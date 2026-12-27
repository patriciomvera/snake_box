import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s24499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135043458626453624) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 9150503904843137646664) (lf 59926403964965) (lf 59926403964965)) (lf 15101206733) (lf 136905641238713)) (node (node (lf 110512261177481) (lf 918826688060915740) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622825) (lf 101164465455116) (lf 16711622825) (lf 16711622825)) (lf 137453719077018) (lf 3490065)) (node (node (lf 114908697043081) (lf 105563719991326) (lf 114908697043081) (lf 114908697043081)) (node (lf 1613893) (lf 97867541135396) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3482023)) (node (node (lf 12953313425) (lf 7600959372857044434988) (lf 12953313425) (lf 12953313425)) (node (lf 114912724082885) (lf 107764488110136) (lf 114912724082885) (lf 114912724082885)) (lf 17114718443) (lf 1135014319085289502))) (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 81372987424776) (lf 130304812884133) (lf 130304812884133)) (lf 1098999269854716100) (lf 16980599027)) (node (node (lf 42333143965709) (lf 17046683676) (lf 42333143965709) (lf 42333143965709)) (node (lf 855787295240175770) (lf 7674701296663068655630) (lf 855787295240175770) (lf 855787295240175770)) (lf 16980353237) (lf 3326245)) (node (node (lf 1237015) (lf 7822320294045380313118) (lf 1237015) (lf 1237015)) (node (lf 5302198343) (lf 8781478931584518651940) (lf 5302198343) (lf 5302198343)) (lf 15638257833) (lf 3359103)) (node (node (lf 95119098552453) (lf 123158724870216) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854109071898132676) (lf 127557308317776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15839592656) (lf 13826023502))) (node (node (node (lf 13221601413) (lf 112159850332176) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 101164197019656) (lf 1466419) (lf 1466419)) (lf 1630359) (lf 139105067245757)) (node (node (lf 918828891648401540) (lf 1117004865827602460) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 68723570745373) (lf 8707628896098669903892) (lf 68723570745373) (lf 68723570745373)) (lf 1876131) (lf 3424585)) (node (node (lf 1777801) (lf 9372080983420424912926) (lf 1777801) (lf 1777801)) (node (lf 128107132035271) (lf 130853024677926) (lf 128107132035271) (lf 128107132035271)) (lf 16846266603) (lf 1008913528579162128)) (node (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 127555295051826) (lf 131405666967695) (lf 131405666967695)) (lf 139104933028083) (lf 1008913531800387648))) (node (node (node (lf 7305658333200028598407) (lf 9298077826646756917264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825508373) (lf 81373255860236) (lf 3825508373) (lf 3825508373)) (lf 16711885001) (lf 14093884496544902529086)) (node (node (lf 927828394321764486) (lf 1144052852273938460) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1441187619047702584) (lf 8560117993903508357140) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3318163)) (node (node (lf 10478164998020038557708) (lf 9150593959243499175976) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13893214411) (lf 1392682) (lf 13893214411) (lf 13893214411)) (lf 139104127639725) (lf 136352529055772)) (node (node (lf 128104447385737) (lf 9298077853035035983936) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 114361826410556) (lf 53331750395977) (lf 53331750395977)) (lf 17114800375) (lf 1135019269370642508)))) (node (node (node (node (lf 1138821) (lf 756683904920027152) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 9372062994310682837068) (lf 33538124849165) (lf 33538124849165)) (lf 15101206673) (lf 1121531563521933496)) (node (node (lf 2885787659) (lf 1116985074618007580) (lf 2885787659) (lf 2885787659)) (node (lf 12819341467) (lf 7674728317161321299980) (lf 12819341467) (lf 12819341467)) (lf 8389402717) (lf 3391773)) (node (node (lf 3422724115) (lf 123155906297886) (lf 3422724115) (lf 3422724115)) (node (lf 117111747322053) (lf 127554355527716) (lf 117111747322053) (lf 117111747322053)) (lf 16040911047) (lf 3424633)) (node (node (lf 1843345) (lf 8265069181109560524844) (lf 1843345) (lf 1843345)) (node (lf 112713566560397) (lf 1507384) (lf 112713566560397) (lf 112713566560397)) (lf 17114718415) (lf 11544059948))) (node (node (node (lf 4630585349) (lf 9297870661063897497616) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674276) (lf 91268592222216) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1098999269653250196) (lf 17114816747)) (node (node (lf 95117487743115) (lf 954868679756480540) (lf 95117487743115) (lf 95117487743115)) (node (lf 1126003272882405530) (lf 129751902421006) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1585320401323098192) (lf 3457327)) (node (node (lf 1302679) (lf 9298077834343338311710) (lf 1302679) (lf 1302679)) (node (lf 13490512007) (lf 9002857874867945439268) (lf 13490512007) (lf 13490512007)) (lf 15638241481) (lf 3506559)) (node (node (lf 1026915284316102818) (lf 116561923440716) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8707854107422429315212) (lf 1900648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662515) (lf 15033983072))) (node (node (node (lf 7231862348606289805445) (lf 136349106503696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825623077) (lf 114358336749576) (lf 3825623077) (lf 3825623077)) (lf 5973385289) (lf 139104127525053)) (node (node (lf 5301739535) (lf 1008919572671741980) (lf 5301739535) (lf 5301739535)) (node (lf 139101174472877) (lf 103364025614356) (lf 139101174472877) (lf 139101174472877)) (lf 1990891) (lf 3457357)) (node (node (lf 2080612379) (lf 112161460944936) (lf 2080612379) (lf 2080612379)) (node (lf 114912455598217) (lf 7010591501604692099110) (lf 114912455598217) (lf 114912455598217)) (lf 16040943819) (lf 107213926793244)) (node (node (lf 57727112241161) (lf 139653010145376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071971074416656582) (lf 7674692312553558081592) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104933028053) (lf 1144021520621748288))) (node (node (node (lf 9740205138888510980100) (lf 864777994168942620) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7852236837) (lf 93467883945996) (lf 7852236837) (lf 7852236837)) (lf 1007709) (lf 140204511707326)) (node (node (lf 44531361898509) (lf 7527028273677414498334) (lf 44531361898509) (lf 44531361898509)) (node (lf 175926223028280) (lf 103364025614356) (lf 175926223028280) (lf 175926223028280)) (lf 15638241477) (lf 3473761)) (node (node (lf 1288063580369010710) (lf 112161729380396) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 13893197963) (lf 103365502009386) (lf 13893197963) (lf 13893197963)) (lf 16980484301) (lf 10940039198)) (node (node (lf 1044928033423917192) (lf 9150512907644345892928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858317001) (lf 7674728344649111994430) (lf 114912858317001) (lf 114912858317001)) (lf 1144050661371822310) (lf 1008922871206674467)))) (node (node (node (node (lf 1138823) (lf 918813493921284112) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856010252) (lf 9298276029010826690656) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12544308438262711230532) (lf 1121530463204868280)) (node (node (lf 13624254603) (lf 12885426204) (lf 13624254603) (lf 13624254603)) (node (lf 16845873331) (lf 134149814779916) (lf 16845873331) (lf 16845873331)) (lf 6241820701) (lf 3522845)) (node (node (lf 801725406134829203) (lf 7379562407478526738462) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 125908377247941) (lf 6789203550022498926628) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 3187075)) (node (node (lf 303139) (lf 112163071557696) (lf 303139) (lf 303139)) (node (lf 114912724033677) (lf 129754989428796) (lf 114912724033677) (lf 114912724033677)) (lf 16040960209) (lf 1116999921515298860))) (node (node (node (lf 4630683653) (lf 94567664025616) (lf 4630683653) (lf 4630683653)) (node (lf 4228210727) (lf 101164197019656) (lf 4228210727) (lf 4228210727)) (lf 974919) (lf 2072701)) (node (node (lf 112709673787525) (lf 1144019866924613660) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362575901) (lf 6789140490831622602772) (lf 4362575901) (lf 4362575901)) (lf 15101272273) (lf 3408193)) (node (node (lf 1237141) (lf 9298086841542593069086) (lf 1237141) (lf 1237141)) (node (lf 1646665) (lf 127554355527716) (lf 1646665) (lf 1646665)) (lf 16712016041) (lf 89619861569552)) (node (node (lf 127004935774343) (lf 139651667968076) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028197556295) (lf 6936804531906789441586) (lf 61028197556295) (lf 61028197556295)) (lf 2007157) (lf 16913031292))) (node (node (node (lf 9597689991) (lf 7527136352371890192400) (lf 9597689991) (lf 9597689991)) (node (lf 4094058517) (lf 6272532573176966791180) (lf 4094058517) (lf 4094058517)) (lf 8120901705) (lf 1139548160517701820)) (node (node (lf 113809185431687) (lf 1008922871206674460) (lf 113809185431687) (lf 113809185431687)) (node (lf 8523358271) (lf 134150351650836) (lf 8523358271) (lf 8523358271)) (lf 1990819) (lf 3375445)) (node (node (lf 1269907) (lf 136350717116456) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443769540) (lf 134151559610406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9224444023324234301610) (lf 107215269134364)) (node (node (lf 57728185999369) (lf 7527172407557188288576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071970524325265550) (lf 103366441533496) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1135043461982863588) (lf 1008916280780783688))) (node (node (node (lf 9731907719) (lf 954849988058529820) (lf 9731907719) (lf 9731907719)) (node (lf 1515577) (lf 103363488743436) (lf 1515577) (lf 1515577)) (lf 1007643) (lf 3211529)) (node (node (lf 1225023080250851340) (lf 9297915704756752678942) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12953575609) (lf 127553281785876) (lf 12953575609) (lf 12953575609)) (lf 15906676901) (lf 3162467)) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 59928820162629) (lf 101167015591986) (lf 59928820162629) (lf 59928820162629)) (lf 139104127590573) (lf 900809546275553310)) (node (node (lf 1400875) (lf 9150539929242110165056) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 134153572876356) (lf 123709085573321) (lf 123709085573321)) (lf 13872496543863466164280) (lf 1135023667417153620)))) (node (node (node (node (lf 1204363) (lf 1134986279256293392) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 6051171642093026263048) (lf 103915460059277) (lf 103915460059277)) (lf 134704738771141) (lf 8389615723)) (node (node (lf 13624500363) (lf 14227767324) (lf 13624500363) (lf 13624500363)) (node (lf 12819194011) (lf 1163278) (lf 12819194011) (lf 12819194011)) (lf 15101305045) (lf 3490079)) (node (node (lf 10182981046450943836164) (lf 8265006123018195828766) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8412634141899923931268) (lf 97867541135396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282196222757367775272) (lf 3416479)) (node (node (lf 1400995) (lf 136352327729216) (lf 1400995) (lf 1400995)) (node (lf 130306960629957) (lf 1556542) (lf 130306960629957) (lf 130306960629957)) (lf 15973843176) (lf 13423370312))) (node (node (node (lf 11074084997) (lf 9150359758868735950864) (lf 11074084997) (lf 11074084997)) (node (lf 7449600043) (lf 114358336749576) (lf 7449600043) (lf 7449600043)) (lf 1777863) (lf 14020088513050675216444)) (node (node (lf 918813498284261508) (lf 1135017065582231580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 68723839311901) (lf 9002749779680795328532) (lf 68723839311901) (lf 68723839311901)) (lf 1892581) (lf 3547567)) (node (node (lf 1515669) (lf 9371900839435329765406) (lf 1515669) (lf 1515669)) (node (lf 57729796874249) (lf 104464745218086) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939) (lf 864780748316999696)) (node (node (lf 1035920284480454790) (lf 138552290541646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758518798) (lf 9002857882564526833714) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8389599349) (lf 918841539252813888))) (node (node (node (lf 11208351879) (lf 9371810759746200797200) (lf 11208351879) (lf 11208351879)) (node (lf 7852154901) (lf 8781289767206029213708) (lf 7852154901) (lf 7852154901)) (lf 1777877) (lf 1720444884832141422)) (node (node (lf 711647915559436422) (lf 1117015860944044060) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 17114341567) (lf 9002812830075578630164) (lf 17114341567) (lf 17114341567)) (lf 7047258181) (lf 3539285)) (node (node (lf 10478164980977407000588) (lf 8265006128515753967656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262142083443769480) (lf 104465013653546) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16980484331) (lf 116559171977244)) (node (node (lf 128105521160359) (lf 9371846814931498893376) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523155985) (lf 7231979464182001549372) (lf 44535523155985) (lf 44535523155985)) (lf 1135043461982748884) (lf 927853686511222860))) (node (node (node (lf 11342520453) (lf 1144001175226662940) (lf 11342520453) (lf 11342520453)) (node (lf 66524816023593) (lf 127552744914956) (lf 66524816023593) (lf 66524816023593)) (lf 1810587) (lf 3375377)) (node (node (lf 114908697059469) (lf 7527046288075924013086) (lf 114908697059469) (lf 114908697059469)) (node (lf 565315) (lf 6789149506826970382372) (lf 565315) (lf 565315)) (lf 1892455) (lf 3342697)) (node (node (lf 855771350710796430) (lf 7527136367765052981292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344827939109294114947140) (lf 134152364916786) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999) (lf 954852741804097566)) (node (node (lf 1053936882281627786) (lf 9371954901322555981888) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448465) (lf 134155988795496) (lf 14027448465) (lf 14027448465)) (lf 13872496542763149099064) (lf 1135030259721961539))))) (node (node (node (node (node (lf 90117) (lf 1144050657881211000) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 9298086864632337252424) (lf 33538124898317) (lf 33538124898317)) (lf 14027432081) (lf 136905641107641)) (node (node (lf 13490266249) (lf 927833887449874460) (lf 13490266249) (lf 13490266249)) (node (lf 136352328261800) (lf 7674692288364302270476) (lf 136352328261800) (lf 136352328261800)) (lf 1810525) (lf 3522833)) (node (node (lf 14026940557) (lf 109961766567966) (lf 14026940557) (lf 14026940557)) (node (lf 46734412161093) (lf 101166076067876) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863) (lf 3252619)) (node (node (lf 15100797073) (lf 9150485875051465343020) (lf 15100797073) (lf 15100797073)) (node (lf 130306155323595) (lf 127555697705016) (lf 130306155323595) (lf 130306155323595)) (lf 16040943823) (lf 1144003926154002462))) (node (node (node (lf 7158066364012550996100) (lf 7084261372214724771856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 81372987424776) (lf 130303739076749) (lf 130303739076749)) (lf 990910679573102740) (lf 16980599019)) (node (node (lf 42334217707533) (lf 900825483422728220) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004373065187498) (lf 7674728318260832927758) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 16980353229) (lf 3162411)) (node (node (lf 2080563219) (lf 9371846796239801221150) (lf 2080563219) (lf 2080563219)) (node (lf 6912860231) (lf 9002839860469435924516) (lf 6912860231) (lf 6912860231)) (lf 136904835915977) (lf 3383707)) (node (node (lf 125905692598437) (lf 136352864600136) (lf 125905692598437) (lf 125905692598437)) (node (lf 8117504253868195217548) (lf 130855843250256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1990771) (lf 14228414548))) (node (node (node (lf 11074183301) (lf 113259361976336) (lf 11074183301) (lf 11074183301)) (node (lf 16308920467) (lf 7010609499510527197192) (lf 16308920467) (lf 16308920467)) (lf 2023575) (lf 139105067180221)) (node (node (lf 1171471) (lf 1135019264605519900) (lf 1171471) (lf 1171471)) (node (lf 12953559213) (lf 93468420816916) (lf 12953559213) (lf 12953559213)) (lf 1925351) (lf 3539273)) (node (node (lf 1777849) (lf 94569274638376) (lf 1777849) (lf 1777849)) (node (lf 128106595147913) (lf 1359910) (lf 128106595147913) (lf 128106595147913)) (lf 15906726091) (lf 1144021517400522768)) (node (node (lf 57727112241189) (lf 139652204838996) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 129754318340146) (lf 113813078204559) (lf 113813078204559)) (lf 136905641320661) (lf 1116999922857476160))) (node (node (node (lf 1122313) (lf 9372080975723843518480) (lf 1122313) (lf 1122313)) (node (lf 7852204069) (lf 90169349013516) (lf 7852204069) (lf 7852204069)) (lf 1777865) (lf 140204310388927)) (node (node (lf 927828394254614662) (lf 92369580261406) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1441187619047702584) (lf 9002839851673342902292) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6778560549) (lf 3375457)) (node (node (lf 1302559) (lf 9298167911833444024360) (lf 1302559) (lf 1302559)) (node (lf 15772262603) (lf 8560090984400371990570) (lf 15772262603) (lf 15772262603)) (lf 16980484325) (lf 138551552344092)) (node (node (lf 128105521160329) (lf 9371864829330008408128) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388905489) (lf 127555966140476) (lf 44535388905489) (lf 44535388905489)) (lf 16712130791) (lf 1144026466477916236)))) (node (node (node (node (lf 1204357) (lf 9663905808) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 9372062995410194464846) (lf 59927477723173) (lf 59927477723173)) (lf 8265082710607389065360) (lf 1121531563521802424)) (node (node (lf 9597722763) (lf 1134999473395925020) (lf 9597722763) (lf 9597722763)) (node (lf 16845889725) (lf 107761535320076) (lf 16845889725) (lf 16845889725)) (lf 6510321693) (lf 3440925)) (node (node (lf 10403094675) (lf 136350046027806) (lf 10403094675) (lf 10403094675)) (node (lf 125907840344261) (lf 129753378816036) (lf 125907840344261) (lf 125907840344261)) (lf 16040911015) (lf 3449251)) (node (node (lf 1843393) (lf 9150512896649229615148) (lf 1843393) (lf 1843393)) (node (lf 130305886871693) (lf 104466221613116) (lf 130305886871693) (lf 130305886871693)) (lf 140203773485263) (lf 900827139401121836))) (node (node (node (lf 1409392645) (lf 9371657637358869921808) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 91268592222216) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 729159) (lf 2089211)) (node (node (lf 112709673787531) (lf 1008911876090232860) (lf 112709673787531) (lf 112709673787531)) (node (lf 1126004372394033306) (lf 134149948997646) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 193520556802136) (lf 3506485)) (node (node (lf 1237127) (lf 9371864810638310735902) (lf 1237127) (lf 1237127)) (node (lf 15503843527) (lf 103365099356196) (lf 15503843527) (lf 15503843527)) (lf 15638241449) (lf 3539327)) (node (node (lf 8412490009117514285188) (lf 123158993305676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854109071898083468) (lf 1933420) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880243) (lf 16644333688))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (node (lf 3825623061) (lf 129751499767816) (lf 3825623061) (lf 3825623061)) (lf 8120901717) (lf 1139548161054703836)) (node (node (lf 5301854223) (lf 1117005965339246620) (lf 5301854223) (lf 5301854223)) (node (lf 138551351550124) (lf 107762072190996) (lf 138551351550124) (lf 138551351550124)) (lf 1925315) (lf 3359055)) (node (node (lf 10671579283) (lf 113260972589096) (lf 10671579283) (lf 10671579283)) (node (lf 119310502109321) (lf 101166210285606) (lf 119310502109321) (lf 119310502109321)) (lf 16040943787) (lf 1335324)) (node (node (lf 31338833158153) (lf 138555109113976) (lf 31338833158153) (lf 31338833158153)) (node (lf 936862535504150670) (lf 8560136028093227171896) (lf 936862535504150670) (lf 936862535504150670)) (lf 136905641205973) (lf 918844288233209928))) (node (node (node (lf 9740205152082650513412) (lf 900806791724777500) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852236821) (lf 93467883945996) (lf 7852236821) (lf 7852236821)) (lf 761883) (lf 140204243271870)) (node (node (lf 44531361898505) (lf 7600815249972386922526) (lf 44531361898505) (lf 44531361898505)) (node (lf 175926223011896) (lf 9002866873271107174420) (lf 175926223011896) (lf 175926223011896)) (lf 15638241445) (lf 3490145)) (node (node (lf 1288063580369010702) (lf 113261241024556) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8634004080183119200394) (lf 114360618450986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980484269) (lf 13087522846)) (node (node (lf 8560118005452542083208) (lf 9298086860234290741312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 123709085573325) (lf 134153170223166) (lf 123709085573325) (lf 123709085573325)) (lf 2039929) (lf 1008922871206674499)))) (node (node (node (node (lf 1204359) (lf 927820693310242832) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 9372081032898448162936) (lf 103915460059301) (lf 103915460059301)) (lf 12544200349672429617172) (lf 2056315)) (node (node (lf 11476787339) (lf 13422362652) (lf 11476787339) (lf 11476787339)) (node (lf 12684976283) (lf 6936642382528994508814) (lf 12684976283) (lf 12684976283)) (lf 8389369933) (lf 3359007)) (node (node (lf 1220629) (lf 7527136360068471586846) (lf 1220629) (lf 1220629)) (node (lf 117111747289221) (lf 6936777502612443775012) (lf 117111747289221) (lf 117111747289221)) (lf 66527500509225) (lf 3219847)) (node (node (lf 352291) (lf 113262583201856) (lf 352291) (lf 352291)) (node (lf 130306960662733) (lf 1540156) (lf 130306960662733) (lf 130306960662733)) (lf 16040927441) (lf 12886237248))) (node (node (node (lf 4630814725) (lf 7084324422609508073488) (lf 4630814725) (lf 4630814725)) (node (lf 2886000655) (lf 103363220307976) (lf 2886000655) (lf 2886000655)) (lf 581655) (lf 68727329366077)) (node (node (lf 112711552868493) (lf 918844280247222300) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389140541) (lf 6936714443421567451156) (lf 8389140541) (lf 8389140541)) (lf 123709823844560) (lf 3440961)) (node (node (lf 1237129) (lf 9371873817837565493278) (lf 1237129) (lf 1237129)) (node (lf 57729796874309) (lf 129753378816036) (lf 57729796874309) (lf 57729796874309)) (lf 15638012073) (lf 107212047613968)) (node (node (lf 92370185240710) (lf 116562057658446) (lf 92370185240710) (lf 92370185240710)) (node (lf 12322920481182758551622) (lf 7674674294856513683506) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8121131123) (lf 17046986878))) (node (node (node (lf 11208302727) (lf 7600923328666862616592) (lf 11208302727) (lf 11208302727)) (node (lf 7852236851) (lf 78074720927756) (lf 7852236851) (lf 7852236851)) (lf 15101272277) (lf 9335178535360133824700)) (node (node (lf 113810124972175) (lf 1117009263874179100) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823350956063) (lf 1212436) (lf 69823350956063) (lf 69823350956063)) (lf 8929278100447367282850) (lf 3391829)) (node (node (lf 1269899) (lf 138549740404776) (lf 1269899) (lf 1269899)) (node (lf 7969930299079227113608) (lf 97867943788586) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 109964249595932)) (node (node (lf 101716168335525) (lf 7822320312737077985344) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712209) (lf 8560145035292481929272) (lf 1712209) (lf 1712209)) (lf 1135043461982863572) (lf 1117002671837872200))) (node (node (node (lf 11342520455) (lf 1008893184392282140) (lf 11342520455) (lf 11342520455)) (node (lf 4362543145) (lf 104463000387596) (lf 4362543145) (lf 4362543145)) (lf 1558312547454107674) (lf 3293449)) (node (node (lf 1225023080250851336) (lf 94568603549726) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953559225) (lf 129752305074196) (lf 12953559225) (lf 12953559225)) (lf 16443547845) (lf 3309923)) (node (node (lf 10671579279) (lf 138550008840236) (lf 10671579279) (lf 10671579279)) (node (lf 44535388872717) (lf 107764085456946) (lf 44535388872717) (lf 44535388872717)) (lf 130307497500845) (lf 900827138461597726)) (node (node (lf 10994736873683535806474) (lf 9298113881832055013440) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027448521) (lf 127557308317776) (lf 14027448521) (lf 14027448521)) (lf 13872496543863466033208) (lf 1144030866671910996)))) (node (node (node (node (lf 1335435) (lf 1143993478645252112) (lf 1335435) (lf 1335435)) (node (lf 130304812884139) (lf 78074452492296) (lf 130304812884139) (lf 130304812884139)) (lf 134704738771093) (lf 8523833459)) (node (node (lf 1155085) (lf 15033171996) (lf 1155085) (lf 1155085)) (node (lf 16845889707) (lf 6936804512115580141582) (lf 16845889707) (lf 16845889707)) (lf 15101305037) (lf 3522847)) (node (node (lf 14295408787) (lf 9150449838557864919070) (lf 14295408787) (lf 14295408787)) (node (lf 8412670170696942895236) (lf 6936804524210208047140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282196222757233557544) (lf 3441021)) (node (node (lf 1466531) (lf 138551351017536) (lf 1466531) (lf 1466531)) (node (lf 121509793800333) (lf 114362363281476) (lf 121509793800333) (lf 121509793800333)) (lf 130857723298000) (lf 13691543628))) (node (node (node (lf 13221568645) (lf 9371720687753653223440) (lf 13221568645) (lf 13221568645)) (node (lf 7449600039) (lf 127552476479496) (lf 7449600039) (lf 7449600039)) (lf 2023641) (lf 14020088513050138345532)) (node (node (lf 7527046280383705464964) (lf 1144024264971190300) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094009373) (lf 90169885884436) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 3195205)) (node (node (lf 1777813) (lf 9371954882630858309662) (lf 1777813) (lf 1777813)) (node (lf 99135754527527676485877828) (lf 107763280150566) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742763) (lf 878307490117713936)) (node (node (lf 126455045701766) (lf 139651802185806) (lf 126455045701766) (lf 126455045701766)) (node (lf 12322920480632667160590) (lf 103366038880306) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8121131109) (lf 954868685058244672))) (node (node (node (lf 13355835527) (lf 9298059812248247402512) (lf 13355835527) (lf 13355835527)) (node (lf 4094107685) (lf 78074720927756) (lf 4094107685) (lf 4094107685)) (lf 15101272265) (lf 1720444884832141374)) (node (node (lf 7600770206283894702214) (lf 1144037459110920220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 17114325151) (lf 97866467393556) (lf 17114325151) (lf 17114325151)) (lf 7047258149) (lf 3359063)) (node (node (lf 10478164998020038606868) (lf 9150449844055423057960) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8560262142083443753096) (lf 114360618450986) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726093) (lf 116561319460892)) (node (node (lf 128104447402121) (lf 7600977398250670227520) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 7674701321951836094524) (lf 53331750412361) (lf 53331750412361)) (lf 2023543) (lf 954875284275494988))) (node (node (node (lf 13490004101) (lf 11274616860) (lf 13490004101) (lf 13490004101)) (node (lf 12953526441) (lf 129751768203276) (lf 12953526441) (lf 12953526441)) (lf 2056395) (lf 3408145)) (node (node (lf 9731956873) (lf 7600833264370896437278) (lf 9731956873) (lf 9731956873)) (node (lf 1614019) (lf 6936723459416915230756) (lf 1614019) (lf 1614019)) (lf 7449944167) (lf 3178861)) (node (node (lf 1302673) (lf 7600923344060025405484) (lf 1302673) (lf 1302673)) (node (lf 100344237589254090412032012) (lf 1458226) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826438324303) (lf 954870333990141982)) (node (node (lf 1417261) (lf 9298276011418640646208) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 134156257230956) (lf 123709085556937) (lf 123709085556937)) (lf 136905775554793) (lf 1135030264486920288))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052856904466556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 9150512914241415659596) (lf 59927477723179) (lf 59927477723179)) (lf 15101206729) (lf 136904835801273)) (node (node (lf 7379454313395251101828) (lf 954855485616750620) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819341491) (lf 103363488743436) (lf 12819341491) (lf 12819341491)) (lf 6510321749) (lf 3195157)) (node (node (lf 14026940553) (lf 112160789856286) (lf 14026940553) (lf 14026940553)) (node (lf 97926681079912863791333380) (lf 103365099356196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831) (lf 3375481)) (node (node (lf 15101075615) (lf 8265060173910305767468) (lf 15101075615) (lf 15101075615)) (node (lf 114912724082829) (lf 129754720993336) (lf 114912724082829) (lf 114912724082829)) (lf 17114718439) (lf 1144021518340046878))) (node (node (node (lf 872488965) (lf 7379409277394614468624) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 90169080578056) (lf 130304812884109) (lf 130304812884109)) (lf 1098999269854716052) (lf 2072827)) (node (node (lf 42334217805837) (lf 918839882200645660) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004373065187482) (lf 107761669537806) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1135030266232471756) (lf 3457325)) (node (node (lf 2080563207) (lf 8265060166213724373022) (lf 2080563207) (lf 2080563207)) (node (lf 13893181639) (lf 101166076067876) (lf 13893181639) (lf 13893181639)) (lf 136904835915945) (lf 3408255)) (node (node (lf 125905692565637) (lf 138551887888456) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 1704016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577896691) (lf 14228676692))) (node (node (node (lf 13221666949) (lf 116557896908816) (lf 13221666949) (lf 13221666949)) (node (lf 133052920774802) (lf 103363220307976) (lf 133052920774802) (lf 133052920774802)) (lf 135254427353238) (lf 139104664527037)) (node (node (lf 2080514063) (lf 1144026463994478620) (lf 2080514063) (lf 2080514063)) (node (lf 16980123837) (lf 97866467393556) (lf 16980123837) (lf 16980123837)) (lf 1990887) (lf 3375437)) (node (node (lf 972878684649324680) (lf 105564391079976) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 119311039013061) (lf 8560090982201348735014) (lf 119311039013061) (lf 119311039013061)) (lf 15906726059) (lf 89620801110044)) (node (node (lf 31338833174537) (lf 136354475212896) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717199) (lf 134152364916786) (lf 131405532717199) (lf 131405532717199)) (lf 139104664576213) (lf 1135014321366990912))) (node (node (node (lf 40134926016521) (lf 756691601501437980) (lf 40134926016521) (lf 40134926016521)) (node (lf 7852204053) (lf 90169349013516) (lf 7852204053) (lf 7852204053)) (lf 2040025) (lf 140204511772910)) (node (node (lf 1187857) (lf 7084306415907579953182) (lf 1187857) (lf 1187857)) (node (lf 1441187619047702584) (lf 101165002326036) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906709733) (lf 3408225)) (node (node (lf 34636696870935) (lf 105564659515436) (lf 34636696870935) (lf 34636696870935)) (node (lf 13758980235) (lf 97867943788586) (lf 13758980235) (lf 13758980235)) (lf 15906676941) (lf 139651063988252)) (node (node (lf 828755251310133384) (lf 7822347334334842257472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750395921) (lf 129754989428796) (lf 53331750395921) (lf 53331750395921)) (lf 17114783987) (lf 1144026468625399884)))) (node (node (node (node (lf 1335429) (lf 864770297587531792) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 9150593983432754987092) (lf 59926403915789) (lf 59926403915789)) (lf 1744981) (lf 9187586568371679461560)) (node (node (lf 10403029131) (lf 1144006672784883740) (lf 10403029131) (lf 10403029131)) (node (lf 12685041835) (lf 114358605185036) (lf 12685041835) (lf 12685041835)) (lf 6241820749) (lf 3473693)) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (node (lf 125908377215173) (lf 134151425392676) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927) (lf 3506553)) (node (node (lf 15101075601) (lf 9371954890327439704108) (lf 15101075601) (lf 15101075601)) (node (lf 121510062301381) (lf 107764756545596) (lf 121510062301381) (lf 121510062301381)) (lf 1144045712696983758) (lf 918841537910636588))) (node (node (node (lf 2483134469) (lf 92368640737296) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674252) (lf 93467615510536) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 974937) (lf 2056435)) (node (node (lf 112711552835723) (lf 1116998268757737500) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548349) (lf 90169885884436) (lf 1548349) (lf 1548349)) (lf 193520556802128) (lf 3350935)) (node (node (lf 10671546515) (lf 7822347315643144585246) (lf 10671546515) (lf 10671546515)) (node (lf 13893165191) (lf 104464611000356) (lf 13893165191) (lf 13893165191)) (lf 136904835899561) (lf 1597475)) (node (node (lf 1026913085091496068) (lf 136353133035596) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 1949806) (lf 1695823) (lf 1695823)) (lf 16846315699) (lf 16644595832))) (node (node (node (lf 1006706695) (lf 139647641436176) (lf 1006706695) (lf 1006706695)) (node (lf 7852204083) (lf 134149546344456) (lf 7852204083) (lf 7852204083)) (lf 6510288969) (lf 1139548161054703804)) (node (node (lf 87420906365067) (lf 1135020364117164060) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564735) (lf 127553281785876) (lf 1564735) (lf 1564735)) (lf 1925283) (lf 3457359)) (node (node (lf 10671579275) (lf 116559507521576) (lf 10671579275) (lf 10671579275)) (node (lf 128106595131529) (lf 8560136018197622521894) (lf 128106595131529) (lf 128106595131529)) (lf 16846250155) (lf 1597468)) (node (node (lf 57728185999397) (lf 139654620758136) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071971074416656526) (lf 8707709980683172020280) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 139104664461525) (lf 927851487487967304))) (node (node (node (lf 9740205152083120300038) (lf 918821190502694940) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7852040213) (lf 97865930522636) (lf 7852040213) (lf 7852040213)) (lf 1007691) (lf 1148555360443678910)) (node (node (lf 44531361882121) (lf 7822176178857304195102) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115691421881) (lf 104463537258516) (lf 106115691421881) (lf 106115691421881)) (lf 16443613413) (lf 3514795)) (node (node (lf 1288063580368977934) (lf 116559775957036) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1679437) (lf 129753781469226) (lf 1679437) (lf 1679437)) (lf 15906480301) (lf 864780749256523806)) (node (node (lf 1044936279962468488) (lf 9371873836529263165504) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027448525) (lf 114362363281476) (lf 14027448525) (lf 14027448525)) (lf 66528306077753) (lf 1008922877850550356)))) (node (node (node (node (lf 1335431) (lf 1008885487810871312) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 76974940848136) (lf 95119232770189) (lf 95119232770189)) (lf 12544308438262711230484) (lf 8523849851)) (node (node (lf 13624270987) (lf 13690830876) (lf 13624270987) (lf 13624270987)) (node (lf 16845873323) (lf 103363622961166) (lf 16845873323) (lf 16845873323)) (lf 6241755165) (lf 3408159)) (node (node (lf 1946329093) (lf 7600923336363444011038) (lf 1946329093) (lf 1946329093)) (node (lf 8412670172896167502018) (lf 7674647265562168016932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282196222757368004648) (lf 3375485)) (node (node (lf 1351843) (lf 116561118134336) (lf 1351843) (lf 1351843)) (node (lf 121510062301325) (lf 114361960628286) (lf 121510062301325) (lf 121510062301325)) (lf 15906709713) (lf 13087801408))) (node (node (node (lf 9463472261) (lf 7527046280379342618640) (lf 9463472261) (lf 9463472261)) (node (lf 7449436199) (lf 104462731952136) (lf 7449436199) (lf 7449436199)) (lf 974871) (lf 14020088513050675347548)) (node (node (lf 112711552835717) (lf 954873077803057180) (lf 112711552835717) (lf 112711552835717)) (node (lf 35738221912093) (lf 7010501419716539875348) (lf 35738221912093) (lf 35738221912093)) (lf 843877) (lf 3506497)) (node (node (lf 1515671) (lf 9150539910550412492830) (lf 1515671) (lf 1515671)) (node (lf 44535120437257) (lf 134151425392676) (lf 44535120437257) (lf 44535120437257)) (lf 136904835670185) (lf 10939924496)) (node (node (lf 126455112851618) (lf 123159127523406) (lf 126455112851618) (lf 126455112851618)) (node (lf 12322785372643846045710) (lf 9002839868166017318962) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 68727329415253) (lf 17047249022))) (node (node (node (lf 13355786375) (lf 9150449830861283524624) (lf 13355786375) (lf 13355786375)) (node (lf 3422855189) (lf 8559928838321111941132) (lf 3422855189) (lf 3422855189)) (lf 14564368585) (lf 1139544861982818492)) (node (node (lf 113810124955787) (lf 1135023662652096540) (lf 113810124955787) (lf 113810124955787)) (node (lf 8523341855) (lf 6936777493816350752788) (lf 8523341855) (lf 8523341855)) (lf 7315726437) (lf 3424597)) (node (node (lf 33537050976269) (lf 139649252048936) (lf 33537050976269) (lf 33537050976269)) (node (lf 8560226109437932765320) (lf 101166478721066) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68726792233005) (lf 112163272884252)) (node (node (lf 92919941079177) (lf 9150485886046581620800) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 129754720993336) (lf 44535523156041) (lf 44535523156041)) (lf 1117027414004498644) (lf 1135017070347386952))) (node (node (node (lf 13490004103) (lf 1116979577059786780) (lf 13490004103) (lf 13490004103)) (node (lf 8120705081) (lf 107761535320076) (lf 8120705081) (lf 8120705081)) (lf 1810635) (lf 3326217)) (node (node (lf 1225023080250834952) (lf 7084324430306089467934) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 106115624304824) (lf 134150351650836) (lf 106115624304824) (lf 106115624304824)) (lf 16443547813) (lf 3211625)) (node (node (lf 12819095707) (lf 139649520484396) (lf 12819095707) (lf 12819095707)) (node (lf 59928820162573) (lf 127555295051826) (lf 59928820162573) (lf 59928820162573)) (lf 139104127393965) (lf 918841536971112478)) (node (node (lf 11611234443) (lf 9371900858127027437632) (lf 11611234443) (lf 11611234443)) (node (lf 114912858284177) (lf 129756331606096) (lf 114912858284177) (lf 114912858284177)) (lf 113643491687329514818043960) (lf 1117015865977405536)))) (node (node (node (node (lf 1597579) (lf 6198817656675055681552) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 6567680476157833232392) (lf 130303739125901) (lf 130303739125901)) (lf 134705007206549) (lf 8523833451)) (node (node (lf 42333143932939) (lf 16643981340) (lf 42333143932939) (lf 42333143932939)) (node (lf 12013887643) (lf 7231970431693979353102) (lf 12013887643) (lf 12013887643)) (lf 16980386013) (lf 3178789)) (node (node (lf 14295408773) (lf 9298023791147809767454) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172895966150788) (lf 7010591500505180471332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16712016103) (lf 3506557)) (node (node (lf 3020234789) (lf 139650862661696) (lf 3020234789) (lf 3020234789)) (node (lf 130305886822541) (lf 127556503011396) (lf 130305886822541) (lf 130305886822541)) (lf 15973843152) (lf 13691805772))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (node (lf 7449403407) (lf 1114120) (lf 7449403407) (lf 7449403407)) (lf 1777815) (lf 114852565098911132447113276)) (node (node (lf 918828891648401546) (lf 954875276826345500) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8389107757) (lf 6789149498030877360148) (lf 8389107757) (lf 8389107757)) (lf 1990885) (lf 3293509)) (node (node (lf 12416360585) (lf 9298275992726942973982) (lf 12416360585) (lf 12416360585)) (node (lf 99135754527527676485877768) (lf 114360350015526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449960491) (lf 900827137522073616)) (node (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (node (lf 131405666967755) (lf 8560145031993947045938) (lf 131405666967755) (lf 131405666967755)) (lf 8121131093) (lf 954870336271843392))) (node (node (node (lf 11208417415) (lf 8265060158517142978576) (lf 11208417415) (lf 11208417415)) (node (lf 4094107669) (lf 81373255860236) (lf 4094107669) (lf 4094107669)) (lf 16711950553) (lf 1720444884832075838)) (node (node (lf 927820697673220230) (lf 1135043453861691420) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 139650863194270) (lf 6936804515414115024916) (lf 139650863194270) (lf 139650863194270)) (lf 7852630117) (lf 3359067)) (node (node (lf 10478164998020038606860) (lf 9298023796645367906344) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663051) (lf 127554758180906) (lf 1663051) (lf 1663051)) (lf 15906726061) (lf 123156241842204)) (node (node (lf 101716168319113) (lf 8265060184905422045248) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523123217) (lf 8560145037491505184828) (lf 44535523123217) (lf 44535523123217)) (lf 8523817079) (lf 1008918479804039244))) (node (node (node (lf 11342585993) (lf 864783491727163420) (lf 11342585993) (lf 11342585993)) (node (lf 136902151184553) (lf 1146892) (lf 136902151184553) (lf 136902151184553)) (lf 1663131) (lf 3440913)) (node (node (lf 14026940559) (lf 7822194193255813709854) (lf 14026940559) (lf 14026940559)) (node (lf 1630403) (lf 91270471270436) (lf 1630403) (lf 1630403)) (lf 7047274535) (lf 3195245)) (node (node (lf 1581215) (lf 9371810775139363586092) (lf 1581215) (lf 1581215)) (node (lf 100344827939109294114947084) (lf 103366441533496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826438291535) (lf 1008895937332641822)) (node (node (lf 33538124898341) (lf 9372062987713613070400) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027432137) (lf 134156391448686) (lf 14027432137) (lf 14027432137)) (lf 136905775554745) (lf 1144037461594194016))))) (node (node (node (node (node (lf 1106053) (lf 711647907975233552) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 9298167931624653324364) (lf 59926403964941) (lf 59926403964941)) (lf 14027399313) (lf 1121531563521933528)) (node (node (lf 1006739467) (lf 1008898681950502940) (lf 1006739467) (lf 1006739467)) (node (lf 12819341483) (lf 7674701295563557027852) (lf 12819341483) (lf 12819341483)) (lf 6510321741) (lf 3375389)) (node (node (lf 936828446616682632) (lf 116558836432926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97926681115941660810297348) (lf 104464611000356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527) (lf 3408249)) (node (node (lf 1581201) (lf 9150503889449974857772) (lf 1581201) (lf 1581201)) (node (lf 130305886871749) (lf 134152767569976) (lf 130305886871749) (lf 130305886871749)) (lf 16040911055) (lf 11275624488))) (node (node (node (lf 1409359877) (lf 7526983229984559317008) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 90169080578056) (lf 846771849111306380) (lf 846771849111306380)) (lf 1098997070629994644) (lf 17114816755)) (node (node (lf 81000834017446539126980612) (lf 927847081589604380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126004373065121946) (lf 114358739402766) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1843297) (lf 3359023)) (node (node (lf 1237139) (lf 9150503881753393463326) (lf 1237139) (lf 1237139)) (node (lf 15503794375) (lf 8560136017098110894116) (lf 15503794375) (lf 15503794375)) (lf 16712016101) (lf 3473791)) (node (node (lf 774711505958748292) (lf 139651399532616) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854109071898132620) (lf 129757942218856) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846332147) (lf 15033720928))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (node (lf 4094107699) (lf 7674728314962298044424) (lf 4094107699) (lf 4094107699)) (lf 6510288981) (lf 139104664395965)) (node (node (lf 43432789811215) (lf 954876376337989660) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 101165002326036) (lf 16980091053) (lf 16980091053)) (lf 1892547) (lf 3391821)) (node (node (lf 1269787) (lf 109962437656616) (lf 1269787) (lf 1269787)) (node (lf 128107132035269) (lf 6936804525309719674918) (lf 128107132035269) (lf 128107132035269)) (lf 16846282987) (lf 107212987154460)) (node (node (lf 57728185999399) (lf 138553498501216) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 7231970454783723536440) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028069) (lf 1144019869408149568))) (node (node (node (lf 9740061023700435124228) (lf 10603446300) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4093943829) (lf 6789149493632830849036) (lf 4093943829) (lf 4093943829)) (lf 761931) (lf 140204511772862)) (node (node (lf 9346855575561) (lf 7379454321087469649950) (lf 9346855575561) (lf 9346855575561)) (node (lf 175926223028284) (lf 9002857866071852417044) (lf 175926223028284) (lf 175926223028284)) (lf 16443580645) (lf 3440993)) (node (node (lf 1288046537603203086) (lf 109962706092076) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 15772278987) (lf 101166478721066) (lf 15772278987) (lf 15772278987)) (lf 15906676909) (lf 756694358199435294)) (node (node (lf 1044936279962468516) (lf 8265069192104676802624) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750363153) (lf 134153036005436) (lf 53331750363153) (lf 53331750363153)) (lf 17114783975) (lf 954876381639639118)))) (node (node (node (node (lf 1597573) (lf 900799095143366672) (lf 1597573) (lf 1597573)) (node (lf 59927477723149) (lf 9298167936022699835476) (lf 59927477723149) (lf 59927477723149)) (lf 64327135043605) (lf 1121531562716496056)) (node (node (lf 11476770955) (lf 11543085084) (lf 11476770955) (lf 11476770955)) (node (lf 12685041819) (lf 129751768203276) (lf 12685041819) (lf 12685041819)) (lf 8389369941) (lf 3490077)) (node (node (lf 12013723795) (lf 139648580960286) (lf 12013723795) (lf 12013723795)) (node (lf 117111478853765) (lf 1343524) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959) (lf 3539321)) (node (node (lf 123158188507280) (lf 109964048269376) (lf 123158188507280) (lf 123158188507280)) (node (lf 130306155323589) (lf 114361826410556) (lf 130306155323589) (lf 130306155323589)) (lf 16040960233) (lf 1008913530458210348))) (node (node (node (lf 4630618117) (lf 8264898028930557345808) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 97865662087176) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 729111) (lf 2056427)) (node (node (lf 95117487743109) (lf 1135012667535654940) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362575917) (lf 6567779561946705330196) (lf 4362575917) (lf 4362575917)) (lf 193520556769360) (lf 3375425)) (node (node (lf 10671546503) (lf 9150512888952648220702) (lf 10671546503) (lf 10671546503)) (node (lf 8486430125394151096454) (lf 114360215797796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712016073) (lf 139651063988259)) (node (node (lf 1026915284114751620) (lf 138552156323916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 61028331806735) (lf 1998964) (lf 61028331806735) (lf 61028331806735)) (lf 1126035163149394098) (lf 16912769148))) (node (node (node (lf 2617319431) (lf 7379562399781945344016) (lf 2617319431) (lf 2617319431)) (node (lf 4094058533) (lf 6051171644292049518604) (lf 4094058533) (lf 4094058533)) (lf 8120967257) (lf 1139548161054572732)) (node (node (lf 87420906365063) (lf 1144027563506122780) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362592287) (lf 129752305074196) (lf 4362592287) (lf 4362592287)) (lf 1990851) (lf 3539279)) (node (node (lf 1302683) (lf 123156577386536) (lf 1302683) (lf 1302683)) (node (lf 128107668971721) (lf 103365233573926) (lf 128107668971721) (lf 128107668971721)) (lf 15772246187) (lf 105564055535644)) (node (node (lf 57727112224777) (lf 139654889193596) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071971074416623758) (lf 9002857885863061717048) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 9298276040563618513108) (lf 954873085252239432))) (node (node (node (lf 9740205152083120300036) (lf 927828389891653660) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11363716799950965997588) (lf 101164465455116) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 614427) (lf 3293443)) (node (node (lf 10035389073414974177288) (lf 8264898036627138740254) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953575613) (lf 107762072190996) (lf 12953575613) (lf 12953575613)) (lf 15906676933) (lf 3539297)) (node (node (lf 10551816850382935736334) (lf 123156845821996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 59928551710789) (lf 134151828045866) (lf 59928551710789) (lf 59928551710789)) (lf 139104127590605) (lf 878307491057238046)) (node (node (lf 1044936279962452104) (lf 8265096213702441074752) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912858316945) (lf 129755526299716) (lf 114912858316945) (lf 114912858316945)) (lf 13872496543863466164312) (lf 1117009268907638868)))) (node (node (node (node (lf 1597575) (lf 1116971880478375952) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 5460875831733246869512) (lf 130303739125925) (lf 130303739125925)) (lf 12544308438262509764628) (lf 8389615731)) (node (node (lf 11476885643) (lf 13825064988) (lf 11476885643) (lf 11476885643)) (node (lf 12819259563) (lf 114358739402766) (lf 12819259563) (lf 12819259563)) (lf 8389369885) (lf 3473695)) (node (node (lf 5704491029) (lf 7822284265248361283614) (lf 5704491029) (lf 5704491029)) (node (lf 7822338331541218279556) (lf 9002812838871671652388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282128667113555558440) (lf 3391869)) (node (node (lf 1368227) (lf 123158187999296) (lf 1368227) (lf 1368227)) (node (lf 130306155323533) (lf 129755123646526) (lf 130306155323533) (lf 130306155323533)) (lf 130857723298000) (lf 13423108168))) (node (node (node (lf 10000343173) (lf 7822194185559232315408) (lf 10000343173) (lf 10000343173)) (node (lf 4228210703) (lf 107761266884616) (lf 4228210703) (lf 4228210703)) (lf 1540295949652901910) (lf 14020088513050675347516)) (node (node (lf 774698310208405636) (lf 1117002666804314140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 68723839311917) (lf 7674584206371291693076) (lf 68723839311917) (lf 68723839311917)) (lf 106994141370981130044981282) (lf 3522881)) (node (node (lf 1220745) (lf 9298113863140357341214) (lf 1220745) (lf 1220745)) (node (lf 57729259970569) (lf 101166210285606) (lf 57729259970569) (lf 57729259970569)) (lf 9150634525732254580904) (lf 13087408144)) (node (node (lf 1035920284480454790) (lf 136353267253326) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551566) (lf 101167015591986) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 68727597867093) (lf 900827140743299136))) (node (node (node (lf 10134610055) (lf 9298023783451228373008) (lf 10134610055) (lf 10134610055)) (node (lf 7852154917) (lf 8707502790911056789516) (lf 7852154917) (lf 7852154917)) (lf 16711885013) (lf 2089087)) (node (node (lf 113810124955783) (lf 1144030862041055260) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953575583) (lf 7674647256766074994708) (lf 12953575583) (lf 12953575583)) (lf 7852597349) (lf 3473749)) (node (node (lf 10478020865789331144716) (lf 7822284270745919422504) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8560262138234951729288) (lf 103365502009386) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13429720636300764741676) (lf 113260637044764)) (node (node (lf 128104447402149) (lf 9298059838636526469184) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 134152767569976) (lf 53331750412365) (lf 53331750412365)) (lf 1135041812513980628) (lf 1144024269602144328))) (node (node (node (lf 9731907717) (lf 1134993975837704220) (lf 9731907717) (lf 9731907717)) (node (lf 8120639529) (lf 114358605185036) (lf 8120639529) (lf 8120639529)) (lf 2056413) (lf 3178765)) (node (node (lf 9731956877) (lf 7379472335485979164702) (lf 9731956877) (lf 9731956877)) (node (lf 1597507) (lf 91270471270436) (lf 1597507) (lf 1597507)) (lf 15369543845) (lf 3309929)) (node (node (lf 12819095695) (lf 7379562415175108132908) (lf 12819095695) (lf 12819095695)) (node (lf 59928551661581) (lf 129754318340146) (lf 59928551661581) (lf 59928551661581)) (lf 9298226494919463764140) (lf 927831144039825438)) (node (node (lf 15772000427) (lf 9150593972437638709312) (lf 15772000427) (lf 15772000427)) (node (lf 15101206735) (lf 134154378182736) (lf 15101206735) (lf 15101206735)) (lf 13872496543862660726840) (lf 1135030259721961507)))) (node (node (node (node (lf 1335443) (lf 6346391609265000529936) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 7231763262812585050120) (lf 103915460010125) (lf 103915460010125)) (lf 134704470204565) (lf 17114833147)) (node (node (lf 24740957921293) (lf 16912449564) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845791403) (lf 103363622961166) (lf 16845791403) (lf 16845791403)) (lf 14832804045) (lf 3227941)) (node (node (lf 116558232961156) (lf 9371810767442782191646) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630279) (lf 7674674287159932289060) (lf 1630279) (lf 1630279)) (lf 15638257865) (lf 3539325)) (node (node (lf 88255274378863047984037892) (lf 113263120072776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306960629901) (lf 1605700) (lf 130306960629901) (lf 130306960629901)) (lf 15973810384) (lf 13825761358))) (node (node (node (lf 11074117765) (lf 109960827043856) (lf 11074117765) (lf 11074117765)) (node (lf 1360147564766511118) (lf 6936804508817045258248) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 2023623) (lf 14020088509751603462204)) (node (node (lf 918828891447050372) (lf 1008918473160097820) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107741) (lf 93468420816916) (lf 8389107741) (lf 8389107741)) (lf 1876163) (lf 3342661)) (node (node (lf 1515657) (lf 9372062969021915398174) (lf 1515657) (lf 1515657)) (node (lf 110514274869385) (lf 127554489745446) (lf 110514274869385) (lf 110514274869385)) (lf 16040960235) (lf 918841536031588368)) (node (node (lf 31338833174565) (lf 136353669906516) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858267791) (lf 104465550524466) (lf 114912858267791) (lf 114912858267791)) (lf 8389566549) (lf 1008911880586788928))) (node (node (node (lf 13356032135) (lf 9150503874056812068880) (lf 13356032135) (lf 13356032135)) (node (lf 7852236857) (lf 6936642381429482881036) (lf 7852236857) (lf 7852236857)) (lf 1843417) (lf 1720444884563640382)) (node (node (lf 927828394321764490) (lf 1144050653250650140) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1581121) (lf 7674674278363839266836) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3391835)) (node (node (lf 85837127663780156267462668) (lf 9371810772940340330536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5302231115) (lf 129753781469226) (lf 5302231115) (lf 5302231115)) (lf 139104127639757) (lf 123158389325852)) (node (node (lf 128105521160357) (lf 9150503900445091135552) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412305) (lf 107764756545596) (lf 53331750412305) (lf 53331750412305)) (lf 16712130803) (lf 1117004870861127756))) (node (node (node (lf 13490069641) (lf 900812289282998300) (lf 13490069641) (lf 13490069641)) (node (lf 16711688377) (lf 97865930522636) (lf 16711688377) (lf 16711688377)) (lf 2056347) (lf 3457297)) (node (node (lf 9731940489) (lf 9150359766565317345310) (lf 9731940489) (lf 9731940489)) (node (lf 1663171) (lf 93469494558756) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 3244397)) (node (node (lf 1843359) (lf 7527172396562072010796) (lf 1843359) (lf 1843359)) (node (lf 100344827939107644646129676) (lf 104465953177656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735119) (lf 1134996726899245086)) (node (node (lf 24741897609229) (lf 9372081002112122585152) (lf 24741897609229) (lf 24741897609229)) (lf 114912724066449) (lf 136905641238745) (lf 1144037463741677664))))))
set_option maxRecDepth 524288 in
private def p24499 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a40bc809303f2152c60d497d92ea25f44b28d4711fe250c1398d60931b19344c6860a9ac311941588bd102722ba447ec11711fa341e2e48d069a8f351c6b04d6585a22e626b0c2d11ac1351e4b7894304e6122c166817705d21abc35a87230dda1c8437584ab095a10b422683d30cbe15e4609cc13183e259a609c96b0afe0ba435786b50e461bb439086eb0cbe10b425541d1967e0744609498d8ac61564681497d9286351c4be898d04f2346c37586ed0d6a0ac41754d479a8e25926b1c27905d135861588b8a9a8f0b446a34d5f87e6307a6a3c94304f20ba435a86ed0dd6346c4b74cd999b2346a354c7010d511c5e2f98d470e2d35760628cf599ea0b9a6adcd370be5356630a8d57857e16e46964d55814205626a9c361090135462e284d29937113c60585bd1935353e68d86eb0dda1ad46a6c2751a970ac41724d178912185468b4d49822e12442de8caa9a8f1c643834d458d1e1bb438e4d43982205a26a0c47708f20a9269fc5b7082932560b48c9505d134f664982e69a77116467d4d39822e32aa69bc5190e0d34d603b8071004534ce13a8d318b7a17ca697c5dd196934b62278ca9891232a2695c30308211b6e6678704886f1c8c36d84369a5317942f384d299b333641744d2788b21092692c4051a47116c25946b78d721ada690c7270d9b1c043664d1f8c3e199a68ec5b90be5346e2278d19891612aa68bc65b19a212aa68ac3f9079d344e24d8d11880212ca687c5271a1a134a680c2c51a0134362ac86230c95337e27581a89917056c6458cde9a17056c64587209a1311341f384a89a0f12842124d058d5e1ad439186ed0d261bac67581688d371ae434d4d038bc6177c2694c97992e05a2680c6250c9d33fe35786b50e461bb434986eb02d211ac2554c9399261c8267ec5890791338e67186928c5318a431384d299af189c2d746998d32335c1734cfb893e109267cc309084133de1f78361074533d635a8c9f02d533ce37686ea99e30f6c5d24cef893a193a653c527194d33b6062816c99d710bc2554ce98bc217042e3861f19cf1994672c5810b0a134a614c2b31851338e39186e299c312ac371872319bf1a4c3908cb09967125c6594cdd9816336e1728cd98dd6335e37686b499ab0acc6474cd388c214bc3074cd18dc6333e3918720999b1894665c4a30ad21942664c2b9191d32e608b8cb899670b4c6594cc78cb61c843918cc58d5e0b92661c2d3198312246478cb50e2e10b438c86e5095532fe1928358997b1c6438b4cbb8e361b5420a4c298c7230a460546d58e161b5265cc491196f111c20a851b181532d630a8c8f0cb61c5c38c87249967185464787170e321a543928cb1984205a2657c62b0bc232b616c86669957105436a870b0d16056a654c639095630a66148716994f178428e84d30c5216043324ca588e218e2651c5b10c7132862e085c709a5327e37686988d131c643444c9d8886182a64dc5f319331bac376870c992f0b9464ac69319271c8c3574c918bc2199a647c6150c7132363498c8b8e461a1a644c4570c15067e019819e990f127c18484228a1f023c625450d8a1e14342224c8598de16a401084d28373065c28781b8990700f405f4c81811e02da63fc4f3083e1762321c2250c8531862828c60818319142768576817b02f400480c08757142c2a583ab037531f6221814498f713cc2e84c7981b231de02b8444896310e421d84b098eb12642124c73812607e2321c03d017e190c1654c71800e0362637c19b0b52091235ec6e10d7931b61c5839f090131ae193835898d319141654c6787361202632c3290045318e22a8444986b011420f811e8373017c0dc4611808a30d2304c609087618420a8c15302a2008a630c0590375190e3248643180d30160ca8c0487330e641c384808df711ec1d34655896e1bec38886f08c9b193423b8654863b0bec18e4c5f80be111262ec195007e087c0d34c5b80b206da62cc08906ee31240f94c57832a011c27b81ac8a870bf402d83c70a120cba2a0c5410a86120262ac19509ea16a40d7800b0489314e2d485d08d4715140fc46778d4619da628c2fb008e13dc18c4c4f85f6011c27b831a8d471c4435143ab802207e21d2c3ab08ea0e92626c365074d1c0e0ca804709ee06aa34fc7030d3d312e2a581f89893155c35187110df5311e391869281c313bc32540df81be00440704c458b521752621c099090131062d484e70b9d28b651a8a1b046e28b261fc2e9187b1c2438586b2896312c4332847b079130ee05c849b031d15362a681f898730aa461bc62f0c5a134a1adc58b02f205360a6802286ab0d6c21c8354986b0bec20f84f3063930ce2a4854709011b4e23181448a371b9428cc7190da512d628d84b50a3130c6248841302b230be36a870b0d1530b62458159095230ae3448c298e321b92613c35f06f5309622d83f1183a308e23a84b2984310d432d4c1f864a0f3a60ec32507e20f2a60dc62b0cd10fee1fd8c19893612ca60bc6250ca530561b083a0982728a451881c71475304632d8c0f8d321bb439442a38a9e1202150c2a308fe0a822c5c12d029605e22b8c58b01b915862b0857109a5303621f843b01060d5a605c447090a12aa604c48707ca0dea603c08d01221202266c4cd0976301602181ae980704341224c018322067a5ffc03d0171) (q (ReplayFast.packedGroup 6 0xd5a6f5c46f02cd372e22a84a10ad20ff464383091b9537a618084269bcf14c43044de586020dea6f1c47b07513786364868c9bbf16f45484ddd85b637626edc61512fd376631586669baf199c33282cd0af205b41db8dd58d9a1a5a6e9c6250901374630a86589b9f10d42f94dcd893a12ca0acc4950d121b1c0ac846f06f5372e1d083a506ca372601e80b69ab735cc2de8d5a8de311b432c453988e2196a28bc3670b060f2226ac53909aa145c2ab86f10de9371e30a85dd0cb1371614f84809823031416a8c1102d9370e04988fa9b8334a43324dbf8bba196a6dec57f0cbd23d62d888f4878b30cc1e2836a9b770d941d14db98bba345a6dbc321076936d601d83169b670d8c2404db1993e05b26d7c45d096536b62ee8c9a9b57053c0bc4da9890a16dc605851b8a3610426d3c48b095605243718c4702cd369636486d69b47104c28c8da18dca12a2096c12d0045367e2ee8d9d8c2a196a6cdcc130c71366627983188bb30d841e445d38bb212f42e94d9786be0ed26cac4a90a3610526c9c12d0221364628581ba9b1f154c3264d8d8c3e19a2002c0050db9362e27483189b131b9428c8d7286770cec2f74d878932114c2594d85808e13dc0d7433b88620cea6c1c61f0cc9360665d86649aff0d7c1d94d39887e183a664c04506310e0e1c18480996f13a418a4cb3864a0d42391c4570e4532160898cfa806f00dc01d842298b301542224c29862210824c1c5b10226109a391c49909651c661bc83b30e271b2c362471189be3162385c4911a711c262448c288e03121465b46fd857232ca37cc19b19091bce13589828dd70fcc375419f89c6067a376c49719910eae0cc83aa83e7064c0f9430585f20c12183c2f9060d1a0637686808d1f1bb434746bb8e261aea342c7130d091bc638986fc8d931c0436446a58e021a9233fc7010cfd1b8638587088dbf1c6436f46c78e321b1a239c72308e51a9e39186a68d5b1ab437c46bf8d5a1afa339c6e10ce512de38886f1096d1b7637984b688e71b7423946df8dbe11ca6bec10f048933e622a849f19f131860cb8c6098e706646394c5b832e316a287c1990a1d311627a8c448a9b06642a641af832a06ba0d6c19503590c5617d831486370bec18d41a9832a06a20d5c1950355069e0ca81a68377065c0dd41b7832e06da0dac197036906ce0cb81b286d70bfc1b5431785f60c5a18cc2fb06310cbe17e832e83f306640fc424583360912601c19b180535ee30f8c9099af179466b43fb88b60fea687c60b0c12359c2ef8d0e9af30c9c2224d4b82ce350e23783b487eb0c941fa83589a0f0d841d34ce188c2337e29786068db71b6c2f94cbb8b9a1714672498b8ab234a24c3c3250889260e132826d16350d0e1a1844492ff16fc4bf4981829225ee2df897a92ff125c15f8639022e32ea2facd370be925ee24b82bf1a711c5e2ee8615092e0afc2dc87170c7125e60ca8cde91eb044c21246238c46188426946c18e161b0241bc563106d1ae64bb82e08d231ae4348483b855a193a41bc55909a520d624e8d24906717dc38287218e461c8432d46c399c210bc2168d42829b052c0a646938162008a337c0a102b903ce419866f0d8603cc41b89430312117c24e84b302921894200883504e6189434982cd192225d241ac83b11ea20d241bc66f01e620cc361894305a6117c24e84b303120524200883504e61a4e0a488370e461a4c062816a906f1abc6a54835906a09cc1588837092a25e417048378226045c683883692f3056c4bbc6890d6120e629f8d2881e719bc22f849d031212cc1e986c30cde127469283f7080203cc41c89831316261c33ec0c7067b0c841af8d791ae103ce05e866f093a34943618163128620c4079898112fe031c05080df14a503ce032896b018e0cf407986c10e1619f2419c66f093a1b0c4a1845f0966062441983d31a4a0fdc200897712f625e403280c706420d7c05080ef1af30ed46bbc6cb0cf1355624a8d549957115c683466f8cde25ba47fc491195519be33786c312ca23fc4a145038c1e140c2224cd999b2181a6bac5e10c1523fe245814904e60ac447f862512ea32441668d279a0a0b8266cc58f050a193247fc48b029223fa625c11702b523d61668c908cdf23d44b74005800a1b8433748f591ea25c247fc2d31a0a09cc6a548fb8332312a47bc4a11a4d23d63618965128609e41678cd8903f20c405089688dd70c9467e46c392861bac24e817f11ea1b0c22e84b30562062440f88fb07a6349420088f711f2019424a80a101ea058447ec6890cf523ee08988fc8d871bac0bf849d11fe250c22f84b30312207c1e98d2507ee100447b88fb11f2019419e80a10d8603d4341c6b90d051b2e39186ca8d47066435146eb8dd623ca6b6c5e119d225f63038cd7194d1bae4be86eb1ad9304e238846902b51bae4b789650c4a1bac6488d6512e91bae16d897509160ab44a18273059a0b9435a86ed0dd612ac226842d095a0f4c35787230e42197c2bc8177182535ce22581170b7a124420a4d7181420f64078433d8a261144032832107ba0cf26b7c6b705d535b64be8965055a250c4b7897104e6346c6b5c6eb0dda1ad41754c9d887a32726b4c4a30ad2192a6b3c5e30a3a181a6b0c4450c0e14bc1974d478946192a4bec97d11e6189416d814f054a0a9c0cd814f05b6) (ReplayFast.packedGroup 6 0x2b7c58f825517652b5e130824b16012ade55b8ad704c22c5255bc24904962ada786c457094217242104f098b0e0cac1e44f03893e0d841f6856506220e82728c3d91ca1105620a8c2f1aa93bd627284ed0c0d3b0e22683db0951395e11e8b3c9a3f11342574b4587f2166a582c0591da928a621584330952338c0b443b38e4e1ca43668cf3076610ac254479194e22c141068b90869b00ec274834d06311e2e10a803f017d15be10b8eec8483347c2f28d7b058a09043268a290ade12fc30f865109421752120ce57094628a42b782fb001e132c010801d097e005c12082c51a3e179421f843b0c3e19a46bd856b0b1e3c242c88ed503f202fc0d5835103fa1e2c1228b450f22144c4a14e57945215bc68f82fb058a10ec6bd8f031cad3ad625084a3063939ce006801b094602fa514c199058a066c15048399d4a073c0e18a288adf187c1628ec3097619a468f85e50bce20e4739856f0c9e19342b08eb496c72d8c5c94ea59dea28925b1cb0f041229f22b7c61f058a15bc17a8d1f087e10ec3348d7b09da13cc7528187027e0d5c5b14f0b811e31c663880b89d6b0b1468f85e50c3e3ad2739ce7319c92ef600580b89073128441c4b638b12102c2d0456f894615bc3284b4596c62d141188bbc9d870b1468f861f0cd234a429f854b1d861942780c01d001e02fa6cac4471b29090612082c51a823c02784c2c504f60bd240fc81f111d3c1e34186ee9e0b028407a4f01858a347c21d8d7b1cae3c040cc883905f63c0e21182c502720bd2780c241058a0a8277fc4f503513bf6052809f108120e61628d1f0876187c3348d7b1cae194407088389c0338040b34efb980e372277ccb7b171209341258249175e2b4c74b8b0e81c312842e680e108413bde12b8af49deb072457b4ef396a62ddc1008b009de3006408f4eef980e3ae405b4d49889635222fac5bd0be93bb627881a89dd700f408f4e09892a02940af41618a1638220abc15708d60582280c5010bd13ba622784aa9dcf12842b185cd0c953b961db8ee388ce12a2770c6690cd6179c3144edf8a663a0a06bc4870951035606b80d500453b76020808b01713b6e04780b8878316841e085989db3010c2144ed78086011c2114ed58376179c285866c9da716241fc859e9b0332ec6c0859c9da319446c0864e9d9f0ff42b485a09d9b0b040ae4ecb833606641504ec98b523b1e27685d09d8b174427984229d8711dc23c82a69d83188c7134ebf8a1a06ea75ec58b1d7a05e41ad847d065a0f2a75ec441025e0f2c1b48022990f11546434ebb94e605545c54eb9807a01042114d818c3e262c6c04223807e088a75bc3f30b12167a74ecd8503d132b63158cac9b431b1c6d040d1865a03441e54d9381023a720a5c14b1b253ad623c8d41054e091400c81f89b1f128c616c5750ca11bde223849107ca02842548c2d0dca11bc363851906fa363c20a46738ce61bda759c14b09013ac60478eaf806a02e2756c3d71d570d7c1db4ea9801631ba6adc44b1ab53a9e2b586509c67116c7194ea5893a395e68f861f0bca193c72b8650825b04bc0964ea38b7e272a750c5dd114117d622585f508293a7e37085f69ce315ac326416f819639c40b74aeb8b7e2baa74ec533080e0d5274dc56b045d07f674d81fd16ae082453441fd83fa07fc5384e9b960a298c1018afe9d3307f41008b909d2f010c74ac4f5035d334623484aa869f33442544341869e0d042224e93890a1052739c4e71ce53a460fe8b60844713c411181ae9d1f0c0c20946db8b72185436d865a993317cc64c84a89d1b16ac6014e8b8b52300a744c2a50a9a0a82743c00903f136961818da4843b08743514e8583ee134a741c32507e60d62716c48b089e38b2740ce6b06a139fe2b48c149cfb128c2b483a09cf7118429783509b1f16c46c74e799b12302a73bc03f016d39d604980229ce7139432644b789f612da738cdd5077139be04781f89cdb0fb41e64e6b80760c72734c2ff090133b616a8cec9ccf12142544e65988e1b8c6844e6389fe18a2730c44302f1397e31486649cbb153c04c81f89cb700fc0d74e598bba17ca72bc4ed0ba91b76276853f09a51af636e86bd0609395631582a49bd7031c6f583b69ca714d43074e51818e03ba727c0c702cd393635f86a0881f2e7c2078ad29c971094210864b023a392627783189c8f0c0c08b8c309c7f19943338579059a38fc1dc4e45829205a2721c32f088939060638db69b4b12346138da5082138fe367869b02d538f63438c470d9638ee6f881669c7310046c34e37898a174271ac4f3062938ce299840506b138c6224897a9c5f387c716cc2b095538ae3868e2999e612aa713c5a70ba13896341871e9a1f12842e48d0e9c471b842f94e21864a0f226cdc6230c951b063448cbd1b350cee37086c10675387e0a4815a9c3b01cc0958df69317158c4c54e1b86be11ca70cc5690806168270bc47d074d343e23282811a1d3856279831a9c270c846bf4e1188ca14c4140860e9c1f121422383e10606368a706c53105021822705c31b09de0e9a704c0590375381e06483b4982b0fb460a4e058bc2183a701c44712f5380667184a89bff187c6fec5e10cc937ee0508a889bf310e422081448a5b14b42694df788ca0a040a24df589ee0c726f9c6cd0dd137c621983b49bdf0f5c6bf4ded8602))) (q (ReplayFast.packedGroup 6 0xb4c36d502b98ae08aa814c151090130f661e82e48b770b9435985bb19fd409e2e9847b08ee389c18884ed0741409623684671f453e9e24484aa9933113c64c4d6f859e373a387cd6f0e1d373e15985b904ea0b9435986e11b9e3e9c2358c969b9f10bc6e74e239c46325a74fc4351d3d31ee2118c7b08493de60658f78a01f0b3c0b55005860240127d2c4070b4138f6063835f1c7a05726f6c31f1bd9388e35985bb885e403a2d9c2cf1a9d04560a48d5c813b12540a482b104ea17741698e231f4a353466385b30b76048c09286af0d621acc30e8ccf0d121b8432f815b02ba17dc27d8115013a001247fc44b0b7a23fa810c30106a923fe0a48117056223fa6cbc3d71b2d3fc67f89020a0470c0c8104c3f85a630fa806c35f20194086225848d0821407e53e8a3d01ce2a6264ac0831dbd30fe2ee8c95085e30fa7e4c2151f9140762778314a037032c1da4e2385a617747cc82e5085e388c3594bbf977e2bb412a8b2ca03316e42de8a0ea02f0fdc6c34c3f987e17ca80ac54f06d5404e1ec8c26a02330dc240500f8dc2373a806c3d90769400e801837e9c830f8c1af8e4098eb114c63a500b886235fa22dc45b064a0fc41a94c6585fa3192804c4d303ee30e2803c67901e140160898f408ac3188c2b04fa58bba3e62740c3f1064a116c7408f9e8e0f3e9438344b18b120fdc25884b2a0070c042d88f7086f30c041bc50018a66166a7ffc2d313913ff62db86389ff7179c3364ff985aa367a7fbc6cb07753fd630f8ea68ac3194432785c50ac13fce04083589fe31b3436b4fbd8b123ef27f7c03f1f7d38de25c8e369fdb2f3c1338b229fd712fc26785d09fd3142c0f64fe7898e133c2f48f9298c3079463081ee9fcb014406c4df5808e37d27f1c5910cc93f8602181ac9fbf010c7e54fdd8b4a174425c85e88b5716ac2f44fdb836606d402e850c9fb3114c63a8d991e81318e1948c629faf06540cc82269b170d1c6c54d3f889634fa7eac4bb099217427e9c0c707693dce30a8f729f57079c7d581ee9ee73dcc6cf4fd18b523eb27e7c35f07ae15fc1d9865e9f9b16c46ca40d787ae035a7e5c4f1035d3f2604780ba9f8f10cc1dd4fc581b201447414fc38aaa0af431b4fc185aa1b6a7dfc4f503590dbe1b787248db7177436d4fbd87f20f326e0c5891b813eee30f86509f730c946314eb785e62f5a6e0c6eb1d6e11ec1b385291b813ede16c8c1a9f6b113c24385bd0a353ece0648aaa9f6315742694faf818a03c25b5cbe116d608145fa437d8aaa028c1be45f985b20bd21b7ccbd0a32124c22585b708220dbc2fc451b87c20c0c28d84a89f5b13d42e846358c56310c153436f86de18d27d5c05303753ea6238816a9f4f0acc1728c970d6211c47d2ccbd1f470acc2dc86389f43001c00480d89f3f116c1f88cbe9f3b37541da4f9b855e0baa7ccc2d3192e11c46634c958bba0b4c1748c950d5e11c43904f97988e333c0b584711b7d18a6290852b0c513a665858e9916bd3e562dc85bd13e53e4e17e84449f2302a405780228223049c0884f8f9dda06a427a864a9a630ca4030475b86b20d4c274831c8eb3112c69845f9891a1b7a037c7590eb6008a036c74d0e96008a000c06d000201ba2f8c5f1085a17e27c6c5dd092616e41598cb48ed71da43b580229f171dfc3c080229f1317741698cb49f0f17941224e8f891a3a3a337c4950cdd1c262df87089abb0b3c6ae4f6784fa3d9a5d9c1cd176536562428d949e1f09947874da9888e36a270fc48b1c3d1bf60a486fc8c7f13cc31f478b811e1e2a6bac45d1ae9067e0c8819e9b47111c2428da29e83114c7a04f85893a36ba7c1c44b1ef938be08b8e2e9f03185416986c29eff179c2f2862919ca19a21e2c481012a0f1202ac055067e0cba38cc35f0e313df64bd847112fd3dee0a7862509461202717c485088e38ba7bcc35f15bd3dde17e84650bc211127bac5bd0b721fc27b9c725197a18d27b8c453093210827b7c0a50e7d3db617d84cf097e11642e884209ed711fc3284f69886a05a27b3c53103d93d96007801d016e02fc7b1c4031cf90a6614c84809ec308045c24f5f8d22057a7aec6250ca13d6e1f68e7c9eb3116421147d987a639ec73e87cd8fb20f5c1f087cc8fb31f641ed87ca9cfb0bec17f8e7c9eaf0bec17e807f08c60d4a7aac3f91ea13d4e17d82ff094615a41d44f5185fe0bf467e4f4f907228ec58481c1167d39ee17d82fd1cf53d3620180b69e97115c2114f49825211127a3c7b906061ef27a2c7e50fae0c0c3f94f4387e632ca7a0c499084523e604f80a111f118fe20f831a8a5b149429646378c6e11a431f4f3f89163cf60a48f1c99c712b4671816a9b7b1a6c3958dbc81c7001c00480e29e77066c0cc82a8843b023c10e4c9385d2324c32f4f39801a02fa79bc4bb03553cd62758f33807e06aa798cd6b18153cbe28281b49e5b13ac0f08f21807206aa0edc1db1e413cae48b830312213ca628581b49e4f01640d94f2580a606da791c05303653c860298505036d3c7e4aa82d511c53c7630a86c29e37039406f4f1981ca02e278ac54b1e293c5e25684af08ce10ac1da4e67888e399a78ac50b0b193c4e049805901c53c46232860e9e1f09741308b2895d7045c5754bb3839e28c2016c02d18012c7e1a48c50962b15fc32e4adf86420f6c1da4ab7956e) (q (ReplayFast.packedGroup 6 0x98412a8bb6a1f72b941248adaa1f343e487d8abb04a22c6287dc267049e2b6a87ccb2b15d209545dd50f7864e0d5a87ac01b001a02ea879c4e70bf61742878c013003203727afcf5f0db122f62428487091622f260bc56b182d43be62b81ad09d60d5a700c149089e122c7004da7889e369a671c14919c5421e0a482d5210d43b66bb8f079e0e03c2651cca318e943ae16d814f1bb2306c2218dc302f143a601c90e789d606b26a8c4a11dce354432550e587be432283dcd73022e1b6476ac69102ad398600480dc8413082483d4bb5878a3982582c3e3149104be76a8b05025e05e2591cb23162e2ee412d8bb496472c8c5948249179d2c8e123824f16451c8630a82d302920ae434c82e7086a1c82257c44f095d1bc63658ccf0de13b1622c849f1d8a33ea852c5e30bbe134c65090a4a1c716246ff500b999e1b2c2bf900b0cb143861e483cd065a036286fc4650c151e462eb8f4b0ba1082686f8a7b04121e4286fc20b041a29c283dcb0b14c6083c3c84e1b8a1a390a659c6cb188e41ea1f4c3e9196535de24383e5095935c62438e1a876f0d7c1ec80c9076e35dc6b850c38942187c3254d2195ea2f5c1308b3487630ec436f46f187720edc21886f08a6f139429b4c938afe0b44649446787be37ac37190c308cd19860b6816b086610d423784710776348433050dd87be42fc77290db8dc6413a86cc62b0cc9435e30084e71c6e14da86ac33706092b8e10b8fca95bb2b7457182691561297e08b82bb14bd434e13f8f10a1a312842e48d00a19f178470850cd885a32d2639c54518e5432e6749058a0ff15a42cb504f82da05ac217907e9bd71b2c6238dea9dcb1a5c77286cd08560ee2233c4ad095e119c82750c9891212b26eac3df1a861b8c6ea4c298b96115c6145093858a3332749c4471d253fce22390929f03101c7f94e8f88923a3a6b0cd671ac1105624884149c9712847254e4789123e0219dc45106751c462248e468327064c3884d0989123422860c44d07ce031c86050c78b52175a85dc6e319db0b546764fa981be2a9a69cc4391a7133b66238fa919d93f4e16989c29bab031c1ef90bb095e11ac233842b02d637547e95031812640c2827c42f209d3ea60628fa8a18b0f4c6ca50c388d612b2827c0c7209e0eda860c3211dc542fe1ef8d429a3f0f9c68f50bd84e60baa85dc3df095a350c3715085819642127b4c5310c1d1c8639086ae99ff311c667865d0cbe11c47b44cd189ea175a610c2d30d5e1ad467f8ccf19e633446104ced999e311c16a8c2119d942e62f1860ea16f1b8c2564c2d8c4a30b285ac4eb180942ce27685d686233a5418881ae8a5b18b4317852d186e178c30650b18c2a18ea6d8c2d51b61428606590a09b63185458a8db10e5210bc6798fa69b632c5439480cb1b6142be6f983b4a15b14bc1aa50ab85aa2c52854c62f1aa5429e00b801d05fa03641e550a58a4e18226a1c6cb188e031c0b6816b0866350a11fc0c5047d402e1eb900a86f3154c1bc503d889e40f2851c5070bd1147e294851e9f9300fc7e450a1859e05b228fc51f09a5427e1018b60a13b1624736509b8ada0e9a84cc13703d9425e13a82e4a12b01d436946538aea194a6b5c2751ad5424e2428410a12309d468e508f86c20fb41d345d987da420417e85d89cdb0d84736508186c20fb47849080a11b0f7c0638e3b8d96311c238846d1c750c4e1898422a1172f843198bf48deb1aec37a4deb818e37ac21983b8a1130d841f48e209dc71a5c62386cd0dc63b8c1da508782d608fc3548696a10b19943338579059a3b940b5846b08de12a46f983b6a1070f7c24384a90dc6311c365907ca1033c0c808430b87da0d8478490110aca0c2c60a507f88d612a283ec35f20f7031c71d4ee58d2e311c36686e31dc933f61b083ed19f941e61fc8cfca0ef040c2d04d378b7a35cc69b85f0956f0f6c55b50758dca1a2415d815c9f9f0cac2224e09855a0b1c704896499af121c7e74cbb8c3e3b9c65d8cd719c941ce30f8ccaa0e3026c0ab506f980e02fa836c61f1dce3dfa72cc5b11cb110a6212842908aa31427bfcf7f0ccd4176663905d05c941ae0868043023d18fe022863ea0d3418417250679a0a0b9a832c5f3207b1c1481e870c9d3f108c6cc84249bdf0c8468f86e30d9637ba419c83305c938ae71486b49067325c74f86b28bef177441985f708d238aa419c5dd10650fbe25180b30aea0fba831c043034d418622790608093118c08e8048a0c31abc35a903d999e33cc81e505f84ea36b282ec6b10d12304a82dc5690806167282cc61f1ad1415e15a9038a0ab15b4117505386c23c0c7848c37090203440a8505185aa05aa827c6cf0d36059a826c49720993fce21f843b0a663fca826c2c10aaa40e46a2863aa0970b544ec504987ae032c75550478b62109a6f2c35f1bc941166798ec2a08729bc1038b54a0830c4c1d14c7780b631da81fc8d511720c0c461503d99a236fa705ce0b074540ee233815ca0731254052815c9e6f00fc04782151e6e07e281bc4030749388e71182e486230c4421443ef86c20fbc1d3503582920ae46ae5033813e0572818c05901b13fc61818ff11c250c3e75c80b880930c3c01b8eb91dae012234cc69902d140be258858907ee11d423b83c9087e1992709c3d51c2540b62278fa69a7f123c69f46db84ea) (ReplayFast.packedGroup 6 0x3b8a8d3c6e301ad3e2e2bf87a084d32c8c7c5826916253e2e591825f16251dee17d800f0042007400b877b1e1a3e2a3ead1b50ebe125c24891a68f9f0bec3e78f0d0fa946d624491b4a37307145a14f539eca3d4a8dbc27319b946d62458485234946ce0948f768fb31e841ed83d30fb239ec3ea51b1801e008400e801700d946be2028e7aa35b117468951ab880e39ea8d4c2fb0fe63c3440251a785f61fec78687eca34b0bec0078021003a005c0378f0d0ec5468e24e91a18c4a39a273ec4011cf939a60a78e68a33f12647b650e988ba3e4a7b5c1e121d13cf616a8f3c9eaf0f4c7ab87cc941711e47b5493f927e28248b88a0aa33b1284210519b820602f27d8c5671f612bbe22e860682ab2f7c57781551515466627a90c6a32f07747df5195872202e28c9cfbf0c0d398608f80071cc1464617d8f0ca31f3e9c2168d9c92d714c42cc49698a6216824b3c17f0cfb23cc4b9918f08be127444788351a26259c259896907c60fdc33e896aa31f0624418518d837e2e0a8c3c5dd04ea461a8c5cc0f227946261818b9ea30f0ac482e517ba2f635da615c0a11aee30ac0ab4d118936117c6884f6988ba3da264bc1490562325a8a9c3d922a5461613a911ea30734f432e5137829244dc6aa4e6b88ba3494202852f19a61264304843f1cd5460676b8e94a2ff065c0ca81e69cd70d4489684f31cd5386e62f8e1a9b17361c63a8f71008a10046c5517d8a5e45f20b4c1491c3e32340b4517d88ca3c4421f860906a20d642e485c71cd545ee615866ea1b730cc2cc42a385460aaa73fc4a31cfd430606390c1217e436a8bcc5e30a3a183a369c443181a020c30886d28dbb168436e859e9f9b0f9c7e6517781162ffa86ac02921a943ae0a2807d031d19a6221861f21d6053c16d817b1b5619a4155858921e23e1a8bac4570c1d398e0b386e3085e12a258bc5e1162e398c3335081893e42028b9c3f31c4117d608b84910be945c624a8e3c9da3128430f8ed0a2df10146c3433d81920cf28b6c5c319c912c6258858921c311dc6fe416f829205ba182c57f076d0a2e144828b18d901a687080de809b013401484df066a0c140758068a2d707ec6c24ed9893e3b628b4c1fb0072069a8b3c011016d459630385df0489458e26485d6a2c319147ea857690bf217c04f80a31181457e22c842090bf217c05288168deb1bd425a503b899215da20ccc051d2a175c3c884191dad32ce0fd80bc8cf7031c0a4809f01e219e433d8cb30d1240ea833c1490572122c833430d864a3d0c7dc8517061a340a726c2d319fd138e27183071c9a067a801d0031d1d3b660238ed8a2bb0b24753515b831e04a46d55159825a11128abc32107ba0ee21bec35f06f945561ae8ade92fb17844be5061a0c20ba234cc1490d320b9c21a86af0d62333c3448c130cb53c1e245809f1e0d400e36886cb1c2537162f08dd88c771a3434886c90e3e18ec31b846d20050a7614e8dc4a2a7028451486791ca1454600880b8a29f14d4896514d87ba36da8a5c4950142404a8a4c6152015451e2508480a28b05247234d459a8a1bb26cdc45f093a12cc2e48f0d1956047489090df0c12178c6c584e9071e366a8a1cc471c89450625185751f3944fe06486f0a0fb0f6483e4da588a216dc6d2513d818a414289dc27505d53c1e78384aca273030c0bc82cd05cd38f60a480a107b238f289bca290d0d3b3604f8ecca26b111c3854cd785a2335a899c54906d51a0634086b4a26313a4303512f856238ba896c46106b13b761c88edca10f03148434fe189ea3f8286ac4d921a944ae0a7862b05b60a9a894c5dd0cbd3fee0da8f291ff5449e24f83090741189e3138596a24b123c2db8d2ea24304e463a4f75859a3762046c08d017124de0cd8199055524d67ba9120812b025406e46bf8cea24f42df89348ceb16e42de893680d31afc33a806898b304ac62c5123840e2bfa7cacf9513f616fc4f851218fde16fc400511f8bba1d6288ec2d30292185415c8cc71fdb10d464b4b118142296a56ed06105cd17b65f385ed17c51bce56e86f31fd909a61348b109763094c5914b13976209341318b1297632c6c12b8bb084830b64120511b8b063882625c4911895394e23282811ca544662c986268287050c09a8444a203127488051178d96333c6bf84310cb144562dc8bd6a227175c30651118bbe300a0b7c32102dd443e1668dbea21b0b6c6bd510b85a2353a6dcc44f1b7138ae71582e69c5310b471451098b621bb236fc6df0d29441e1698dcea20344047c251059b66134a881c5e11bb9440630f85e11fc633a43254c218bc24362313cca70c4e37f229cc6af18423414667842d0a7143fe5f28b2b16d308045b450fd893a406e2b58f9d8c4a0b1c3284c658d0e1b2c80d4bb98aca134a01bc0371d3d2ca605680b500451af617c86bc962f1784335430586e20cd41824aaf868e0c5221ec43d155d2b66044853b03e52b562b683a4955f06e40db805d0889094600880090109093e1288bb915aa09a41278ad884a32abc1288b2904b22c4a128c25104d62c5a557caaf1566094c55c4ad597722b5412b8ae6977309b4133825517710d4e2318c65004601d41a94dbb818e37ac8034a298d96311c0a4907c87ff032c167816b14523e72024c07f08c6127c1848c8707fe01241a9811b18ca02ac6dd50fba1f6)))) (q (q (ReplayFast.packedGroup 6 0x1d5232dcf630f3a07ec7b280a514f906361ab86310062058c3d08e7d106a43f433e8f650cb6063420487510f721edc05283d51511196e018816306ae1e8400e801701b6196c0c587508cb743f47b281630c6219f473e876b0cb6031c52d465b83161cea1abc6310062058c3d086cf0cb639f441a814723621cbc3a983d321fa19f41ab873f0e7a0d7c82b832118c91dae04f8f6e8ea7117c6e6472f83121b3a1ffc14906be0f5c1ff46cf80621cbc7b187a900621e840078021003a005c7ab86cf00d91cbe16f8163031d1cb622781491a321b8c6238f768d9f122c06582cf19c500c63b5816f0bd604a4367803108be3f9a018c0310f511b3e367876a80631dac0be80308de30f7c1eb873e80631dac367803102de17ac09484591fcd0c8e25091a0806305bc1918031099e17ac25f91a10b9e1b3c39687bd0f8a16dc378472d82de17743d0872d0ea61d8a396c16f0def0b446dc4323806239a4309816f23421b3c3e4880516da0c8c3b246f18f42132c26386f68063120c367814f094e05bc2f587a1001e132c2678021003a131c25f80170de2173c252836d00621cbc3b987630e5a01ba3b9c5dd0ea7346c3718ccf0e9315fc168865e8e5f1e840b7814f0d9e120c37884a7094a0db401884cf0bd612fc2e784cb098e1ef43e2872d8b6e1bde2c6857f17f91bc60b7844f0f420bfc7bd86f70f721d4437887bc8def0bfc7bd86cf02de1e8437b872d0eaa39e43ed472d82de177466b87a08def0bfc7bd844f0fe61f943b286f19b12035a018c7c90e5e1fcc4028b6d0eca04a4018817b0e851b3e16d814f003a005c094817b23690c8e15c8d2c85ef0b44892416f85ee1dac0b7818b064505be0b787948cb70bfc24e8dd282df1eb419187a1235a46bc3ce879907aa196c3da85e11eea43648748579024205bc3a6465ba35a1e748d7879903121cdc16980c71c821b3c34d874d09bb05240b54357856a19ea17bc2f702fe1ea2191c7a905ef1eb426e832305ee0d5c26e879d0f4215fc32a8cd70cb51af637890b68cb706043ca465587ae121c2168431095237cc6bf457b87ae137a26ec35705ee1eb43d091ab0f9a13742bd8655184215fc3c246558f421eb417b835723561f3426e8c212356196c226865501ae1b8c3658f788cab137c3f2457b8caa1af42268def09be15ea35ed1ab1842196e26f87d68cab46ac32a44dda3561f343d0857909ba19563ba8def0ee513768d584dd0f9611343e687a10996131c2bd86570b1915ee3f285e10c56421226ed1ab0f9a1e8426584c709ba32bc2c644dd8af237bc243835f235615ec26e87b68af737bc3a943b3889a384c36591a686af0bdc3d687a10e6e15ec1ab80c90caa15e43d083df076617846ec82cd21ba1dd43c08eab1be643921d9c5790f420f7c23387750f021e1430a83b28cab0f7c32a87811842137c40246558caa30843da465587be137c30a83df0eea15fc1d9c48706be0ecc88b86590dc610b4254461999e643921abc017003a036c39b84a70f420bec17e861908161184297835700c6032431883df0caa1dd43bd8487088e1d1c25480a10dde1a0c077465585f63c3431883df0cb6399c32a86e30dde1d546f586830af203bc04f91bd0f19196e8d291530fb519568a983df1cce1b8c3778deb0d0615e472880a3237a1d2230cc2fb07be39ec30c80c715460bec78684a7031e32bc26f8f448c3318c417d800f003a1dd43bd8773060602e46fd87468c2f0b5c0a784cf004218941628245054915ee3d682f70c2e0bec7868737220615ec3d083df05fa18648d487e50eca399c37286ef0d8e1a0c8a58f4508c214bc1ab80631e0918663d6861705ee0bec78688bd0e6e1e841ef84ad0dc63e2c89f46178f5a0bdc2bd87b08b6b1bdc05082ad02ad15ee3d0873722061e742bd87b48afb11841ab457b87be122425691490dc5137e065857f05aa3b9433044dd82920ffa17bc7ad05ee1f6439b42f78f5a1f6425382f709be1ed426e87a10afe119a26ec4a70fb20bdc26f87a109ba1e1226fccaf031d13768e38773089a0f7c064857f22ae1b2c3718e671f4e1dea17bc7d90f420bfc7bd87b105ee0c8e8d987b48063111c15c83df095a1bbc35b86e5197a146437186cb0822365431c8637006211b430c861709be44e456f83b506461af217bc17d07be129c3ea84ad0dca32f43718ccf08ca04a47c985db06da185432d82cd22b6030c17b82fb001e008400e801700da1e943ca849f2212108217bc61507be129c3ea84ad0dc6333c32c857d0af61b9465e82f7001e008400e801700da1cb43ca91c50dda3c1c26e85570b6a19528e3c3fd1cf53dde06590508fb31f647b187b08fb33b0c3ec87a11b621ed2761c17b0ed7003c010801d002e1daa3ecc403235605ec6e282cd094e1f5465787a11eee04843ec8ec3238d1f663ec8ba49d873b0c67887529d87391462386e31d86419c3db51c799e21dca8e2c2b92161470e2048d869cc7122c0a483df018e3b946f58e62a38316dc3f651bf87ae1d528dec56b0b312db63f985b710092cce5998a8f03fe2db28ddc0c715552b5620180b315a93db624f8f6c9c0f0f541af83211c0d3d1e1fe856d224d382e7a08e971ee12a2617d8d871e8e2a221fdc2fb001e0bfc00e849b1a260fec20084531c160e842b680b6a36b03740bc451b888e146a771c32107b6) (q (ReplayFast.packedGroup 6 0x1682766c2fd1d9a00c2778c2c51eb93b9600d8f389dbb006400580be9a432afc6908aac9d9b0fe41e54eb7801a007c08f4ea788ca45e465090a521bd39f60098007023d39ee08b84911ebe35ca720ce41160539a622c8b329ccf0d847844e6180723cb474a8608966712846c291812339297652e8207159d10868c0842083ff07fc5874a699666298e531820d2245298e531820114d12d665ac8b0695af43ec5818ad71559394600c800b016d07fe5b081ff14f92e5e5d5820d14f92d665cb820116b134860f88e508a3b14746504abb9a423984131826515753986572826d1649395627a8e5a9ca339041308e4b957e08045674e419ec22d5271ecb03155a2b5c14784809c53027c83d4e138a1a3c925dec0191779194e31284a30ca5382625e81ac9c0304ac84a4dfb893e115c2104df18c563dfa1fac46307e937be8788e608b6b0f9473381170dca1a242da4dd3828a04a40c74d8985ce1abc35a8ccf19e6463a397c2d11a7a367a35cc6b90e5d35fe53f8b1903fe2d926b8c1f91cba054c2404d6182923522696c10b023d34ae43d827911392c366038c828c6b18d40fc4b019a562c045bc824916192c06131824d160134ae5c38b0304ae2dc266fc4610bc2337a671c27305c11b0624b86c099933dc46648c74996b0ac408b8c4b185f30bc74747ff85b61ffa64cc09301b9319616882cf124516be2e085ae985b115c18d4c29893e354a600c45708892ff6278822118092fd6343842f22852fbe2b680b3074d2bbe7f08aee96bf2d7c1344b239f2a2c8a5b6c45716d92ec617e80310fa2291c2c483d097230c9c0a14b6d96a2172c3034b5f8272093a5abceb717cd2d4627484e708412cfe21f866a966f002c0424b3584962ba2591c5d317cd2c4e284832e9623116463d4b09802606ea47ac0591d7d056e24b861308ee1a2465e815b11ea18e2577cc5709ea1e42573c04321cd2ace8b889b8955f0b946638e290d692aae12f825d0e0103f60bb80fd031d2a8e2748aae8cef121464c40a78cee029a546c1df21cd080e1018a8d14d208145384a8d841e081c5ab420394f62d7c1018b909517410c5c24a8998a23f84210469985621a6252cc2b9196907265a88bf903922932523c017003a0362520c4491a55198e21f8663079128c62f385e51f610dd65188a8b17da0dd45f743c387861202518ca3117ea0dcc5474a3186e20ddc546497f81260362379c3e3148d096e379825b1e1e2acc1318ae6917b275c18189f284d309a45898b2284d32ec4134425b8de63c3c12d825f157120160048ef085330a6c14c47ff829e39523f9c3151c6a44c21a7c489089e0d3c6e347ed8b6e408a183c337060d14e61698538887b110c21e45f7889e17da1bec49306f9138e1ee90c0806700cc27147e58f9a432a3c7c4a30f1d146e243851a8327081c0c947e18bc22bba07cc0f91db91f761b3911a8fb71694879477b85fe1dea3ecc039232d026604c90148faf127c61447d59ea200c23e8cf5500611f367ad80308f9700c46b047b1858a38222ecc49f0bb11e8622c8e4a8623127c188478f858a30b231ac1530c69064e29d81928f1b02cc82a477ba14e00c23bac49d1d4d1dce0f3813f03d11dae2f185051e211d0e25c84c50bc614948ba85d68e7f0f94876473d82923b32397c2b520651cb601a808f020202da378c1df1f7d1b3e2708c008cfb095412c8b348627127c189440f881e2eba0e8c67d03a22cdc33ec67d146207245c1467d838e071451d465b8cfa196c58181c7161119f657b8b37039a2cfa32dc1c32319070652081c1164903062a280c08af712ec8b144df9dee2aea1bec3d906f9131e21384a488cf084c74b43fb8916338a1abc2b505cd05be03e8df68177111c4bf403182de1d343d0803106ae02ec68d86e3188e05243ca80db8196403a05dc7a90f4205bc01880bb0e9a0d5c0b185eb099e007425f8017233e173c0c480db07f61f143de873b0b6e46ea1fdc1890bd6467c1fd88ff10890fee0c484670572125c71e879d03120fea233c3fb018e003c00e80b916221f821abc18702de17ac05d8feb06ae062c3a6803102c61e8400e801701b6119c3fd8741018e16e455544679a361b8c39688050e8642346ab435786ae00c43d08fb70af2119c0c3873686af062c3d4418da3821fea05dc0310f420d5c0c680bb0ea21d7c84982410eca46fc26f40bb817606341ab8625006205bc3d084cb098e15ec7b1865b058a090433e87dd0ffe1e3c2b5915d0c9a12842d887ed0b1a16742bf84071fe21f4233ec7a102de00c41ab818d0af6196c7b18f570916113c1208f63029212a437180cb09be38ec6b887e48cb73d8c3e087b9089e0d7c1eb80d70dc61b2c0658df11c0115ee0188149017606341ab816f0f4215ec32d914112c915ee018814902de1e8412090930af6113c24586f109521b8c33e9083217e0b543f2467da1261bc412084df0e8515ee007801d212602e412080170062058c06d818d0f42132c26387dd0e821ffc06380a10b1a15fc52c40bb831a0d5c018816302de1e8400e801703f615ec06d80bb1ea61dac33e87dd0e82031c1ec8a29200d19f63b58149089e122c37890750951196e3e087b90e76113c84140bb81761d448498754817715ec0fd800f003a0db405d8733018e028c52d457b8cb619f43a882410ebe15ec3b2467d9ec6) (ReplayFast.packedGroup 6 0xab414382cb0efa40441158f4f006a094405c477d822e40ac47588e92006239a3b8c0a9009a1784788813902ab045c1588ac8809b12c401891190bc2119416f840d02fe18ac6fe85850a5e329c7218daf235a1fcc5d885272202062406f8dc5059a433c3be89431aea16c42d4804d055a0a1c0aa8fef0ee240ac3cfc27311c51dc65378b8116aa064c5c24155881a08ac7758ad6809b1ddc0fa87711fde3f847b582b117ca2f845228155009a2a7a3b8c2df045e30ec775803505622cd451f8bcd178e2f240268a9a815302a42068eb709a213043b882df219e1194248879f0c0202fe2eb8199032a003400d8ce90ad215ac32280bf03fa03ca674c1990b4233a4163904299d306640ca800d003603cc5348f4d1dc91e7e0cc819505be18ac6fe85e10c0e163c3cf864d0c960b1c7398a6901e51e7e16f862b1bfa1784303858f19be13440cc8195098216142c48dc5059a33c40a4824f0eee08ac156809b02ba1a1c62384dd01961e7a127c2cb049d02a605484650bc2433c3b8877d0c0e16c46e282cd206502a686785e11bba0b7c3158dfd0b1211943b8877d0c0e40547f78fbf0fb2038c0548fe3020e063a054c2df0c5637f42c4803108ca178486787710efa181c674901509ea37142c28f291bba41542c0840d0151405686785e11bba18ac6fe8589006211943b8877d0c0e33a480a8f292089415680a8eff208b04fc7a750119f7e001c7a2c32f02852ade1c2839509011df63158dfd1b8a162401885270c02163c4be8285052e19343bb81a9161625cc15c8b928eef08a45c3822c8ee318ac6fe85850b0216246e282cd219e178420690df1e2216c42c787710eee06540cc8f45055a40aa3bbc163081a40423b8c62b1bfa1784788859319a616242c285811b8a433c6ee9011033606543be8eb70ee22adc3bb50119e22163c29390df00620b7c7538943015302a40c74e438026049c72140a980621e342528f5720860a24808836b001202a40d6822aa08708a47f7822c92870b2c0d48f451286143c1044f4584522c2c4a14ee381720214534822b1e8933c62f08c211bba16242c085931292134c3be877719e21dc25d8c5950b1e43846d7494b81963b8c06d494985fe2ec24a3c58900610ece4a5894707662522819c2b12055386e1a08e1aa05705246258bf50e15408e08a8908a02b23bc80688f0878b12941e24e3f86be032c71f84331bad403e35882e0a01b111c7be50078c62400687e89669fe3100484d4feb8ada166a7cac0c922ad3e4e0c48d5d10893e2e16d915a9eeb35ac4ca455186ce15426b5c8991ad63dd27b2c2c305e93bc60a48f649ad735ac4d48f8b1de2061c42282411aee1b8c67689c29ecb44f44e14ef19f163d947784f8b831626f276dcedb04513dee85d8d769ccb35944224e19800e454239fc0a10e7d362630485df0bad35ae0c5836d003e26f26b2c1490b6744f46078ff8803f007c44c455f9cca44f200fc9a90abe16cc00f4bb98ab62ee2476c2b12275007e00f88ec92d308045d54653858e194a476c8ed132a27044df82b11ad640b2476c99511da4504334890691db270c88589be8cd319a46ee47e587fa020c8a747a385a2362200fc01f132a1e8c4e182d1056236244e047a3a206241a3c6c56d0f1a2b5405982872055007e3f287cd0ad21e8c4ca9141094623b42988281094e063c0a790db1d4e066c006801f032a047c56b48ed8c4a15a425180f31f1e270c4768b0f17563dec1008e5d16c123b616e8d648f4726548a08569080625a43d180f28fcb44343bc87e48f47128c31284030ad225a47c787a31c322c940bd819d11d93866139894c8f4718946b486011c3116ce2af89a90f4626542d989be92db0ae44e047a38f4625b46e28ef19de2270a4b6c7a312da052424582cd1a0a0b9c4ca478d95aa315c3c6496d85620afc4f947a38c4a333415682c70f4635ec2b484a30292058c24584a712da270c16a8d05031e100c4b48f8f165a067417389568f47058c16e87a30fc93dfe5b18f79843a3a427b7c3d10061157e4d4855f1ede3dd60be89069edf270c7b2cfb70af216244d98e63030e21127b1c3fd2001157e0be89070abe3bc6245814905aa1b0c30a89c08abf128c3c78ef10abe0b146808625030e21144b6809f05762a146b88e551d213d863728d189e7b122c79e469381561a4a7afc391045d3d7604f81569eb718ac5dac14f05b637745da8c1a87eb01fc1fa4d5d82920ac46ae4ded85a219726d0d0450e51309e8068c2708563682613d00d1bda309a7abc09905313d5614a8f5385263bce04c848095133b5c5448fbf08510f0e24d8d52812b016c24083c301292e1e01f90e6849f066c0ca824e96e3328432641db83b6196a0dccf2903723452563cac7170e09645b84eb99dba3baa724c4591a433ae483745e98b4a17a22b1c5631de5250e0ed8942966b34841238b349a432eec12e8ada8ac739041258d20808b158c2b48f0d1a0601146708e489b23001c00880be8b3f36442cf4f518c4a0aa279acb93213e29f2766c2ff1d993cbe7978b61168608c45cc41db961e3cd40ed8b89037e2d0a7a2c9431e732c3c79aca3d03962e22748cb931d222c3a74cc2fd05fe0f240184b0ba1fe3a64585820515fd3a6687f820b1d313c3e0ef8f349e0f152c2c64a419b8639741e5448d891a290277bc59d09fe))) (q (q (ReplayFast.packedGroup 6 0x354c3178c371a063f3a32ac57f0caa335a352d1031385150665585c90942053c312864b0a82011234ccdf309591a2e08d81108ab30f2c01843f1924e0c14497404d81421c4200ac04d0d320054318868b009a0fc408b82d121fa1a9200ac04d0f0a00542ac478582fe0fc23c1c11302ad1c2e24d8ff08d4b259c475897706ad1a2e00a884903120fc22acca3f12790fc615883f1088e124402682d11c55013600a804d13990fc600a89c486e70f845ca4211859e38aa079c46319290056079846504220dcc8d6818907e205241698117056240ac625881d0b621a1c6b38c471c8a137409080c30ab23e1424e83f7006200542ef849d106a189487e864b12ce20dc77e8797170a1e6a2acc2b10292312c34386cb188e212c4d7907d196a26e461289a487e306248d683f1106a18c487e82b1022e259c25888f9120a2e1448144b1904e20940528b8487e306248d682b1022e24344828bb110410dce10880f306e644bc1f8862506e60b4c0a48117056240ac62585b10d0e1a243298d69188e1ac44b789ab1c8a029465a842f18622684180852f19c230345bf82e2895311941408e11088643aa1f8c373225e0fc220bc1f70eed0fc6169881d138d0dce1f88372882714bc670843f07d50fc651f890d121206f416f8c0b0dde1adc5e382b521790fae03f840722590dce47182df031e0a04708844308ca45e4298840d00fa07bc0f6814500862c2408f42e99ed2379c2ed85b114b10846079804d082e08444e4818921fa21343be83f084230ba41408417121e0ac40a484470c4a124408b8c4b0e162554345868d0d1216c436a86a50dca35a43298413095226c44ba837106e6067410842e9882e18c417481891f0a43f44b3877d07d62132174c2b113920ba40a484b11896255434482730cf6403a258c149088e2e046f342e9882e18943c187851d4e045c15885590962128c1748d6906c60f4c2d883a716aa3a4a258c1171256383c2da89231056101c8be44178f96105c4e782b90b7e19ec81544178962062442691ad09222504158892b022e16fc0508157170a1a2c49186d5080a14bc20b813f20411f2e3e58149096246b47358ac8905b05244aa89b1109a269c47e866e8f97250415c8117201a24ec8d681891cd624ac41587e512450ea62f185df1f610a2e167906681e701343e580f305150ba62238491095236546d186e50b620c0434483a881e709c4079882d18161bbc35b82d105d120b6079882d022e16d44d886250ad235a42d88601218a1682079c28104e220b40bf82df14de0b4408b82b105c21ac43448157013e02840799141135529be0bf89c88517013414587ca8fcb02845c246d3887e14c43f286d2933f09cc4aa428b905a0b7c4cf8a6f0516302c37786b705a20d5c5e3c0f30ca616c465c428b82fe0b445bf828b058e0ac45be4b7f84e6253a537cde70b6232e470885df1bce14c40a7846522f205fc3d387a9106e3a9c08b82b121b6128c4d586d301422e144d0499f905a053c0bf89c9133e2f1c4aa82b1236d0a2e07282df01e60ad404f8b7f16fa29bc14380bd051631747204bc782fe20b40a7899f139218940728129081a0b7c1668dab126e1ed44aa8ea70b6a26c466684a3228242a41b18f8f01e637bc0ce8e3c933f27243128e111bce10fc2d881170b6a36544d883e707be128c3f28d53133d20b65e3817f02f620b413882d1108e0ac466e485d814a2172416c17f187620b45e68652905b0b7c07982b5108e302c37786b7105a0b446714c3b9bce2f362d88cb9108d2f1e0bd884c8f9705fc3e548fd91fa2f1a3e5c04d09621f2c6058bc98dde1adc15887488f9728fc4e3474985a20b9a339cd3d0e91000625a8673000100560188d670c0e149c2ca864b0c4600543e54bc787c601947824bb18b7e02846a28156970b30bc0ab4b818b621c2a1d4c4a30ad235a4326847b055a0ea25aac6d901363b521d4d071075119ee167890e87e318c44b3817f1f0a0fae1e9890f029219ec4dd83eb07e22b264d88cb5134d2a6e2518cf68d330b4c08b8698947f0b4440e48eb8efa3d744b3481d857212442df90cd1bb512c64e4900d139d0946168890e809b0ac4258825102fe117c026902f1a26207448544b18312094602688eb09622a6c08b870104a216c4329c2c71ce112c6158811711d6013451f8a9b18161c0437286ef0b621a2435b8c4b02ae051c09482b12272027c258865312e12a6e02689c4947f05ec0268848942314cc7d249478b7e2842475c04d1d4632e44e248e98b12357a06dcc4701b5239e4858115109120764db884922e226b23bec2b50572259a128c251056a25c2128c491138a111c1288e2a8ee3251c6c64719897214ac7d544b1938a1cfc4d64251859e242a127c58b0489055616d8c1a817f377416d84431b5502a616d814f0555013616f840d219e02a40c4804d0982134475b8155017e1f820aad1ad001a006c05c8199032a00543158dfd0a5e2ec42c98ee304563e14300824e809b02a40bf862b1bfa16042bc8dc5059a12c401891ad0312433c2f08491220201343f08f111e5216c4128855309da3f8c2bb813f0272050c18f8155055a08847a7877d06aa40ac180881d11d623a41ec871884a302a40bf82df0c56178402687e10b62433c6fe8f291e2212c401891010b0a15e46e282cd235a06242d084050ee2) (ReplayFast.packedGroup 6 0x4be0a7862b05b624dc191906c812b000416f8f8b002a26b40a782db0c5604bc49b812908b20b7c24f8f6d1aa602542408619088a0d8c1b28f870bca34a406e87ff01522c445a880510596084c09c81d118c22542145c4a902f6000428482cf0292122c00a8d050516128480d835712e11d9e2c483f921b228c42ce43eb86be0faa00ac001002a26fa145c00112160a2c4e54737889a3e9a39ac2fd05fe3dba2a0c24916f51426000890a895300044e240458b920112174c5e10fae170c39a4001802a150400087370ed217242d88d8707ee46b428482e90dfa12a41588305956626ba174c5090ed217242d88d8707a612646928189235a208448282e9092a240c48688e300ca33547128f0485d346b43b485c90a12241424a81891b0e0fdc410828105a20ba418289308a130ac422e87790ed21d9c6c383f7093234940c491ad0f1217f409c81431fb2001c1978509184220b23c4c78910591de63b38d8707ee06248d690cf056221344d8917113751d9e6c383f700620f4c24c8d25031246b422e877915121da47ed85c30b9620843cf85e10c5637f43c48ce70b2604fc7a787668f3f24ac491833d12651e263158dfd0b2638123bcd0cf121d1da66c591210c111cde8d689a90312211439b8657120e05243b48ef10b621a5437e868920ae19bc4b390fd12d91da60c488450ed20ab43be8e7112d91da68d689a922e226cc1fb87211f0a270239bc189108a46b44d482b10e6e24e4817862b1bfa24b41dbc579076d1cde8b889c3205e26ca39acce518411b0e61b82a309a512a60c4884b0e6a1cdc6cd43ff82a22072000c54100020ffc65581130b921284254876907661b0c3d9867a8d87052424582d30d861e24309883a8ed31da433dcf0d0b920bec022c4571ace12846868045195512a665581130b9238341d98b7f12123ffc158867b1391011602286251aa10ffe0008541002a0b7c4de848b120e0ffc7e982b10ef214e43c482e5022609cc254894c8ef326f44e183ff88ca17846bd8dff21c616042c2803107fe328466c8d6c8cf705247f6905c8767172422b85e11bfe430c2c78606800300042a083b281b7178461080db19bd0ece16f818e82d31a2465e86391c3e16c464240db8fae45b2000c79f0a821de406d800102d20ecc221816f02260ac44754169856205a441589c880031de43cf80010cf60ece1d98b7f223a271a33dc457050214c430685b10dfa271c1d9c2b1091614e416982e680031e7c2a0877901b60ac400081699392209447c82731e3d00062a0877901b60ac416f82dd0f3e052422b807d050214c40f781ed0c1a16c44e489cf0cf60004165822102d2044c70e83b30376269c285844d12962d144dd416989161b040b486e519d523e624581490cf6349a475c2d30f12176c1698149138e125c6858d9c9057110c7c0816f0226387c4d38689089a3d82000c0e5104a06f403e853103de290c5ee800106720cdc1988bdb17b2100c628482589160524682899f05c91ff601883f91d311f5e22b85cb0a4e181a3cfc5410ef2036c48485410f3d1f462018bee8f3f0ac43e8890f04a2243424586150f3e2aba3e8c2b108ae0a0448782d1121a14c466085b10c1a176c7c087d71a2d0fae1ea8db6876701fc2978df907d5036e3e882b101b6433c24581491b8a0b3461085890af2178422b82df1a0a0b941388e0519a6149c2c789430f1a09cc1d940db829230848678dc5059a16241588b7f01b51f9e29783ea81b70b944da80db0d5d1f468678dc5059a30842c285810fa20ac4484848b0f3e0b9435a8cf3095611344818cdf0b86172c3b484d28fc7162461047d7889a240a189c11d06251de62a080150ef226f23c4ce1f02d21a242178f608ef3241c4e091451386371416690668ddb0ae436043ff803e122c3bc83ff0fcd15060bf85408c3343c42c545d98d1232f4652866e8a8318640bd80150bb21f5c31284a119560c8c0a784810b923b9c6b4901b0a82301487a8e5d03fe1e222ecc14f0c3205ec00a87d70dda1f8c42587af05620b4424587491c561abc35a842d199e33cc32f86731aee15e44dc85d9135d1f8e15c87a28ddb1f5c3d489c70f4e211c158812908ae053c30a849705a21d248c186af0d6215fc66786890d8e32f44da8d9d0dda42042ed85b113563ee4050866f1342055c23783e3022637a41bd47d7908a26f400f8bc91aed1ed66bb8c2b22f61e6c372811308e20c0465e90470c711e6e0508d7722f61b9423786c718111e5e2c48dfc8d4b336c6bb461982f600543528619056218940a784a109020d7478683011956044c8868797109a1e6c0508c091bc2055a3cdc5c9064618948868d690fc615023cbc323221a1ff42a0461985621862388c05b078e326230cc01502f61a9488188250c321c441f280a10916115c6bb8c2b0dca044c34486c7197a19bc237847106f60c0421385b10c72273a388d10310991866881861901862134094814f08ae1ed44e787b313621f5c24f87110f3626ec22283df0f2d1866426812908ae053c16f915b0f6a273c3d989b1059a1f5c24f871105ce26ec30c86b4904f143440e4825a206272240ec7d7093e1f2e61b9104861b0fcc1864797863e122c25686e30f2e1b923cdc5e31a0630dc6d947978d961e5c1da469987ae1a64756479788de0d740adc15b09011e1628484448e23)) (q (ReplayFast.packedGroup 6 0x27e23f5c18b01391bb6062884c810f021c4b787eb05862e4a212c4590dda10923f5c125010f401c04347e9800206246a488548f6746446cd423d98de2cd2043c087031608f23d3c9df0f0745c44f446fd99da1a1a337c0011a260fdc4d8917113d908f6337809d047a000435c91ad08ba1bf4297813f1d061c8600089910e3345c44c9423d84e20a0c0008189107a117c000899b029200044cc85b90e2e08f421784510e2a263c62380831c9e3b7c4c9466f8cde00048d687890d721bf6000899b029200044c8898f22e238c44c9901713291ae60c4883c8cdf000404e899900020b54091899a8c3b30dc3d9461b800226522ecc0011335135e0008990856b00040c58964856316fc2de8a12847b125c6474087847a021c0be8908847b021c092c001132d048e2dc84971a5d0276000899c810f062c0bf802b8002240200ac1a30e31001611e8b3880030ac400086fd0dde1adc89d8014800319bc15a801504ea0ac404e82d3029200542ee8001198e0b947cc905d1c4611a430e861b0d5e1ac42178123024a044c2d88e4d1f2e1a2441984fb02ba135c015808711ee1e0c3f487eb0009027616987210292005400087f70ff20ac43c18c97230e388c507842f022616c422c809d19f6281a0dccf2703710ad635c85d90cde20ec47582b51292187c00087a70f0626f422c84a120da3b4480d8285050e25bc5998cbb20b6360c4c58e4914d11de65bd8255161d1ae6337801500020b3c6e789c68cdf000415a89088bb30ac40009023056b17643bc82b485c70b1c60b42b58bb219bc0bd8015000209d416882b505c61abc6678dbf08e211a435c88468cdf19bc2ec48f98062034c76648eb8002211a337c66f000205ec423466f91d6005413a82d1056218940a780150bba000466382e508e21ac4344866f11f2261464984a31aa6262247cc0150bba331c238846905ca1ac4344815d013641741638ebb058e2df409f817711db28cc0738a9491d7005413a82d105620b9400a800105a21abc6678d9f138d217604f885c91cf02f424f8eee91531ffc30c8f8690c704e484c45d98bb21bf437786b711da00522ecc17b0bb120ee00089c88f53162430c8c6e8bb30ac400a913b107604a46d580c30d62146435786cb029e000400a89c9108e35cc2ec89bd025e271a2ecc49700021e9c3d48cbd0a3200546b985b9204a26f436085d9022626ac8408c87136a45344d0483b80020b6c4e4482d880641fa3bcc2d10ef120ae8c58dbe904b124424a89a88fbb0fdc3a947d788021d4a387c0bd150919d65dc83a08963176c13c81158e1e17ca000c11500021e0c7c940018cea18c422f8001056204540bf833d0312373408b840521fa100425889668ceb05fc00082b1022a005419e84911ae6352436a84710e363e8c0c48828867b06244224001822a00040bf801504ea17746ad89068003344400086310562005419e907b013e400219ec45f022a26a441a817f1b9a24841e983f7067a24b2000c2b1002a00042488d731a9241ec36a847101421c6c7d1817f1251000608a80010ba6039400a817f0cea24e481780df1f6624b23becde51e81045608a88351c720454312863108a612648e1901721fa1e844b3877d1666392477e87d58c4a2a145328645151e08047a98a6a8f673a1415344d987b244da1b2c041232902ae0558364860f1364183479f87b228a2054c62b015116be2ef85ae8183086c0604789a35a39aa3c1c8ff00291de66a780148e7f35ac454431388b20c4a39ec3f30fb91bf668d8014800317ac00046999bfe16042c290e30062328231dc4930c75189e74c862689ab1f546c0441989ea10621f8c4ed22c10f561ea8da4861f13ec26a4305892e1cf215cc49908a608bc114808f061d045608a8699057205fc48642b9822a005415c872e822b0c1415883f102fe25048e1811510c51bb62d48b108d7b301c18743f1857205fc8e1830507e2045448743058d7a361c204902f08a6344c0bf884b05620c1448646bda2de0054229902f1a2617ac2dc86bd02261bb435888ec8d7b12642298f4118ea2c4474f8c511c6e17942d480071e8a2b5a34cc2d3002a09d48c38d4d192e044c359842f18ea1b8472c43f190421bf442640959b0a382a00ac0150d7a1de404a87830e7e20d480b869902fe0fc23c1c6bd0c4a025424c873f176a0ac43bc8001022a242a35ec2b10002272c39f87830ef2025400089ad139a028430a86bd0e911e0e39f8783012a12647ad4673819219ca3c1c7790002242c81a89ca8ef302540c4800110911af635e86b08dfb0ae424b814905a61bf430a85b118ea044c64546738afe0b443a4867323061abc218846d1fed1da61e1832d02a11cfe71c80948d7b125c3448cbd0f06328a34cc095055a1df4312877487e3000449f82d107e2052406284dd0d2a1a5c34486cd0cde280434c8a0487e300041f846998afe3e52284c56907fa12a61a9912686cb100c62643578b0607dc2a8430b87be15fc35e428b8afe1a6204ac001012a0a2c4858d5d1091025604a8657002a116400081291fce053c14589c50f56212424582b105a21e8c3a489cb1c561ad4250842d089a33cc33989a31aee26dc18589ac812b025414582b10002239a04ac28b000202544e6435386ca321c18483fd02360d4a04ac01505be3e2c06184a9025e0254000873f1091) (ReplayFast.packedGroup 6 0x38d45fb43799a22225208ac9af022a0de4383c189102d0de60c582ad1a2204540bf81891022201c40d880d05a6177449d8275103212743a983d3137a331c17288450c4a11c4234846d0d62388c36385b11ee20de432541158316129c15681151382045449f46db826e00da17bc0a10d0e1b140ab90052295045608a84a7055a252a08ac2f70db61c1c0008d87080a22ec2288d11055a18943d085b104ea000475081148e0f1b6c000817f12791b6e17b86db22de18c40bf849908be344431282c70f42348459989670b62191438380a314ca2a3c1008a6b0526405c4a84707800221b413a8c3e8db70bdc8b7817f1a221cbc36d84930e0e0b4c7c6470780021c1c43546db800222cc43684510db51cbe0bf82ad126626da17bc2f70963000445042f785ee05fc31880e51a220ab416380bd12ce12c4499899e8963177425880a31bbe112c2d889b2896300044de886c85ef0ab468889c3096205fc17b800111aa22d4249870788a21c1a17bc2ad05ee039449c44b1906a000439788e11a2205fc46b85b70896117c07282ad080a269461283251f421d6c0418813096222324d2c00110f234444d880e5119e0f640638fa88e5f20d400082ad134a1cbc46a49a5855a34444e180e5080a05fc2e98a01134a0f642de8bf6940310140bf845f184a0c947d0875b04ea16f409f8bd6934b000446689a510dd270e00088c31352123c2db8f8902fe21b24e0c087115926fe000898e937b09d41698c3d223d26ee46e800113f52336466800113d526de48e800110ed26ce13a8114935f129c4d6c2ad010d24fe000889c891f123c49f49a785ba0aaa4d2c2d32249268e163896680ab015440947558f7200043aa499f922e0004438498b904600044034989922200044354985909e000440749778d260e924b6c0011125254614a8ef2929b090c155494b810e22424a1cb9514e603b451a47078c2a17743839090927f124c4d4493980020ab449c493d90f235bc470493b8002441c403493990ee24cc40c493781da294a499cced0d5e1d221d5c1fb0755130e25c84c30aed0c1e01483068f7f10e421f8ef48ebb1efc3ae47a78f4e2462497c92f14e11efe00087be8ab30bf417f85588c531394314492f952a03a45c7492d8a6214bc04243c98792198c1958e5e8c5334a4314427d8a6209f40f3492b8b4a3eb2494ce7d1c39248e00391668fcb07ec0fc4665811e085473b46298c52199237ac3370dea43522ffc0391f7d0d0e2fd85ff06861f92490c1fb016d241e0888d34920b215c03289d6897706a40d384bb1d0d1bee23b86fa920711dc6f148ff88f2385a47ec40b0b2d23b61c48c6691d7456463c486190c223ac5e581bf164d23ae43081c703862c6a430cb4d15f607345a3485388a62a22426c49b182920ee55b80b8906723b45384813828204cc22245938b262e1c7b581068ff3170c64447438e8618223fbc4610fee011c23090f700721fde7df8d6682f304b40bc47eb83ce142c7d547e99bea0d1c6c347e5810a119462c431986620c623ebc199186d1f5610a850e8f67412c48840818102364c2998e9c8f4f3ffc4cb476d87b2350c66247218e42031406588528e43208c06489148e3f031406588128e1f21b4435830310e11bf6462830311751ae624990b08d1b027c0528860892f000424a849713c119be7258aac8c773cac4894491892234fc36c86d50d221c6c0af84711ff9100600088230142244a19ec00112890c167458ae8824b12f481d409583f63be2043c125030e0c140928095010e07ec20080bd10ba0cf2200c12521260c1604a89c7012a211c0438401060a0254484817d0249108622c8d8508410c1637e83048aab0b546de8f76884b14bc7674125824a02560c58094867b0b145424095810e10942aa8095235a3e1400083f70e421ae204ac5550c7602543ee833d029200043f48d490f4d0cf6000833d135203868b889e4812b07ec04a8d872386466c25480e08c771f5c2aac1fb059618ec2aa4639821a3baa2aac18903f60b2c31c81fb05960004591845f183207ec165809506261554595809f150a0e5c05b8be5011e2da22aac0010d7110960438001084a1554337818902fe208c48b8117000220d48d689110fca244a31dc1890c7519be0c481fb059618ee0fd91ad0c7302f42548a848aab00042aa87b302fe1db22aac1fb059605fc00081fb0312208c04f91ad0e1d10960438425080112a600084a8884b1094000817f0312246c4118e29122d12a604f80a510a110960fd800102fe0624411809f084a1f5c00081fb08be2ccc411809f0c4a239c07044258002246c24c82cb123a125c30a81230b7218e4166871d0d1e055c0ae8113028e10945888c750b4e0a92070c4530c4a038424e8835202e1f546644401810e1fac4e4818b029200043e384010c7612a43d98f85031227d41e9885909220574346867f1f5d12a631d8401000205244ff8497095227d408b85bf02be1a4438f8fc30aa912a600084a913fd18ee000809f03122162254c0010312216404f8305095215568d689e28953155431d4401800227f4200818908be000442c866f0ea510060008149031221646a489f50932027c22f87c90f8e07ec4ff82cb092e16e418286910e3e18e431b8fc30c26154c4f188e7062610048478a83095227b41ee89d88fd700043f5893b02fa))))) (q (q (q (ReplayFast.packedGroup 6 0x14243418d7707ca028437186e505c61a2436385c90b8a0dec1808423022630ac6aa82ad08e202647dc85011e85026666780990e2a443c15345098c4a14246e582c71e7505660be800102b2265233cc3f308c614bc8be813f1d0505660ac86790b6a1ec20acc1590e7119e632b817d0002018c3cd87ba82b31ec41b6801f18161b943cd84a30d1205f4000901b12ca045608b874280c3053c094817d091600043d887c10d92116433c8115095a1b9436386750c4a0c8c250914706ba0d9c1b48683014205641bd85cd0b8a0c0421181130236047461582ad1e76134c01180d50656143436d80608e7300040be89908d9305f400087390d061b244ca468382fa000434189908e7300040be898e8e5f0a0475346c9822e383a341c7c10cf319d4312814f0946354a33ac17d0002195c3c9806285c71284000815905c619e2186c17d00020c340bd873882b3116447b919d02260c040ac406382fa00044ce806302fa1762031c0631ab205f400089988c370afc077430d82fa0004186817b10b10c36000817d00c605ec42a8d5910ad056e72986631c19018e232817d00021ec418687c913fe053c15f900d13ea03bc4f1908100c627b2077c48b0f69018e000817d0f921194094848b07be032425686e30dde1b2c34180ef13b214bc3ad867500c6278a077c48b07be12b437186cb0dca03240be8001029e381c56f89e308de0d7424f815a80c7028407780630d910c363d8817d00021f043f4861b133600040be814f08ca04a43ca90810e5e14bc186472f8c2a000415f89bf089a32a439789908c3705f430d47e982fa0004806899a8f831ec4245830b0eeb05f43ba47b1800205f43d0c17b10791e6e0be80011336111c6ed430b81920c2a1a9c4630a120ff424f830919f20d4c1d190271e8e239a33ac3fd093e0c2467c83530b8619d23c1c5b113191dd600089928edb3b6c117476980420bec786811e8eb7178c6bc47578876179463d47539bce14c47d584f5035e3984003874f83763d9a3a2c1a309a507ce29d8c4903e51d0e15d8f5c8e63115c369917910391cbe615872f0f35161e2c3858316e11cbe18089828e3314bc7d2471593d2402c4ef45ed8bda2f42389d0811ad51b6e22c86da8dfb14943a1435385fe0d4a284c7cd0a1115662ac8ebc8db31264429462f8fd231421abc62f06ad1b5e6b5899e8da7177c3fc462180561dd22d7c6210b5d1b262438c268d230bf43b4435386260d4a145c487051514261898508854718bc15145038bc6140a340c0010f61198e14086d28c7b0004695453985a60b9c100c2d3040111262428210876f1d7c00087c086fb265c000889a86f300ac44d42f790f2000448f42e1836a076a11bcb97161d08063578539188e333c23584691961066e79e891a830b066c0cc80a882af066473a835a818f0d84063411587ce0f944e840c78b12031c33190d881c308dc5b040c78b122cfc67e40bd88922602015c18b018e0454315802b205e000468882ad12ca117c0c4817f017a06140ab82e11b0e12648b786bd01c20de42f08dc5219e3f8c4298f570455055e0c4902f0002055c1bc8dc5059a1c840a48c4b191a13720abc189205e000448d891513160edc61040bd82fe04540c480c7205e344415680bd09ae0b84070902f000220f4000871881c345bc8178001122a262c4c482f70d961c841f540bd82fe06240638d11055a045c6b986d90d22358420081568057062c06381150c5607ec81780311a220b2c26b80a5005617846e28f8522023f8c143919b032a298c53d402b818e00044cc80c7055a344408a81fb059612747ad84d7014a00ac0a488350c5640bc0008e7b08be062405e80e10e42037c3d08b330c8a293c52b82011eaa2942015c49d1eb600aa1bcc0010f062152170c99f01c30004070425581be1c8452d4185818e0004688899081e3286450b82551439031e0c480c7030a202c0788d11022a0b8431582ad112a227c433889d1b8a0a140628dfd0af2178422e84930e961d34817897d112e16c4174835f07b237ac6eb8dbb1c7e22643688715085e11c431e841085c3440c44e40f181e2031c161888e81e3031c0c280f11015061631889a281e3045468882ad205e22540bf8867112209d4167876d1b9e2332063c0f1022a40bc1bc80c7195e09047db8817119623742bc83d901920df2063c11501e240bc018837903f63444165849d1eb61d4c1e9818505c21a0406388ad0e9e4402063c2cf018d1a0681780310e62440440b42e1a05e00c446587572201061681780310e8a440443a40f190160454078902f06f2028c0c280df1a2207ec05e88670e3e294a078c891022a40bc1bc81fb1a220ab416f82cb093a3d6c13a875307a6202c43382cf0e3e0b8434080f08c7b0ddc31e4115831604521bec37d0e263aaa33cc4a912c904564d781148ce732dc80e85a081c30384422415f8dae1b64364869106f611bc0af41158312228440581151121031e0638d430cf203c208ac1150dfa05fc7c283f7055a19ca078c0a301e11bf6405889106f20454688875b07ee361c39788d70f1222ec37e83e317da38d46fa8cb71b6a38345978bf31492073c446472f822a1d6c1fb8d8706f2227c68882ad02fe1cbc3c4c3f708ba1e24297813f197d1d6e45082ad02fe19ce499867310dd1cbe499886b133e1c3c1f185bf17da) (q (ReplayFast.packedGroup 6 0xbc66b5806118161b8c37285191fe60bc443c870f061619e44374371822e3552178cced114107460c5811d00c64344178412f88b2315c76b8fbf22bd04760e8811d02fa04ba171c44b0b7a045c20a411d85c605240e880630316047442389c51392177467682d5227a1554368869b136a1cac80d865f2282194c23a84a10af226ac2d891731ad612344d042e383a2062c44d41d180c60b8c0e8817d10cd074603181d105c70184161c4a12035074608e8063101645044508f7b1129072e3b581b4825f062c484411d8482018a077cb4b1456072c57e409d86e23dca04cd019128e2832031c18b03a2026408e827b025e1bf44e382e3023a09ec16182f5059a05f404c80610916103436984250a6200347d580ef0f0220a404e806281df03bc226885b0f9e375404e8a02884b14d47298083181a1824221841f1bed0b8e04c889e825f02644e3809902fa074444f82e31096113c097430d898a14942f1911285c3149485c42d99b12183a12ec25d15e90a9661b815100460a94121861c8133062c04c82c3057e2e4a04cc2d703a2047413d82d90dfa09ec298917f1bce3d941668fab1c2202642ed85df11360b8468b844d11250b8640d876510f222ec04e84e3119d0b6644d82c3001a074440588670b6a228208ec11d05b2254a16bc27b05ae3d9216cc18b023a0b640e8894f12aa01144718f1f1e7d0b6608e887a83a30b0c284411d8586062c0be811d084a1194423827b22f206d42898908823b109416c806108ca09ec3699179036a0b841868137023a439c0e8442582fa142416c85f5084a27122fac2d900c2116413d8b891fb62d0c0ed91b9038e28f47b58ba885c7242c17189ca837f06fc51345b589120b546d88ced1ef63c746dc88cb0dc623040a3876118161c4a293ce7d02890b660c5817d0a1209ec16c846522f206d440588670a2703145c48b43153246e40e38fa1147a2ea4028892c85b30b6444e450984f617e2212c9c9084a242216cc86711360b643718ccf113e3fe44504425884a271a00dc97b17ea312a006c01b001a06540cc8fd7017215b4114427b830e09ea178c80b00c2211a13dc27f04f618948ae82c3212615ac32984a10a120bc46a0450998de3114005876c84f7062c13d44ad871e3d7a1bdcd291bb10d7625e824486a706d40d984c50026091213dc17d04f60d4c1bd889a86a709c413d827f095a0d4c487890d06a60d7448543538a123cf41a989ca8a1327341a9c18706a512b643388a1113e22742278fc0884b05242d98846882f0afc04343539a361b9c37086e3188e122c22780ef06a610d46d384171c890d4e2278d1c81df03bc42542d9a05a227a13dc17d030e109416c8dd90bca179c1618ecb195e09ec4a48fb106a510962128caf095914064b08045111112b64e28061113910960be84251ad6112c13d8501095a23bc443898112c5140616c862b058637642ed843f087609ec7fd84251ad63b2c13889491be204fc28085090a2620e40d290ef134114262fa889a8a03326c6b544ad80c221ea212c17d05860b647658caf04f625246f88dd9097a159c0c3835382723b143ab8d411f0e002c3b68fbf06a5105e16a86ec86f7021c15f89c686bb113c38b435388b2315c8af84271a8204747048c02861b115c0ca8c571e96109c23c85cb1f7e002c0078c6f20110b8e79e89cc84a73cf44ba4159874208741d140619ad6111c245806109561b9428c811502b20b8c12990931ae6111c24584ab0dc633b42da8a0885c735ac223848b00c212ac3728519022a05648498d73008a16d44934253848204520acc1151ad60b14232827f022e05643808eb704a61e0a158c013166d094e007876882b31c04572825f15d104560228d6b00c2045c129811505c60ac47db85790b120562158c117088e122c25587010dc633b415842e38d7e1c0208acd6b088e018408a8caf04a6122c077411584a601143bf87811ad6045c0308447091612ac38086e50b62119413f8e0d0d1245e43058609022a177c29389731f62134c161841684a740346b5418588ca18320acce63137104be022848b121a03be25586e319da273a031c941061624c2030cd6b030e018473c884880c301846b581171c5e1c0455585b104a609fc86f8ae522222eda030c045030e2082022c17d0002018c030812f008a266a04ecfb106ae1d12022c061008a18ac0a7817d00c630a400087a108b2186c4c8404580c605f40008061025e266c094806308b2122c3d8877507be12b437186cb02fa129c07280611f16030c04e83b5063e11140008185008a05641a982db132203bc15688a8813b02743ba806300c204bc315814f02fa0004236835d06be120424f8d5713c1056656f898e813b122c3d8877507be12b437186cb02fa129c07280611f16030c031812f0c5600040c2814f08b201144fd861b13be127c1a9848122aa2752030c06102fa0272031c06302b2187c0a7866905b605ec0aa8653058e1ea41524159808a01840be800113fa39e44fa406380c605f40008e791329018e022817d000227c480689fa808b01840be800102b2440c3e487c700c6189402289f5022e16d44f184251ad23f344ec414d98520cb40a6415980c205f40008159221a26720acd103061902663318e5280c3195c094817d091600040a7806108c605643d880e50cea1894250914706ba) (ReplayFast.packedGroup 6 0x343a28dc00f0c4514260078ca089bf003c69444d3801e30da1adc00f06b513460078c38899f003c2694023801e008a265c00f0806127c82944bf802e2362248c07d03d907360e681c314cd1216007897687a3130c29b43b7801a2d8c120434f801e04f448342c9837a0b22191cc0315750af613b8998855f0af415788ae85ff244c000886c85fb162c63742fb89da431a176c701110d07460de81d084e72244139887a85a72c3c2a08b88858700ac156886510fa22344458cc3110d09f65878b8904c62eba04cc02b0131070646d82d510e5027e156809e837f31943d940ef81de07040e281be84a7003c8bc8fb0845308a45a9824b157d08a652e8207049629b2106ca8b16ee092c52e8ac083fb0034534824083f300ac677418d8ad6090205bc0b7004300843c941158cfa137a05bc0010e95021e010875c80df06640ca8fd703fa0902018c22916160902010c021058a00c4010806f05da06540cb81db0f0d00c60ca802100de0bb40cb81e70a6200c2037c195032e01bc13e80318f5e134426085d100621eaa037c00d048206640ca81970f0e01b60ce8508806316e45d74021801a09040cc81951d21007677681a7007e080a00bc2bb010d003e00b8021094201bc01882fb05fe0bf480b800f030e41e43fe83b70af2113c00e848700da12ac22c86e30846333c09884450bb602dc23881490cb21d9205bc031002e405c0078187076e01bc227801d090e01b425586e3188e3b3406182fd05fe41e4828816b059e1f22036cec3001d0076010800f030e1f343aa400f801e00840188017202e0c8c162818e801f0074265800f03f2005c1618020801f003c00e80210f9a02e4036856b040501b6007801d00421f3405c8f350481008605b802100da063c05b80210d0501b6036811500021d8a036c11500020bf401882ff20f223e405b806f002e01b43b2874705a636e48cf83b6822b3b3406187fd0af20bf401882ff20f223e405b806f0f8a1f243b78dc705aa1ca464f84dd0ea102de006801700da02dc7b68f00816f005c01882fb05fe1b2424f86c680df01b43d64021802e405c0184017802e062400b803107ee05fc3bd4017816e01b401882ff022a063403780170f8a1f0c3de87b90b6e146c3db86eb0cf1005e00080b70ec601bc3ce800100620bfc0109173002e06343cc851b0f4902761688d9e804300c42c480b700da15e41068001031a008426784bf0b9e0bec00b876517e20d3c168809c841b063403687ef088e01bc3ef80b7100200c417f8fa70dc6333c10691730fa624d428d420d80da00c42bc8589100618546f6406f822a01bc01882fd19fa063408a80b70cf200043b186f70ec901be036876100021f0a010c0b7090a12243f84017816e01b40078021003a005c3b187610b6e01ba0c6c3b7022b1d340068241016e04543fd82c100da1fd40c68d6b099e12fc2e7800f0042047c0d78d73022e1b5455c84910e36083431b40b780da1b6c3a68001016e1fd403087c2816f1d3400086db04a61afc05b83b70ede1f2468d81490dc6311c67690510cea030c76640b784a6061c006800f0996007405b83d08db71f74018461796c22eb411c8b9884a7185c12991a3076d094e35f800f0042007400b80450eca01bc03680450ec2113c3a88c0b0dce1b8412946bf92920b6c3b843d183f200c417f82fd07a119e63e487510f8a011479e876e80db19e403681870f2919e600091b08ceb1ccc000873a8417082c58743d18ef6291c1e88591001a090400784bf035e29a204fc061010d01b60078021003a005c04f817f02fa0edc022806c813f1afc0c5800d048219e417d800f0042007400b86751e1a0b146b587690db61d043af809f14bd19d635f86790cea1b2236dc06100d91b2625f800d099615dc120800f035e08da35fc6bf031d1b1e1f683a28d7f00c41fb877a845b119463e8f108407080c1168240840b2e4c5b0820517551a0e1db8045236119e60078021003a005c05b800d0f2a0004036467580620fb43bd42e5880e42b2100c20105a6425a15ac20105a60b92129c5dd1a6509061298675111e090400089650cf2434415a4253911e0114479888f00022594120806121a225cc6578252856b0ad4447800112ca01844b7467992e6105c4474675911e00044b28caf04810ad615a888e8483223c15a896f111e01144798971111e00044b2824112e635644ba8cad111e00044b28971048225cc6ac8975089e34643728689057e355c6098113091605240ae80610bca3b140c3881e848300044b2844f1a321b8c120897519da061c41846638c2a1c22330d0ab181e1982329c6af0d6a1b2c6798f16818f0fb406345f983323a122fac8e5000221922dac2191cdd158602280868a5738b481c451391620b54434420f841e2eaa284cb0715fe08c457b44e39b0a100c81b85a10a56396a246c49f016240a2241c20716c110961468b0085e3113c2dc82f0882b08246408b0a85eb115c0a7882685e3185465442d788063faa091c2bf0245054e0a981f51ea10b260ed8f231e7109ee24f915e83a33f6c32d400d830e003208ec0c5019221ba031c4a10ac100360c5811d00c643446b58caf0f1e0744164827b05ae0bd480d8653001a0b3424185b105e2226c20a8579121205244e48cff0d0e0dc44d544158ad616742cc852f08160d5c7538a470e69))) (q (ReplayFast.packedGroup 6 0x39c52480e981d22852073c0eb01cd03c60788779926e2a5a3a1c221088d1ca6015818e8c53163c31446938c8a0452306cb3115e209b45fc45db961e2b4c1368bae898f131c24045bb867a1526432814710f9151e5878baf04ae2dea29cc5a51d8d138e7ed8f4e803f000400f89ee87070e4c1c144498b521e42223c77915a50ad626982aa822b045458c82b517890ece5f58b2d04da2bb215ac26d15b5094601588ef028e2562108c2ad1c5e007a100c02b124a051c4ee418184a2051e00082ad03021194108889f028e18ac61087e3192215e444b82cd0401051e01582df06fa000405b82ad11420b3c15a86631986391c1388273113216c40a385310c1a176c2ef85e31a2e367436e844d0e5222544498cf31f0235dc4054211830200ac16f837d00020ab410885391141084601582df06fa000415683b31132111c224420181960b9c67a86af08de311c3658fc7214106060c0800105be00ac156837d1142080444e41818002138c44e827500560b7c1be844f00020ab416782110302121c2d890591129138e000889f1ade2272248c2ad21791216015837c874324a40dd438b8a620a0424842a38dd611ec3cb41ab85a22b720c0c44f0b75039e54b80e714ed034e1518774819b100c06680d30ada02cc083818101a606aa0c1c6d5180106060f085a081a706042b480d322d640da069d16b080606042b480cd01a6128c73f83a106c61dfc82c81af097213ac2c6882c830306040c1838b008a0df21c5c89f0596224415b8b9281a700fc01c8106819f13ac2cd40cd819a034c2b686a30f72033a069c0cf093e034c251838b01ee40dc1018703189e1d0c7b1438b83020b2a069c0cf093e1d946278a110355033e06980cf0357315c3b240cf81a6033c00582a5080606ac27585a0854b13c40d5856c819f034c06680cf080606540118693008e1d9439d83a481a703340678403032a0e2c0698023008e1212069c1950716100c069859b0a4213ac2a38363099e11f423d80cd019e002c0d7817705490e8e2908fe881a7100c1c58ef70716100c1d184e30346034c0ca858d02ee1b22152c2a5042625322a3c4030f6245ac1d043a3819a033c2a4854707450e2e06787b5019a15b42ad87e5080615a43dd83a307161eda3ddc0cd0ada156c3f287b98ad20e7c3dbc18105963cd21d1ceb3032a008c34983a28f6b15b42788403035e11ec23b803f0747011c1d144cb94fe298412c8a9081a32b4c5bd8259175d003e24f8f0307f20d840688f0909a6132c00790408f6743c41df86fc8e371774227906484a72af455881c315c107ee0fd871a824b07ec092424184a6090200ec1fb00390f460fd83d082a7054c120406380c609022fcc5f904810b5e16b824089c707ec271441583f61052152c2a50481005600a82408e2f1c5c12047b18fa209023b6c76d048112b62568240801b003412044c383f6130a3a9c1fb0ea512ee0fd84ba8f5f07ec49147ad83f63c823d5c1fb1e6502060fd8080884307ec21047a983f639a23d2c1fb1b910d5e1ab82408c3b187412042b985720902376c6ed04810ea61d482408d4707ec351470b8e1609023bbc77704811e8682182408f3b363c120479b83f63ae23ccc1fb1db91e560fd8d908f2707ec787478f83f629023c6c78d04811e1e0fd8b0c8f0707ec77d478183f642d23bfc1fb1ca91dee0fd8e768eeb07ec6b8477183f639821f7c3ef04811dbe0fd8e508c6b07ec31a472d83f61cb2363c6c704811dae0fd90628ed307ec4bc476783f631ca3b2cad5048110660fd84188cd307ec334476383f631a21f8c1fb07e11d8680d82408ebf07ec77f475d83f6396a3adcf9d04811d5e0fd8e5c862307ec188475583f63a523a8c1fb1d11188631082408e9b3fd4120474b83f63f2a3a3c1fb1fbd15ae2b582408e8b07ec796474383f6370a3a0c1fb11f51cee0fd8eec8e7307ec74b47359d360902399c1fb1b951cc60fd8c828a1f07ec287470383f61c0a397c1fb18a915360fd854c899b07ec2664221844209020d0c1a1048106be0fd81ae844b0894120421f843e0902163c2c70481085610a82408433086412040b5816a090210dc21b0481085e10b82408427084c12041f783ee0902056c0ad048106a60fd81a8835707ec0d541a783f6069a2aec55d048115b62b682408aef07ec2bb422f845e0902115c22b048115ce2b982408347068c12045678ace09020d2c1a50481089e1138240859707ec16540af815e09020fac1f5048115d62ba8240816702cc120471b9b92201424f8c06891b20bc0228808801f003c24642f5801e0bd2031c00f00c517e600785f8854b003c152414d801e053238bc00f1651035600780d486f7003c1bd4715801e1cba2c3c00f0b0d055e00781568e27003c3984629801e18a21e4c00f07911c3e00788ea8e13003c7704701801e1f5a37ec00f22b105e600781788c3b003c30e46f7801e1f2a1ffc00f07fd1b0e00786c28ddb003c3b340db801e036a174c00f05d10ea600783a88dbb003c40e4693801e1a4a28ec00f0a391b6e0078bb88dab003c68146c9801e37c2363c00f1f611afe00788368d07003c58b467d801e1b72096c00f025919e6007897c8ceb003c8804659801e446228fc00f0a3d14b6007852c8c47003c84045cf801e37022b5c00f1f21054600781508a83003c7604537801e) (q (ReplayFast.packedGroup 6 0x2a5a187c3f704190c3600082df05ee35bc46f430787ee0be61e582eb88ea0b5e22f84b285870b7c167828b85a20bda12bc3f71b9a083421c878f200d094630a865d0e561adc159874882cb11442ee861509261fb43688ccf08e610dc0b28d9e81cf039c3bc424f8056082420a8cb30082213210dc54509ca15da067c4f1019d08361e783cd0872308a0fdc0930ea1075e022887c81031ce43aa875f22d600e410d82250452075c66880810bd606f456781250a620db412740818ebe45ac10d82250452075c8cc8cd10102092c0fd85eb037a2ddc5b981250a620db437a8b7483f708a40eb91990eaa00e451741d7844a45ac39c8f4b03f6086c04082710eaa00e4004877f0ebe14c40f6872f03ae0832127cacd14421bd4565422984360204138877f0e721914114872f0eae0832114c6470c82191410d80810efe1ce43978271041a0a4c2404225843602043bf87550e7208947e885d31faa08a418983f0845309c400487e50419089601582ad0b6208a4162893f13ee0884456891b0f52052489a89f08437086c11241d783ae1d042cc4229810209d401582ad058a064c44887a9120235844ca42258aa602043bf87390e5e08a2110c8ad008a27da10dc28d010209c404a41d994fe092c530408184360b2c0ec8bab0efe29f41038b610102190432387570901086e1798b8883b319140ec81fb8eaa00e4003875f0c8a07ec24f83930ba60b2c298859f1ecd07ee32283f10ec6130c3a7408188f2020432281d9883216943af84211c22174a040c08105261dfc1798a8a8103076423c84210ebe1dfc1498a8b03be16643aa84f50baa16940f9800703a602042d083f91626050a0f9c14f0e5107663af82810efe0a4c54541a183ba45a20cfc00110f505760ae8786833707ec6594193932e01144484191877a44ca069c29301a5000e2ab81f30dfe000c34f86ce82d3192c6a3815d89421e6a098c48902d1046e006811b026205746ac899c82bb003408d8131008a066c4fe4131855a22b417888b0823704c400688910236264a098c00d091200b41568589112226640988d1b1aae16e47c180c30dca1b9c2388995213a23a422c8689197a26444c7815d0c6e0f8430d8377067620f42888b448263003402289010292380c01582ad133226542278d1b0b72369c37286e70d82048421a84590dc2044c2f9827104ee063c0a2807d1289046e006804512020ab408d8999089e346c6ab85b91b4e1b8c37286e708da38ec21984350d9632f43708adf07ae0eec2f985ef0c6e09dc18740d7988e1b8c34b86cd01ae10ac6cb411b801a01140658900821f0cf416140e19fc217fc0a2406781fe08aa02fc001028e219a025c0e115310096006802b031e01f423282810a62433c1c581ef042613d401480250882049c098812b0fce31bc05b853103de06840a8800d05ba06ec155830d074611dc16b8e9e8053119414080b70a6e45e41d04025801a00ac140818f00fa14c40f781a11bee087c109838b219e039423281bd005a017c61a811f081a16640b082dd1d7e012c014800d05ba00b4516802500ce19c435d810f060e2e7a087cba7173a064c5ae4029945a29d401480670ce21aec1838a7880bf0a0403e853103de37dc27a838b08ca004c08d830d037500b6015800d031a00b410d8ec904a2017c637810f03b205bc0c7405f831a00b410d85a9016e159c0cf8ec90d8e0bec02f81910ada088405b86c908ae16a401582ad049e030c63780190016043c37e850d065643c407d8f4f03d215841124251805a3a2c10d42418502061210dc1d9032200b411085db1806131409c8faa83b3067c0c8802d0ace15b40c682210aa602dc00686c903b2086c1a982ad0ac209cc17586b1197a09047a7813f0cb50906440888b0d722232112c881110e2234145888284370ab42b0802b116222bc45588a5091242c438e8cf302f635dc40641d9816e159c0cf86c9032200b40c68221001a076410d83530cb5086e0c88221005a0d4c006818d016e159c0cf86c9208a07662a48251000225744728f3d12bd06c62328606833f0a140164191805a0a1410d858f0c2d0176422884f06062142019c7910cb500b60168221161d00b601681390e8500b61108b01033e06c43a1856d0c22017426d8191031a086c112802d0d3a1a8435681d91d8e168c0198b61173e2eb429e82f9096d00ce0c684db044a15b4308802d0d421ab40ec85d3081a164411a8033173d08d65cf8333174907662f5851509f2017c70881b4833f0884169874304420174288819f027a07a20cfc1b10e8615b4308805d09b60894006802d0d421ab40cf85eb0505067e28a84b509f613f45a08b3b0b220ccc59e402d833e00b453a41b18e8601740e18b43037a06340d881bd1766063405b8f25098a38dc23282408363106c7ed405d846a076402e81b104ae2fe20d8c23503b22f0202ec23503b201745c1824916e9017e0c680b7075214e202ec2350e86063405b843d0a0a017c02e81b10d8e1694222841b8c06106c2e94505846a141421d84431d7d141611a843d031a06ec7088e36887b141421e81b28a0b10ec7ed443d80ba017c2b3818d087a42cc60085d0887b13140da41d9831a088428282d30a8e18040ec843d21ae1f6c2e98c63036d08d65d4858f04362d845a1823517591e4609e8f4e81e3017c75f40eb81e2) (ReplayFast.packedGroup 6 0xd5e060835d03fe0032189c3570d1a230a060c54506ba003418982f3058a03042bb84f104d10c4e1ba8313045d09a62128b6284b7096c086826886eb0edc1aec21d001a088c748835d00590dc63028f4886df13b47638e2718da04920e0c02b135a07021aec18719650d5e34680a310310d4e3ab8298845f1514117433b88ca45e2196c0e51241069e0d381a900160d7217cc2f91d210c5e351831380122b8a187c4ed073a1122107cb93041e29f2186c59502450c1e7c38ddc85d70b541754301860236a217cc20504463cd2175cced0dc63ba4235846910550b9e0c6896a84371e5c23d858907f241e431387bf0435035e1af83d7059e032c06b816d209e10cc85742df816e14b2161c2c30a250aee29187f6857309d449f42af85760aba0d0c1a10ee1095e05b854084a303dc8bb424f8aba0d5a0a9c2c702a508fe534822a845f1f9400642278c3e324434c86791bfa178466c421b87921c2210bcecb0c39083679a822683e30f6455341df83120736000880a82cb032c2bf866082b3146c3284123841208ba074c703054a0e9206cc13706a902f65228a4d0c66292a034c8a5057e278202bc9e107c6275a026c17f07ee09440ac902f03161f74026806900ae1cfc48b89f51cca27ca02bc15903162244817818b0fba129c02b8417136d015e0c587dd205e0564034805710b2215c16a812280af062c3ee8497205e056403480bd00ae036481781590316267206cc0a102921774676913d05aa1a1c362869b1aaa1cac0898dbf0cbe3d04236857906020dfc2a98598817b244c45289e113c635944284069809a062c0ac83f7017a01a44ef8723135102f645687230e7d01a602b818b009a01a40ac83f7205e361c48b89f5108a274c16e82d5018a028405e406982b20fdc8178f9f0f1204cc09b807513e231d44bf8fb9183e1694851404d88be062c02b8159081a01a40268f9f1d0203cc3c48f43027e3ac403a84b912b606dc42a891b13be22b46fa897f0142031452781cd14a901360c581591322062c0ac902f01b20bdc458885913b2052402640d98316056441e818b02b22404206818b02b20fdc81780c505aa036445183e306060b745508be91f420c5a06cc2d5018a052426e86950d120dc205ec3e315423c2c543406983161f740ac8069136e22bc4f080bd10ad01a6225845f0316015c0ac902f00d20bdc4c088b080d30364074844b00d103a630a85dd0b6e1034247844b19da16cc60886d108de05242198411114a05941808f431145036630a8851104620347fc814906dd02f60a482e280d33df4434405783161f741fb802b00ae036405e80931f421db42c78068817b0fdc17c87dd00ae036401580e90eda00241178eaf007a0ae40ac902f0872110405e853103bd02f63ee805701b200ac074876d001208bc75783f7064a010415c8159205e083410b821b017a278c4ec89f512be03141818065143d02f61fb815900ae00ac3ee80d901d20ae4117876d00820c94187857900123abc1068217043607c405e90870e7d086e48989110c760d4a05ec15900ae00ac3ee80d901d20ae4192830f0af20fdc3b68009045e3abc020820d042e07c405e9087114502f60ac805700561f7406c80e905720c941fb876d001208bc7578041041a085c05e83131149085e411880d109e02f4422420d93ae278445e885712ba241437941df828a09c428885d305ba083410b81df1335085e434891b1a6e1b5a106c9fd116234dc4fa41df85aa2244575899481d30fdc2c7820c81b3086c127405781d2024c06c805703bd03a67e487dd02b20fdc81784a701d23dac7e487dd02b20fdc0738823101a052442b8c5708b61b644278e31108903a629981e1042e08fc073c0e701d108fe20b885681d303a45244217914a228c40680e71609077e3ee8199012603647f2805b042e38cc29881df08be036402d8fa11fca13ac387892b1992149a10bcfa121cd0566175821702b20fdc0bf809304ae062406c805b0a2e1f947d08fe5047e40bc16182df00561db431782e705ba250a175c21707820562173c00107ee0dd4408421782b2024c1fb817f04ae062406c805b0a2e1f948188fe5042e0b9c034c2eb00d10b9e00083f70b1e3e7c0f48f4f1b0e19cc440887f2312221212bc23f02b2024c1fb849b06c21c2c3518d06847f0fdc11f825189360b5a11fc15902fe024c07b8c7082b3056412b8001047e1d5c0bf82df07ee0f34287902f05861d0404b82af183a00ac4978b8b10320a6c14c8107078612646da903f171908fe0f8817f04ae05641fb8757079a08fc81782c30af2185415b9182847f40bc161857900020b7c17b88e1056e000481782e70d5e1a9c11f81891035056612b817f000240bc161825102b20c344704159a05e05fc1618307064a095c00082df07ee07c40ac832d1b0e08342bc91290e4a1c9c28c86a9067621dc17f88710fda262219dcd87000208fc0c488191022203c3f68844865b0564817817f05860944183832500020fdc43a88c1116e0c4c38340e981d2286a0acc307064a0cb41fb802b0332126c1b087b10e16056433280b50d220544311829f1c2a2d7a128c3f7041a15e4183832504ae05fc8178d87235a19cc00082df03120cec1288811108a462440742518ce6000412888c3117240fc1a9c3e317350cee17b88c5103622ec189c0c507c6)))) (q (q (ReplayFast.packedGroup 6 0x5ec165802d0766010c4a28067014d03ae746802b055a0ac40c7856110f6029e053860c8113005403c81b10bc611948b28013036e1824746806d011200ac3068729027e067c053c167039209b40e78a228113005403c81b10bc611948b28013036e3a341428dc500da05ec03f860d076620e4021894480f30a3414280151e5d01b6014806d0596005462e802d08ca01e407280891ed6439c80f800b048a13142ef860b0a5e1ca4094837100b6150c2ce40a5855a1584015848507ca064a044c01518ae119403681b11d1a109c221807901ca00a41428dc5059600b415685a107a61ca42b08dab0442030c1e0837904b20edc329849080f300a403682851b8a0a4414782cb002a315c62e802d08ca00ac05d903700f206c48b285990b423a3400c8191098d01e614282cb04263cba017cbab14fa2e7c5b0802f01122b641bb80a680db00540368ae701a101b6304813901a1010e0a3828a8053010c05b8465044e359c00a8625058e35a401486bf0b5e0a341428b9903fe32cc3ca817b036e01b478f40298c4a35a405b867b058e010c2328227058a01e4659879b082605ec08a828507660b0c01481be80f30b1c11b8043802a3174163873b034e1dac09284bb01d500a626b88250052000405283e1132a0ab408b830302be3a3a014c001005624644f782010292045c6178680804b017c448401588ca0a0401280150c1232740a281e11575005617880251c22110c0b785df02b614c41708281016e00ac0c7867d00520b1c0a78043002a1b52021c0b7005615ec12786dd081500a62988281059608a401481e6804b0b841408e11004a01e470685fb03de010c2104079804a384417080791c1a108605b85fb0b92191c2848645023e042c86d4025826e0094706441b817605dc80f4025850238442f085df087e110c1708465016e00ac2fd886303de2ff42338cd10e7213d420f841d001a087c01286d509a615f40a7817b05ea30cc2a888f50176102c07344198b8a17342674417911601144b141c5838a2bda208c27b1009103e0a882b48007138429d800287e323c40a3895c87d300ac7c543e59e6222621dbc88b110a198c44642218056064a108c3e51159005e1568001002e088410883b686830d043f243e3a2be34b21dfd15f0c710d063d4880481c3119409480e084fb0b1c13e432f805618f40eb427d84fa139c62982d2821b04341428f870ccd016e02d8341077e0cba06dc3e318ad02ee05d800101b5084610881490a550f96015873f07ca22c2110c8ad044227c204bcc07012e08aa078c0f108890ae615c889087cb36b445543e38a6a313a1ecc02b1156046c45743bb805627dc08d89ba875f0eec5634221800200ac1568221075e246a1e7c8d3000227c21e6c04510f50f262c5818e86770f6419d43c384b2229a1ddc3bb04ca0ef61258b7887772b441268ac4813309ec030cd6b013216fc2de806111b90ede0158919123621a473c86d6812f025c62143af9c5e27da05dc0bb10350ea64ac8001110d0e8e31280d3850e0a3406942e188ca0b821d0c54b0bf21b543c242e185020b821c5c79d0aea240a1bfc195033200c21bad179099d0d5e60d86670a7e137a0b2c2d502c90cee24a80a109b21e7c08986c50ef90af61f383e507be228c45283e9114d028e254880d014622920cfc19f03ad09660008896840f18f415e894483af075c4ac41cd8bba19da0b3cea516610496265820717f62f0c12c8af281d72d94561825916dd036e05d885881b33dac09240698c561af202ec6cd0775015e65780db00d2015c688902f0bc211740159103031207344c580df01d601742028cdf0a5e184406c405d908a1fcc4c28a9d00ba0c0c000881081b702dc06d8166839b00ac0349103205e062406f8057131603ac5498845022e202a075c72100021c7a034ccaf00d2000402b845d016e089c15f818910ad01a6034845d016e089c44f4069995e0acc448405780ae01a41598057000217840e6845d1a22059c3f980e5205e440c08e80df154a40fc05b867480d3015c00080e5205e00ac881811d01be2a5202bd103039a0394688902f0bc21174015862b1842037c2c2858100ae163c2c88ef50fc238146d786f908f2384409c813f02862c4c1548e190ade03aa02bc0e5205e32bc39080df00ae18c42f081cd08ba34440b387f300560cec1ab8665153e2a9452d8aa906ee01a21abc33b01ca3714688802b0246023c14b8bff21f10cee01580310bc200ac70882031fde2e1c3f04057839a344481785e108ba440c05b862b044e32bc4db8057115e27ac4f081491c7d07362f08cdf1a4a11dc6fe85850b02334c29784050056384409c813f06aa315c27986f921f1059e68885e109322db466480b705d102ee05d8131058a212a098c1cd107902ee0e6883d1016185419d80bb108a116402282ad001a20840a4904d108204c434a86e50e4a3464864842f085a11340b38dd1107e0ebc2bc908910850cee0158657135a2052189c54b0b310bc613f833b0ea60032092c7d90c1d0306092800d030e3bf40068125030e030401581af058a0c4c17782f3055a02dc1ab84f103b21b2442f82f111410d762078d6a83b31cec0408de6835f217445f80a3102904961ae80c105e62a041ab800d06ea03040d7800b058a04945fe835d048a0762060c00d01820d7479a437589e2) (q (ReplayFast.packedGroup 6 0xefc580402f81820e5c006813f016e13b4322855b005e03fc0cd87a508fe409c389880480db010c0368b6080f3010c0ff809e806f0034197863d04ee0eea017c02f15ae01e476440298052026c02181ff006d01c600a8282806f00a404d8043013d00a601b809b007201dc00682ad027e00a45c44037813600e403b802d1ed6010c0ee8b8900e204dc561826504962dbc5b285a9051e00dc04485a0806f04dc00a81410106025c62280371fa1025e00a8141188a127c2114089963e0d241c68381189e120400a86411d8901c604d81d5007201dc5a18233153208c40388b9880ef1d2c0334071801a00ac0bb80fb031d01b64b48b0e80cf010c5d5848314f9016e322836e806f128401b404380ce0b1c1438067002a0a34109806d00b62efc0218129012d016e09c807080870a1c033800d002a010c2e984591c6e01b42f4808900ee0a34109802d177e111404b8dab02f61c4402d859c812f00340c081c10236266a044c067001a005402185d308b238dc03685e9037604ac62f407780ce003400a80710506084c3b9407180ce0a3410982d280db019c0068043050e00542e98459042600ac6ec8c1b0fb601b43f581d107520f342dd406d80ce084c09c828d088d019e033804300da191c1d1406d8596019e033821d00ce01dc03882f3055a0a340448097010201b40308af5077a2d5a04bc2f300e20a3456b408980ce0a340ec8ad680f302dc044407180f2005403840898da6115c1ba407980ce01de32486451a0101c603880670e8e0bcc2e9826880e3019c060849f052a15143ba406d80ce03040408ed915c5019e00a8067044a08dc03382c51faa16d2033c067051a0bcc580406780860bcc021800d051a0ebc3c0876b0b320eac43140438086084c03384cd06820b2a033c28d01a1010e14685468067152c1bd402f95ae431c55d402984e200a400a820680532f441038bd100522f9c86f824d04ca177c5dd8c0315d100a60148b2b1f7e3f84005823c805309241308305177500961898202803f00ac24e815880372f5c1358ae4802b009400d8029002a3a2c637828d050a002c6e28fbf005e172432282c5058e00ac11f8b590cde1e64021836d1122045c00f402f8052005400d8c6f00163efc146802f030e0b2c01680330c020b2c0169077045500ce63781271d1611940338144805f00a400d8c6f024e002c0098e8b08ca00bc300892d028900be0148015003631bc0058fbf051a16a405b802f001a434c3b785e301d608fa017c2cb005a00a400a801b18de002c7df8019051a0a441478032804b00a400d8465016e05ec0128c6f050a0bf40be801900160b2c016802f0bfa180437e90f10f660f1c2cb4033845620ec2d0402f82fa00548818033005e09cc0524033825205ec00a8029003631bc005802b08ca3a2c0be82851ba60d0c69c8025059602dc2e58183049e1862012c17b002a00a400d80250c8a31bc163828d0ede08fa012cea91f7d006e014802509ea00540d482130bfe317400d806d04fe0b1c01980710e52440c20d407183e60aaa019c4770b4e2bba017c2ad22061582012c06d0272111a00dc0e50052005400d8c5d18ae13d40d48213005a00ba00dc06d04fe11940bd801b005216c400a8025021e00cc30084e280370094036803302f6119400a8fdb005218047a78dc5059a00a413f8015016e0ab41f885f50a92051c0a4801b05d2255a019c0b700660094014806d04fe00542ff807700e20544088834f059600b42b581f5047d00ce09c806c804b02dc014869900da172413f85b1002a0b1c3af803302f601e40ce8089004a000408b899481130b74138802b055a09bc55a86ab008622443d3868f1c3e2402019c029002a0b1c3af86010b9239f40d9803300f302dc014827f002a1a6415685bb0ac221ea036c029016e01e434c806d00f2178478880b70052139c341828921b218ac0c3801500560b2c016821b0f1a0ba42c084a5078a12042c9809706d501e60368187005216c400a81cb011201e4057809f014e038423b8479134d02be1638187042605ec0ed810e814f01e404482c7002a01b40c3802908ca027c07084f5025e0b7479782d8813f00b4115407981120b1c00a806d00f2061c01485b108ca02dc7f78219015e15ac0938503013e139c0e8817b021d027e0c3840f02f60b72044c06d030e00a400a875f0596172432386450b8e170404f83a30ac62014044409f805201b40c382cb0b82171c3238465016e45e404f8293050e1b0a04fc01500da061c014875f0596191411f408988ca02dc3988eeb024e042c28186f680f300a42d8801508ca004c0bd8187025601c40a28c351cfa3c3408780071f7e072c077406d88ca45e400a806d014e06d4014800d0ebe022403c85b1013e2b5a053c029002a01b4006875f08ca45e405b85c30b96134c07580a7001a10740698783047d03ae36d80c0814f00a400a806d001a1d7c56b409f822600340158d6b013e0bb40ce8b03038a2892036c46522f200540da8029002a00ac23280891ba63f84015806d031d022600a80290bfe04dc56b4079805617846578ddd031d01b6077819e805300a4006801504fe18243b490df0bbe0c8c00686090ed22c02014c079005201b409c8b0080f300a40368114805301b4014801508ca0a341428dc500f206c48b285e31d1a004c0db808901d6) (ReplayFast.packedGroup 6 0x38c0838dd2803b371461084650bc202dc0d886070cf214c42c78297006200740b341b18502119402b9103031e3f6c3008135027e06c47a78186836330843f184650bc2464c62b800705ca2c4c222418f801a063a0d7c00d132d06ae006899a830f003419e887a812b00341574039801a0df2019c15505b600cc051400d830e0032012c095014d0036012800d0086009400680a7004a087401c800c814f01b41058baa814b06640ff4025814e19940528223014d000e00180248353000c1bf41a78006096a0d0c0030715067e00188608337000c18640bd800602f20c8c00303f5062e0018734830b000c3a6401d80060072037c00300dd018e00180628307000c20a4181800612b20bec0030b0d05e600185ec82ef000c419416f8006085a0b4c0031e69059e001877682c3000c3d0415f80063d420aec0030c6905660018fba82a3000c101414780061ffa095c003141504960018ccc8247000c845411b80063b2a08bc00316d50456001820c8227000c6a0411180061342087c0030c9d04360018bde8063000c01840fb80062ba2075c003054d034e0018bce81a3000c15440cd80062df2060c00317c102ee0018be28163000c5f340af80062eea054c003153d029e001800d014e1d2c004822f05f1029e001820f0019029600182050019028e001912a813f000c83940998006332a04bc0030c02193204ac0031efd02260018f7f0ad902065d28b9f066a28f203cc18b03be20f203bc003041e1f54102407180062912036c003172501a60018b4e80cf000c595406185b605e202fc0030245016e198863e8097139c37c403d800612747dd861f03f200f40009073014632cc52f404380062d8a01ec0030e722d8c00187391ef100e60018e90806f000c585850f041100d60018204805f000c326402b8a1e166a014d1110309005e00184d10542053c16e40158006083a009cb1d1692070c5e94003802605ec0014013802a004c00680170052017c43440298026003400b8147058e0f6200bc013001a00ac00089970002004c08d800d058e1762009c02f002600dc3a380788027004c01a8285002a00bc01482cb0c4a000c02180b7006e192432281ff173213c4214835702f6005c1614037805e019a01ac02f00260b2c033864501a100be01a802f0efe034401780290eba12f43cc8244805f00bc03640358052004c165862502b900be01480130c86004c16586450446000c0218693050a0ecc07b804a8053004c1658625005200bc11180350d260a3c6364035805200bc1ce80130596191400180b1094618941f18c6c805f00a400982cb0c4a351c3bf806c8053004c1658043005215a4534402d84f6047a014c00300260b2c8b58a9b0c4a00a4033822900ee1d1c068828f0706041c06680e28027061c001c0430006004c00681ff00ee019c040916b0e8e030476c835c8027000c021802b055a063c00a80130ac200b4165814f0c4a00bc01a82110f5211648a38a690c8a23dc8ce8139070e028c54040358056063c00a82ad0026158415c402f8056063c15680130ac2005415c8035002602ec016802f05960ab4015818f0ac2005400180431f363cc435a83cf19e61ea46bb8d1f14d2230445b864519f100d600980bb005a00bc16582ad0056063c2b082751f363cc435a8cf31aee347c01a88d711761ccc4d84035805e0ab40d5402f805a0b2c312802b031e053c15680130ac200540018043097e22ac46d82751f36177435986e10eb223443d48459228e29a432288f7233a04e41c381af150100b616380130176000c014901f0056063c0bb802d0086185a016c013055a00ac0c7856106f205dc0a78015057202ec0b0802f006a00dc09c81431fba00b408a4037805600540c7802904fa03bc0f5819e806b2e240218015016e01c40d181430a0e00b415a402f8af2030c18f83c707860f7c1dc86cb0dc6432425788dc805b141c2d540138056063c0948029008602dc315802d005e0fa40548ddd02aa043421d8f87028a004c00c80710ae2068c26f402f8cd20b2a016c079000700bc001821f0efe088c1658cb30c4a351a001c03906da00d4016802f0056063c00a8029008600dc09c827d1e7207bc1978b67164a000c5ea4037805e00d401c80ad006e00ac0c78015007a127c7ac836507120b1c0a79027090100f616385d2807300e45de803718de111a01ccbbd1c3200dc01a802f0056063c0948015005202dc156803d027604e41288eeb04fa3ce41ad841d03de12341d481d70a020b34034832f0d4a41a44d84037806a00bc015818f002a00e401b81390bb500de014802b04fa3ce40f78037082e44542804039858e00d601782cb196618946b4802f0056063c0a7801500b601b2017c015008602dc0068cb30f5e0bbc17982c5006a01b4017839f073a159401e808918a638dc2074035801a00543bf916b01322eba017c06d15762b5c1cf830e805304dc014813f171100a60148b0f04c22b4a014c13f171200a410f877f175e09940148223043e1dfc017813f15a60254165829102d100a60148a7c805f04fc0148043016e00340178a81006a29940fe8263049203045488d7f0c8a0a3c764871305f500d6017800d007201da017c00d006a00bc3bf81a122d62ebc07f877b1966104418882c500c100be017806d001900be09f80c1073e0e7401780899576))) (q (q (ReplayFast.packedGroup 6 0x8c2b5808d0122451c12b8327088a141c2cc408382a6008a03fc04709ee3ad430880c6802700ec00984f71bea314475a8083025d004e1a6803b03c600bc30884f31b323ad418e834b067e18940c6883500fe32ac05080b70106061c03a8133027e063c40986bd00de08fc56b82770902153c20c8e130a0e067c14b801304a6099c57c823b1641031e312810e81830d5408680c1018e076c51c40c786660ce451b40c186aa0304086406f82e201ba060cba114760cd45ce406f82e605d41ad400f81c6058c08680cd0e6e1b8c62386cb001e01bc026812b01960f6c19083eb077213740d682390476100c54b8b5b1e262cf2037c18307b6032c19083eb0772352c1da8579024211bc0b582cd04760674335840308762a5c47a8b3c801f038c00780a10fc606ea007c155019a0434071806f02460fe473c815f057e030400783e1136101be2f580cf1f7a03dc03780c6819f16240aa83f9019a043439b86e3188e11d423d847d06ce03c406180f709ba01bc16680eb0cd605742f285e709be1b1c067805e81e30d8423d858902aa033408687370dc6311c1fc8d150872110421f866d059a1374078819d07c2395c5d140e3821a033479e84890c2a0b540da81990cae058c2268d17095610d43718c4719da33fc0b6801f0af2030c1fc8e6d02620f840778b94819b227c00081aa8177062400f4097819a071c05d400380060404071802f0bfa078c05b8e1103c20582001c10101c6025c0f190770005038e0f18003020200bc0ad80e30a6241da071c00301c605820adc1e30006040401781e70946056c0b08fef030e023c7578f3882b7079c25181e3020202dc29882e70b4205f40ad840a83cf1d840f1c101005e00943bf8014805f00bc080c18d004a088c18b816881c706a4071801d005e17042e3812503ee1e2c2fc851d1dee16640808f1500cd0786092818d005e17042e3800303ee07d43c585f90a3a3abc033850b0b31077e231810c818f1bb42c48ed307f2173c06390d90b3a0f4421f85170c5107760f78f39030d044e43380010225015e0f38056812b02540364045800201140d741db97360cdc5d0416f82de000446441d987fa04320e3c1c700d1075e203810c83ab0c9408641d1801615b20e7c279030d072e2d8818b8942043a04ccd23021901de36583d7019641246cb8e3b0761013646780010315005e00b81890099005e04c847908ee01da006c00d002d072600682b8838b003415e41c3801a0bfa0e0c00d058506fe00682f681fb003407e41bb801a26720d6c00d13c50676006899083330034453418b801a27b20c1c00d132505be00689e682bf00344fa4143801a22aa098c00d114904ae00688b0824700343e34113801a2402077c00d05b902ae07b80b8814b07840f18abb0a62078c0f08c4115ad01de817817f00ed02661fb82d680ef003416e80ea80cf3d3c0f481868057048c5fb401f801a04c2005c00b002a007c01883910a1e167200fc39100ee1672005c00b073a156c8b5847f08f21dd40ff400ba2d6007c0058066803f00ac2ad84ef003e002c8b58099014a1b5470840998056002c1c7916b0ad207fc14f90270a8d00ae8b5800b046d007e0058703003e0e3c02f401f803e0264381802b030d019e1cc8236805702540ce8066803f1c0c00581ff00161bec2b484ef0e060664351800909a618b414f801f0df615a427787031c4e151a00fc01f1ace111c20f85d6803f1184616400b87360e74476800b0156007c38180ee803f0e741c8801f09ee13a4015803081df1534018401f873a23b41c885a10a421c0401a400ba2d60e7402081828007050c0c680b7037e00bc077801f0016025c0c582bb00061422077c18d037e00bc2ff81c3047d002e0df818d005e171c095801f0bfa025c08981ad001631bc077815e8227063400f8097005e17f411f80efa00e00340c6875b005e171c2e085f9024a119400e80b7025605bc08982dd025211141d0832b11f9007e00681bf08ca063401785c90b8e02dc8bc8187003e374c7f08e7d036e03ba0a1c1bf08ca063401785c70b8202dc0dd80e300be05440d68007038200bc2fe809702862c4c2cc416f801a0a5c6be824502de111419590f10791070e232818d005e171c2e0813f038345e42fc41bf816e063429880030e2906ee0c68718832700340c941b59b422c520d9c00d116201144fc41b180fe04320b3c35502190596041810c80bb0594238805c814324fc050405d819605947bb855508da1a5c218805c814300344cc407986c2388408640578cb6061a01ec00d02aa051c688902f007a114c24c818900ae100431586bd04a9015e006803d031201e4688815502ce0cec4c8403d801a40bc688815500ae051c086818900f200f40a480a113d2276c17189e4814300346888825132a003403c8d110142264201ec00d205e344402b803c82cf00348178992807b246c4898401122a245c01e83d512390286050879f06061b148094155801a22420a3c17b05b6051c0aa85890c320c1a086c96d021900f6006849d007a0612086c00d131d038e1fc818d02fa1672070c2d120c1036637c81108097043403883350181006e00d825f04b9007605b84650bc2015c3f18c210b0a160400e8cd31c0a182c29886590b1e0ba4305804b1c86036456b8eeb00bd0366006860b01c22b9c7f78fbf01b2) (ReplayFast.packedGroup 6 0x1eac012404f816603fc0058080809302cc00580ff0181011e2d081530049009e01383a4808308d45d4403b8ada1672013c00d00bd00860288084800f00ec0248047000e0082008c2cf0225002614b8030800f00ec067803b0192011c1c78007019602ac00680090022045404980dd00b2019a008c047001a00ec05580c901960e3c00380f90013407c00480111e310026033804502523afa003c007001201040134047803e00ee006803b0206017c027818109de03ac00381050206066c0ee8459026a01a201dc05b001a06040208007008e00ec0068aa301d612e42b3815d00a9011e01d8047008a04a4006845900b6001c020806983363afc0334063853236aa01dc03b001a04dc09f8abb09e60c64006803b009e0e4411f8381071a04fc09b829d15ad015602a818680b7013c0104055836e3d3a010c00d03020082027c4ef0261011e08380171a22003401085670632001c00480410076009e06e901e8043017c01880410245004e049805101b900360108c570026009c0068381071a0e441c7806909ee011c0ca810f03b20544073805b1c3a0114014812900de0a7c14d868b02ad00a6022806f0901008662b80130502009c0068391071e13dc304852501b6054436985f88027004c013800d07020e3403484f7021e033405085b9011a12047138bae801b018c2d0804700aa004c0068a8d019a02842dc800517ad003602a84f7008e050c62b800d02ca00840ac843f01c5003662b8281004e018c77b805509ee011c0ca80e7093e34ec03584c9009e085400e853100520032035c4f70da6022a031c56d004d0156013856d09ee004c0358c7f0ba6389c4958fd1004e3bdc02a806909ee011c0a1807118ee018c05988ed011b053c0224071832a01c4059871702960112038c19511fe05bc0b8405580d2009c62b8047032a01f44098055029a0112035c0271dee315c02384f7032a01ac073805b0b8638741ff406b98ae0a0401384f7008e050c00980c702ca0084668808d01c6169c6fc811f021623b4431859b02a2007478a40699a22009a027cef7074e0d8c04540279bea009c24c84f7008e0c6404c402798ae13dc023831902ca009c050802105021824308822c804f315c27b8047063205946fa840d002603340a181bd0bd616e40aa82b304ea031409980d303a604e405880fb00e201a47e88027009e02bc03581090ce21a1408c40d381a618440a24133825204cc022801e8027049400941718d16008a0b7c1510126018a047c08f0659001600281c882db00140e2411d800a047208cc005023105ae002889882c700144634155800a05520b0c00511b5057e06180cf011903b653e80ed147905760d1805e82b713ac0cd414987ba05220a1c1df08b2039a095c00502861cfc0e6812a8267110409980e281bf035406f4159804209020a9c4f10f5905261f3816e82630e3c18c412f85820adc0a141278ada1682091c08f1e31039600281c08133012404c40df86c20392029c0530109024604880de811b02340ea80e281cb07541e5408581ca021206ec0e501b9007e0eb801e824306c400f40b38166007a087c403003d04361fc801e8207040c00f41078812007a082c105003d03fe07f801e81ef05ec00f4061829e0182017c4d5005d03ce08085a081e3078c0d0409583c60252042c331010903ae198831481cf0cc418d40e386b2043206fc3510219033e1f9810c81970d1c08640c986920432063c30902190316299810c818714bc08640b98a520432055c345021901d603a810c80f701ec086409f86520432048c32702190236230810c811702dc2674001833a000444a407f84b2060a03bc1ad0002231202ec4b1037501360cb82f4807b0adc03640218a6a0432007c49d03c60612002c001000a0eb40078d110312007c0648021007a10140bf80df03e20672010c00f02fe00840894049880a0432010c005001e062400f814901923444000819d037612541af80910dbe4142007c08d009a007c0a480050002008401c848b00ba06ec00e80a11a361b8c3728077033a027c066800f009201fc7ba83010ec901360b1804581ca063a002c045021a0004045804d03060004079808d02c603bc01c81bb09163cf416a80cd000602841758ee9003e1b8c0dc8f97000a33fa026c08b008a0434055804d011b00040c98112809b1bac1b488e901860a8c050873d08c600040b180210072369c09089870bca147c1fa8fc4808b011404680b9002e013205cc08d0662000401e408d811a00e203ec07d003d0236022808d066202e400080210306044c2c480c7003e0f9c06283fb059a306a063c001001e078c37640b98002051c0d94045811602ac02281130cae03bc01c82d502920cc4000848b0abe038c00f81e307de06741fc8372815700040c1408b8002022a048c6130c2a03340f18620811b00040dd408b802e060a041c1e3200d01762bf805c80ff0b04036406381ce0066083801e8027004c0238df518a213dc75a807f0852171422a819503c600640a28e01024e35f404140198026065402384f71bea314475a807f0852040400c815902a21714655808b0a96428c031408b808e13dc6fa8eb500fe10a408086f10b31018e5c884188033006404580aa8033078c09a812f03a610a4378810119560654698808d0032018c22a8c6b020602e2046c45503c6)) (q (ReplayFast.packedGroup 5 0x4c066902d035e021c04e803302c1008609280cd175e01b43198baa8037002400280190ada02245d2879301d900560038187024a033400480190c02030c00a809500ca15b405e4015801204f43008f6b0bb5001e6888009024a0334138851100320a0405085b90be21c346798007018900260048d110027011400c40098026001400480150b1e07442b6802d00f10056002859d029e004c0048195000a399c27584d30c46160c2678015007e23b43ea80d101b241ac1218f6b01be006c0254015800a00540134009800a004c0a78125011206a402f8623004200dc05a80090592061c29885d2801306a458081a7001203542ac40218112008a009c02100260014014802b004a00b63a2808080570084002803a80530014005803a804700142ce40218b1e004c01084eb09ce13a402f8025034e2aec05a802c8043163c27f8d11035200cc0a78125000a0064783858d022200c426486f7019a052424f91990055004e06180c501422e240e78154800b049400c8013000a061c68881d9019a026c1e9806501ea19fc37480079a1200e2002cd110042004c1cb803503520fb40928395016a02b40038019008a04b4002804303de07942988023027600a470d87db22bd010e14081391eb2174c2ed4005802600d400c8045024a03341ca800707a608540028271050204e40508f590b72174c05882b3014604aa002c035034600640228021024a0014298846505b207b40098035016a0e5c0d480ad025a001c6fd85c3009900160028b888053033405085b90c72174c5e280b1048e2f5a011c0cd014216e47ac85d3008500860098035072e06a40928385072a02d40568007003201cc011813f008a04dc0a080291eb2052c052829f0b5a00c466881a305be028400d8178800f00d400340138032076401a80490ae605740c3806502b60fb402784b918b6004c27a81a5024a033401080bc802708fc0098f4e809f00d4024857300be00d402481250346061c0d284eb0ae6130400c83ed1a2207640a8804f02ee014c09f8096809f011406682b303ea018402740498092344400c8035000e0fb407880cd009e0acc036404f808a06bc0c181b309120c2a024c0191a22011402480fd023600ca024c0191a2202fc0224043803602c201ac035008600fc0b48043007e012400a4043814e0e5c0214035806a012400c808f002901260248019072e1d9c80f4049809200d60b483970069012600c8d11008a04a402783930091013e396801480931d5c1a9829d029e064403140478566055200cc10f0092009c0128169002a011c3b38018808f01f43a28046804f15b401340498092013c05980c50172) (ReplayFast.packedGroup 4 0x55400080030071000604180cd002e00040bf811d1e360acc0544003894e001c0508003019a001415987a300b9001e13a80e100ba00160a38005008a0002002c00f019a000400b811d1e36011c054400182aa001400480a1000e002c07b800101ca36e40668625207a09d48c2800d0e36072c4d4400d81ee0004072800b00120284003844f090e12ac3718ccf225215e46dc80cd0202189413a905f0bee1c6c28885b10b3604340c586d701ae058a005c05d000303dc00380090142113c2538001090e004c255801f02421bbc35b81df0022358c0c380c5026603cc0b380e3019a027c01e8ebf001a002a009c0070002002405080f70022044c06b807f021a02dc7da8dcf02d600bc0664009800e129c00e80f701ca000c0668013000203bc03f810d06e60022000c0050001004e00280130caa36c40e14013800a06fc06b8076801304840af4007817600e2002c005000e0024093400b80ae04fc0334009800e001400c8d1100160024009816700f605940ef8075030e024409f81b700ae025c15280e91e6e04bc15b816d022d004e002800b000e0102004c1250199001e004813f001209c42888125002a028451e801b004216c42f8870d19e61c146678019000e061c03280b91a22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24499 : (runProg 6 (evenMask 217) (s24499,get4 s24499 0) p24499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h91 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s24499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,Z5793,Z1102,Z1102⟩,(R u120 Z2089 120),Z3093⟩,⟨⟨Z186,(R Z5080 u78 78),Z186,Z186⟩,⟨(R u76 Z1459 76),(R (R Z7000 u64 64) u128 128),(R u76 Z1459 76),(R u76 Z1459 76)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3397⟩,⟨⟨Z392,(R (R Z5248 u27 27) u91 91),Z392,Z392⟩,⟨Z1731,(R (R Z7423 u24 24) u88 88),Z1731,Z1731⟩,(R u113 Z2603 113),Z3830⟩,⟨⟨(R u80 Z811 80),Z5474,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1970,(R (R Z7645 u24 24) u88 88),Z1970,Z1970⟩,(R u120 Z2815 120),Z4248⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4772 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R (R Z6752 u24 24) u88 88),Z1139,Z1139⟩,(R Z2202 u105 105),(R u109 Z3137 109)⟩,⟨⟨Z262,(R (R (R Z5137 u27 27) u78 78) u91 91),Z262,Z262⟩,⟨(R u93 Z1513 93),Z7146,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u109 Z2361 109),Z3496⟩,⟨⟨Z512,Z5279,Z512,Z512⟩,⟨(R u43 Z1789 43),Z7450,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2661 120),Z3880⟩,⟨⟨Z921,(R (R Z5675 u27 27) u91 91),Z921,Z921⟩,⟨Z1990,(R (R Z7673 u24 24) u88 88),Z1990,Z1990⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z4488 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4841 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R (R Z6847 u64 64) u128 128),Z1254,Z1254⟩,(R u107 Z2239 107),Z3191⟩,⟨⟨(R Z299 u78 78),(R Z5169 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1539,Z7223,Z1539,Z1539⟩,(R u113 Z2510 113),Z3654⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z5312,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1869,(R (R Z7509 u24 24) u88 88),Z1869,Z1869⟩,(R u113 Z2712 113),Z4032⟩,⟨⟨Z992,(R (R Z5696 u27 27) u91 91),Z992,Z992⟩,⟨Z2032,(R (R Z7726 u64 64) u128 128),Z2032,Z2032⟩,Z2973,Z4572⟩⟩,⟨⟨⟨Z139,Z4881,Z139,Z139⟩,⟨(R u26 Z1321 26),(R (R Z6916 u64 64) u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u107 Z2276 107),(R Z3237 u47 47)⟩,⟨⟨(R Z351 u87 87),(R Z5192 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1646 u16 16) u24 24),Z7252,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u49 Z2529 49),Z3756⟩,⟨⟨(R Z697 u16 16),Z5409,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u109 Z1918 109),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2769,(R Z4180 u78 78)⟩,⟨⟨Z1031,Z5766,Z1031,Z1031⟩,⟨Z2060,(R (R Z7786 u64 64) u128 128),Z2060,Z2060⟩,(R u107 Z3031 107),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4752 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,Z5836,Z1112,Z1112⟩,(R u120 Z2095 120),(R Z3100 u128 128)⟩,⟨⟨(R u1 Z200 1),(R Z5085 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1495 93),Z7016,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2332 45),Z3452⟩,⟨⟨(R u1 Z414 1),(R (R Z5253 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1768,(R (R Z7429 u24 24) u88 88),Z1768,Z1768⟩,(R u113 Z2613 113),Z3860⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5489,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1976,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z1976,Z1976⟩,(R u120 Z2821 120),(R (R Z4322 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u88 88),(R (R Z6794 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R Z2206 u105 105),(R u109 Z3145 109)⟩,⟨⟨Z276,(R Z5151 u78 78),Z276,Z276⟩,⟨(R u93 Z1517 93),(R (R Z7169 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R (R Z2457 u16 16) u47 47),Z3540⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5290,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u107 Z1819 107),Z7459,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2666 120),Z3885⟩,⟨⟨(R Z931 u90 90),(R (R Z5681 u27 27) u91 91),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1994,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z1994,Z1994⟩,(R u113 Z2928 113),(R (R Z4496 u27 27) u91 91)⟩⟩,⟨⟨⟨Z87,(R (R Z4846 u27 27) u91 91),Z87,Z87⟩,⟨(R u26 Z1309 26),(R (R Z6873 u64 64) u128 128),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u43 Z2244 43),Z3204⟩,⟨⟨(R u23 Z310 23),(R Z5173 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1560,(R (R Z7229 u24 24) u88 88),Z1560,Z1560⟩,(R u113 Z2515 113),Z3675⟩,⟨⟨(R u45 Z622 45),(R (R Z5355 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1876,Z7523,Z1876,Z1876⟩,(R u113 Z2719 113),(R Z4132 u78 78)⟩,⟨⟨Z999,(R (R Z5701 u27 27) u91 91),Z999,Z999⟩,⟨(R Z2043 u111 111),Z7735,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2984,Z4588⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5063 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u26 Z1325 26),(R (R Z6959 u24 24) u88 88),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u45 Z2300 45),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z357,Z5200,Z357,Z357⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7264 u64 64) u128 128),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2551 113),Z3761⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5446 u27 27) u91 91),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u109 Z1931 109),(R (R Z7604 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2774 120),(R (R Z4206 u27 27) u91 91)⟩,⟨⟨(R Z1038 u88 88),Z5771,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2076,Z7797,Z2076,Z2076⟩,(R Z3047 u91 91),Z4673⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4760 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1121 u24 24),Z5866,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z2176 u41 41),(R Z3104 u128 128)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1499 93),(R (R Z7036 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2336 45),Z3458⟩,⟨⟨(R Z455 u105 105),Z5268,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1774,Z7434,Z1774,Z1774⟩,Z2628,Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5664 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1982,(R (R Z7656 u24 24) u88 88),Z1982,Z1982⟩,(R u120 Z2869 120),Z4360⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4801 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1159 23),(R (R Z6819 u24 24) u88 88),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u43 Z2222 43),Z3158⟩,⟨⟨Z286,(R Z5156 u78 78),Z286,Z286⟩,⟨(R u26 Z1531 26),Z7192,(R u26 Z1531 26),(R u26 Z1531 26)⟩,(R u80 Z2479 80),Z3615⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5296,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1837,(R (R Z7482 u64 64) u128 128),Z1837,Z1837⟩,(R u120 Z2672 120),(R Z3978 u78 78)⟩,⟨⟨Z972,(R (R Z5686 u27 27) u91 91),Z972,Z972⟩,⟨Z2008,Z7688,Z2008,Z2008⟩,Z2946,(R (R Z4508 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1313 26),Z6888,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u43 Z2250 43),(R Z3208 u128 128)⟩,⟨⟨Z333,(R Z5178 u78 78),Z333,Z333⟩,⟨(R u23 Z1581 23),(R (R Z7236 u24 24) u88 88),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2519 113),Z3707⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5360 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1884,(R (R Z7566 u64 64) u128 128),Z1884,Z1884⟩,Z2731,(R Z4152 u78 78)⟩,⟨⟨Z1009,Z5753,Z1009,Z1009⟩,⟨(R Z2048 u111 111),(R (R Z7740 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2994 u90 90),Z4604⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5067 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1413,(R (R Z6973 u24 24) u88 88),Z1413,Z1413⟩,(R u45 Z2311 45),Z3352⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5206,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u80 Z1657 80),(R (R Z7286 u64 64) u128 128),(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u113 Z2555 113),Z3765⟩,⟨⟨(R u80 Z751 80),(R (R Z5451 u27 27) u91 91),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1955,(R (R Z7633 u24 24) u88 88),Z1955,Z1955⟩,Z2778,Z4218⟩,⟨⟨Z1042,Z5776,Z1042,Z1042⟩,⟨Z2080,(R (R Z7832 u64 64) u128 128),Z2080,Z2080⟩,(R Z3074 u64 64),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4766 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z6733,Z1129,Z1129⟩,Z2195,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1506 93),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u109 Z2356 109),Z3465⟩,⟨⟨(R Z481 u12 12),Z5272,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1780,(R (R Z7443 u64 64) u128 128),Z1780,Z1780⟩,(R Z2653 u56 56),Z3875⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5669 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1986,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z1986,Z1986⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z4480 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1163 23),(R (R Z6823 u24 24) u88 88),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u107 Z2228 107),(R Z3181 u64 64)⟩,⟨⟨(R Z295 u78 78),(R Z5163 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1535,Z7200,Z1535,Z1535⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5302,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1856,(R (R Z7504 u24 24) u88 88),Z1856,Z1856⟩,(R u49 Z2682 49),Z4010⟩,⟨⟨(R Z986 u91 91),(R (R Z5691 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z2021 u47 47),Z7703,(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u26 Z2959 26),Z4560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4867,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1317 26),Z6898,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u107 (R u76 Z2272 76) 107),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z347 u87 87),(R Z5184 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1602 93),Z7246,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u49 Z2525 49),Z3715⟩,⟨⟨(R Z693 u16 16),Z5377,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1888,(R (R Z7570 u24 24) u88 88),Z1888,Z1888⟩,(R u120 Z2762 120),(R Z4166 u78 78)⟩,⟨⟨Z1024,Z5760,Z1024,Z1024⟩,⟨Z2053,Z7769,Z2053,Z2053⟩,(R Z2998 u90 90),Z4624⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5072 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1431,(R (R Z6977 u24 24) u88 88),Z1431,Z1431⟩,(R u109 Z2317 109),Z3392⟩,⟨⟨Z383,Z5214,Z383,Z383⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7401,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2575,Z3800⟩,⟨⟨(R Z776 u111 111),Z5465,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1964,(R (R Z7641 u24 24) u88 88),Z1964,Z1964⟩,Z2787,Z4230⟩,⟨⟨(R Z1091 u87 87),Z5782,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u120 Z2085 120),(R (R Z7848 u64 64) u128 128),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R Z3078 u64 64),Z4703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4728,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,Z5800,Z1103,Z1103⟩,(R u120 Z2091 120),Z3094⟩,⟨⟨(R u76 Z187 76),(R Z5081 u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1461 u90 90) u91 91),Z7003,(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,Z2329,Z3399⟩,⟨⟨(R u80 Z394 80),(R (R Z5249 u27 27) u91 91),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1742,(R (R Z7424 u24 24) u88 88),Z1742,Z1742⟩,(R u113 Z2604 113),Z3854⟩,⟨⟨(R u80 Z812 80),Z5478,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1972,(R (R Z7647 u24 24) u88 88),Z1972,Z1972⟩,(R u120 Z2816 120),Z4250⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R (R Z6763 u64 64) u128 128),Z1140,Z1140⟩,(R Z2203 u105 105),(R u109 Z3139 109)⟩,⟨⟨Z263,(R Z5148 u78 78),Z263,Z263⟩,⟨(R u93 Z1514 93),Z7152,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u109 Z2363 109),Z3517⟩,⟨⟨(R u43 Z525 43),Z5284,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u43 Z1801 43),Z7451,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2662,Z3881⟩,⟨⟨Z922,(R (R Z5677 u27 27) u91 91),Z922,Z922⟩,⟨Z1991,(R (R Z7675 u24 24) u88 88),Z1991,Z1991⟩,Z2893,(R (R Z4490 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4842 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),Z6848,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u107 Z2240 107),Z3193⟩,⟨⟨Z300,(R Z5170 u78 78),Z300,Z300⟩,⟨(R u93 Z1547 93),(R (R Z7226 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u113 Z2511 113),Z3660⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R Z5315 u27 27) u91 91),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1873,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z1873,Z1873⟩,(R u113 Z2713 113),Z4048⟩,⟨⟨Z993,(R (R Z5697 u27 27) u91 91),Z993,Z993⟩,⟨Z2035,(R (R Z7729 u64 64) u128 128),Z2035,Z2035⟩,Z2975,Z4580⟩⟩,⟨⟨⟨Z141,Z4903,Z141,Z141⟩,⟨(R u26 Z1322 26),(R (R Z6934 u24 24) u88 88),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u107 (R u76 Z2277 76) 107),Z3255⟩,⟨⟨(R Z352 u87 87),(R (R Z5196 u27 27) u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1647 u24 24) u64 64),Z7255,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,(R u49 Z2532 49),Z3758⟩,⟨⟨Z724,Z5410,Z724,Z724⟩,⟨(R u109 Z1924 109),Z7583,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2771 120),(R Z4184 u78 78)⟩,⟨⟨Z1035,Z5767,Z1035,Z1035⟩,⟨Z2062,(R (R Z7790 u64 64) u128 128),Z2062,Z2062⟩,(R u107 Z3033 107),Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,Z5851,Z1113,Z1113⟩,Z2097,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z221 65),(R Z5086 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1496 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2333 45),Z3454⟩,⟨⟨(R u65 Z437 65),(R (R Z5255 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1769,(R (R Z7430 u24 24) u88 88),Z1769,Z1769⟩,(R u113 Z2614 113),Z3861⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5491,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1979,(R (R Z7652 u24 24) u88 88),Z1979,Z1979⟩,Z2827,Z4336⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1144 u88 88),(R (R Z6805 u64 64) u128 128),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2212 43),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z277,(R Z5152 u78 78),Z277,Z277⟩,⟨(R u93 Z1518 93),(R (R Z7172 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3569⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5291,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u107 Z1827 107),(R (R Z7460 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u120 Z2667 120),Z3886⟩,⟨⟨Z932,(R (R Z5682 u27 27) u91 91),Z932,Z932⟩,⟨Z1995,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z1995,Z1995⟩,(R u113 Z2934 113),(R (R Z4502 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4847 u27 27) u91 91),Z88,Z88⟩,⟨(R u26 Z1310 26),(R (R Z6880 u64 64) u128 128),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u43 Z2245 43),(R Z3205 u128 128)⟩,⟨⟨(R u23 Z320 23),(R Z5175 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z7231 u24 24) u88 88),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,(R u113 Z2516 113),Z3680⟩,⟨⟨(R u109 Z657 109),(R (R Z5356 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1878,(R (R Z7530 u64 64) u128 128),Z1878,Z1878⟩,(R u113 Z2720 113),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨Z1003,(R (R Z5705 u27 27) u91 91),Z1003,Z1003⟩,⟨(R Z2044 u111 111),Z7736,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2986,Z4592⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5064 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1326 26),(R (R Z6970 u64 64) u128 128),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u45 Z2301 45),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z360,Z5201,Z360,Z360⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z7270,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u113 Z2552 113),Z3762⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5447 u27 27) u91 91),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1939,(R (R Z7622 u64 64) u128 128),Z1939,Z1939⟩,(R u120 Z2775 120),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨Z1039,Z5772,Z1039,Z1039⟩,⟨Z2077,(R (R Z7817 u64 64) u128 128),Z2077,Z2077⟩,Z3052,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4761 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1126,Z5872,Z1126,Z1126⟩,(R Z2177 u41 41),Z3105⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1500 93),Z7044,(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u45 Z2337 45),Z3460⟩,⟨⟨Z459,Z5269,Z459,Z459⟩,⟨Z1775,Z7435,Z1775,Z1775⟩,Z2648,Z3868⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5665 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1983,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z1983,Z1983⟩,(R u120 Z2872 120),(R (R Z4474 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1160 23),(R (R Z6820 u24 24) u88 88),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u43 Z2223 43),Z3176⟩,⟨⟨Z289,(R Z5157 u78 78),Z289,Z289⟩,⟨(R u26 Z1532 26),Z7193,(R u26 Z1532 26),(R u26 Z1532 26)⟩,(R (R Z2482 u111 111) u128 128),Z3616⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5297,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1849,(R (R Z7485 u64 64) u128 128),Z1849,Z1849⟩,(R u120 Z2673 120),(R Z3980 u78 78)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z5687 u27 27) u91 91),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R Z2017 u47 47),Z7691,(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u26 Z2950 26),(R (R Z4510 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1314 26),(R (R Z6889 u24 24) u88 88),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u107 Z2269 107),Z3209⟩,⟨⟨Z335,(R Z5180 u78 78),Z335,Z335⟩,⟨Z1582,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z1582,Z1582⟩,(R u113 Z2521 113),Z3708⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5361 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1885,(R (R Z7567 u24 24) u88 88),Z1885,Z1885⟩,Z2734,(R Z4156 u78 78)⟩,⟨⟨Z1017,Z5755,Z1017,Z1017⟩,⟨Z2049,Z7743,Z2049,Z2049⟩,(R Z2995 u90 90),Z4612⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5068 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u26 Z1424 26),(R (R Z6974 u24 24) u88 88),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3357⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5210 u27 27) u91 91),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u80 Z1663 80),(R (R Z7289 u64 64) u128 128),(R u80 Z1663 80),(R u80 Z1663 80)⟩,(R u113 Z2556 113),Z3773⟩,⟨⟨(R u80 Z752 80),(R (R Z5452 u27 27) u91 91),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1956,(R (R Z7636 u24 24) u88 88),Z1956,Z1956⟩,Z2779,Z4220⟩,⟨⟨(R Z1067 u29 29),Z5777,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u120 Z2081 120),(R (R Z7836 u64 64) u128 128),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z3075 u64 64),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4767 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1130,(R (R Z6736 u24 24) u88 88),Z1130,Z1130⟩,Z2197,(R u45 Z3117 45)⟩,⟨⟨Z247,(R (R (R Z5133 u27 27) u78 78) u91 91),Z247,Z247⟩,⟨(R u93 Z1507 93),Z7128,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u109 Z2357 109),Z3467⟩,⟨⟨(R u76 Z489 76),Z5274,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1781,Z7444,Z1781,Z1781⟩,(R Z2654 u56 56),Z3876⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5670 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1987,(R (R Z7667 u24 24) u88 88),Z1987,Z1987⟩,(R u120 (R Z2889 u88 88) 120),(R (R Z4482 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4812,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1166 23),(R (R Z6824 u24 24) u88 88),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u107 Z2229 107),(R Z3182 u64 64)⟩,⟨⟨Z296,(R Z5164 u78 78),Z296,Z296⟩,⟨(R u26 Z1536 26),(R (R Z7201 u64 64) u128 128),(R u26 Z1536 26),(R u26 Z1536 26)⟩,(R u113 Z2507 113),Z3633⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z5306,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1858,(R (R Z7505 u24 24) u88 88),Z1858,Z1858⟩,(R u49 Z2688 49),Z4012⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5692 u27 27) u91 91),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z2022 u47 47),(R (R Z7704 u64 64) u128 128),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u26 Z2961 26),Z4566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1318 26),(R (R Z6900 u64 64) u128 128),(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u107 Z2273 107),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z348,(R Z5186 u78 78),Z348,Z348⟩,⟨(R u93 Z1614 93),(R (R Z7247 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u49 Z2526 49),Z3716⟩,⟨⟨(R Z694 u16 16),Z5379,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1889,(R (R Z7572 u24 24) u88 88),Z1889,Z1889⟩,(R u120 Z2763 120),(R Z4168 u78 78)⟩,⟨⟨Z1025,Z5761,Z1025,Z1025⟩,⟨Z2054,Z7770,Z2054,Z2054⟩,Z2999,Z4628⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u76 Z1456 76),(R (R Z6978 u24 24) u88 88),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u109 Z2325 109),Z3393⟩,⟨⟨(R u80 Z384 80),Z5215,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7402,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2576 49),Z3810⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5466,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1965,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z1965,Z1965⟩,Z2801,Z4232⟩,⟨⟨Z1095,Z5786,Z1095,Z1095⟩,⟨Z2086,(R (R Z7851 u64 64) u128 128),Z2086,Z2086⟩,Z3080,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z5820,Z1104,Z1104⟩,(R u120 Z2092 120),Z3098⟩,⟨⟨Z190,(R Z5082 u78 78),Z190,Z190⟩,⟨(R u93 Z1493 93),(R (R Z7008 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2330 45),Z3413⟩,⟨⟨(R u80 Z397 80),(R (R Z5250 u27 27) u91 91),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1754,(R (R Z7425 u24 24) u88 88),Z1754,Z1754⟩,(R u113 Z2605 113),Z3858⟩,⟨⟨(R u80 Z813 80),Z5483,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1973,(R (R Z7648 u24 24) u88 88),Z1973,Z1973⟩,(R u120 Z2818 120),Z4252⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R (R Z6781 u24 24) u88 88),Z1141,Z1141⟩,(R Z2204 u105 105),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z267,(R Z5149 u78 78),Z267,Z267⟩,⟨(R u93 Z1515 93),(R (R Z7157 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R Z2381 u78 78),Z3531⟩,⟨⟨(R u43 Z530 43),Z5287,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u107 Z1815 107),(R (R Z7452 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2663,Z3882⟩,⟨⟨Z928,(R (R Z5678 u27 27) u91 91),Z928,Z928⟩,⟨Z1992,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z1992,Z1992⟩,(R u113 Z2921 113),(R (R Z4492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4843 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z6855 u64 64) u128 128),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3202⟩,⟨⟨(R u23 Z308 23),(R Z5171 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u93 Z1549 93),(R (R Z7227 u24 24) u88 88),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u113 Z2512 113),Z3671⟩,⟨⟨(R u76 Z615 76),(R (R Z5353 u27 27) u91 91),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1874,Z7517,Z1874,Z1874⟩,(R u113 Z2714 113),(R Z4122 u78 78)⟩,⟨⟨Z997,(R (R Z5699 u27 27) u91 91),Z997,Z997⟩,⟨Z2038,(R (R Z7732 u64 64) u128 128),Z2038,Z2038⟩,Z2978,Z4584⟩⟩,⟨⟨⟨Z160,(R Z5057 u78 78),Z160,Z160⟩,⟨(R u26 Z1323 26),(R (R Z6945 u64 64) u128 128),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u107 (R u76 Z2278 76) 107),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z353,Z5198,Z353,Z353⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2549 113),Z3759⟩,⟨⟨Z736,(R (R Z5444 u27 27) u91 91),Z736,Z736⟩,⟨(R u109 Z1925 109),(R (R Z7587 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2772 120),(R Z4188 u78 78)⟩,⟨⟨(R Z1036 u88 88),Z5768,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2064,(R (R Z7793 u64 64) u128 128),Z2064,Z2064⟩,(R u107 Z3037 107),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4758 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5854,Z1114,Z1114⟩,Z2155,Z3102⟩,⟨⟨(R u65 Z225 65),(R Z5087 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1497 93),(R (R Z7026 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2334 45),Z3455⟩,⟨⟨(R u65 Z440 65),(R (R Z5256 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1771,(R (R Z7432 u24 24) u88 88),Z1771,Z1771⟩,(R u113 Z2616 113),Z3863⟩,⟨⟨(R u80 Z823 80),Z5502,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1980,(R (R Z7653 u24 24) u88 88),Z1980,Z1980⟩,(R Z2839 u87 87),Z4340⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4787 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1145 u88 88),(R (R Z6806 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2213 43),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z283,(R Z5154 u78 78),Z283,Z283⟩,⟨Z1519,(R (R Z7190 u24 24) u88 88),Z1519,Z1519⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3613⟩,⟨⟨(R u107 Z551 107),Z5292,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1828 107),(R (R Z7467 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2669,(R (R Z3926 u27 27) u91 91)⟩,⟨⟨(R Z933 u90 90),(R (R Z5684 u27 27) u91 91),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1996,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z1996,Z1996⟩,(R u113 Z2937 113),(R (R Z4504 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4848 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1311 26),(R (R Z6883 u64 64) u128 128),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u43 Z2247 43),(R Z3206 u128 128)⟩,⟨⟨Z328,(R Z5176 u78 78),Z328,Z328⟩,⟨Z1572,(R (R Z7233 u24 24) u88 88),Z1572,Z1572⟩,(R u113 Z2517 113),Z3684⟩,⟨⟨(R u109 Z659 109),(R (R Z5357 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1879,Z7534,Z1879,Z1879⟩,(R u113 Z2725 113),(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨Z1004,(R (R Z5706 u27 27) u91 91),Z1004,Z1004⟩,⟨(R Z2046 u111 111),Z7737,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2989,Z4596⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5065 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u26 Z1327 26),(R (R Z6971 u24 24) u88 88),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 Z2309 45),(R Z3263 u111 111)⟩,⟨⟨Z366,Z5202,Z366,Z366⟩,⟨Z1652,(R (R Z7271 u64 64) u128 128),Z1652,Z1652⟩,(R u113 Z2553 113),Z3763⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5448 u27 27) u91 91),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1943,(R (R Z7629 u64 64) u128 128),Z1943,Z1943⟩,(R u120 Z2776 120),Z4214⟩,⟨⟨(R Z1040 u88 88),Z5773,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u120 Z2078 120),(R (R Z7822 u64 64) u128 128),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3067,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4763 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R (R Z6719 u24 24) u88 88),Z1127,Z1127⟩,(R Z2178 u41 41),(R u45 Z3108 45)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1501 93),(R (R Z7109 u24 24) u88 88),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u45 Z2338 45),Z3462⟩,⟨⟨(R u26 Z476 26),Z5270,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1778,Z7438,Z1778,Z1778⟩,(R Z2650 u56 56),Z3873⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5666 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1984,(R (R Z7661 u24 24) u88 88),Z1984,Z1984⟩,(R u120 Z2878 120),(R (R Z4476 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1161 23),(R (R Z6821 u24 24) u88 88),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u43 Z2224 43),(R Z3179 u64 64)⟩,⟨⟨Z292,(R Z5159 u78 78),Z292,Z292⟩,⟨Z1533,Z7194,Z1533,Z1533⟩,(R u49 Z2490 49),Z3618⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5300,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1850,(R (R Z7488 u64 64) u128 128),Z1850,Z1850⟩,Z2674,(R (R Z4002 u27 27) u91 91)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z5688 u27 27) u91 91),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z2018 u47 47),Z7695,(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2952,(R (R Z4512 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4865,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1315 26),Z6896,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u107 Z2270 107),(R Z3210 u128 128)⟩,⟨⟨Z341,(R Z5181 u78 78),Z341,Z341⟩,⟨(R u23 Z1592 23),Z7239,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2523 49),Z3710⟩,⟨⟨Z688,(R (R Z5362 u27 27) u91 91),Z688,Z688⟩,⟨Z1886,(R (R Z7568 u24 24) u88 88),Z1886,Z1886⟩,Z2754,(R Z4160 u78 78)⟩,⟨⟨Z1018,Z5758,Z1018,Z1018⟩,⟨Z2050,(R (R Z7765 u64 64) u128 128),Z2050,Z2050⟩,(R Z2996 u90 90),Z4616⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5070 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u26 Z1426 26),(R (R Z6975 u24 24) u88 88),(R u26 Z1426 26),(R u26 Z1426 26)⟩,(R u109 Z2315 109),Z3359⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5212,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z7292 u64 64) u128 128),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,(R u113 Z2557 113),Z3794⟩,⟨⟨(R u80 Z753 80),(R (R Z5453 u27 27) u91 91),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1959,(R (R Z7638 u24 24) u88 88),Z1959,Z1959⟩,Z2780,Z4224⟩,⟨⟨(R u93 Z1076 93),Z5778,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2082,(R (R Z7839 u64 64) u128 128),Z2082,Z2082⟩,Z3076,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4768,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,Z6737,Z1131,Z1131⟩,Z2200,(R u45 Z3119 45)⟩,⟨⟨Z256,(R (R (R Z5135 u27 27) u78 78) u91 91),Z256,Z256⟩,⟨(R u93 Z1509 93),Z7138,(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u109 Z2358 109),Z3488⟩,⟨⟨(R u76 Z500 76),Z5275,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1782,Z7445,Z1782,Z1782⟩,(R u120 Z2659 120),Z3878⟩,⟨⟨(R u26 Z894 26),(R (R Z5671 u27 27) u91 91),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1988,(R (R Z7668 u24 24) u88 88),Z1988,Z1988⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z4484 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4839 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1167 23),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u107 Z2230 107),Z3183⟩,⟨⟨(R Z297 u78 78),(R Z5166 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1537 26),Z7205,(R u26 Z1537 26),(R u26 Z1537 26)⟩,(R u113 Z2508 113),Z3639⟩,⟨⟨(R u76 Z605 76),Z5310,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1862,(R (R Z7506 u24 24) u88 88),Z1862,Z1862⟩,(R u49 Z2694 49),Z4016⟩,⟨⟨Z989,(R (R Z5693 u27 27) u91 91),Z989,Z989⟩,⟨Z2025,Z7707,Z2025,Z2025⟩,(R u26 Z2962 26),Z4568⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1319 26),(R (R Z6905 u24 24) u88 88),(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u107 Z2274 107),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z349 u87 87),(R Z5190 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1623 u87 87) u91 91),Z7248,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,(R u49 Z2527 49),Z3733⟩,⟨⟨(R Z695 u16 16),Z5380,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1890,(R (R Z7573 u24 24) u88 88),Z1890,Z1890⟩,(R u120 Z2764 120),(R Z4170 u78 78)⟩,⟨⟨Z1029,Z5763,Z1029,Z1029⟩,⟨Z2056,Z7771,Z2056,Z2056⟩,(R u43 Z3005 43),Z4632⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5078 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1457,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z1457,Z1457⟩,(R u109 Z2326 109),Z3394⟩,⟨⟨(R u80 Z388 80),Z5216,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7410 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2579 49),Z3811⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5472,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1967,(R (R Z7643 u24 24) u88 88),Z1967,Z1967⟩,Z2804,Z4234⟩,⟨⟨Z1100,Z5787,Z1100,Z1100⟩,⟨(R u120 Z2087 120),(R (R Z7852 u64 64) u128 128),(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3082,Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4751 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,Z5830,Z1105,Z1105⟩,(R u120 Z2094 120),(R Z3099 u128 128)⟩,⟨⟨(R u1 Z195 1),(R Z5083 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1494 93),Z7010,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2331 45),Z3451⟩,⟨⟨(R Z402 u88 88),(R (R Z5252 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1755,(R (R Z7426 u24 24) u88 88),Z1755,Z1755⟩,(R u113 Z2612 113),Z3859⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5485,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1975,(R (R Z7650 u24 24) u88 88),Z1975,Z1975⟩,(R u120 Z2819 120),(R (R Z4266 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),(R (R Z6792 u64 64) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z2205 u105 105),(R u109 Z3143 109)⟩,⟨⟨Z270,(R Z5150 u78 78),Z270,Z270⟩,⟨(R u93 Z1516 93),(R (R Z7162 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,Z2435,Z3536⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5289,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u107 Z1818 107),Z7456,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 Z2665 120),Z3884⟩,⟨⟨(R Z930 u90 90),(R (R Z5679 u27 27) u91 91),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1993,(R (R Z7678 u24 24) u88 88),Z1993,Z1993⟩,(R u113 Z2924 113),(R (R Z4494 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4844 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1308 26),Z6863,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u43 Z2243 43),Z3203⟩,⟨⟨Z309,(R Z5172 u78 78),Z309,Z309⟩,⟨(R u93 Z1554 93),(R (R Z7228 u24 24) u88 88),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u113 Z2513 113),Z3672⟩,⟨⟨Z618,(R (R Z5354 u27 27) u91 91),Z618,Z618⟩,⟨Z1875,Z7522,Z1875,Z1875⟩,(R u113 Z2718 113),(R Z4124 u78 78)⟩,⟨⟨Z998,(R (R Z5700 u27 27) u91 91),Z998,Z998⟩,⟨Z2041,Z7734,Z2041,Z2041⟩,Z2983,Z4586⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u26 Z1324 26),Z6949,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 Z2299 45),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z354,Z5199,Z354,Z354⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z7263,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113),Z3760⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5445 u27 27) u91 91),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u109 Z1930 109),(R (R Z7596 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2773 120),Z4190⟩,⟨⟨(R Z1037 u88 88),Z5769,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2067,(R (R Z7796 u64 64) u128 128),Z2067,Z2067⟩,(R u107 Z3042 107),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4759 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,Z5855,Z1115,Z1115⟩,Z2175,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5090 u27 27) u78 78) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1498 93),(R (R Z7033 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2335 45),Z3456⟩,⟨⟨(R u65 Z446 65),(R (R Z5257 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1772,(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),Z1772,Z1772⟩,(R u113 Z2617 113),Z3864⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5663 u27 27) u91 91),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1981,(R (R Z7654 u24 24) u88 88),Z1981,Z1981⟩,(R u120 Z2867 120),Z4352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R (R Z6818 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2214 43),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z285,(R Z5155 u78 78),Z285,Z285⟩,⟨(R u26 Z1530 26),Z7191,(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3614⟩,⟨⟨(R u107 Z556 107),Z5295,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1833,(R (R Z7478 u64 64) u128 128),Z1833,Z1833⟩,(R u120 Z2671 120),Z3970⟩,⟨⟨(R Z934 u90 90),(R (R Z5685 u27 27) u91 91),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2006,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2006,Z2006⟩,(R Z2942 u105 105),(R (R Z4506 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1312 26),Z6886,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u43 Z2248 43),(R Z3207 u128 128)⟩,⟨⟨Z331,(R Z5177 u78 78),Z331,Z331⟩,⟨(R u23 Z1580 23),(R (R Z7234 u24 24) u88 88),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2518 113),Z3688⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5358 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1880,(R (R Z7538 u64 64) u128 128),Z1880,Z1880⟩,(R u113 Z2726 113),(R Z4150 u78 78)⟩,⟨⟨Z1005,(R (R Z5707 u27 27) u91 91),Z1005,Z1005⟩,⟨(R Z2047 u111 111),Z7739,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2993,Z4600⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5066 u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u26 Z1333 26),(R (R Z6972 u24 24) u88 88),(R u26 Z1333 26),(R u26 Z1333 26)⟩,(R u45 Z2310 45),Z3325⟩,⟨⟨(R Z375 u16 16),Z5203,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u80 Z1654 80),(R (R Z7277 u64 64) u128 128),(R u80 Z1654 80),(R u80 Z1654 80)⟩,(R u113 Z2554 113),Z3764⟩,⟨⟨(R Z750 u47 47),(R (R Z5449 u27 27) u91 91),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1949,(R (R Z7632 u64 64) u128 128),Z1949,Z1949⟩,Z2777,Z4216⟩,⟨⟨(R Z1041 u88 88),Z5774,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2079,(R (R Z7829 u64 64) u128 128),Z2079,Z2079⟩,(R Z3073 u64 64),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4765 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,Z6731,Z1128,Z1128⟩,(R Z2180 u41 41),(R u45 Z3111 45)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1503 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u45 Z2339 45),Z3464⟩,⟨⟨(R u26 Z478 26),Z5271,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1779,Z7442,Z1779,Z1779⟩,(R Z2651 u56 56),Z3874⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5667 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1985,(R (R Z7663 u24 24) u88 88),Z1985,Z1985⟩,(R (R u120 Z2887 120) u128 128),(R (R Z4478 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4807,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1162 23),(R (R Z6822 u24 24) u88 88),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R Z3180 u64 64)⟩,⟨⟨(R Z294 u78 78),(R Z5162 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1534,Z7196,Z1534,Z1534⟩,(R u49 Z2505 49),Z3619⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5301,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1853,(R (R Z7502 u24 24) u88 88),Z1853,Z1853⟩,Z2678,(R (R Z4004 u27 27) u91 91)⟩,⟨⟨(R Z985 u87 87),(R (R Z5690 u27 27) u91 91),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z2020 u47 47),(R (R Z7696 u64 64) u128 128),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2958,Z4556⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1316 26),Z6897,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u107 Z2271 107),Z3211⟩,⟨⟨Z344,(R Z5182 u78 78),Z344,Z344⟩,⟨(R u93 Z1601 93),Z7242,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u49 Z2524 49),Z3712⟩,⟨⟨(R Z692 u16 16),Z5376,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1887,(R (R Z7569 u24 24) u88 88),Z1887,Z1887⟩,(R Z2757 u56 56),(R Z4162 u78 78)⟩,⟨⟨Z1019,Z5759,Z1019,Z1019⟩,⟨Z2051,(R (R Z7768 u64 64) u128 128),Z2051,Z2051⟩,(R Z2997 u90 90),Z4620⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5071 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u26 Z1428 26),(R (R Z6976 u24 24) u88 88),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u109 Z2316 109),Z3372⟩,⟨⟨(R u80 Z381 80),Z5213,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1678,(R (R Z7399 u24 24) u88 88),Z1678,Z1678⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨(R u80 Z758 80),Z5464,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1962,(R (R Z7639 u24 24) u88 88),Z1962,Z1962⟩,Z2785,Z4226⟩,⟨⟨(R u93 Z1077 93),Z5780,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 Z2083 120),(R (R Z7842 u64 64) u128 128),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R Z3077 u64 64),Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,Z6741,Z1138,Z1138⟩,Z2201,(R u109 Z3134 109)⟩,⟨⟨Z261,(R (R (R Z5136 u27 27) u78 78) u91 91),Z261,Z261⟩,⟨(R u93 Z1510 93),(R (R Z7144 u64 64) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u109 Z2360 109),Z3491⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5276,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1784,Z7447,Z1784,Z1784⟩,(R u120 Z2660 120),Z3879⟩,⟨⟨Z906,(R (R Z5673 u27 27) u91 91),Z906,Z906⟩,⟨Z1989,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z1989,Z1989⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z4486 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4840 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z6839,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,(R u107 Z2238 107),(R Z3184 u64 64)⟩,⟨⟨(R Z298 u78 78),(R Z5167 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1538 26),(R (R Z7215 u24 24) u88 88),(R u26 Z1538 26),(R u26 Z1538 26)⟩,(R u113 Z2509 113),Z3641⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5311,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1867,(R (R Z7507 u24 24) u88 88),Z1867,Z1867⟩,(R u113 Z2708 113),Z4020⟩,⟨⟨Z991,(R (R Z5695 u27 27) u91 91),Z991,Z991⟩,⟨Z2029,(R (R Z7711 u64 64) u128 128),Z2029,Z2029⟩,(R u26 Z2965 26),Z4570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1320 26),Z6908,(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R u107 (R u76 Z2275 76) 107),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z350 u87 87),(R Z5191 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1625,Z7251,Z1625,Z1625⟩,(R u49 Z2528 49),Z3735⟩,⟨⟨Z696,Z5381,Z696,Z696⟩,⟨(R u45 Z1892 45),(R (R Z7574 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2768,(R Z4172 u78 78)⟩,⟨⟨Z1030,Z5765,Z1030,Z1030⟩,⟨Z2058,(R (R Z7781 u64 64) u128 128),Z2058,Z2058⟩,(R u107 Z3028 107),Z4640⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5079 u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u76 Z1458 76),(R (R Z6991 u64 64) u128 128),(R u76 Z1458 76),(R u76 Z1458 76)⟩,(R u109 Z2327 109),Z3395⟩,⟨⟨(R u80 Z390 80),Z5219,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7411 u24 24) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2602 113),Z3813⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5473,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1968,(R (R Z7644 u24 24) u88 88),Z1968,Z1968⟩,(R u23 Z2807 23),Z4246⟩,⟨⟨Z1101,Z5788,Z1101,Z1101⟩,Z2088,Z3092,Z4708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24499 ok24499)
