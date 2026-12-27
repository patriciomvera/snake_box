import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201096216) (lf 936856487249707076) (lf 57349)) (node (lf 10847144904496058220550) (lf 1080969471201902620) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843434569) (lf 122604673761288) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587536) (lf 90170691190796) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 92919001325703) (lf 1144024269602144328) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635782310) (lf 9298167906335885885470) (lf 130854635782310) (lf 130854635782310)) (node (lf 6510288981) (lf 12617777235) (lf 6510288981) (lf 6510288981)) (node (lf 2089153) (lf 801722101290909716) (lf 2089153) (lf 2089153))) (node (node (lf 114359947894920) (lf 918844284810657864) (lf 114359947894920) (lf 114359947894920)) (node (lf 12953575583) (lf 123157382692916) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 12617146416) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 747687705881919524) (lf 3309863) (lf 3309863))) (node (node (lf 1946378251) (lf 7822284261949826400280) (lf 1946378251) (lf 1946378251)) (node (lf 1044949476249747652) (lf 1135012667535654970) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 6051171642093026263048) (lf 15906726059) (lf 15906726059)) (node (lf 3359067) (lf 114354578456624) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 1597468) (lf 1062953973449588798) (lf 1204363)) (node (lf 57727112241161) (lf 1135030259721961500) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724066449) (lf 14965735436) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 97864319909900) (lf 8523800679) (lf 8523800679))) (node (node (lf 5033271307) (lf 1134990678645768216) (lf 5033271307) (lf 5033271307)) (node (lf 133602810945683) (lf 1134999473396072488) (lf 133602810945683) (lf 133602810945683)) (node (lf 1827019) (lf 1004396186398179364) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 8707908119275567382548) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 927825091356753944) (lf 29139004497941) (lf 29139004497941)) (node (lf 565315) (lf 13690830906) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 950373882530496562) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 855774093315080228) (lf 3309875) (lf 3309875))) (node (node (lf 86441664369572064459407374) (lf 10603446300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8634004080183119200394) (lf 7822320312737077985344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900154029) (lf 7674584199774221926408) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342691) (lf 1044949469739221040) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221568645) (lf 1008913530189774888) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580068) (lf 7527082316872943042590) (lf 127554691580068) (lf 127554691580068)) (node (lf 1728659) (lf 116008006647822) (lf 1728659) (lf 1728659)) (node (lf 16980599019) (lf 846767998940528654) (lf 16980599019) (lf 16980599019))) (node (node (lf 1207006483456303108) (lf 864777999537930270) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 64324987297813) (lf 1008905284121002036) (lf 64324987297813) (lf 64324987297813)) (node (lf 1135030266232471756) (lf 116009483534372) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293455) (lf 10737877040) (lf 3293455) (lf 3293455))) (node (node (lf 954862087049461892) (lf 92369177608216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7822338331541218279556) (lf 113263120072776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 116011228954686) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 936838890231824420) (lf 3506497) (lf 3506497))) (node (node (lf 123705863905425) (lf 1134999473395925020) (lf 123705863905425) (lf 123705863905425)) (node (lf 130306155323589) (lf 9298167925027583557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194347) (lf 1071931485487235080) (lf 16175194347) (lf 16175194347)) (node (lf 3457393) (lf 855781793520402482) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 1134993975837933598) (lf 130304812884133) (lf 130304812884133)) (node (lf 679959) (lf 950363984912433172) (lf 679959) (lf 679959)) (node (lf 14093884496544902529118) (lf 1071944682177413140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671480971) (lf 918833289694380084) (lf 10671480971) (lf 10671480971)) (node (lf 34638576115755) (lf 139649520484410) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101206689) (lf 116009617752102) (lf 15101206689) (lf 15101206689)) (node (lf 3522845) (lf 129754989854828) (lf 3522845) (lf 3522845))) (node (node (lf 10330573011789929414664) (lf 112160387203096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57730333745221) (lf 139651802185806) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241449) (lf 1071979319612260414) (lf 15638241449) (lf 15638241449)) (node (lf 3391821) (lf 1062952877293404198) (lf 3391821) (lf 3391821))) (node (node (lf 10773348927598900822020) (lf 14227767324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912858300615) (lf 9371954912317672259668) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 7674701293364533772296) (lf 62129722695761) (lf 62129722695761)) (node (lf 3473789) (lf 1044939574134423608) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 155655) (lf 864774695634100248) (lf 1044949475376562256) (lf 155655)) (node (lf 15503515783) (lf 1008916274136809500) (lf 15503515783) (lf 15503515783)) (node (lf 62128917192781) (lf 1004407179635572744) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846348531) (lf 801730896981164044) (lf 16846348531) (lf 16846348531))) (node (node (lf 92918464454789) (lf 1144030866671910996) (lf 92918464454789) (lf 92918464454789)) (node (lf 62126769446953) (lf 11544100904) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288921) (lf 116011228725310) (lf 6510288921) (lf 6510288921)) (node (lf 2072769) (lf 882786895388934164) (lf 2072769) (lf 2072769))) (node (node (lf 82814444134824463330082835) (lf 1080976070419546188) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356228145) (lf 1080962874132086836) (lf 35738356228145) (lf 35738356228145)) (node (lf 1089999768121016514) (lf 116011630624816) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3260715) (lf 855774093315014692) (lf 3260715) (lf 3260715))) (node (node (lf 10671579275) (lf 9371846792941266337816) (lf 10671579275) (lf 10671579275)) (node (lf 1044949476249731208) (lf 1144026463994478650) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846250155) (lf 8781289765007005958152) (lf 16846250155) (lf 16846250155)) (node (lf 3318163) (lf 7785087024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 123158389325852) (lf 8781713156148537688168) (lf 1089541)) (node (lf 31338833158153) (lf 92369580261406) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085524113) (lf 122608297689100) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023655) (lf 114361826410508) (lf 2023655) (lf 2023655))) (node (node (lf 10403045515) (lf 9664151580) (lf 10403045515) (lf 10403045515)) (node (lf 133052988022930) (lf 7600923341861002149928) (lf 133052988022930) (lf 133052988022930)) (node (lf 2056403) (lf 116009483042852) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 747687708834709540) (lf 3547567) (lf 3547567))) (node (node (lf 46732801187861) (lf 1134990677302804504) (lf 46732801187861) (lf 46732801187861)) (node (lf 1663171) (lf 16107044922) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 116010423058482) (lf 15369543845) (lf 15369543845)) (node (lf 3227961) (lf 1071946878650089508) (lf 3227961) (lf 3227961))) (node (node (lf 105014166282383) (lf 927828389891653660) (lf 105014166282383) (lf 105014166282383)) (node (lf 59928551710789) (lf 7822338327135587500096) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 747672308692598792) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342697) (lf 1071984262045827120) (lf 3342697) (lf 3342697)))) (node (node (node (lf 882795696851320965) (lf 548922) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1400875) (lf 112160789856286) (lf 1400875) (lf 1400875)) (node (lf 12544182333624451366932) (lf 1044957718626762766) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2072701) (lf 103363622928398) (lf 2072701) (lf 2072701))) (node (node (lf 1216014781350232070) (lf 1144001176435408926) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103915996881045) (lf 12886310976) (lf 103915996881045) (lf 103915996881045)) (node (lf 778271) (lf 950357389050527782) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 130852622024752) (lf 3277077) (lf 3277077))) (node (node (lf 1677910023) (lf 11543969816) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 138551887888456) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 116012436914256) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 936839987327270950) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453079192) (lf 12080021532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 990906280989769924) (lf 8265060189303468556360) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943823) (lf 936823494652919816) (lf 16040943823) (lf 16040943823)) (node (lf 3228021) (lf 8781695112063214223410) (lf 3228021) (lf 3228021)))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (node (lf 129754989961380) (lf 7600923336363444011038) (lf 129754989961380) (lf 129754989961380)) (node (lf 974871) (lf 1071972719723921428) (lf 974871) (lf 974871)) (node (lf 17114816759) (lf 846766899831537684) (lf 17114816759) (lf 17114816759))) (node (node (lf 13892706439) (lf 13691387980) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124557991190806554) (lf 1144026467081896012) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876647) (lf 116009885696042) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 1071971071261786192) (lf 3490079) (lf 3490079))) (node (node (lf 88520954929301) (lf 131951596797976) (lf 88520954929301) (lf 88520954929301)) (node (lf 99135164195684672269221896) (lf 139652204838996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638012073) (lf 1062963868517163088) (lf 15638012073) (lf 15638012073)) (node (lf 3359055) (lf 801734199945347114) (lf 3359055) (lf 3359055))) (node (node (lf 99517145063557) (lf 17046683676) (lf 99517145063557) (lf 99517145063557)) (node (lf 131405532717199) (lf 9372081028500401651824) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312605488510992464) (lf 8560226073697495678984) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3383707) (lf 114356994572344) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870333587488792) (lf 1062977068025610344) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1008918473160097820) (lf 31338833174565) (lf 31338833174565)) (node (lf 132505178595533) (lf 1071972718918615048) (lf 132505178595533) (lf 132505178595533)) (node (lf 68727329300565) (lf 1071946878649925644) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 110511187435657) (lf 1144037463741677664) (lf 110511187435657) (lf 110511187435657)) (node (lf 167133284139057) (lf 109962437656616) (lf 167133284139057) (lf 167133284139057)) (node (lf 614427) (lf 116012436684880) (lf 614427) (lf 614427)) (node (lf 1144052859925168320) (lf 81371645542420) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 10403111059) (lf 1135039057157390448) (lf 10403111059) (lf 10403111059)) (node (lf 1441187619047669808) (lf 7822320306140008218676) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 129756532932656) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 90167738499108) (lf 3211569) (lf 3211569))) (node (node (lf 156132597514252) (lf 9371873814539030609944) (lf 156132597514252) (lf 156132597514252)) (node (lf 5302214667) (lf 1144027563506122810) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930667) (lf 666607519426314248) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473761) (lf 127555966140464) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409392645) (lf 10603749406) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 810742501530304542) (lf 57728186064937) (lf 57728186064937)) (node (lf 8265082710607389065360) (lf 14966226956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2015464) (lf 1044939574134423564) (lf 2015464) (lf 2015464))) (node (node (lf 13624500363) (lf 123154966773788) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 9371810772940340330536) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056347) (lf 1004407181514620964) (lf 2056347) (lf 2056347)) (node (lf 3293449) (lf 936838893184614436) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283283) (lf 711652307900809240) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 116011227922488) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 1044938478649671716) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627843072142) (lf 1134993975837704220) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535388872717) (lf 7822347334334842257472) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 8781397851398063046664) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309933) (lf 882803388063350834) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1543626759) (lf 13087801408) (lf 1543626759) (lf 1543626759)) (node (lf 1342130965958639626) (lf 131951999451166) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 120960574963860) (lf 950349691261059092) (lf 120960574963860) (lf 120960574963860)) (node (lf 1711436586065756268) (lf 1062952875682791438) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9731956875) (lf 1008898685172187176) (lf 9731956875) (lf 9731956875)) (node (lf 103366241058964) (lf 16107536496) (lf 103366241058964) (lf 103366241058964)) (node (lf 1826975) (lf 122608164323366) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 12617777208) (lf 3424537) (lf 3424537))) (node (node (lf 10671562903) (lf 1008900884732313624) (lf 10671562903) (lf 10671562903)) (node (lf 15503794375) (lf 123158993305676) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960348811304) (lf 129757338894444) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342661) (lf 103365233541158) (lf 3342661) (lf 3342661))) (node (node (lf 319523) (lf 927840484519739420) (lf 319523) (lf 319523)) (node (lf 1062970472298815684) (lf 9372081006510169096264) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9372026984762366017742) (lf 74774575775752) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3277175) (lf 104466221613112) (lf 3277175) (lf 3277175)))) (node (node (node (lf 40134926082057) (lf 131948912001059) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819193999) (lf 9298023791147809767454) (lf 12819193999) (lf 12819193999)) (node (lf 1728663) (lf 122606687879206) (lf 1728663) (lf 1728663)) (node (lf 17114718399) (lf 765693304271880212) (lf 17114718399) (lf 17114718399))) (node (node (lf 114908697059465) (lf 16107307120) (lf 114908697059465) (lf 114908697059465)) (node (lf 138551351550132) (lf 1080987067414872160) (lf 138551351550132) (lf 138551351550132)) (node (lf 876611) (lf 950373881993625642) (lf 876611) (lf 876611)) (node (lf 3227941) (lf 1071986464424575084) (lf 3227941) (lf 3227941))) (node (node (lf 720660063086346376) (lf 900803493190123544) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 128106595147973) (lf 138554572243056) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 129756532998252) (lf 7315742795) (lf 7315742795)) (node (lf 3375445) (lf 97860293378096) (lf 3375445) (lf 3375445))) (node (node (lf 810742502202318980) (lf 131948912001052) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8781650092566125297806) (lf 1004392885984198664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194349) (lf 738668406630367244) (lf 16175194349) (lf 16175194349)) (node (lf 3539327) (lf 1071986461069115448) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 1144021517937393688) (lf 8560172060188781084734) (lf 1597573)) (node (lf 26940786663433) (lf 1135020364117164060) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573265) (lf 122606552645644) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724904574675183108148) (lf 107756703318028) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7379454317793297612932) (lf 711652313672171544) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11289668610479358230546) (lf 131952670539816) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1810643) (lf 14966587508) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 103364026073108) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 83566776254488) (lf 1220629) (lf 1220629)) (node (lf 12953575585) (lf 9371954894725486215220) (lf 12953575585) (lf 12953575585)) (node (lf 7852564549) (lf 116010422566962) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 8707664933691781955620) (lf 3162419) (lf 3162419))) (node (node (lf 10551960965571011592206) (lf 9372026936926361485336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13758980235) (lf 1144046255204073530) (lf 13758980235) (lf 13758980235)) (node (lf 13429734148749317144652) (lf 738665108900970504) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162467) (lf 1044939574134423600) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 1080971123556745246) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 1144008873956327454) (lf 128104447402149) (lf 128104447402149)) (node (lf 679955) (lf 1004392886386851854) (lf 679955) (lf 679955)) (node (lf 8389615675) (lf 6567779558648170446862) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887797112474035109892) (lf 94568604368926) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 9372080988917983051816) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980386013) (lf 1044951123033391140) (lf 16980386013) (lf 16980386013)) (node (lf 3293453) (lf 936839992696242214) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283269) (lf 7600770210677578252312) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111478853765) (lf 131954281152576) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 129756532932664) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954585) (lf 864783491727163420) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082885) (lf 8265096213702441074752) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897103) (lf 855758700152225800) (lf 62129856897103) (lf 62129856897103)) (node (lf 3342703) (lf 936852088532107314) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (node (lf 128654404575370) (lf 900806791725006878) (lf 128654404575370) (lf 128654404575370)) (node (lf 974937) (lf 116008409235476) (lf 974937) (lf 974937)) (node (lf 16980484285) (lf 738678309751390228) (lf 16980484285) (lf 16980484285))) (node (node (lf 113809185431687) (lf 1409168) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737953443865) (lf 112161729380410) (lf 35737953443865) (lf 35737953443865)) (node (lf 193520556818520) (lf 950373881725190182) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391773) (lf 104466222415934) (lf 3391773) (lf 3391773))) (node (node (lf 711652314142883974) (lf 8855247886883911794712) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1646665) (lf 116562057658446) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1004417078864248894) (lf 15638257865) (lf 15638257865)) (node (lf 3539273) (lf 91267250192422) (lf 3539273) (lf 3539273))) (node (node (lf 10773132748219717271556) (lf 12885426204) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100949364644900102929465414) (lf 9372081008709192351820) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946225) (lf 1044938476770623496) (lf 62129856946225) (lf 62129856946225)) (node (lf 3375485) (lf 129754989428792) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205152083657170948) (lf 1008913531800387648) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040583335) (lf 9371846796239801221150) (lf 16040583335) (lf 16040583335)) (node (lf 2023623) (lf 14966587440) (lf 2023623) (lf 2023623)) (node (lf 17114833137) (lf 1044916484390125588) (lf 17114833137) (lf 17114833137))) (node (node (lf 936836693155233928) (lf 900825488254632000) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 69823350956091) (lf 109963242962996) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 116010422517808) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 846768000416923684) (lf 3162407) (lf 3162407))) (node (node (lf 87971199090824) (lf 1134990677303050264) (lf 87971199090824) (lf 87971199090824)) (node (lf 128107132035269) (lf 927847081589604410) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181262891) (lf 74770012012552) (lf 7181262891) (lf 7181262891)) (node (lf 3490133) (lf 1071954575231434800) (lf 3490133) (lf 3490133))) (node (node (lf 1026919682631049348) (lf 918839882200645660) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535523156041) (lf 116007603929096) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177961) (lf 1071934784021839884) (lf 16175177961) (lf 16175177961)) (node (lf 1597584) (lf 1044939579771912254) (lf 1597584) (lf 1597584)))))) (node (node (node (node (node (lf 90117) (lf 13087473688) (lf 1044942878306795588) (lf 90117)) (node (lf 10847144904496058220550) (lf 1135012667535654940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62128917192783) (lf 116011094310920) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 91270202834956) (lf 1990771) (lf 1990771))) (node (node (lf 110511187370119) (lf 927853686511222860) (lf 110511187370119) (lf 110511187370119)) (node (lf 130853293572238) (lf 9371954882630858309662) (lf 130853293572238) (lf 130853293572238)) (node (lf 5973385289) (lf 14161510560) (lf 5973385289) (lf 5973385289)) (node (lf 17114734817) (lf 8707664924895688933396) (lf 17114734817) (lf 17114734817))) (node (node (lf 1204243) (lf 1080973871396290632) (lf 1204243) (lf 1204243)) (node (lf 17114325151) (lf 131953475846196) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 14161510448) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 801730896981262372) (lf 3162411) (lf 3162411))) (node (node (lf 3959660571) (lf 8855301930079440338968) (lf 3959660571) (lf 3959660571)) (node (lf 936859236700815496) (lf 1144019866924613690) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846282987) (lf 6124958618387998687240) (lf 16846282987) (lf 16846282987)) (node (lf 3391835) (lf 127550328602672) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 13086703644) (lf 8707908152260916215888) (lf 1597579)) (node (lf 31339370061861) (lf 1144037459110920220) (lf 31339370061861) (lf 31339370061861)) (node (lf 132506252353741) (lf 14161510412) (lf 132506252353741) (lf 132506252353741)) (node (lf 1684415537856004198) (lf 7785086988) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 2885804043) (lf 1143997877900525592) (lf 2885804043) (lf 2885804043)) (node (lf 12081062034) (lf 1144006672785031208) (lf 12081062034) (lf 12081062034)) (node (lf 2056415) (lf 122606552743972) (lf 2056415) (lf 2056415)) (node (lf 3318163) (lf 8781695095570539806740) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 954846689523630104) (lf 46731190542357) (lf 46731190542357)) (node (lf 614467) (lf 13825065018) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1044951123972915250) (lf 15638241445) (lf 15638241445)) (node (lf 3326259) (lf 936838887815708708) (lf 3326259) (lf 3326259))) (node (node (lf 88521357615255) (lf 86865311154204) (lf 88521357615255) (lf 88521357615255)) (node (lf 1679437) (lf 8855337980866691924032) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 8560027915313891016712) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178857) (lf 1062963868517138480) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074183301) (lf 1144021519011135528) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 10603675678) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1744981) (lf 116011094360078) (lf 1744981) (lf 1744981)) (node (lf 17114816755) (lf 7231871352502177021966) (lf 17114816755) (lf 17114816755))) (node (node (lf 1171471) (lf 900806796556959774) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 1080962878159061044) (lf 103915996995749) (lf 103915996995749)) (node (lf 794719) (lf 122606553301028) (lf 794719) (lf 794719)) (node (lf 3326223) (lf 12617777200) (lf 3326223) (lf 3326223))) (node (node (lf 954862087250813060) (lf 7822176175558769311768) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8412634141899923931268) (lf 116561655005256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 122608298721342) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 91263223595046) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454609) (lf 1144006672784883740) (lf 123708011454609) (lf 123708011454609)) (node (lf 130306960662733) (lf 9371954901322555981888) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194343) (lf 7674647250169005228040) (lf 16175194343) (lf 16175194343)) (node (lf 3482023) (lf 882803391284674610) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (node (lf 103365704237220) (lf 1144001175226892318) (lf 103365704237220) (lf 103365704237220)) (node (lf 778263) (lf 950367283447365652) (lf 778263) (lf 778263)) (node (lf 14093884496544902398014) (lf 87970863284244) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 113810124955787) (lf 1080962876280012852) (lf 113810124955787) (lf 113810124955787)) (node (lf 11585104751532957909018) (lf 1144024268058640456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1013431976714698912) (lf 116009885630506) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359007) (lf 130854501482606) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028832560988180) (lf 113259898847256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 122608298131518) (lf 16175145161) (lf 16175145161)) (node (lf 3457357) (lf 8560226090190170095654) (lf 3457357) (lf 3457357))) (node (node (lf 99517413531813) (lf 15033171996) (lf 99517413531813) (lf 99517413531813)) (node (lf 131405666967751) (lf 9298240000213807661152) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695729) (lf 8781505937789120135176) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506557) (lf 1062953972912341048) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 155659) (lf 864774695835664408) (lf 1062963873886077008) (lf 155659)) (node (lf 126455112851590) (lf 1135017065582231580) (lf 126455112851590) (lf 126455112851590)) (node (lf 62128917192777) (lf 950367282642059272) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315699) (lf 882795691481792524) (lf 16846315699) (lf 16846315699))) (node (node (lf 110510650499205) (lf 1135030259721961507) (lf 110510650499205) (lf 110510650499205)) (node (lf 167130062790696) (lf 98967321215016) (lf 167130062790696) (lf 167130062790696)) (node (lf 5973286937) (lf 122608298491966) (lf 5973286937) (lf 5973286937)) (node (lf 1974497) (lf 936830091722686484) (lf 1974497) (lf 1974497))) (node (node (lf 10134659219) (lf 1008919575893114958) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047669808) (lf 1135006070465839156) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 122608700391472) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 936838887815643172) (lf 3309867) (lf 3309867))) (node (node (lf 86871821664394) (lf 7822338305145354944536) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663051) (lf 1008919572671742010) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 6567707497755597504520) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 104466221613104) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 139651063988252) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 756691602709479454) (lf 57728185999397) (lf 57728185999397)) (node (lf 132505178546321) (lf 122608700391436) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114783987) (lf 127555966140428) (lf 17114783987) (lf 17114783987))) (node (node (lf 11476787339) (lf 105562780467228) (lf 11476787339) (lf 11476787339)) (node (lf 16241811602) (lf 8265006128515753967656) (lf 16241811602) (lf 16241811602)) (node (lf 1728667) (lf 122606552809508) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 90170691354660) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840614172431630340) (lf 1143997876691763224) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1613893) (lf 16912449594) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 122607492825138) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 90167738564644) (lf 3277113) (lf 3277113))) (node (node (lf 8191075032088930599054) (lf 954849988058529820) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 846767998537875464) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178861) (lf 1071986461069115440) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1105927) (lf 1597498) (lf 1105927) (lf 1105927)) (node (lf 58827831861259) (lf 113260301500446) (lf 58827831861259) (lf 58827831861259)) (node (lf 12544308436063486623764) (lf 1071972719321268238) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 882808890587643918) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1216014782356905994) (lf 11275468840) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 103366241173668) (lf 13691617356) (lf 103366241173668) (lf 103366241173668)) (node (lf 1843423) (lf 116009617260582) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 97867272749106) (lf 3293461) (lf 3293461))) (node (node (lf 2080563219) (lf 94568201011224) (lf 2080563219) (lf 2080563219)) (node (lf 5302198343) (lf 139651399532616) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040680) (lf 127557510332520) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 1044926379994775590) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453079184) (lf 98959939239964) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1062963875027697860) (lf 8855355999663247949896) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718439) (lf 1044909887320424456) (lf 17114718439) (lf 17114718439)) (node (lf 3277173) (lf 8781713126461723738162) (lf 3277173) (lf 3277173)))) (node (node (node (lf 22541666164743) (lf 17046683683) (lf 22541666164743) (lf 22541666164743)) (node (lf 12819194023) (lf 7822284265248361283614) (lf 12819194023) (lf 12819194023)) (node (lf 103367511432038938879508502) (lf 116008409792532) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816751) (lf 7674584206371291693076) (lf 17114816751) (lf 17114816751))) (node (node (lf 13892837519) (lf 13825605710) (lf 13892837519) (lf 13892837519)) (node (lf 106115557138605) (lf 1008922876307046484) (lf 106115557138605) (lf 106115557138605)) (node (lf 942183) (lf 116011094589482) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 114359947657296) (lf 3522847) (lf 3522847))) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (node (lf 99135754527523827993837576) (lf 131956428636256) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8855486620552901755048) (lf 1062965524495695952) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408207) (lf 93466273447978) (lf 3408207) (lf 3408207))) (node (node (lf 125906229469349) (lf 105557411708956) (lf 125906229469349) (lf 125906229469349)) (node (lf 131405532684431) (lf 950340894362599432) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488242360368) (lf 8707800026287440527368) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3408255) (lf 1062977062656868408) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 1008913529116033048) (lf 1071984267280367720) (lf 1106053)) (node (lf 22542605918217) (lf 1135019264605519900) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858316945) (lf 116007604486152) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329300533) (lf 90167738400780) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 110512261177481) (lf 1144046259834699888) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369155863667154984) (lf 112161460944936) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1007643) (lf 129757338665068) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 855787293226024980) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 1144052853481914492) (lf 12013723795) (lf 12013723795)) (node (lf 175926222979120) (lf 7822338320538517733428) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852630117) (lf 129757338239024) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 801730897383931940) (lf 3244337) (lf 3244337))) (node (node (lf 1279038238836817932) (lf 9298167903037351002136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99740291179273090748661770) (lf 1135023662652096570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 103364831543304) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490145) (lf 129754989428784) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 13087522846) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 11544018974) (lf 57727649128457) (lf 57727649128457)) (node (lf 8855446076609906933904) (lf 950340894765252622) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056315) (lf 738678309348737038) (lf 2056315) (lf 2056315))) (node (node (lf 909820593553129611) (lf 138548129792028) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 64325255864371) (lf 7822338313941447966760) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956932425629850) (lf 950367284521107492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 1071946882005975076) (lf 3178765) (lf 3178765))) (node (node (lf 99516071190661) (lf 7084261376612771282968) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926681115943859833552900) (lf 113262583201856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 122608297689144) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 103365099814948) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140077751713934) (lf 1144001175226662940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 59928820162573) (lf 8265069192104676802624) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 7674611221371986198536) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342701) (lf 1062947375842525234) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2617368583) (lf 13691805772) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 138549069316126) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117112082825364) (lf 1004392886789505044) (lf 117112082825364) (lf 117112082825364)) (node (lf 208915598835820) (lf 855762002311102478) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 113809185431691) (lf 1134999474738790440) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737953542185) (lf 16912842876) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 950363986120392742) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 114359947362360) (lf 3490073) (lf 3490073))) (node (node (lf 10268893319) (lf 1144008873553674264) (lf 10268893319) (lf 10268893319)) (node (lf 13490512007) (lf 131955086458956) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960214593576) (lf 130856045215854) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375433) (lf 936839987327336486) (lf 3375433) (lf 3375433))) (node (node (lf 352291) (lf 1008905279020367900) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 8265069198701746569292) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 855787292420718600) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 107764756545592) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740061028098481635332) (lf 131948912074810) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040583339) (lf 9371810767442782191646) (lf 16040583339) (lf 16040583339)) (node (lf 1827015) (lf 116009886548010) (lf 1827015) (lf 1827015)) (node (lf 140204578889919) (lf 765693308298412052) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 114909770817679) (lf 16912613500) (lf 114909770817679) (lf 114909770817679)) (node (lf 138551351550124) (lf 1144046258291196016) (lf 138551351550124) (lf 138551351550124)) (node (lf 106994141370981130044981282) (lf 1044951123436044330) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 747687701318516772) (lf 3260709) (lf 3260709))) (node (node (lf 87971199107220) (lf 918817891968040984) (lf 87971199107220) (lf 87971199107220)) (node (lf 110514274869385) (lf 139654083887216) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 130856044626030) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 855781789896425520) (lf 3391829) (lf 3391829))) (node (node (lf 1026919682631073957) (lf 138546787074076) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8781650092566125265038) (lf 950350789967396872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194345) (lf 747675606019325964) (lf 16175194345) (lf 16175194345)) (node (lf 107212585435160) (lf 129750157590584) (lf 107212585435160) (lf 107212585435160))))) (node (node (node (node (lf 1138823) (lf 107213658325020) (lf 8781587032269226901566) (lf 1138823)) (node (lf 57727649128487) (lf 1144027563506122780) (lf 57727649128487) (lf 57727649128487)) (node (lf 132505178595473) (lf 116009885581324) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936101521842143284) (lf 114354578391052) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1138699) (lf 10201727000) (lf 1138699) (lf 1138699)) (node (lf 11289920815357093109794) (lf 138549740404776) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1810635) (lf 950350791846445092) (lf 1810635) (lf 1810635)) (node (lf 3252619) (lf 8560145015501272629268) (lf 3252619) (lf 3252619))) (node (node (lf 15944596496403) (lf 864774695634042904) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953559201) (lf 9372080995515052818484) (lf 12953559201) (lf 12953559201)) (node (lf 7852564517) (lf 122607492333618) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 8781451909986754379812) (lf 3195187) (lf 3195187))) (node (node (lf 10551960982613777399830) (lf 9372080980121890029592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15772278987) (lf 1144052852273938490) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590604) (lf 738665109437841416) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3228003) (lf 104461389774896) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4630814725) (lf 1134993975837745182) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 98966650126366) (lf 128104447402121) (lf 128104447402121)) (node (lf 1745107) (lf 950352989393338382) (lf 1745107) (lf 1745107)) (node (lf 8523833403) (lf 7231862345302922264590) (lf 8523833403) (lf 8523833403))) (node (node (lf 1207006482449645572) (lf 810734804009386014) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339638464533) (lf 12081004596) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804045) (lf 1062965521542905892) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 1071947981517602854) (lf 3326221) (lf 3326221))) (node (node (lf 810731505810817156) (lf 8855148807692109463576) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125908377247941) (lf 138551351017536) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 130856044576824) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 8781532974780047196196) (lf 3375425) (lf 3375425))) (node (node (lf 106113677910161) (lf 927833887449874460) (lf 106113677910161) (lf 106113677910161)) (node (lf 130306155323595) (lf 8855392024062220468288) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574799) (lf 882780298319101960) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375473) (lf 103366039339058) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059301) (lf 918821190502924318) (lf 103915460059301) (lf 103915460059301)) (node (lf 729111) (lf 950357387842568212) (lf 729111) (lf 729111)) (node (lf 16980353213) (lf 87970862792724) (lf 16980353213) (lf 16980353213))) (node (node (lf 10671497359) (lf 11543904314) (lf 10671497359) (lf 10671497359)) (node (lf 1405158271937314856) (lf 116559775957050) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 193520556818512) (lf 1044951123167608870) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440925) (lf 107764757299268) (lf 3440925) (lf 3440925))) (node (node (lf 1253401) (lf 10201022488) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 123159127523406) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 1044957721847988286) (lf 15638257833) (lf 15638257833)) (node (lf 3162443) (lf 882808892198256678) (lf 3162443) (lf 3162443))) (node (node (lf 10773348927599102173218) (lf 13422362652) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 100948774286038799349235726) (lf 8855446074954330406990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913489) (lf 1062952875280138248) (lf 62129856913489) (lf 62129856913489)) (node (lf 3391869) (lf 130854501072952) (lf 3391869) (lf 3391869)))) (node (node (node (lf 84122371432583) (lf 918844288233209928) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040386703) (lf 7600977379558972555294) (lf 16040386703) (lf 16040386703)) (node (lf 1630359) (lf 116010423418930) (lf 1630359) (lf 1630359)) (node (lf 17114833121) (lf 1062930883168043028) (lf 17114833121) (lf 17114833121))) (node (node (lf 114358941237384) (lf 1080969473349779520) (lf 114358941237384) (lf 114358941237384)) (node (lf 69823350956063) (lf 112162266251316) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 122607492284464) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 7674593222366639472676) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 1143997876692008984) (lf 1269787) (lf 1269787)) (node (lf 114912455598217) (lf 954868679756480570) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 855758700151930888) (lf 16040960235) (lf 16040960235)) (node (lf 3539285) (lf 97864319909936) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 927847081589604380) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 122604673695752) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856721) (lf 801722100888010764) (lf 132507057856721) (lf 132507057856721)) (node (lf 139651064135806) (lf 1062953978281427006) (lf 139651064135806) (lf 139651064135806)))))) (node (node (node (node (node (lf 155653) (lf 83566776311832) (lf 1062957276816310340) (lf 155653)) (node (lf 11342766215) (lf 1144019866924613660) (lf 11342766215) (lf 11342766215)) (node (lf 53331750395977) (lf 122608164077576) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 10737811468) (lf 7852679219) (lf 7852679219))) (node (node (lf 110512261111943) (lf 1008922877850550356) (lf 110512261111943) (lf 110512261111943)) (node (lf 130854635782286) (lf 9298239963929923944478) (lf 130854635782286) (lf 130854635782286)) (node (lf 5973385241) (lf 14966816928) (lf 5973385241) (lf 5973385241)) (node (lf 2072817) (lf 801722105317441556) (lf 2072817) (lf 2072817))) (node (node (lf 1543675923) (lf 927853683088670796) (lf 1543675923) (lf 1543675923)) (node (lf 139650863194270) (lf 138550545711156) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925315) (lf 14966816816) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 90163711967268) (lf 3195179) (lf 3195179))) (node (node (lf 3959676955) (lf 9298023787849274884120) (lf 3959676955) (lf 3959676955)) (node (lf 1044945627757707400) (lf 1135017065582231610) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 846754804398145544) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 129749620293680) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 107215269134364) (lf 8781695128555888640080) (lf 1597587)) (node (lf 26940786647049) (lf 1144046255204073500) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085556881) (lf 14966816780) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023667) (lf 104466221613068) (lf 2023667) (lf 2023667))) (node (node (lf 5033287691) (lf 92368640737308) (lf 5033287691) (lf 5033287691)) (node (lf 16241819827) (lf 7379562412976084877352) (lf 16241819827) (lf 16241819827)) (node (lf 1826971) (lf 950357388916310052) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 8781713109969049321492) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 1008889885857382424) (lf 46732801155093) (lf 46732801155093)) (node (lf 1614019) (lf 14227767354) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1062965522482430002) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 1044925280483213348) (lf 3178809) (lf 3178809))) (node (node (lf 88521357615247) (lf 864777994168942620) (lf 88521357615247) (lf 88521357615247)) (node (lf 59928820162635) (lf 9371846814931498893376) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091597) (lf 8781388844198808289288) (lf 139104396091597) (lf 139104396091597)) (node (lf 3228009) (lf 1071971067906097200) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (node (lf 127554691580040) (lf 105563719991326) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327135043605) (lf 950363984509779982) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816747) (lf 103363622862862) (lf 17114816747) (lf 17114816747))) (node (node (lf 43432789794823) (lf 1080950781652107294) (lf 43432789794823) (lf 43432789794823)) (node (lf 103915996995733) (lf 1144013272942362676) (lf 103915996995733) (lf 103915996995733)) (node (lf 778319) (lf 950352991003951142) (lf 778319) (lf 778319)) (node (lf 3391763) (lf 127554087092272) (lf 3391763) (lf 3391763))) (node (node (lf 1237015) (lf 9371702677753190219800) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 123158724870216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 116011631607876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 103365233475622) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745617040) (lf 1409052) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 130306960629957) (lf 9372081002112122585152) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194319) (lf 801715508247674888) (lf 16175194319) (lf 16175194319)) (node (lf 3506545) (lf 936846586813218866) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (node (lf 129753983303844) (lf 7379562407478526738462) (lf 129753983303844) (lf 129753983303844)) (node (lf 974919) (lf 1044951121959649300) (lf 974919) (lf 974919)) (node (lf 14093884496544365527102) (lf 6567779561946705330196) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 13892706443) (lf 1179706) (lf 13892706443) (lf 13892706443)) (node (lf 11585104751532957843482) (lf 927853684967718988) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 122606955397162) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 12617777268) (lf 3408159) (lf 3408159))) (node (node (lf 10330573028832560988168) (lf 116558433779736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729796874249) (lf 131955623329876) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145129) (lf 1044951125180874820) (lf 16175145129) (lf 16175145129)) (node (lf 3490125) (lf 103365501911082) (lf 3490125) (lf 3490125))) (node (node (lf 95119098552453) (lf 16107044892) (lf 95119098552453) (lf 95119098552453)) (node (lf 131405532717255) (lf 9372026976508780085344) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722499121) (lf 855758703776219144) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539325) (lf 104461389774904) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 878307490654584856) (lf 1071971073140834384) (lf 548875)) (node (lf 1384489) (lf 1144024264971190300) (lf 1384489) (lf 1384489)) (node (lf 114912858317001) (lf 1044951121154342920) (lf 114912858317001) (lf 114912858317001)) (node (lf 1126035163082014898) (lf 936838887815544844) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 92919001325701) (lf 1135030259721961539) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369155863667154984) (lf 11274764328) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 680011) (lf 116011631378500) (lf 680011) (lf 680011)) (node (lf 1974465) (lf 1062930883168108564) (lf 1974465) (lf 1974465))) (node (node (lf 10403094675) (lf 1080977169931173966) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028280) (lf 1144013269854797876) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 122609505796144) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 1044925280483147812) (lf 3326251) (lf 3326251))) (node (node (lf 1279038238836817932) (lf 9298077831044803428376) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302231115) (lf 1080977167783411770) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 666607515399782408) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408225) (lf 107764756545584) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 878300893987373086) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 7084306415907579953182) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353681) (lf 122609505796108) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114783975) (lf 129754989428748) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624270987) (lf 112159850332188) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 8855301938875533361192) (lf 1482805) (lf 1482805)) (node (lf 2056395) (lf 116011094540324) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 103365100175396) (lf 3211529) (lf 3211529))) (node (node (lf 99516071190675) (lf 774706007527112728) (lf 99516071190675) (lf 99516071190675)) (node (lf 46734412161093) (lf 17046683706) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 14161510456) (lf 7449944167) (lf 7449944167)) (node (lf 3309881) (lf 855787294299766820) (lf 3309881) (lf 3309881))) (node (node (lf 8191210140627843104918) (lf 1008893184392282140) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 59928551710733) (lf 8855355995265201438784) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 7674593206973476683784) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195245) (lf 103366038847538) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1006706695) (lf 12885426211) (lf 1006706695) (lf 1006706695)) (node (lf 1342104577679573002) (lf 116558836432926) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 120960574963908) (lf 1071979316391034894) (lf 120960574963908) (lf 120960574963908)) (node (lf 208915598884980) (lf 936852086116188174) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1216014782356905990) (lf 92368640884776) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103366241173652) (lf 14228488276) (lf 103366241173652) (lf 103366241173652)) (node (lf 1827023) (lf 122606687027238) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 103366039699506) (lf 3375385) (lf 3375385))) (node (node (lf 2080563207) (lf 918828892184739864) (lf 2080563207) (lf 2080563207)) (node (lf 4899528711) (lf 113263388508236) (lf 4899528711) (lf 4899528711)) (node (lf 108807456308923179341512744) (lf 127558315638888) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260741) (lf 801731996895559718) (lf 3260741) (lf 3260741))) (node (node (lf 1008911880453030032) (lf 864790088797028380) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1062970472298815690) (lf 8265069196502723313736) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040911055) (lf 1062924286098341896) (lf 16040911055) (lf 16040911055)) (node (lf 3342709) (lf 1062947376379822130) (lf 3342709) (lf 3342709)))) (node (node (node (lf 40133852209159) (lf 17046683715) (lf 40133852209159) (lf 40133852209159)) (node (lf 11476983951) (lf 8265006123018195828766) (lf 11476983951) (lf 11476983951)) (node (lf 1728711) (lf 122606553661476) (lf 1728711) (lf 1728711)) (node (lf 17114816703) (lf 738671710534139924) (lf 17114816703) (lf 17114816703))) (node (node (lf 7600770206283894702214) (lf 14228258900) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 139101174472885) (lf 1080980470345105492) (lf 139101174472885) (lf 139101174472885)) (node (lf 843843) (lf 1004407181917274154) (lf 843843) (lf 843843)) (node (lf 3178789) (lf 1062977066146562152) (lf 3178789) (lf 3178789))) (node (node (lf 88520954929289) (lf 139648178307096) (lf 88520954929289) (lf 88520954929289)) (node (lf 99135754527527676485877768) (lf 138553498501216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 127557509742696) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 936852087995236394) (lf 3457359) (lf 3457359))) (node (node (lf 99517413499013) (lf 112155286781980) (lf 99517413499013) (lf 99517413499013)) (node (lf 8781650092566125297862) (lf 116009215262728) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312604388730732592) (lf 8781587002582412951560) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3473791) (lf 1071984262045827128) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 1080971123154092056) (lf 1071986466303623276) (lf 1138821)) (node (lf 57727112241189) (lf 1144026463994478620) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178595529) (lf 14161281036) (lf 132505178595529) (lf 132505178595529)) (node (lf 68727329169461) (lf 103365233393676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 110512261243017) (lf 1144052856904466556) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (node (lf 12765696389844098957338) (lf 130856850292846) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3187075) (lf 936852086518841364) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 711652306021744664) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421857) (lf 9371864822732938641460) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693637) (lf 130856849883184) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 846774597486788644) (lf 3309873) (lf 3309873))) (node (node (lf 156132597465100) (lf 9371954879332323426328) (lf 156132597465100) (lf 156132597465100)) (node (lf 13893214411) (lf 1135030259721961530) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930661) (lf 936836692550746120) (lf 68727060930661) (lf 68727060930661)) (node (lf 3514795) (lf 130854501072944) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 918841536971112478) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 94568603664414) (lf 57728185999369) (lf 57728185999369)) (node (lf 696403) (lf 122606285078542) (lf 696403) (lf 696403)) (node (lf 8523849851) (lf 1071944681774759950) (lf 8523849851) (lf 8523849851))) (node (node (lf 42333143932939) (lf 139647641436188) (lf 42333143932939) (lf 42333143932939)) (node (lf 29140480991253) (lf 9298113868637915480104) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305045) (lf 950373881590972452) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 90170691846180) (lf 3195149) (lf 3195149))) (node (node (lf 117108257235077) (lf 7379409281792660979736) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 116011630624824) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 8560145024297365651492) (lf 3522875) (lf 3522875))) (node (node (lf 88521357598865) (lf 11274616860) (lf 88521357598865) (lf 88521357598865)) (node (lf 59928551661581) (lf 8855365002464456196160) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 74770549178376) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3211631) (lf 97864319959090) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9597689991) (lf 13826023502) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 139648580960286) (lf 11611234443) (lf 11611234443)) (node (lf 729171) (lf 950350790772703252) (lf 729171) (lf 729171)) (node (lf 16980599021) (lf 8781532962685419290638) (lf 16980599021) (lf 16980599021))) (node (node (lf 87420906365063) (lf 1144006673993547816) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737953542169) (lf 17047060606) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457315920) (lf 1004407181648838694) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 130852622024760) (lf 3522841) (lf 3522841))) (node (node (lf 10671546515) (lf 98966247473176) (lf 10671546515) (lf 10671546515)) (node (lf 13893165191) (lf 138552156323916) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 14161510516) (lf 16175145191) (lf 16175145191)) (node (lf 3408201) (lf 1044926379994841126) (lf 3408201) (lf 3408201))) (node (node (lf 417827) (lf 1144013269854748700) (lf 417827) (lf 417827)) (node (lf 61028331806735) (lf 8855365009061525962828) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946281) (lf 882808890184990728) (lf 62129856946281) (lf 62129856946281)) (node (lf 3187075) (lf 114361826410552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152082650513412) (lf 139651063988282) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040419471) (lf 7527172388865490616350) (lf 16040419471) (lf 16040419471)) (node (lf 2023647) (lf 122606956314666) (lf 2023647) (lf 2023647)) (node (lf 9408965512754617893054) (lf 801722100888240148) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 114909770817673) (lf 17046831230) (lf 114909770817673) (lf 114909770817673)) (node (lf 1564735) (lf 12080070708) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1062965521945559082) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 6567788577942053109796) (lf 3309861) (lf 3309861))) (node (node (lf 84122707067016) (lf 927825091356999704) (lf 84122707067016) (lf 84122707067016)) (node (lf 128107132035271) (lf 139654889193596) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960523) (lf 639585914816921608) (lf 7449960523) (lf 7449960523)) (node (lf 3424597) (lf 1044932977064558640) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284316102788) (lf 139646432919580) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 78068546912268) (lf 132507192074449) (lf 132507192074449)) (node (lf 1179683) (lf 882809993186279486) (lf 1179683) (lf 1179683))))) (node (node (node (node (lf 1204359) (lf 286748) (lf 8781695118660283990078) (lf 1204359)) (node (lf 31338833174537) (lf 1008922871206674460) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085556937) (lf 14965669900) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 130849266073612) (lf 2023543) (lf 2023543))) (node (node (lf 1006739467) (lf 83572547862552) (lf 1006739467) (lf 1006739467)) (node (lf 11289920812058490978322) (lf 139649252048936) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2056413) (lf 1004393987374891044) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 882786898610257940) (lf 3260675) (lf 3260675))) (node (node (lf 46731190509587) (lf 900803493189877784) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115624304800) (lf 12885426234) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 116011094655026) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 801730901410463780) (lf 3227955) (lf 3227955))) (node (node (lf 10551960982613777399822) (lf 756691601501437980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893197963) (lf 7527172407557188288576) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 846766899026231304) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260771) (lf 936856480001851440) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10000343173) (lf 1134993975838007326) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 810734798238023710) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 122605076348942) (lf 1728707) (lf 1728707)) (node (lf 17114833147) (lf 7674584203072756809742) (lf 17114833147) (lf 17114833147))) (node (node (lf 1207006483456303114) (lf 10604380190) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 64325255864357) (lf 864790096044884020) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353237) (lf 1071972720797663268) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 103365502828586) (lf 3162383) (lf 3162383))) (node (node (lf 954846693886673028) (lf 9297870665461944008728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111747289221) (lf 139650862661696) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 14160920632) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 8560226089090658467876) (lf 3408193) (lf 3408193))) (node (node (lf 123705863954577) (lf 954855485616750620) (lf 123705863954577) (lf 123705863954577)) (node (lf 130305886871749) (lf 9298113881832055013440) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 936823494652854280) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408241) (lf 8560145031993947045938) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 927828389891883038) (lf 130303739125925) (lf 130303739125925)) (node (lf 680007) (lf 116008409301012) (lf 680007) (lf 680007)) (node (lf 1139548160517701820) (lf 103364831641620) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 113810124972175) (lf 12080775220) (lf 113810124972175) (lf 113810124972175)) (node (lf 1405154423310975000) (lf 123156845822010) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101305041) (lf 1062965521677123622) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 114361827065936) (lf 3473693) (lf 3473693))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874309) (lf 131955220676686) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 1062972120357503038) (lf 16175145189) (lf 16175145189)) (node (lf 3342667) (lf 936852087726800934) (lf 3342667) (lf 3342667))) (node (node (lf 10773348921001831055364) (lf 13690830876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 9298167932724164952142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913457) (lf 1071960074534895624) (lf 62129856913457) (lf 62129856913457)) (node (lf 3416479) (lf 12617416760) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92918464454791) (lf 927851487487967304) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040583311) (lf 9371864810638310735902) (lf 16040583311) (lf 16040583311)) (node (lf 2023575) (lf 14161281080) (lf 2023575) (lf 2023575)) (node (lf 2089201) (lf 1071938082557001748) (lf 2089201) (lf 2089201))) (node (node (lf 114359947894926) (lf 1135012668878323776) (lf 114359947894926) (lf 114359947894926)) (node (lf 69823216705567) (lf 113261777895476) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 14160429104) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943))) (node (node (lf 2080612379) (lf 7527136356769936703512) (lf 2080612379) (lf 2080612379)) (node (lf 128106595131529) (lf 1008911876090232890) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 882780298318807048) (lf 16846266603) (lf 16846266603)) (node (lf 3359063) (lf 12616925232) (lf 3359063) (lf 3359063))) (node (node (lf 1324080283297005574) (lf 954868679756480540) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 62127843434573) (lf 950357387037261832) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177937) (lf 81367618715660) (lf 16175177937) (lf 16175177937)) (node (lf 107212584484888) (lf 1071961177536184382) (lf 107212584484888) (lf 107212584484888)))))) (node (node (node (node (node (lf 90119) (lf 83567380480024) (lf 1071964476071067716) (lf 90119)) (node (lf 15503532199) (lf 927851479636181020) (lf 15503532199) (lf 15503532199)) (node (lf 62127843418185) (lf 950363984107126792) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986896947) (lf 747687700647411724) (lf 7986896947) (lf 7986896947))) (node (node (lf 84122371432581) (lf 1080980471888609364) (lf 84122371432581) (lf 84122371432581)) (node (lf 130854635749518) (lf 9372080983420424912926) (lf 130854635749518) (lf 130854635749518)) (node (lf 6510288969) (lf 104464342736958) (lf 6510288969) (lf 6510288969)) (node (lf 2072801) (lf 103364025581588) (lf 2072801) (lf 2072801))) (node (node (lf 3422724115) (lf 1008918476381487180) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 139650057355316) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 122608297689136) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 103365099257892) (lf 3244331) (lf 3244331))) (node (node (lf 10671579283) (lf 9371810764144247308312) (lf 10671579283) (lf 10671579283)) (node (lf 1044949476249747592) (lf 1135019264605519930) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943787) (lf 7674485120582419595272) (lf 16040943787) (lf 16040943787)) (node (lf 3539291) (lf 130849266139184) (lf 3539291) (lf 3539291)))) (node (node (node (lf 873778601320824964) (lf 109964249595932) (lf 8781713142954398154832) (lf 873778601320824964)) (node (lf 57727649128485) (lf 1144052852273938460) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178579089) (lf 116011227922444) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089207) (lf 107764756545548) (lf 2089207) (lf 2089207))) (node (node (lf 5033517067) (lf 1179676) (lf 5033517067) (lf 5033517067)) (node (lf 133052988022930) (lf 7527136365566029725736) (lf 133052988022930) (lf 133052988022930)) (node (lf 1728715) (lf 1004400584444756004) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 1062930883705405460) (lf 3514795) (lf 3514795))) (node (node (lf 46731190509573) (lf 1080947480969052184) (lf 46731190509573) (lf 46731190509573)) (node (lf 1630403) (lf 15033172026) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1071972721737187378) (lf 15906676901) (lf 15906676901)) (node (lf 3211577) (lf 1062939679261130788) (lf 3211577) (lf 3211577))) (node (node (lf 105014166282395) (lf 918821190502694940) (lf 105014166282395) (lf 105014166282395)) (node (lf 44535388921869) (lf 7600977398250670227520) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091565) (lf 747672308155727880) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309929) (lf 1062977062656868400) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 475171) (lf 13221798021) (lf 13221798021)) (node (lf 127554691563656) (lf 109961766567966) (lf 127554691563656) (lf 127554691563656)) (node (lf 12544308436063486623812) (lf 1004407180038225934) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1144052860663513322) (lf 801718806782558222) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1215988393071165446) (lf 1134993977180651550) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 99517816152213) (lf 1409082) (lf 99517816152213) (lf 99517816152213)) (node (lf 1040479) (lf 122606686961702) (lf 1040479) (lf 1040479)) (node (lf 3178773) (lf 129753110380592) (lf 3178773) (lf 3178773))) (node (node (lf 2080579607) (lf 810742501127651352) (lf 2080579607) (lf 2080579607)) (node (lf 8412670172895966150788) (lf 131954818023496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 114361826435152) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 855775192826642470) (lf 3178821) (lf 3178821))) (node (node (lf 1008894837821472912) (lf 112161729380380) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8707854109071898132676) (lf 7600977402648716738632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718443) (lf 103363220275208) (lf 17114718443) (lf 17114718443)) (node (lf 3178869) (lf 8707908135768241799218) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7305658333200028598407) (lf 16107724912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989961386) (lf 7527136360068471586846) (lf 129754989961386) (lf 129754989961386)) (node (lf 581655) (lf 1062965520469164052) (lf 581655) (lf 581655)) (node (lf 14093884494345342271550) (lf 738671706507608084) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671480967) (lf 12886081600) (lf 10671480967) (lf 10671480967)) (node (lf 11585104749883086422042) (lf 954875282731991116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 876645) (lf 950357389318963242) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 936856485370658884) (lf 3440927) (lf 3440927))) (node (node (lf 10330573028832560971784) (lf 123155503644696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 99135754527527676485877828) (lf 138552693194836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 1062965523690389572) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539277) (lf 801734195918815274) (lf 3539277) (lf 3539277))) (node (node (lf 125905692598437) (lf 16912449564) (lf 125905692598437) (lf 125905692598437)) (node (lf 113813078204559) (lf 9372081019704308629600) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 7674728314962298044424) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359103) (lf 107759924707384) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 918841536568459288) (lf 114361826705488) (lf 548883)) (node (lf 26940786663461) (lf 927853678659469340) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573325) (lf 1062965519663857672) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329415253) (lf 1044925280483049484) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 92919001391241) (lf 1135030264486920288) (lf 92919001391241) (lf 92919001391241)) (node (lf 167133284016168) (lf 105564391079976) (lf 167133284016168) (lf 167133284016168)) (node (lf 1007691) (lf 122608701145156) (lf 1007691) (lf 1007691)) (node (lf 1843393) (lf 1071938082557067284) (lf 1843393) (lf 1843393))) (node (node (lf 12013707411) (lf 1080987065535823968) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 127558314950704) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 1071946878650023972) (lf 3178801) (lf 3178801))) (node (node (lf 156132597514260) (lf 9298086838244058185752) (lf 156132597514260) (lf 156132597514260)) (node (lf 7181295691) (lf 1135020364117164090) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 114361826410544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 10603487262) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 9371702681051725103134) (lf 31339370061833) (lf 31339370061833)) (node (lf 8855446076609906966728) (lf 129757338238988) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023657) (lf 130854501072908) (lf 2023657) (lf 2023657))) (node (node (lf 11476885643) (lf 113259361976348) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 9298023796645367906344) (lf 31339638579237) (lf 31339638579237)) (node (lf 1663131) (lf 122608164306980) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 882795697656070180) (lf 3227913) (lf 3227913))) (node (node (lf 117108257235091) (lf 86871619387416) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 14966816824) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 936852087592583204) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843104910) (lf 1080950779503951900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 8560036922513145774088) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244397) (lf 855781789896474674) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617319431) (lf 12885450816) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965346338) (lf 123155906297886) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 990909030104334484) (lf 116009215361044) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 208915598884972) (lf 1044938477173276686) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 87420906365067) (lf 864783497096069160) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517749035156) (lf 15033794656) (lf 99517749035156) (lf 99517749035156)) (node (lf 2089183) (lf 116011094556710) (lf 2089183) (lf 2089183)) (node (lf 3408153) (lf 97867273240626) (lf 3408153) (lf 3408153))) (node (node (lf 10268893331) (lf 954857689203769368) (lf 10268893331) (lf 10268893331)) (node (lf 13893181639) (lf 116561923440716) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 129756533588076) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293509) (lf 801732000922091558) (lf 3293509) (lf 3293509))) (node (node (lf 303139) (lf 900818886352863260) (lf 303139) (lf 303139)) (node (lf 1062970472097464516) (lf 8855365006862502707272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718415) (lf 1071931485487300616) (lf 17114718415) (lf 17114718415)) (node (lf 3252619) (lf 1071954575634579506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134925950983) (lf 17047249022) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040419495) (lf 8855301933377975222302) (lf 16040419495) (lf 16040419495)) (node (lf 2023635) (lf 116009618112550) (lf 2023635) (lf 2023635)) (node (lf 17114783935) (lf 6567806583544469602324) (lf 17114783935) (lf 17114783935))) (node (node (lf 88520417992841) (lf 15033565280) (lf 88520417992841) (lf 88520417992841)) (node (lf 139100905971885) (lf 1144030865128407124) (lf 139100905971885) (lf 139100905971885)) (node (lf 942187) (lf 950367284923760682) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 1071984265401319528) (lf 3195173) (lf 3195173))) (node (node (lf 88520954912905) (lf 864774695634288664) (lf 88520954912905) (lf 88520954912905)) (node (lf 99135754527527676485861384) (lf 139653010145376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 1071986467847127148) (lf 7449976939) (lf 7449976939)) (node (lf 3490127) (lf 1044938479052324906) (lf 3490127) (lf 3490127))) (node (node (lf 125906229502117) (lf 123151745237020) (lf 125906229502117) (lf 125906229502117)) (node (lf 8191291231262545068174) (lf 950349690455752712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107241) (lf 936823497069035528) (lf 132507192107241) (lf 132507192107241)) (node (lf 3506559) (lf 127551134302264) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 1135014318682636312) (lf 129754989494380) (lf 1204357)) (node (lf 31339370061863) (lf 1008919572671741980) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912858284177) (lf 14966587404) (lf 114912858284177) (lf 114912858284177)) (node (lf 13724936101522781798452) (lf 12616859660) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7379454313395251101828) (lf 83572547616792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32439150206995) (lf 123156577386536) (lf 32439150206995) (lf 32439150206995)) (node (lf 1827037) (lf 14161281140) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 1062952876085444628) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 10200776728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575613) (lf 9371873829932193398836) (lf 12953575613) (lf 12953575613)) (node (lf 7315693605) (lf 14966226992) (lf 7315693605) (lf 7315693605)) (node (lf 3326257) (lf 7010564478907416199204) (lf 3326257) (lf 3326257))) (node (node (lf 1302559) (lf 9298239960631389061144) (lf 1302559) (lf 1302559)) (node (lf 15772262603) (lf 1144037459110920250) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 6125057697579801018376) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 882809985133166640) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 1008913529518686238) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 918828892587393054) (lf 92919941079177) (lf 92919941079177)) (node (lf 942163) (lf 950349690858405902) (lf 942163) (lf 942163)) (node (lf 8389615723) (lf 6125057700878335901710) (lf 8389615723) (lf 8389615723))) (node (node (lf 1206980094170578948) (lf 756691608480841758) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64324987412517) (lf 9298167911833444024360) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101305037) (lf 1004417077119418404) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 103365234393126) (lf 3244301) (lf 3244301))) (node (node (lf 117110136316053) (lf 7526983234382605828120) (lf 117110136316053) (lf 117110136316053)) (node (lf 125908377215173) (lf 123158187999296) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 127557509644344) (lf 16577798375) (lf 16577798375)) (node (lf 3162431) (lf 855774096939008036) (lf 3162431) (lf 3162431))) (node (node (lf 106113677910169) (lf 92362869375004) (lf 106113677910169) (lf 106113677910169)) (node (lf 12249124497688531386436) (lf 9371873836529263165504) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 103363220209672) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 855787295239290930) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 14227767331) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 864777994169171998) (lf 15772000427) (lf 15772000427)) (node (lf 729159) (lf 950352989795991572) (lf 729159) (lf 729159)) (node (lf 16980598973) (lf 8781695092272004923406) (lf 16980598973) (lf 16980598973))) (node (node (lf 9731956871) (lf 98967590404148) (lf 9731956871) (lf 9731956871)) (node (lf 31339638497305) (lf 109962706092090) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457315920) (lf 950367284655325222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375389) (lf 10738368568) (lf 3375389) (lf 3375389))) (node (node (lf 10671546503) (lf 7822230218754297856024) (lf 10671546503) (lf 10671546503)) (node (lf 8486430125394151096454) (lf 139651667968076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 1004410481794383934) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424585) (lf 1071947978161717286) (lf 3424585) (lf 3424585))) (node (node (lf 1351717) (lf 475164) (lf 1351717) (lf 1351717)) (node (lf 61028197556239) (lf 9371954907919625748556) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946257) (lf 936852085713534984) (lf 62129856946257) (lf 62129856946257)) (node (lf 3219847) (lf 127555966140472) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083657170950) (lf 954870336271843392) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819161231) (lf 7600959365160463040542) (lf 12819161231) (lf 12819161231)) (node (lf 1826967) (lf 14161281072) (lf 1826967) (lf 1826967)) (node (lf 2089213) (lf 81367618945044) (lf 2089213) (lf 2089213))) (node (node (lf 87970662170760) (lf 138548129792058) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738356244511) (lf 105565196386356) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 116009886187562) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 747687701855387684) (lf 3326245) (lf 3326245))) (node (node (lf 87971199107208) (lf 1080947480969297944) (lf 87971199107208) (lf 87971199107208)) (node (lf 128106595147913) (lf 918839882200645690) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 738665108095467528) (lf 7449960491) (lf 7449960491)) (node (lf 3473749) (lf 1062947375842476080) (lf 3473749) (lf 3473749))) (node (node (lf 1026919682362613892) (lf 900825483422728220) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1712209) (lf 950352988990685192) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 103363622584332) (lf 16175194321) (lf 16175194321)) (node (lf 1179715) (lf 936853188714823742) (lf 1179715) (lf 1179715))))) (node (node (node (node (lf 1597575) (lf 548892) (lf 1044939574940074046) (lf 1597575)) (node (lf 57728185999399) (lf 1080987063388209180) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178579145) (lf 14160429068) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800691) (lf 97860293378060) (lf 8523800691) (lf 8523800691))) (node (node (lf 2885787659) (lf 864774701003046936) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 864783491727310888) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810587) (lf 950352990869733412) (lf 1810587) (lf 1810587)) (node (lf 3285391) (lf 936830094138802196) (lf 3285391) (lf 3285391))) (node (node (lf 15944596496389) (lf 918817891967795224) (lf 15944596496389) (lf 15944596496389)) (node (lf 1597507) (lf 13422362682) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 950367285460631602) (lf 15906709733) (lf 15906709733)) (node (lf 3277107) (lf 103365099323428) (lf 3277107) (lf 3277107))) (node (node (lf 10551960982613777367054) (lf 810734797835190300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15772246155) (lf 7600959383852160712768) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 7231862342004387381256) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309923) (lf 1044942872669356080) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074084997) (lf 918841537642201128) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 7379508364282998194206) (lf 92919873962120) (lf 92919873962120)) (node (lf 1990867) (lf 950357387439915022) (lf 1990867) (lf 1990867)) (node (lf 16980599027) (lf 8781388847497343172622) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887797112474035109892) (lf 86871082745886) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 918833291573428276) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353229) (lf 1071979317867429924) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 936842191719497770) (lf 3244303) (lf 3244303))) (node (node (lf 954862087250813074) (lf 6641584554839210524696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8412670172896167502018) (lf 112163608428616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 14966227000) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 8781587017975575740452) (lf 3440961) (lf 3440961))) (node (node (lf 106113677861009) (lf 1008898681950502940) (lf 106113677861009) (lf 106113677861009)) (node (lf 121510062301381) (lf 9371900858127027437632) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503584177088541573222) (lf 1044909887320358920) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3441009) (lf 8707718984583891894322) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 1080950779504181278) (lf 130304812884139) (lf 130304812884139)) (node (lf 974931) (lf 116011094409236) (lf 974931) (lf 974931)) (node (lf 2089087) (lf 936836693356052500) (lf 2089087) (lf 2089087))) (node (node (lf 13892722831) (lf 98965710651444) (lf 13892722831) (lf 13892722831)) (node (lf 11511056563710483300376) (lf 131952938975290) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101304993) (lf 1071972720931880998) (lf 15101304993) (lf 15101304993)) (node (lf 3490077) (lf 127555966599272) (lf 3490077) (lf 3490077))) (node (node (lf 10330428896601853558792) (lf 109961363914776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120437257) (lf 138552290541646) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 1071972722542493758) (lf 15638241481) (lf 15638241481)) (node (lf 3375437) (lf 1044938478783889446) (lf 3375437) (lf 3375437))) (node (node (lf 88255274414891845003001860) (lf 13825064988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929432590) (lf 9372081009808703979598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856716849) (lf 7231979435594699227144) (lf 62129856716849) (lf 62129856716849)) (node (lf 3441021) (lf 936853181466918968) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110510650499207) (lf 1135017070347386952) (lf 110510650499207) (lf 110510650499207)) (node (lf 104465014505614) (lf 9371873817837565493278) (lf 104465014505614) (lf 104465014505614)) (node (lf 1108007568218308758) (lf 14966587448) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2089185) (lf 81371645476884) (lf 2089185) (lf 2089185))) (node (node (lf 936836693155233928) (lf 1144019868133081152) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1432213955031851066) (lf 116560312827956) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1990887) (lf 14965735472) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 8781397866791225835556) (lf 3260711) (lf 3260711))) (node (node (lf 1946378259) (lf 7600923333064909127704) (lf 1946378259) (lf 1946378259)) (node (lf 128107132035209) (lf 1080969471201902650) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 936823494652559368) (lf 15906726091) (lf 15906726091)) (node (lf 3424599) (lf 104457765847088) (lf 3424599) (lf 3424599))) (node (node (lf 1324114368224616482) (lf 1008911876090232860) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 53331750412361) (lf 116007603994632) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175145169) (lf 81371645247500) (lf 16175145169) (lf 16175145169)) (node (lf 10200834072) (lf 104466222055486) (lf 10200834072) (lf 10200834072)))))))
set_option maxRecDepth 524288 in
private def p29588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x375c161854f1b85093e35287cc801b07cc12582391bd200342968ded049e0b6e13d88d6849f07cc12582391bd200342968ded0f5a07cc6e48abb1b66074c10690951b7a0c2483e824f05b61e8e8448702801b375c3d182c3001a370a3d1cdc91b7a1e8c6f083091bae42545688abc8a9f2aec6d981d3212a0b246c78def020e181485b854e8f47092c6eb90691b86003413b88d6801b07cc12582391bd22aec6d981d30592363c6f786050a1a153c34a87030f32094400684f28a9f07cc12582391bd2143410690950f461f1c2a7861906b2420238dc7cf0f491a5e025802684972aec6d68db303a607cc10682450a4643641258dc303fe1bec34b87050e36375c6ca8abb1b66074c84a90c31b1e041c14e86051bdd365655d8db321b642ba125c1f3041a37246d6824b1bc242546de8309157636cc0e990d903fe434c37c424b8496421a3dac00704a1092e86c8abb1b5a36cc0e981f3041a092c6f685772126080483280071b0e094438187050d2a1a5c38787b5212e0c1c6eb8d9504c206a481883050cbe16fa84bc1f3041a36f414690972061424e55d8db31bda15dc0e986fb0d2e1c1486d825084972aec6d981d32156424c84f824b217d427e55d8db303a642ac84f46b58fae1ad2855c1f321b22aec6d68db3041a1c1434b86fb20ca42aa85fcabb1b66074c85f50d9957636cc86c90db813e35fa86cc1f31b5a14cc6f684e9157636cc0e9820d04a21c1434b86fb03fa014c6c3827d1bc22aec6d981d303e6083427482510e061a543928dc9212a36f418482daa1a71a5439282daa17f094405190aaa15f2aec6d981d3213f09442b990ae95a30c6c6ca46938d26004255dc1f3041a42546de8dc9213e2aec0f58ad10612375c6f090c30586363c6f78dc3020e18140ea90d31b5a0a7438d86970df642fc0ff50d39b9236f4568830904d63782568c1f3041a434c34a86f915a243346d64ad1a1b2427c56881f3047237a46de826f0bba37b286cd09f21b202ac07d88d8a1b3434c34a86f921b2427c12c50d983e608342c085871bda180411c8dad21af074429981fea1ab160412c50d38e1e07cc106828b1b79235e84a80fb11ad2aee84f9095157543460e8829aa19f149c2d950bf8a6642fa866c1d103fe07f429980531bda09d46c350cb8a5a152e2ee854aa1930754302829aa18f1f243e787ae8e3318140ea8718a18b0c8428c84450665430e02182c903f143061e283bd09651c6685b870e83e707cc6eb46d58faa1c62354c6a90da942fe1398deca17b12b41e650bb8e3a1f3c38350b58c5e11fa1a3c325068d379e032847e957f14d42b5474d8e9a1f2e3db87ca8f5b09e46f0471fa1621eb20f9cd7f157e41bc6f38def0a3207cc1648d8f088a42541618dc30c0a1c7c0f982c91b1e0b0c6e181071bde18140ea9095216942e6083860503aa1d1c85bc695216b1c6414e4abf83e60b246c782c31b86041c6f7860503aa425412d82611b6637ac2b9869b813e0944383869b0e3a0a720f9cdef212a36f48528de70a3207cc29185271bd237ac2f18d7f07960ed455f825b1b6642b62b981d3215907ce6f790a51bce146419081f303ee096c1308029008636cc6bf8deb1b1e074c04f8573076a111412883330e061f543a350b38d6a42c63eb8710a15b027c1da90aca15f425c6f550ad8b321eac34a870304a142ae13e8d868f671a943d950a98faa1be2852c0470a5207da2cdc513064200d41da83330c2a166a84ad0951b8642946e450a78f56166284cd0990df11bf634d86fc8f4313cc35287a0a14b0acc6f743eb864e01841f5853d06ad15f62be857f0965425684a8d8f021e0ab415150a3821e0a8a850c6f90faa1c3a84fc25b1bad4276154850304b1426e387828ea12b42546e450998d2a1e8c2a5509784c2375a849d0931afd425615f8deea127027c12650918df6423e3eb8704a0fb0b8483e8dc2a11b1c6438fc6950f8e186214cc10705311a7e34f871ea1171c64844c7d50e49421e8348dd6a10b41ec3595069858641a2841c325008e14a41a15081888611146f3907f864a011c29483448d9707440ff46a382561a8c365507d8586375a83dc7d50e0541e637d87d70e350f46025820a87970f4424d83caa0ef0e641e650758b3602fc839c7b10d731e2435c50718d6e1d2e3e7874aa0df011c29481f48de31f3c378506d8a2e00dc0f0506b8d661d1c05f812906651e6e34d879b09e541a615182a5002e13e40fc5067896a138a832c1d300a60802831c7e90dc541460279050a0c302c4259505f899610a4271505d8996416e21d847e9b47086c1078da2a0b3132c207839507dd41062669040a0af0dc423f4d099a16342423f4c27984e30a423f5055a06e06cc829c189004d414629782028b0716142c184b2a09f1e342a9c7dd0ee515462a984e50aa141360c480b2a0971dd43e986daa093063426b90478db241163ee878c8edf0e741fa4669899e11fc33484b28ce7133c23f867309651a9e353876ea08704dc0ba446388d2118c331440d899a0d3c1ca840d07dd41061a783f2a07f369c6da821f1b7d40f6331903b8dd21e543f7503983060b8a81bc155030e06ca81ac59f0b561422819c4c309021362818cded1bd617646de502f89121352816c4f7008607e2815c10f054d382e0e781dc9afb382c019802d1af9382e705802b1b3d) (ReplayFast.packedGroup 6 0x252c14482d90fcf455c86647438232441a34dc69b0d0e2b3a36cc68715b91a6e564868515121b641698ac70e86114456a84c30c760be434d84590902198c57687e7051243c23a1c4c315862b14144863b05f21a6c18784590e86198c3a287f08f27190431f85088db32b243428a8915ae2b6c8c58af305120c4c39e87410fba1e5436c879321f240cc08c8aee95b7130c56f828906261d043ca87932066136c56d8409097a1f0456c4ad79592130c3428a8915ae462c579919115c52b5e2618adf15ae4646144915709a9412e3e98756889310d409190f9209611220afd11702bd2bbe8918aeea31f1f7408c86d921f1463616c8948a3170be431d869b2313116485f51878f2e461687c86e18e8a1b828b3c7e9098e1f9c331469b8306130c31d82f909b21e2c3c687930fd21f743ca872f0fce1b643a082e305ca198c33290f90322459c0ea81070c0e15dc34d471d8f9e1c728c1c63b2303060c17e90e3a1c6116c22c903ca2ff06d48bec15109a2036c07f81ab00f6021c0c39052a2f706d40a884d101ba106c0d584af0b8a0fc2885c4d1069e105c885517989a20c0c0d651778ed21d4a8bac435089145ce6f5873ca2e30d2c1b6512d8fa61efa575c1c120bd058e896816315d60464891516f85120c428b6c32d06cd45ae094818ea0cf04a483346a180221e24350516982fa447e264911ea2cf0b4c18651658a3e14228b1c14702c51de63ca8778a2c30b6416989468ed31fa43b441678a6a17420afc16708b6057a8afc493031d457615c818ea20b058c88a873e8f8310ec88247b588761ed2226c7c30f810cde19b844ca24710ec8914f47823205ec0c74f099b723d1c1098f08a2b712148964451887612f4228515982a213440da81ab02ee05cc0679158a07f3d2c11a903ea2b304b489a51578f261e543a08312882b105482051558246063a6f4c4c91bd1454e21d84509bc30bdc0a3830d1bc242ba8a8d0b10e79453e090907d229b1b3c0b1514b85fa40f6263903ca17f131c85f5149823205828a3c2cd228b04e40988026a287060c83e5141897a197289fc395096544ae2618635225544f636f87950fc540f681e819aa27704640c75139818603da89bc09102ed44d6043807b004d44ce31c90968e631f74398477d8fd21df4235462d8c5618b42845131a1b60c42897c7450e851db63e1876ca25b048c0b1512b8cc6436426c4451826e114226ac48708161352894c41b07e541f6090818e9b1f05f431a82fd031e363c83e5127831e363c3f35125830e009a891c4bd08a1103606f840ca1db036c0e646e38e761d043f487950dc61e4c876819aa2430be417248d78876235a88fd0cd028e1e5c0cd86eb8e8a1baa88eced11dca0af4756511b896e10942715119891243340b191178f1e44563e986d0a22718a431285088fb71f743ed864ea2231d043ca879309b137a66f4819a9b9337243f347c98f9e1f2287dc4c721f5439687286e2a21f19143218508a21b10fc321860c88a710ec229510b81ba0fba884c43b09761142883c43b08a1441619a844ca207104c1ca83c8a203130c39d878b0fb20c3c26d85e50c9d43fe21d844ca1fb1e543c950fb8912437426c50f98306063a87bc18f0d9f37ac3674dad82fa051c6d6819aa1eb051c85750f38dc643c63f490ef8e760c3a876c45b09b143ae2e385cb0a1143a60919067886a419a873c6390c99438e26390e2a1cb1fa43c5507d898e41f2871c4d90f161fa483ec6e30fce41f285bc4c7216d43860c480cf0355437e81990dd861a436e3c987950e8143663c590d38fd21f9a840c2fb2101433624484d8a17f198c3f387e90e760c3285bcdb3210e1f6c22c87dd0f1a1362858c7dd0fb542be26482f7030a066a855c7df0eea112a84fc78d2065425e3bc87950fc619323b9c773212b1f743aa50938c9a37bc81947758fa61dd2844c4350902112c8279032a10f131c31a8db30cc61f6c3ee87eaa103131c31a8db30fb61f7437287eb20fb066c2348662a0d31dcc3ee86e4a0cf112c832c7750fa61b6c0c75045836e40c60a881729bdf41143ed46e98f2a1ba26f6d047031d37ae3ee86d89bd30c346f0c6e31b931fa439d4db38c6a19326d6c18f1b431b8c6c7c7e90dad35fe265906683bb00ec0ee47b589760cd422746f980ea1be43ea86aa8a83150c2a0847e83e7150c0f9470584ae1422369c7950da51c0e28f85b483ff1c146d690951afe1bb43ea87030df237240068da11b7a088c0e790cd03fe07f46d984e90f691c166c78de1212a35fc37687d50e0600346d081cf04d609e413b87051b65370e184828a9b2b42c43774d8f9b7a00346d08dc90612088c84a8d7f1b0f1bbc3eb8711051535fe6e4800d1b4236f4111800d1b42073c0ed851b1bdd2b46087813a957b189c3184abb8cb20bca382cded1b0e139e2bb8aba8403014c0e784e70402139427481db0f4a2aea273c1cf0df21bec3ea87d70dda1c140ed84e71575017602e847e9577028c12848d7896a11423e6c5690c611eb619083b506651e9683d86ec8e9f1e243a746a5a1521bb234ac353004d0cc619084450661153e17b8a3a85b7027405b424b8ba616c20f9c065041500366eb81f3001a092c11c8de9157636cc0e9820d1b7a09846f58d7f0ae6178c04f82510e061a5484d400d84962aec6d9800d0aee37b416d800d09d2)) (q (ReplayFast.packedGroup 6 0x1b7c3994143897e16941e3413f8286005c09f52498ac60e02923d22f2065491621380faa48742c4372521b95921a3c90d52418e721b5a91fc4830eed48f60558026a47703ac1fa522d8c6a252a90dd22d1592486c46c523984de19d2867c581219d48b656689c5245a252291bc1231bd948d687c9233a08e1f9a918c1230fce48be3c68deb158548b6091817d159e37b66f687e6882310441f8522b865212ca914c61521cd489e2a385eaa44b061417e92238c76438a910c205047d487e2bd8508a43b41c4197464b830a192a90dc1bb146548663a886f6a42f14941a1521582521dca071c18901c606aa8eac5bb0c6a434c8ea866501860bd40d8521382fa066a908c35708fd483e30a81291d3148362c7832b079d41661aa80e920b1482e17187350fc9482682384d8a40f43f426c5205869e0fb2901c7e3240343f426d51ff8102054c0ba51fd871a1ce28fdc6250c1947e623e8172a3ef12bc1e651f5869642e28f9c481080a0cb48d640d981b2009a8d7d1af089547c607080e7004d47be8e5865ca14f1e0485351ed8ae21ce28f5c08f02f147a60478176a3cf11ec0ba51e58ac214228f1c529068d478623e8176a3bf1db43c851dd82a205da8edc3fb217147660f48026a3af189415251d5a1a61da431a85bb0cc211941ef51cfa39e05d2325c2fd0da1111e2238adb0c950dbe3c7904b06dd474e825836ca3a3412c1b451cf88fa18c28e6c1250c2a112a8e5c4ad079d47262b485610685471e00e813aa38b1e4c25951c38c6a19828e0c48f0cc146fe249866287d3160c1f483a0a37b0e641e451bb86960f6a8dcc041068146de18181b2a36b037c07f51b3828e05f40cc504fa09e111a8d8c4d902fa1e2c8318198a1e3024c2b490f0a35f154c3c684d88eef0cb48ba83b70ec21dda8d6d1750aa61e3426b4773865a1dcc8ba51ab87b217a4353c6a70f892b5e1b38ad7076d46a60aa8026a34f18d433151a5895e0fd28d1c0db01ed42ae2b490ab070946863ef864ca33f18748cec5470c61466e2db9199872a0fb26cace0b1b2a0a4a8cbc155022d4656350877ea32714841a151918baa0f62894c5970bd1446634986c6a223418c3c584d6a1730e341ec50ab88f218c2836d0ff220e04e41a1506b8c620cac2a38366a0ab0edc247864ea0a343fc824c045068536b63f480ba9b47163c1e643bb877612ca311c5bb07b113ce31184f28fd31a6435b47dd823244223ebc03d0082113a3eac05b08fd0cee19d90fe8fa7046422947d18b1e193a3e7c3fd0b2e0edc1ec87690ebd1f0e32490aa8f730c8483547b7898644623d6c4c322211ea62648dac8dc7130c371479f856642e23cec4d120a91e6626190488f2b133489441dd8a3a07723c4c5150f591e1e10c8da28533075414c4763844241423a2c1cf20d90676264819c83fb07440fe429d83aa0a7214dc1d505350a7e0ea829e84a3074c128424d83a60932129c1d304a50cbe190832e86670c8419941db839e076a0f0c1cf03c10f6e26283da889710d42254447886a111a26dc4c309b5198e2638662834313240d04199899206620cfc4c9033d199626386648cc3131c33043df898a0f7a1ecc4c507b10f7626283dc83bf073c0ef41d9839e076239ac7450e691d763ca875c8dbf1e5436f46998f9e1a62357c7cf0d5d1ca63e787288e931f5c3a446ef8fae1bba3b0c7c30ec511ae3e9846a8d8b1f7436241098fba04223adc7dd0ec11ce63f4875a8e5f1fa4397469d8e721a723c2c7390f711e0e39c87a88ea31ce43a846c18f121b02358c7890d61188e3db86228e571edc39546c98f6e1b223c0c7d50f010e4e3ea83928d271f5434947378faa1cda35ec7d50d79188e3e8862289e71e7427947818f3213ca3bfc79f09e512563c384948ebb1e1424a475b8f021252362c783092911ae3bf846a87271d6c1c9469d8eba0e4a084c6c50211004634e80108d331a64008514b8c7606148a5518d8a5e080e0e8820289ab130c26a419b8992066a8c5c48909af130c26b47c189761f0288dc1510359199e2638666a21b132c88d50c580724312273c1d309cd1dbe266876e867f0c9419f4345864a0d12306c43f0c19045e220811689c7132c271444f8876113a1d0c32907410d06192834086870c941a143ef899a0fba1abc32706ad0fc626683f087db13341f643f3899a0fca1fac4cd07e919d62678674836313440d841ab89a206aa0d6c4d1035906be26881ae8c5718ac886503789a240da8abc14f02e144b602083c8836713440d9511786a211fa878c34f082e0e1a817c4890986059488b902ea1c30e541e6433788760cda866c4cd069e11fa855c65f0d2242562b1863095e70afc1608f1e95e31cc43724aef82e605dc097913495db13448704ae386ee11fa4a5c61512952b7e26584b7083a138a56ec61520cd1d5e2f5912d0ead1d963ca8764929710d44a54adb8ef21f8a56bd0950ec12b162228366958705f40c749538b6e17a24a8c5230ad5252e326812921551dce3b983668fcf130c86646d9819e035401344d9898613620b1c67702c51b46264814703351a6e09190f882c72a24564869b231a2b2434d8a890d0a1b643f38ad50c760be43438162861744540b2416395e22544144830b217e1cfc23484590fa61b440b146d98db21f9e4a5918d0986462c579895305121f9a4a5c4c315be) (ReplayFast.packedGroup 6 0xbac1778201000a328c1d788d10e32328413292d5197e17bc13d82408e3309b413a8c9d197e4b44299828d0e2610c637e86ca800b0ebc100884305d60ab46518431000a00c462988cd058a0a2c6618719194d2356302871d0539210e17782eb094a12840f1825b05860b2405988d1099e134496e8843133a26dc4e1818505ee488a421c4d11452234423b84a5022e210c469c2f71519210e0be91691086438c8c186351541210e267847711aa2514421913502e9234626784cb09a22abc5168ab115562a7c4dc88cf8c724602218c43104020bac1d784cb09a230e46518bf1013a233414587110d6a31b40e481cb01ea02440478cb7154a2aac20280ba919b133c2688305196222de1848caa8863080417782eb075e133c2658069116e027421886ad0d621ad438a80bb119a4b3c65148cd87460bac1d784cb08ee134424b81ed03de09841648175220e07241a38c93076a323a45bc20105d6132c23b84d118720b240ba81c9186910c6034820105de0bac26784cb09a20134039815b039203dc63681e3114a233c45b88d311a22354466817d05ee18e48714201954610c415683af25a61bbc38882ef05d64bcc03482ad25a61bb436a907b2152132c23b84d119ca080467d92df18f12a8e21882ad075e4b4c37a86b10dda42a401982eb184a2a8c68a8c31198e34241368c3c9a13132c268804d00e6056c0e48c789863013c9714aa384de2a8c6634431855a0ebc96982ef05d64bd41d78033055a4b4c37a86b918624bdc37690a9099a11cc23a84cb08ee2fec67292eb01760e8c1d983b51a1a34241bd843101ea31e2975c007013a30f413a826d25d6345297bd2d30dda41ec689c573256930c66128c311a25345e170829a98630ebc6128c31013e0ab496986f50d7200cc175847308ea132c23b84d117f602ec1d18c790392072c043809101ea34341d892171a1133ee15682c51a2e33ec17090c89863344c12f8ce4984b0ab41d792d30dde1c4497b43af855a0ebc61282eb05de30c2100cce50402341a618cc310dde1c449798c1ca5f3028c12852f785de0bac97952f58dde1c4497952cfa59e0a3a979d2d1051d4bc60278202a5df15dc128454d8bba14b42a652ed800e01d2618c1db0a3630c2100d2ed1a2a09e413e8cc7040230f2976c57709ce094461e800704ee4bae9718cc6a5d31bb4854827104d609cc61e8cc71a2a4b9e02992e295471b2c0fe853300a6345413a8c3c94572a7c51582fb15454b96029820298331bb485481fc875f0ebc60c45ef8a6a1334267857b0bde1742971c53304054b862e992b0985f16842844c2d80a646321d7c3af04b63092615c5330bb24ae21d7c3af184920fe0be818c875f4b8460b81e303de07b425284a1099611dc268849705d6098416182c90392072c6178117220e024403d80ef01ea0d140598c2d079a30ac01383af107d4b8660b84cb08ee134461282eb05924b7e0ba81c8a5bb132c54b52db8902135a96cc4cb09a2072a96bc15b05bd03b602a80eca4a3494414552d585de4b4495f52d380660762968c4cf09964b3e2e98690a59b1e9412852cb85763cca79acf35057a407a964c16b24b102e601a832f20e202e2963c52d0ded4afe04f92be8def144437b92c58066382a961d0830686010412352c186f6420a95fc577257b0a3c928d25104a14aee02992baa1670a3c85980baa57714bc95cc28f2142080a95bc4e509d2166295ac09f04a12f561808bd4a5670704886527186960ffc1ed4bd5837649c25e7c1bf06392f2e5e78bcb07fe2f525e3c409178d2f261fe840117912f1e201840b178d2f3e1fd8405179d4ac62bd85b0a55f015c0b59298a55b12f487f51c5897e4712955c37d0a4201041a252a9890e0ffc26b52a7821a02a401352a5890e135a22bc4030b76115c330845908ca135c951d1df07b1115e3f687ef0eda43f41ec845709ad4a8686e84d8a53f121c2059254a53b158431850d18c0a434294dc63102ea3bc6020852106fa0d0a777c5810a4e09742da4ec99de23b242f18eee9f6b11343c84da7897a12fc1a34d999b32089c10d82331b2d36666cc822d042a369a6cccfb51b314a6601e8098a52f0b4494ac10f05554a4e009801d027945360db81aca0cf060c8334fb584423bca78ed23322853a16244914c9d0300840a04e659d023a1478e82bf1cc93a1615e82bb1d093a067da8e8105823c4a948c40909ad4a3e0218047089d4a363f6876d0c454a2e25a9289a1fe441c022813aa50f11ec0ab83ef250b0e74013528387e60fc423d84af03651b6693b86d920a749dc0d881af02ae414a940c0d101ae009a93fc08900fa009a93ec4f905491bde2a687830ded49be0dd926ea4f7144470586a5040549e657882e2a4ef061c0aa81aca4eb18548445273a4320cba8cbc187232d1e9e35887a6a3531e343f3514d824245348a1519182ae46a2311c407071a0d2c3114777880e0e348c88776a4e3036c0d7526f860249b606d81b0a4d70c040d8526982fa1b42933c59724cb18e432752638b2e193a930c3a10965497e3ae87e2a12f425c225525d8c8a19d292dc6f10d6d44ce2428615226647322d3c5a704d149660858158a1b3199c86c84d686eb0dd423f52578a7214dc23f5255a496135a929c32d22e92b6e56d8db2a4a3423c388524f82421eda926c1830321492e8b3878a8b4b))) (q (q (ReplayFast.packedGroup 6 0x220e17187330e621ba43f5888299ff0fcc1f88355250933ee26a840b0f2233b622685ec87b30ffc1a583d887d3418c2648639215e06142308738815b12cc05683e899cb016c1b983568f9f0e343e74cd595ba124c4a54cd1836a05440bb8aed2269333621e83270c4e11fa663c63b08ad32fe1fa842e996f037c1fa4cb1811e15aa657c615212d328e25a90fe99430ca4193841901be0fba64ec647096532560b5847e9927408c7d085d9204932167328e91055e39b23c3cd99190a1e1c77e82251b5d220e0c2887d85fa198c43dc4690335050e1fb8c75028621ec1fd840510f921ee44183ff10f5050e19283290285323e192832701220e0a642cd991b7e3c341098f4a98eb0c94193924898e3462c82391428eef078c165477381a60e741f747718696122c196812322ea1dcc3b887690eed313625a844e9853156c8f24c27890a43a25fdcbfb000a2b8418e81bf11b12fee6148005099631345fd8949184e2b3a626c4cf15a9311e04a8569048d30a60028c28986b1bac3f88664985313445194c27a2d2271260bcad514662fee17e8ac695c303b40028ac8947301f491048438b86170428447638b1a1422352c0532571125e0e8876281db125c51c80ed186a305c645884304ee1a92421c27104fa09dc63a8c9518e215dc29992b5086310c438347a58f4a4b4a076c8431472125c18380ed0402311a076c30701da080468340ed860e132c26880ed01de072a076c307000a132c23b84d101da07240ba82c915c103b6183847308ea132c23b84d1184e4b7c0028bfb15120b240768247047e33b460e827b0cb235846ae85d9257d210e51c830710852b8645b8a8904ee08fa51cc005099e13446148a3905ee2b82614c2fb05f228d214fc605053d308635787069083210489a4c1d899e132c604c5650d212b962918c08892f31345728496981308f401f81f495cb0c1c10049c78c02229611d88a4892f125c6148c210612307224bc30715420c1c0028d4315ca4b6400282ad0996134432c81c902b6125c5fd8c09190a4b4c016804d191e1bd224bcd5d099613440e484a1092e03d40478d59079a058c1d989c695cb13342508475099e132c24b86910c6217fc2fc85f31ab20f346ae8d6107660f545724c8f8d6201ca642c4cb08ee13440e4817505922a846584c7980ea314e35886f4989b31e418384cf09a231fc1848305191528ae12b8255187a28ac1054c4984fe14fc2e84c0584aa009a600c53f04152fee6838d33045e30225f8c38d0c6a115a45bc8b717e2328c1148bfa97e308bc1118bf0916f33fc65582251801001645b8c0500090a6e38e829a980b08346828d2f046208bc10b8d4d180a229466846a58d4a31e261ec5010412009a615c283184b14ec1054bf584160a0a5edc05900aa0a0a45bc2eb116e2a8655084cf09a22f2e5228b3d17430bf458e48b785d6133c2688305116d2a965528cff194608446634aa5954a32741118ccc954b085c1078caa945f145485648d1a1760a7245bc2ef05d60014239847508ee125c45b8cb104b609841648d0719da35746998d63220e309c118822f25a2144c6ad8c09215a4aac6ab48b7800a08346838227041e08946ad8cd51812229629d881b80b2082a395c57304a11bde82591708d4b31c410b8c7e875f0ebc6638bfb0426328a1d7c3af041e08645f843af97ea089464e40ed815603b2146c04d00e500161d78005051a098c0f186f71a850ebe00288b706323212146c28d116e00141d782ad0e561a946518d0725d24b4a352c307055a206c18c86a490372e8465846a5863a31b4138826b04e64b4c61a8c710d4a3252395c28d000a22dc12e8d4304e209ac139831918f230d46498c71192a014c61545ef903644d4452428d851a1344514872b051a17ba395c28d15191bde2688a8d145217be26782fd15390a3617a8255000a22dc0f1831d01da0a3465740ed899a1344136823f01de03b2146c2ad075e4b4c37787110dea1ae4379872b0066001445b831d03c609a412a83070bde09bc4688247051a0a2c67f8d151a1e1bdc96b8aa48def343c29685d30b52168c2fe86f7145e0d640208342954b027426684cb09a202ec1d181c7012603d468685db17960f545ed428d987a312462685dd0519234615692d30dde1c4437a86b10d7200cc11d85f9154a23441458c3c91a3132c26888d1038d2a9611d847702ea04b40998c390595234604e84cd099603ec14580bb17f60e8c0268075119b0d6421745ef848217bc14348b7919a2a8445b46a58d4a4b9a466c8d1154a233400283af055a132c268826304aa309496c8c53039130e61028c392529314e23b808f02ea08fc0878133040a0aac61cc507004d30966368c791743361c9694ab1890e2e82552c005119a0b2a550c4d115422a8e17d82f914852a8626784d1165a0bdc52a4a9fa4b602da517cca31a1a343c685835d258d28ae00f8508928b18d487148d1953e132c55584cf156213445169183137123360f18719116f0014421c4cf09a20c146a14719899e134451584cf09a21c6451682fd15611c6626784d1108500161d784cf09a20bac177800503c6096c13088d10e322a34421c2f705f228ba38cc2011a0e08046768d5d25a2027c2b992bc8403133c2688304800b001410082eb075e328c38c8cb104fa09c465f92d519411c661008ca3116e) (ReplayFast.packedGroup 6 0x1340158074a75b451446b4fbb842e1b2a799cfbb1e660abc7ee537f8c6a0bec0be90f3061e11a49bf43dd8ed2434c1ee53ab85f618d4332903b0da14ea66f593a4a74f1b5c9d2d0f9213b046446b41f98586096c84e82a9004207e29d1c09d01753c967828f2504363bda733ce6705723caa2a0c54124214e8609087a8a73f48043e251fd898a47f29cec10d0275470606d80fa87bb0f7c1ee846523814e6e3f38797225e1e346f5878b21a61cbc244863b05f2060c33282e525420c3c0c882d9257d355e06e8d57037a126c24f83ef273311ec0d5536b8b8a4daa9cbc151037206c284ec017002a096c84e47b98a2a0ed43dc5159a2b2061c668539588b2421a9c9c1230f514e460c282f70339067e17d819ea71f157c2ac910e833f434c831819ea71b2e0c2dd8b7ea7170b546f04d4da2a235326abc1bd1aad4e26240844a8acf10ac2b352bd877a4af2929c48324a51ee601a87b89873043c61c4841811e2102943c155250d485624192148ee30ff43b85387872e1632923d24709b121f60c290d320c618ec43e538585f616ec333538385f62da20cfc19d033e124c23153818806136a9bfd1670e75199e83190d30cca199c249887aa6fb19949bdc5b726d533ee2a48cfaa6f3099c95d8262995f120465753778f16136a872d0e509b54dd61038244a6e70ca419283cea6b718d432742a7888210fc153525b8b9e4daa30bd30f0c2d2ed61ca925a97474d6c5da8ba2a6b7102c9ad53719852091a9b7d28101f5356e20b8d5a92a7151c4a947178e2e0a3a9b6c399016548ae21e922a91f723e420588fa8107020c0ba536b81be104c9b4c39507e14d9e2d7865ca6cb18e49b1c4d926c337bc327535f888210fc1554411872a104289fc4cd227d4d7619e844e81d3039407451d187fe47449544bb588162ed2904d209107d4d6e2018b9ea3cb10248f25359829e04b40b853578b7627ea9aac2bf031d4d4e091844aa6a3048c561534f8b5e0bbc963534d85de4b3a5dac3ff17694d2e2928346a69342fc99ad33506194d1e0879345808605029a1c6e3061d4d0613a8600a67f0a3c850d0a103f94cf608c90f8a3b70d2c952878b0ed2476a99dc4bf0b5e4c1299cc2fb13d1012609a8048a27744ec883533781ee040406183f707b54cd639e8deb22bd4cce91289e8a2a30bec8a84fb59f6a17aa998c6e306194cbe0be8de8a32b049c8ca532d8bbe3b4a995c1ed04c54ca610c8c30a64f0c247615325a0c642ba6adc34f1ab54c8e2108100a64316a4134531fa6364422030c061226d0da61a583f906d1017e02f820aa63b149487f531b82322b0a98cc59716614c5e0ae836c97871b3c8b1456788f2159c5e1522388560e1a811d2332499018623d902280bb018402e4b93a4461e2a5c3c14712d52e165c28b93170d4c5601380d101ed45ce0c79173061d4c4e046813302f14c462128d7ea61f1e043e3530d852a0b8a985c18511054c2621383ca8d47041c3515307884e03f2971c105020e4b8a982c39508260f32351c6a30e414b7e96f83b680930ce43eb928f009143ce879819aa3eb0fe48fa52e3a4f242ba6d1c6fd25c5194e1ca84131b46194a981c40f09c54c062148d7ea3a347443c752a386960ffc95143e387c611fa85dc29d2176094297fc2f716554bf61448312a5f70bdc57a4b0985ee2c2297bc525067d162e37e86b68743162c1d0514d85ee453297ac24905c94bce84182688d2b0c9c34a52eb8d6a1ab25c9c32d17254ba62e28600a5bf0cac65152dd883235fa96cc125195d4b5e31a863917054b561c68d62a5a70bec5b746f9892e013c37c5041882e41025e1c093070d2e5e1c687690e72117485c4b7d97862df417d8b9697870bdc17e8bc2a417482c8734feb8a82082a7f0c4f51fd5327628385050652327279acf351fc1478e02391e2a5a30d0419f90830082148412351b5882e46d2174c1d303aa0ba2967c1e305a14a5e94b82caa5970dec3eb8342a5932c9c17e8b6e99db078c13147e199da1f82963c1e304d1464e1bc9192a57b14942bf85b0a577149c0fb52b98b0216c27f5c4fd0b6137367f58f27045a37327f8cf851fd617747f8529589f2140c2d840d981a60362942c58f04cd497620d83f0a4b70d541fa52498a5a1e6a074c0e9004d491e6f790e6a4471cbc172459d8b3a1422910c069205d47961fd8bb4a39b219c013504f880a0cb482784d6a35b4ac492e85b09207101448151818fae05c28abc1472295454617b8b2c9a9b2a8c6a68a62a29b499c874d151061d434676c84e11fed42b61448a88a127424c768509789c2402a849c4e11fa907e612c84f703f1407e193843d08fd3ef609791569d373ef474d82b9203d42062388170822f053c08b4c3d987a082a812c41b2369353617b8d4ca0470e1c1c18521068d242e20483fd121539b639882e29ac710d436246a79042009a03cc6a70bd501de03b800100f11dbe072876e906720cc0134d6185ee23926aec2f913d1356e06f85cf07e5355e20c84e29a9b0be452a4d4384364aea699c61521252f262018bc89a5f0acc8684439857e4b2a084c43902110e4e19183928d3b0c8c34e4d1582fa4202666c4cf1999343e0a8914c9a1b015c96441dd890a47320e7c1cf03b91e2601a87889a1712048d64d09852a0b9c124826705860992683c129248d341631a82fb21c5)) (q (ReplayFast.packedGroup 6 0x124e3ba84932341503605a896913ca046409188d716c950260c187dd031d4906175831c831b048c0c6513d8c4e1f3288cc67f16e5421e3478b389a0b131c21a81830d3618ec9204339a28a441a0ccc4bd0965034e1b38b46816b034c0cc8307067202d43484b0382fa341205ac0b522322d9205ac0d316e60ce45b886350332279405a8b031296185422c908705f22ca288cc19901a62dcc19c8b7113ca02d45818b2905f24e9c9d4872f0e7a4fb418682b1056643e489e8db2867323c44f28199016a2c0c0698b730d0e2dac19c81b514a20bec0be8d0716ca448c08c9118953350240cd433993ca06643438b6b01a62dcc05a8b030672294417d87351a0e0c345b282d322462a6408c808f158605dc36b814520c6484a19cc9e503321a1c5b580d316e62ca40c182f90c760ce408c818f190f1b5c6f590d30f1a198c22c84d8816b23c443391590332034c5b9941516d65034478841916ba10a45a392b316a607044f28b290c760be4183886510c629441828c870169506e3438b6aa82b23c459480d316e650341fb84db0f16219c43e9414a8330bbc166540da81a23c2a0bc5b70cc91ca6383872905b95036433940d282b4564528540d93ca50345b580d316e6504e8c18b28a81b219c47881c127f603f4080808725014c6e0be82fb03221b5c83190d3242611a48d351678dae18748b34199967206643478b6a8333066459c940d1bd64c6c5945411811a05d2a06c8f1037e1e3426c84db090e0fdc5a3809101fd4c6e0698b7313ca43e48c18119208a29420cccb3911e25044061940d09b627940be81bf0f161e348318deb0332051498d8172a8230fdca088b4707fe037c5ae5411837e219c048913702f211ec0a78383008a4a02a06c0db14a14f1692b856a867305440da8aed10ce0ce489a8187281a06aa19cc1b502f1034e4f2867f16d6034c433833907ee136c3c68deb11e206d459490f9023205e48bcc151036a4f1219ccb29067227940c1867f16d6130c06981510c72189c8bc94130f161e346f590b1249a43e432781190b1e441c5b284350e720e2c1d69410a827136426d9033090e2d945a3843b219a2d741fd941311e145e60698151093e23c40da917881a7034c33f8b6a81a71a040695411879a2d4a069ca511672034c9f99410a8271a545a95411823227948e6c17d2233063c36b8deb20c61e34a04921281a7034c19cc67716e1034e59c8a5101a64fcc43189e5167205f4819878d1bd6063c09381910f16418c0ce809d10ca0474909814d0d261c9434c86bf0d6e05143cb912f061e437c3c7904b09022b7406488f102b60b740ba822f012202ec5a3832d06d1034e59c8a5111e24fcc5b2911920c61e2c26c84db090e0fdc5a3869501222d4c8f3817501f60fec1c18153029e2d7419c80d3239944664f2817d0dc60c340ad886510c6484c0ce814508b6052c0a684d902ea1e340478deb1532063c0c882d30062027488c812aa81f023c0ba540d81b623c285ac05700b642d2a05c18505ee447aa04c45b09b1501e0c2911e83bb1e342a981dca80b12fc2d791eea8070b1c851540188fe0ddc0bb53cb8a6615dc9e55099a132080a72bce571caa0d8c6c44d7d805e35f29ffc51f0b614ff618180eb0cea12b425883f508f606ca845c2b3211530266048630a7f7053c096817282bf057c26c50dda1ba1f9a9fcc2af1f994fde1db85d506cd4fd63388282a7e70bdc59453f186c602e2966c573259a1d127d6c2fb02fa18d485f8ef988d237a2743c229043a3be2579caf31d0d3c567d682b3057a3c527d6cf1f056e3eb2579caf31fb94c960be8add22d6116c99286d6a1170b7484593d6a1731da486990b908ca1982981c4b726054fbe20484da9bdf37bc26b48838c76061417e88829bdb04846f653ed8c7240e23d6c7ad061d481e22c9206a61f0b549878618a7d71fac33152e382321c8e14a82ce849f18e417b81851a2a363c441887d25c60ae49eb86050fb21c8c9ad824f0a2618629f4c40f26d1482e13382c904c947d616992fca37f18e4905476b87ba1e2a39ac73b0f5a1b8c869810588b246fa05ac2f7071a05f42648739092a1b1436b86eb0e6a1dac0c890f9272242bc17291f5006202d408280c509ce4f9e350870aa7cb11c40ba51d1890e0d2c8e853e387f6135c8fe878aa1db06b487681b2a64f3b649938ed08ec710f421f84a709521d8a72ece5d1dca0afc76853e1a71e19d29efc52106894be62b992f88e9b0de419f4331888a0cc43a686189913322c644847e9d7b3b641708ebc84a715cc12953dd8a76018a9edc5a90795018e0f9820b00c611fa75bc25d15c93ab67568ec3041e3ada9ecc10702554f5e302829ca7ab146c160803703bd314e0178c5300e94f4e05184e701921b0438553d1802a09540fa53cf8a22077a9e6c21103bd4f2e101800704a14f2617d87a8a78f05440bb93c599a203c49e1c187035546f62cb86350c461f6c3b54d578832355a34ac09109760cd43da842100920e0c09791bd0d294f061cd83f4a77f04340c55067890218548334c5398a6073a9dec78d09b54eee0df809102f1417e0de905ea5e342a436a92f109d60a720f8d2bb04ce07c29dcc7e321fa4b6a9dbc03f276b148c0fb53b3888210ec0a0526b82a206dc9355181826a4602937c15124dd4ec60a88aed035603fc0c39134a75f) (ReplayFast.packedGroup 6 0x19e60a1824f10aa131433c881325b21ff44088183086a1fcc0de910d0d0e203c40b838d0c72507a33cc14310aa19e44304835836a50d233cc8850d0e21bc434942310a64acc3fc4143906a00640128023003e050c419442385f20c7a0a1c855106a21fc4438325244a21bc6668145215e418c3c590330286136c95686790845221e31c888712220bdc0c290e310dd244600c80250046007c4194887999a051400c80250046007c419863905ee06146f490af0dca418c39890b10f16440417182e50c9e439c81984db0c0a0acc2b9851307f61864863859890ff093c4014835849e20d44428802906f0fec8fe9376906b093c43f88030c7213440a8901f106a20dc3c5483589a2054480f8639206620d436b8837a1a620da41ad43f064a20d487c487f910e21a20a1c855255221fc26d83f70806050c6478910910f093c40184d102a2407c30e8325255a21bc42d863b05f2492c819488582a233320a1c85507fe0fdc0a18c7510fd093ea20824f10a920b617c846316ca1b12414c42b18e9108e2018886863f18ec2dd8664849f056c18f819705ee43d437587f1287e2d1c8b4824f112a221431d84cb106e493a127cb471052093c96c8888863f50fc2118183063e225431d882d110a12245ae87e705aa1e346f590f90322046c4474895864a22249568894911f1e2c869872f03060be417182e50cca198c04f85770c3e42ea442c32511090c7e18f886f0c76131434d86d7086a060c39c838f1bd61cf436d877521a61cbc24282f90cca0ba4331830d0b7a187c30bc2d50c2d108e211882d064a48d441ac7d310b520b696c885a884700640128023003e1a9c00c815b004a110c09e8639190a10d428385050c92191c26281830d36048c36b8deb0dc2434c39c878d0fca0e343f3864f0b1e20b491a8639106e13443248325065210f4429886f096e0f1c17c8665193a108c2db8834906f187443782f90cc520d6a1e81a301a621bc2dd8e60905b20b441a883701da12dc8a74885911e4ab44424829830a0bdc88f90f50dca37ac19288290d3643e43e98884a883510433f943f024648d2a20d44110b54bf616c92fca8830c94229867f023248d600c80250046007c43092350d4d50fe00c80250046007c35352d9864a328a87bd0f722c5321624292d8856b399464282b1056a3caaa1ec4cb203d4ede11e93b695bb120c56e543b8952128c23f45a3a51e4ed22cec5a30b394ee635c86c10176000406347cf86960cb43e75177a77248a21edc34b065a0e341b4917707b550e609b8172a71318549c4543789b211648d347a183a214cc3d0527da4fa07daa1ac15123d150ce25f913ea86316ec85c476b880616ec3b5521586964852a17c2111f0550b631d930a8c2f4d4c43185190c2d4cbe16a932ea85745148845429826e114aa13c1372211509626c845b215d508e1fe85970c6a4d6c2dd9421a1721f62a0fd25f24cd50763ec9266a837054406d81aaa7d747543ec48f18d1623c26f3d25f0c9d15066f385409f0305f46134da182fa2b0c6d0819a95e32bc49f64f4d9eb23bdc15b8f4c9ea74fac7c08f53041e3c8a9f5d3eb1e16085c77d53eb8422088c7a452f18d9e05826cdcdb51b52083c6cd524f803e00940ac901ea4573d541138f42a4333a1c6d5514f804600940c5922aa23305f40a3914ea2070acc9eb461b8c92186a051c1d30146013434950ef820e4bc284cc52f00a6426214fc107053d421e222879f0f11262e1da8445131540f638d870696e70b549274b7182fa4d0a5b5c6b90175199e17d866696cb118422f903c88c71fac372863b08c642ba5aec2f925412d4e90c81ce968f048c17b87a89673464423f4b2985f621f48774a51811e03da4f2c63b0cc91dae3b592da92d305f4879830f08d21cec39e90d31bd6457c3314863824645d2069c8630232034c4f280b512d2048c8918b6491e31a1c069486381a6506c4318b2890cf0bd4876486585f645a2431c0b512d248d44f2417f897e440a069c8f1016a25a44f2886510c62dc40698b65024612144338b6b09b21e2c3c6878f0ed237ac2a990b1222a457c561818f032a45d4327849102fe060401a832b0b1e0ed45a983cb082610845ae8b4724e2052434c86bf018d0526026814902c1219e84380d316ca2ce425b8b530cfe2dcc05a896913ca048c47893c914a2355c4334b3991e21a3c59c93eb037a44629f5c9e511e202d44b480d316ca19fc271910d16e610645a9886796ba0e346828b2881a7034c4788867038606f459c911994a24fac88c540d85aa453a9f5c9e5016a25a4a0693c890cf034c5b8868f0cfe2ce45b988f1221a2d4c6bf841916ba0e3431a84c713ca219c22f8b2903061ce49d348678c6a12d447880b512d22794433941514a2504c59482f527524faaa0ac14702fa0bec81e541381b61b643eb80f681a72dc45b580d328294fce0dd831c81a702d44b4848909b21e3c825878d216237ac3c584c328262dcc3408b3927e6294431386310606034a885c119052a078c16740d38a8e12ec5a9849d0936279447886750b6e2ca40c18639249a193c1d983b5075a2e5c39c8b5d08ba442c06953f3816a25a44f293f322d1504e4f2849f283a2ce4a0f941314a1507e5ea88f0a83b02d44b489e527362ca2a0ac0b512d227945b5848909b21e346f58b290e8643e28d0c4b121d9)))) (q (q (q (ReplayFast.packedGroup 6 0x4f34014802d006e2fdc62b8de918e500066fd821108761b2c36a86ed000246341018cf309ca4f3401d802d19de4aac5fb4001842210ec000804f279a4f3c5fb851d19e64aac6774dfb855a0abc1538ce68d970844365821109d64d7c673829d001207f26f4c43b0882372e0b7813c9b9331840ae8c069b6b317c0ae8c029b5f2fcc0ae8c5497f331640ae8bf89b5b0af49fc43e7899a11b41f384b29b53129c1f64af386223724332443995e610e473482bd1d31366e1ac9216986315dc618909104a13646087813c9afb4d8426b473585f61cd2638c03b18e10a36015828c90ef120443b4a51837e2942431c48510c50cce28e83329a1f0974867429f85720a7a650c0691af9327624293528743328405a40b181620e8219dc4bb06751f0e34687c2972f13145cb4c8f887a32725d0c2fb17410cce01d833298eb06149a14c718a3a49cc0e74c198432085c6cd4b6589764d725aecb5d16ca3c2c10d8f3c96cb08541078fa096bb3d8c7a482271df50cc628c833096872d0c5ae903f046208bc6d74b5d968636a47a182331ea92d0e5a18b5d0432086c6e54b5d968636d41108f829687085c10f821d1b7d252e5a1894b1e4a085c10f8f0c96872d0c915822304563d2a5a1cef71de608c477e494b841e0854a17490d87f62432449cfc51d3e0ac47f448919ba236441588dc483d307a4167488f9bfa37fc1598dfa91133b2444485d90bba3bb2444cec70baa3b1242dc05321420a2a42cc6fd03f9215e0298c1903b1215635e86b280db0d641ab40518cfe2d8c3408b35164a2784008c051002223b2028c7e70f16418c87a8a4d0f1a37ac8a18183032243e408d806d16d219dc0288b6688d7173c9fe401192ca21545b4818310ae216442d8a4d05ee1b8c186846b0f161e348318deb215e4e4487c8191028a052c0a6809d023200c400886c902560b4ca078a9488d7136c235891090b721543fe8b6890ab216c31d82f9230629348ac883515fe2a54169918916b9014656688ed01b6014459a8301037649bc4f0896501fa0fdc638924115fd014647680db10b601443a090fd09b613641fb848912ca06d49d8405191da036c42d805116d20be4186885515fe0b544b281b5278e4ec242ac8ed00a22da417c863910b645644b289e103061f9c9cd878b0f1a1fa63978deb21621b661728607a4ce19e2028cacd13c20c0c3fd89650fce1e348588681166a1e5c89780db206e244406d926700a22d3c444839904aa4132246c3cf079a10cc1bd817488d7100c20488ed16b2496c5a743d78b9e054418180eb27fa06cc23c91a480a30fdc26d81830f1a37ac0c890f9216231c408d805116b2104c5a7926716ce2244036c63b111d01461fb84db0f1a37ac87c811b18e2060c0c8803107ee136c3c590d308462da43c690b112960fdc26d878b20c643d452690d308462da418180db15fe12243b4872f0f1e215c42c83a308421b645a180f708d6224c0369271013a02ec35b869900a201346db88551ba501b61eb83911b0a02ec03687e888d70d2c26183d907be123c24680a5071e4ee405d870b0e421adc128869905ce014414e860708d5252e5a792670cee2d9a449c1b512ca27840dd8b35037a2d8c1fb918b0f1a37ac87c811b0306064415690b10f161cbc56682ef16ce18e4447864f16d2224c488c67d01a5224e87385130c72060c933867905ce181484693d6912319dc5b446d981ea2c9442d917912ca01a42098b5908422d0c1a5842516c6121c1fb918b0f161e3c869904b06da152454a80890db20bd4181831f16d1222642d80fd01f606ec93f8b3525fa2a52443c5a9084e140430092ab01f5220604e80c51b5906de0db91dc90ff12044a5487983c608fa43bc123235d1fee0a887fa833b05f40ce486f812205d242ac309205d02d605a884a90a715248b84837864a20ce25d90fe905b100c872482985fa0672412c6df21f1206625e832521fd205e17a92408ffb06d40a887fc902b06d40a89136901f48cc34d480da1f21b843f290e68ffb0c0c93647fb836a49b23fcc40325b61e3c825878d0eb6121c1a5838d065a4fdc8ed475d8c7220da282c639098a0e34a0f4501884e4f6a1ffc1bd26210f76240904e816b0f743ae88550a0202d440c87fb112220ac0c183ff23161e346f5818f064a0464091845311110ffe1ff8403110220a444940b58d0202d215ac2b51cca0acc15b8e66816b0f7405a880d0eba21e441287e70f1a37ac19290f90232048c22988768a0302d442887fd102e205432f88550a0a140434685d10ff2006428280250046007c407891103761a9c06980db08060a14638825924822112407c019004a008c00f880e902f20543ae886105fa501a40ac3dd1005204e78a8f32901f0c0441943dd816a21441ee880e90234444909480f8d1a034a1eec7fd07ba1e2c9c0885487bb1d741ee88608ffb1d7443043dd90aa02d442884030ffa434c18f85bb05fa0f740618019004a008c00f926b10651ff605a88510d0221ba3f9c3011a1d1d7605a868f10a1050e0de910c816b02d40a1868710d102d60a180b5122221540128023031619fc31c864909960614262843d193a21bc25b882d071a214a33cc639249a43e43278031013e093e05d90850e55050e0a18860816b050c12786790fe602d4430446188c21d7205ac68b01691fce409868b1029) (ReplayFast.packedGroup 6 0x41c632850d24910a7e04f82ad053e14fc97787070e3a317408393d71a790f4630283210a321a843cd852b07a116fe6a082791aa514fe12682e11a6209e469d44f189e2094214fcca9049a0b8404f846f199634c414f872b25de34e469d831589ca18c214fcd2d013e1c1c385870d0dfa1b043c28c7d062a0a7c182865f0ce234ec2bb8533265216fc5ff85dd0bb234dc69c826115c90a7e0cb81a91882014c063424d813e093462e829f1a790a6625584a7087a110429f827b041602cc8ec424d813e0ab42e0824d0531170604f85c1049a31ac30282ad1a5e345c62a827918c117062e08c69013e35cc14fc29f049b1a7c384824c8c3700cc11181d88b83027c97787070b821c7415690c918d5170604f92ef0e0e1c7415682988adb148c2e0806b0ada078c30d90c31a05186e67e843b08e205d462c8bf9088a25922b6c06b0b82148c2b6861b03ea2a2400980430d9611145f58c5d043a309462a46cb88762b3230dc2611a0515b62e0806b09320cac25383cf087611c42b6817518b233f46888bf9131515b62e0806b2416148c23881f5008605d41278c590863126419584a7079e10ec222894f15ce05741da8d38849f126419584a7079e10ec60786cb17d501ae2e0832b0a46129c21d849900d60f3c218824f181e0ed42b681f515ce010c2228bea8adb303c1da8001013e099c90582c317d61e7c5fe424f800210ec238856d04ce482c16181750c3608bc1278c67088a05744a1424f806a027c127461b813e34e462e8d19076a1e7a2b6c4990656129c1e7843b03ea2a24021822f18ba1b2c69c443180d6000401a809f086234e4127c3b5049d10c629185c100d6078c218843b08e215b408c844502ba05d44a7456d8002148c11c81e30862083428c8321087e10f43a385350a1215b430d8c552186333a30dc04f256a2164383443189320cac25383cf0876303c1da8ae7088a2fac8618c0280d700042e085190642027c21d847109ca01ac106823903c6186c3a38119088a05d44a7815d1b5e3044299843125dd1d1e11c820d0002027c3a382c918d22fac6188c548e8f08e41068001013e354c2bb92ef0e1a1d1c5f58bf3058e1e843028bfc8e8f027c6188cce8c372ffc69d8c31199501ae27280010b8201ac30d8d2d0b821394000806b0c361d1c6018a89006a027c6a98bf725de30c41d88707199e3524357853b07a21bcc1ac80748e8f08bc601461b8592098462e8beb045e2a22035c0350642027c21d8471023211140ba861b058609844a78a8900d608bc16c921b17d901ae0e98bff1a3234ec035810727ce4bba30dc11908e205d421d8d2d180636d411789428b831464000809f055a08f42e08ba909ca306c222874707460ec46a98d4925de0dfc2fd86f30e0e3f843e4861a8e8f027c862874720f64bbc6a94c1b9752170428c832118360ec411e8001013e074c62b857725de1c1c62f8d49058e0dfc68e86f30c0a14ac3cd4c7384ee02ca62bc4e51aa5306e5d48ae50b8208f401a8001013e2fde27285190642148c0e9843f087a317c6a982c70aee347412886050e0e1d2c3cd832f0a560d642ce856a975317041338ae48b8308f4572832b094e10ec24c82c90586098417583cf114a170468c8d2518b6332467c83b5088a085c55945c1914a126419584a7079e08f42e0844518ba316463383b518aa085c54945c189320cac25383cf047a000404f843b0b822acc5d4879f18b2319c1448a2e8b8308f421d83b1076a34446b58d3906fe170466e82171529170611e8523087e10f429d85090ad617043b1479fa18a1d1c3cf907b0e5634e2000c43b0002327c6758bf703be2b949db92ab04c20b241618cef183633d467b8ce918ae421c6734bf799d2077c5fb8001193e33ac6628c5702ba11c40ba8ce3045e129c21f843d087612642918c1b18e608e429d89430a1233dc2228cef23c641fc83783790b420f32662c43b0882010c164814098e73314027802b19c608bc0ae80730d5631cc1538ce7056243ba639cce3045e33ac0008c9f055a0b0c8778ce698e305744a44c3b8746478a4abc12312f1251e10b8a8e927f10ec22093448f970d6483f46f38a3e17ec2b544e58a6a1392365c445076a2b9a000c00119d11b263028107053900060008cea89cb10fc21e851f243d04ae2f3828e806f057403b400b809a01d2000cce3044600dc6fd8001198a10ec60d803303b21bb437a86d50d721ac40ef84e517ee1b2c1ac800b19de14849ef833f008a0e8c62b80bb02ba001c039400b806637ec0ec86f50d621ae437987cb0d921bb436a80370a3a002c0ae8073000e002405d832d0255002e62b82c519ee339c3028619065a02ec00593d68d9701dc03a815d0012315c1628cf727ae339a272c53b1836075c21f843d087608ec9558a8919de099428f859d0ad60d641bf8c71076233c201bc03717ee000466288a503bd00de01b8c571bf60004662843f087a10ec2388069045205740ba893f12ae33dc9ea84450dea33bc35881df0a76148428484e500ee251c1ac85a125a113960eb8265128d077e2378630806f37ec21d813f02b611c42208141007a05dc5fb8229008a33bc28e8c1b0066077c37a86b10d720a3461d843b00e601dc003835f017633c41968036807710ec220803d1b9500de07988ec8003000428d8cf68003000437d86ef1bf6)) (q (ReplayFast.packedGroup 6 0x35141da8ab3088a35520f0c203062a012c0e981e084171ecc38b41e19a9e300c62f8d531a8a00ac28a83b503c21ebc3d8874b0d5e1ae43c480bb0182001c09180728407148c0078001053e0974101855703ea005486a4203801e000477783a31a1e0a7c29d8eb70096074c21d8659199e300c62f8d531aaa00ac994804f0df61c043a486b1218a080a025c04b041e085c654804b0436086410b800f00022ffc696825b15ca34da025c20b0096129c21d8499049a093c8f1907f062a0f3466d837b04662fca127c04b049a337462a81d319be335c28a83b503c21ebc3a590c519c10936105820d001e00042c0825d0a4e07d400a82588417012c64d8223199507862ec856f076a1662025c1d3001e000402581e10416093c1268223044a22945ff424d8a760934136843b197a30dc18b87b1197617642b7825f19664aac5f7822f1951097e12f83218a2a1662126c43f087a093218bc09d00621ae418b8cb30176097e1d183b1076a32d465d85fb0b02097c38143178d821ae404e843b255614845f7804d01920f5405d8cb507461d32127c1e1049e088c1138d36849f32e41188ca884170784105853b195a089c6a5420b83c208341058059195a089460141e1841a078440d800f0002078414f820d062e300c609825b20de093c6054317801e00040f0829f00960834238822f1a5a096c8378d3d02ea10c469a4315894e10ec24c91e320fe0de41e6429f887e10f42c085270a11078629d81e1045e08cc69b41e18a760784606823117fd078627a820d001e000421e8441007e016460281f480970ab400780010096074c10681e117d608bc62e41e1895612a4253843d088211bc2388499007e0164013826d04d609549e8867503663184837852701460f3c56c8a3705fa2ba2025c43f087a10ec0258c51044e08946328beb04da14ec9558c3318c6027428e81e10dea1ae405d80a3049b16048b241d3801e000413a81d283af086c61641d383ae012c0e982ad053e09320e8c05303a242a434984ed25c90a7e6548c41041e215a126c1d3001e00041378cca840701d43e58d4483d7086c2c58c2c83af003c000858703ae074c156843f18ba34dc69681f904ea09bc68c8d3d1882332c083821b185a41e49eb41d7887e10f429a85230a11074e035800f0002074c12d826f04e6075c669830915920c6c63741d7801e00042c3806b03a6096c21f846f087a085c54481eb0a1214d431841d3801e0004137806b001e00042c3843f087a074c28481eb03de148c0eb8a8883a7003c0008273001e000413a85350a5613d403584ab087e10f423881b303a6078c8758c171a81074e0eb800f00022a240f68ccf151210f422081d304aa1a5a0ebc2170462336a0e9c20321521c3c6e18d408147319c1da8c6280d74d7c167400fa6be003a025c0330062314201bc7830e2d003e025800f18b63474018809f049200dc65281d30dea1ae405b80310492027c01b8ca503a61bd435c843b08da01ac0518d2101760e8c1d98d2526964bdc02084e5070d074e156861b1a31028e0358249013e00dc15685f70146074c2bd852525620bbc2da41d3994a4b3469240a3994a00c404f83a3078234943a28b6b0de901ae124809f006e329401882ad1a3e14740f086ed0dea1d3c3588d29064231ec018843b088a43141d888ed1a4203d40798bfd187e0894051811b051900de2378d191a5200dc68f856d0c6100de018843b23c641fc1d1835901761adc38d86af00d62ff4117803680d70d6421d92ab06f6348c69082310bce1542025c00f013e074c126806b0586349c664804b1a3101ae12681d3013e092421d8ccf1aa63554696821703ae30c46a58c0300d64aac6a242999a7a111469a424d83a60ab4007935f013e349c6648ca525de083c3d2404ba5de14cc02541d3801e4d7c0e941d78a1a354c69692ef207a075a0e9c09f04920ab46938d1d25de1c1c378871b1a32186c6528d29049a348c296850d03a50936694853b0472148c03587631a3e098483741d78a5a074e118854a801f003c0eb8722809742447dd400f8e460934170800f062a16fc14f800f062a093417082ad07a20c5c04f824903a60a64025805904f231846038dc90062041c117828d0d5641ec2788692862f0b8404f8c691abe35cc083831704a2235438343178ae635bc130831715750f460078315049a0b841e8827b04ee357a1e8c2e1189609e46224315853e003c1568315042e0f4427584e90d3e4f5c004810703fa319c37d908f1a2513a637f87091f7613a495a44eb87a20ab46358d71020e344c383871d0dfa0a742758fba87a30a54166826103be13945728c6927ca31c4608431588de337c67083d1062a33721e8c2490876144c1e885e50bc6336466d806b19ae0de483f43d1813e1cac38687b30ae610ec29f400f853e027c15692ef0e0e1c7437e800f07a231543648ce08a7f28bc2cc8c3b19ad0f4610b90d6801f027c977870b0b6e0934170800f03de07b41e8853b03bd0f4604f824903a612ac253843f087a10ec22085090ec61684130934b18be35046a28031020e0c84350804b18e6009a007c00f013e4bbc38587070aee0924544906f046208bc1e88ae5181615b460943d1813e074c6328d650062041c1e88d6c801f083411c809f25de1c1c2bb81d3001e35b42ee92be801f1c743029103001e) (ReplayFast.packedGroup 6 0x1d3c07d453da57600fc559441592962d0c01f92ba882325348bd894f0a7a2aec20880dd083603ea208c1bb0e9e4edc13485c501ba2a245649161276e21fc20d8d5708224a0c1f8841519fe0bd424d87d7087228bc5604abb8aca14f620d92e889e314f4278891a956b10149524317862e2a3a559c0dd01f528be186874121fa437c26d8b11080a2c4a4a7c94f0d0a0bc24c5ce771f120ae47b8494f837625362e280dd08360fc43ca84af2731250e600827e90ff0ca443f49278936127c059422186c6088202fc2390a76017a1f6c32706520fb405a48d5a592293a43fc32710ae02d2421c5c5016a210a43dc4c525a9216615f8eb4833310ec0cc485788360fba412d3b319291f8600e801302811f2e8f890528f931e0c9df47b181ba49723d7c0eb01691e963d28e711ed60ae47b347a58f4a39cc1588f688f4b0afc1598e6e8f4306fc45e479f9f7e3f8c15990208f130bf49c94785822a062a3c1c0151d011d8e1598ca48e9f05bc01e813a8e9b4e74259474980be0a023a3cf7f1f360acc7b94745871a48fa391c5d111111c7625b84e28e3704dc0bc4703a23a1c0c7688ecd0e2f0acc7724709897e4d9a381ce5d008640ac27c81f68dff3f4479682bd1ffd1bee2778a9a8df306fc04381788107054c04146d5884216bc1e546cb8a26429a105c2fb234e187c310845f0c6a131c0be8d1504164c6c37290b10d8a4d6c2b886c98a260eb4853420b82fa082a363d04502321a0a277c4ef14511a8e93384092405153e1d6867889df13bc4da8a97151a233c3408a9c89df153c4da8a97151a2a3c0be863905ee489454e861b22d219f4069910120c61cbc1f4819b27da0b94053814b09dd153e54b8a8d244a2a744da867d01a62a3454786391e3a0bdc30d91010a9e1cbc22d814b20721a8684592468d3f102489446378c6e47b43274697861e1cec3a08693a1a643f4a1b4683a30e40ca328c13f1b220b2a31ec63d0ca23dec1578f108ca30af41598f028c7b3e2478282b71ee1186e0c282f7266117062378583222516fe0dc90308b6b145401a832e89df0b74392907b0daa0a7427782508b4b14441168e0a8b2b24942048926844308842ca45a3897e0f322cac02b0df1162e150860c8aef12ec870456da51204fa2a7c1832426368437282b11cd914b621c902b102514ae75e8ecc80931a04024450d8026471a21ec5a9079910c62048def24cd012633e867f0a5a143421e852b030601243198b3710fe2cd406984310f1a136c26a8409165e1f04598454b8b2a1844328453f886246a229ec12902422602299d31d0b6114b60248af68a5701243408b1c8a1b012434089d889e304944fe44eda3a61e3a275c52121fd10f6340843c89d346a46f59143165510f6024863d16750f560c18b970dae450a024c63d00922c1421e83d5096219b488d81b50092237221ec04906f619b4024863d060e0bc43358ffd087a13a451d863315ea2c0463a89112202177c2ec90631afa116c90944e98092272221ec63d060e0bc43358ffd0c661a0c86880d30bae177c874864e87ab19fc0248af5160227244aa87e703061e346f5915508622bfa1bdc54f25f628f2083c10700621a8c9eb40498c860a9431e830705e20124336837b1f6e0acc7ff4337a1f216949f64171a26a05c214fc53d06ad01460c1916b22862592024c337053e0124319867f087a0f540248633053e0cdc33f843d0252014221ec9e31a6627821eac01116c50146028922924ea1f8c41289e2866f189c31e830705e2190c1528645093a43fc1928631102630a4852431785aa25020d6c151037206b2024c29f05ea0124521831712b618cc19b8c8516490cde33f849d060e0c5c94491070216468218bc4b102a206b40da88e48093190c32282f71096012416988d318522af2024c2f713ae05f414f83d512b6012458f8add164a0cdc18b4431893a37ac89d4337893a121c26c878d1bd61d0c561404985ee212c3218645096212b431984a9093a10c45938d33164a0124313938f066e43ac28483510cfa19a42a280d302a6053c1038c3d11a61dbc8fa8b230e82100c9004431893a2bac6b043d585ee275c88c8489062f19fc593429f8c7a0f5414f92ff062d0f5632182a4853f18f414f83d5060e0bc4218867d0cd619b47fc8ffd01a617747c544318c7a12744098431276a168c0218ab5025219b474944318c86191431e886918510f5631e830705e20b4c1bd43d180864ed21bdc66d1fa10c5e31e831714a50c8692b8356862f0c0c18b829f0c7a12c41bd83d10cfe2db418384d3064243b21e8c63d036a23ca1bdc63d16550c5e31e8b2b09620a7c31e8317064219b40d64321828a05444b582d51d090c5e31e867f16d90a7e31e89e68533023c123425f906a28ca127c5970fc2499a126c1830a09082e17d820390f6469a0fcc1c123d507862ec935a83a718ec17c81a9861a42fc9038740814706a407981ca80d70ed46a2404b86f646e2007c06b03be012c0e9800f00020ab4253843f08e212641018315079e078412d81f915ca05d4126824f18d2318c05185d90ade082c190424f849e302c6388d34849f10ec1da8ae7129a111414c815d182509362388175062a10ec6338c0f1ace34946b88d39006211140ae93d912861b1c11c90ef19b9078624c8203094e0c541e7804b0876078411e8d4f18be))) (q (q (ReplayFast.packedGroup 6 0x1cbc3c68deb0f2e44bc190830f1ac222f2190c6770512236447288bd11e6232c17b8c128303193403781810cee120426c878d1bd60c841ebc18322d62372190c8df0b2223da0c0c1810c9a01bc24084d90f221134190830307ae19dc0a8878d1bd6130c313843511ca23ac479818321f2100c28286390d8a35f408c83df11d20e2c2c78675093a1232190c30307ae22140a8848109b21e346f5828911ca236446590f90a7a04648ff83208a7b0f5c0a88627099e172c2e3853d0f9a10fc2a0847f10f202041ab464d80de23ba319d0f3023205140b943218c4e19d4a1d84a9099e0c8229ecc290c610f7e31385b7233a17aa190c6310a7a0c82037c06f01a50dae24f81aa80df0f7c0c08725090213643c687971bd644bc1878a9102fa2b0c17b848109b21e346f581910f2e44bc18782f50f2211343c7904b21621e2c093811d0902130c33b8627086a212c4248847165618dc57886750c66191432187390c9a193c05084450b2e18c429e854718522c7c54680bb0d6e1acc34c8393069601bc1b54af18c4e16dc2e78c3b16452a4654886770ffa16e255bc1830c0e18e41734a918cee1ff4529843509021364156878d216237ac3c5872f09861ff452181830d46181c31c924d21f2439c39c82e701420474093860f186525c69fd808f02ee4c4c469c15326291c961ef81810e4a19dc5b687e9964e1f3e17b87278c72060c187873b0fd21cf2392c7fd149d0f7e0c086770ffa0f7c39285b902fa1c84393848109b2341c3c5878d15ea1cbc6f590b118351c9e5809325164d1c960c0867707be0a240ad82ad0f9e05f4469848109b2437c3c5878d05ba418c6f587250e4e484c0ce8ac303221af435a8145029a027408c8127017621bc064940f0ff22a42469c28902b62b3c5b68a97164e078c4068119281e0b3c0a2829515e242ba403c4ef156d0f7e3fe83df06f616e417b8d07164d0f7e17a82890c4e1f3c0be88d305ee023c5938b2b1092212c563884710f2120426c81e3040e1e2c3c682990ed237ac2b485611586064458f910f023a049c33a85b70b9e0f7c59147cf85121ff45218a4f14a628cc51486a3090213640f18a490f1a1e3c14c925b1bd642c482585470ad2292c87c90e7148e100c1a58ac487bf1f3c1a5840111020f7a390cb6d1a0e2c122dcca4f1476294c2c8c12924e9060633f81808a7b189c9f08630830314f40c0889a8a7b060414e43918fce48c460b429d91ca1a6c6f5878d0fce23ba0c0c67f168e14f462080d30c4e19dc235896b090213643c690b11bd61e2c39784c3086a33540c0811d024e256c4b181830d46493433c863921ce0b9c39c860f053a0e443904181890213643c690b10aa637ac3c58769211243e48ba8195031e457c3078611100a201c4ba832b006a12440c0864f0b1e165c2c8897301760f2c35b84210f3616e44b84c41968e259c29ec53d0fce1e346f5869b01a630fc33b8b2a987f21dc3f3878d0aa6218c28c832b024637ac34d8847109242c43c587690c1e457c8aa81950c9e12440c080350b1e165c2c88b2101760f2c35b841308421e6c5918b1f0b7316e41ec453d81a614f433b8b6c8a7b189c21a846b0a7a2c9c1268b5a8a7b121466a8627086a0c0c06d846b016a2c9c5808b5116b61a6c0c184490c72131436b86db0dc21ce4195872f20961f941c5864f159e163c1e583cf1a120fdc210849d093e18ac5a28675035e43ac29e85c701ea07bc9b88a96987718c42019226986f0a5433c82e698671c8414e4c2d880214f2056c4c101592d1e33b867f168e24bc069817d12ce120426c878b0f1a1cbc6f590b112d6256c17b8c1b8c721b62406c2f702fa063c40683370dae37ac831873d215e0c34187814b0512422a5a3c67f168e293c3f38c178f1a37ac60b4b47a46219fc5a38b26982f1a6c5214c1383c63032608c6a31275303e4ad8b1f065a218a606d3ed25c643e2605c5a90c0112e60f181c103f2023c51c9313025a4c5206ac4b909c5019e06a8066964b2c940088b62980f2fb459a41078e62041a1cdc39b0b1930160a98176980304cc37c4bff812246d25fec0c320c646ca5fcc43101a52fb63478bec97ef176c7c84bed97da2d8a5f9c24925092fbe31c8d7c97db214c4f04beb81224c8a5d4c2f90f292e5e93b91f103612dae3388ee296a7100c9de4853964a214c0084b13893a12b41e44b118dae37ac831878d28492b768c18bbe90a71a04592885315ba23b257fd04709a92b769378afe959b0244658485390a60044592472196d61c82429cb250d02259456e8b690fce1e348588deb0f161cbc0c1863b159a1a241758b6710a643e257fca4d23062da2573d30d05992b963c5878d0e5e37ac083d0b1020d00460088b3495bb259478e8afe95b3023411f4ac18a0242949904abb87ea02d2559d0b1250a193a545c5a104ae099a517c47d129f159431848538c9e04642c78d090599041e0c193ed21ce43e4926915d020d1e5631a8489216e1364895878b0f1a1e5c30f862121a642c4897866526b60c34289856f261d0c2e18790bf0e7e11a422c830a8ebf09a4131931d25711d3e2dd86350b2e0e3485c875f25bd171617e831e8a7b122c0388852882b12dc89f433396a60cca208c41101ba21fc20d927f01f51046208894d129e171420d80dd0e9e1e540f9853d0bf2105421c8a8a8e9f) (ReplayFast.packedGroup 6 0x1e348588db30c1e4d6c31a8deb0f161204263843512b620043ff818305f24934362863722560eb4225431380de01440ea82dd15e240cc3c6855310c60cac6f5869b024642c49ad8195076a163c590930911c90b76037805103aa0b744c98b95111a222c30242dd92ce174c249860f090a131c21a8b2710be21740c182f90d36341422486d70dc2434c3f283a883ab185c4b640ed81da30340f182f2833f0b6454e40ed830618ec17c80ed21f1058e16a831280a3014406940ed82322b9a028c1d50d0e01440ea806f01da0b74819878d1bd6058c1eb88e482c701bc16e819f20661e346f58163165a060c8b58b0682c7056c3658d0702c50b76477819f164e2dbc365887d16021b5c09490f8833f110c0a881b501b606ac0c381b502a21ca40b98019028103b60ea8051055a056c0378463090240cc3c68deb1082058c076819f0232097c3d682890721097e17c88e4833f43e44724163a0661e346f5878b20c612040be82fb270a067c0c887ad21be484c04e8289029a0b7406486c10e5903b624080ed20661e346f58481060e35343d6828902c6097c08c934d1451097e87c8a4281db03b40a891590ff6036c1938329016a407c17a83ef07ea18741fb85b721b1058e12f81629083118c819878d1bd61e2c8318481108223d4561811922a21eb49098289028a503c54e484188c623d4819878d1bd629540a89159036a05cc99e887488c70c1c4208b7d16de2c9c231863b1bd64c2c87c8295023250645674841949e23bc0a887fb036a036c57682f523ba05cc9fd81ab108204640bd828922e51dde0a9807b02ed0a7608c829c8d97293c24090330f1a1e5c6f58553225e28ec094916b23ea457c8ba849114520cac22b808f2156292c523817f23e629221c8c8d9269a232a14ec145281d01460ea868703aa01bc14e805103aa19241c886ca853b0754037829d00a3110c4b3848120661e2c3c6872f1bd6256c4b6818305f218ec02887ad05c625541448949052a25041778776853b0a7406d806f0246192430b86cb20661e343c88deb0aa6113434d915f031e065443184910656115c591817f1642102460783b5082e41041a7895307011b2e0378617164e217c42e860583061a6c68282f90c76309c36b86db1bd61cbc86987750e7a0b9430282e28c2f2dbc4078b2c8b7f0bec4b4444b8c421b2a0eac0d303aa23cc4c6861711d6075447282f902b61c9c144844b03c243e408c85bf1179078631a86d70dc207824c6c61703aa2394548889a92e304640b9439f873e163247bc40f233121ee07593688c2f075403788f48927309c2498c9c8a6316ec5ad433791de2c0c45e41d580de0754475833703820e841838617060a35345ba887b14a614c4069487b83820c1c76c82f109720bca30bd2b31aae185c0698b2b030618ec5af8b5510f6108a394d3c722f9185e2798151106a355c0e092b317b22f7c55c8be916360ff406d81ab093e2bac5e88549242913ce1d09158866f13cc03781d511d6185c17c833703820e8418383051db20bc406982f902b61c9c144844b12e228a230bc33703820e8418383051a9a3b6417880d314864dfc1448971151913ce03781d511d60cdc59680d32566056c0378a5516ae20348a68119051207e454e433787420cdc0698d5709e60be431992b322b21df2279cafd01a50cde0e08d5725660e8421a8307066e060c0698b570a0a2d8219bc83522b20bc43818b0c861f2cac174ca5323062db20eac4f3098e23dc21a81d505d2265c4bc818305f218ec19b893d10fa118c39d86d70e621b14187830d249a45ac1728289014215e43948250866f18ec6ab81bd131e4434211887b13190ba647b84f303aa0cdc0c1869b05f218ec6828c270dae1b6c6f583230e5e434c3ba873d05ca0b8c17486058af218142428663061a188430b433791ee13cc59581d583aa256c19b80d290f721ec3f5433785f21c9c144844b066e24ba225c2f90c6a34547d6880d2616047484543379aae06f488689612846258a0eac4c7086a048c242844b0c1e304c0c1869b05f2341454884490dae1b8419b832321a61f940ea83a9a34e4d6c31b862107521b2a609c0d302464f245a3ca4315fb355c0de8b23221a508c59044f380de2dd427988f695b710941e544f381a601bc4b6806f086a13cc52a8d57037a44345ab8b2d049b09345b048f791ee2b6c578cb6d20661e346f5896b0d362caa56dcadb01a51b6631a818305f21b62548c63515212b6e31a8adb12ce40cc3c5878d0e5e37ac858935b12b6165c33c818322412b6e31a8c3f164e2a4634d82f90dae1b8439381e1a1a61f940f0866491ef01bc0698b7512da30fc5b7477d95f6508c57e46338c2a4e5491645eba0ca494a225cadb089514c654d828905f605f4319896889e705f4264806f086a048c2428f812726051c0c7860f0c2221b443586d70db61b7437091150eea11343f2916302c2218c31b830905b201a41958a9d21562d2c1ad835f06c61df42f5853109e523ae037872490f32c1c580872196061c82392c3070d211a666f58731181919362d68c2e8b9704cca08453d881e43820d8c303036249dc05a87ca83630c0c23580eb08fa06c2246c303050d0f7e1698a28864300740a7921080df19f433f806e8303173c05a90ea80df034c326806f03020c8445e8d0711b90c8624084d90f16)) (q (ReplayFast.packedGroup 6 0x6bc12cd123255a011408c83a9078e16e459382590aa318ec8e4863122ce43e212cd34f159d03b607681af87522c9c580863b04b103b62a78b6d0752131c31a8b27030603b42dc830d035e42fc39d873d0232117c39c8deb21624424926935b075a2d42076c65f060e302430e91a70fd637ac0764411945e1a421eac77308210f1e99a81ae84b30484126c2d5035f42fc186846908b244120cfc1b52835055e1838157033e1a2c3438d57037a19fc5ab81af05e232045ba8b2d049a034a0d7c157033e19fc0d7868b037a12d49808d5720da13d427b84eb263a17440de888901a506be0cf80510cfe2da20cfc05107aa067c324889516de2da48918571224604640d7896c833f0f540ab8307078e067c17885b316de06d46408835283605ec4a68703161a2c6c58a875d162d067e1ea805102ae0f1c2a785910c6e2d5c12c896d060e06bc08c910708a6126c24f832b0aa243b417a819f21b9154606d814508f6215c2be8b61153a158c21583fb05b248841c342598c6e0c1c2b28a2f0c62159c12c878d1bd6191408c85508c8b06bc87c897a8aa3441c229849f2586420c876852505a20904179826b04c90f1e0ab83d500a20f1c5b78b570aa218ca302c4090c0a136a319c96d16ea034c3f384090c0b1e346f5875b216218122c8cb6f07ab19dc33e815703ea164431387fd060611ac319864507aa1f9c244878d1bd61d6c85880d30c2213a62748b0487ab189c024867501a62db42db8b0116b62c9c1fe863907a919165a88afb1e3a2c8231bc151036a50e22c8c7fd0b2218ce4b380d312c2102426d878d1bd61d6c858860512d51646313846b060618cc06986370fce1e5c897878d21621d6c6f5848901b6184459590f925fa046454d84530c621f3477885908c6f2d5406987e70f2e44bc3c690b11bd61e2c39792fd16422a4c87c8ab722162b2a319cb5101a62db431385970c661cf497e8b2716b62a5c0c183fd0a0a4a743e691ad085e35a2319cdeb0eb642c4302926707fa2e2a302c5970c0a193a30bc3ef0169184620485971afa181682a915f06561f4a2dcc2d9152d164621780fa82af050c02881570cfa0f1c21380db26d621fc8bf85908b672dbc4b68b2d1e3a2c1a2c8d10902321f045b781af12f626444c490f9208e4aa22bec96d16962d8454e807123a1055e02881570aa21ff41e38649112a448c2b8c12f19a1154618383db8ffa1a420abc05102ae19dc1e391230f8204641ed899512f626644c48aff21f10f6e08c8b6f035f1f9c3c68deb035d09663f384d9090e26220abc15712da055c02883c716de1f9c3c68deb0fba06be87c8b2c82af01440d781f50976036c181903707b612c40c492890c4e0c0c33a833b0876496c05a80db09a2442412c883302ae43ac23f860d00b60b1416380fb0a830f0413443dba4b602d4181862701b60c1c876815707b619d4142804904aa50aa1edc303060e43b40ab80db097610ec81b84d10cd612cc1cc928904b3496c05a942a83eb01442a741af8a9e07d40d780d283eb12ec06d8303206e189c25881890cea171c12c928908760c0c92d862701b6442409c87c104fe02d426891910a8106be25d833b08760c1c17980db060640dc92d80b50c4e134487681af07b6055c2a88675095a19143218049221204e414385090a760f3410380f503ea42b47838f911b6e08b45444551897610ec33584b325120e64a15454f860e2c921edc57d0b650f1e4298be0867b0cf441940a78656029a1b5c36b09c50e4e24183f907b50cde86991a685d318d464241d5816a4a02053c38b078d01be9e1841080a30144345806e8143341c57a406f814e01bc02881d501421a14174872105f621e43198b6c861f024491142e985d21a1452942e98c9216e2050c0510d16029c0ea805105d20284342830e8143029c02885d301410ba60ea80a700a20cdc34282e914c10cde0ea80a7066e029c0ea806f1a9a014431a84431486293c2409033190e44ac3c5878f0c3a1cbc8259095146630342a7907f0a01028617d817d098e10d45818d150c6a184498d885d10be082c3f587ef1bd642c436286e9031e4d6c0508571033a049c08e83ad0b3222041c987aa8a9f12048958a490c3a11943e18631148e151c0a6c40522d9029e028868500a21a2c03781d50a9e35345b7817d20661e2c3c68b2d16ea21b443590630e5e0fa46f590b10c7242bc9c882e5014e43e4327814d02964be409393e68a9f07540378a548927503c0e5817288c718a4312859c88972c0c432896a83ab014434281d488930b4c54e43d7952e0b4c58043a985f22c9a1c8c843065248ec05a41d580a21a2c03781d507220ea4819878d1bd62cac0c1916b16090ea624084d90f1a42c46f5878b0e5e16442618435160e18d49ad8af503060be492687390a9e0b921c8cb6d16de2c9c17c863316010c4e0c1873125ea2aca0eac31303aa01441d490330f1a37ac1eb839111e50f5e819878d1bd6174c1c890330f1a42c46d9860f26b61e2c86986351bd6120426384350fea097c47287f7225619940c1924d0c4215bc36486c481db1cc407643a991de05440da80db15da4fec8ee887f22690c4e189848109b21e346f581d500de23d41c8c151036a036c0d58f4702e50c4e0378b6e85bb15443d3807683ab014434580510d0a01bc02881d50ba60b741898af12066) (ReplayFast.packedGroup 6 0x4894595419182fa2c0c5a58b57090e101426c878b0f1a37ac3ad90b1032241541d683e91659041e529815b14aa041c521430f8122158c8f3830e841719f4a138a4f0ba62db4969817d09922dbc42e885f16a218d4105931b0fd61fbc85886e926b6484c1d68460853b03b408f867d00a20a741898633160625b48a891688627294c33e831314aa24bc418882f0f290c4e33e8d4c853b03b408f867d149e06c614e831325a605f477c81b0862716e44b3429d860e302430e81b196da2dbc4b386352829047e183869101a6014407681f5023606c41d48313053a047c5828a9b05a6186c595411f8c0a047c6ad837b0c2247d439e87411bd643f456184db0232100c3da8b4c8c231a54549437b8d2a2bea08fc15b0df6047c16991f50c360dec58f453f89b613542018b40853b189c07681f5023606c41d48313060e0bc429f87cd25fe2cac5a48b11090e102c561829d102114fe31380510c0a1f340ad811f0a7e496c308453f82b62c8429f8b3e823f4bec57a811f15f10c4e18383130d211b2e2068a468627034c1898a528d9304d45b2437ba1b61352189c313060e0bc436486fb23ea1d0487e84db09aa1024201837b24b6356c53a46c98c0a184492d8a488c2310ec313808f0f9a4a74318855b0d92133c05a8321054618ac4098c2904721b2c884861108a51b2e09a902d2502095c14146c9899e173c0c08321054618aa1bdca770d2a29ea189c30705e228f41bd86390d46290434a8a31147e0c4c362c78d09a90ea606980ed149e046c0d8815b01da2db4593880d02322db4593863905ee0c1c17883a90df6503c567814506261b9485746458bd246ac3de848f0fb517b62f686450896266a322c865028e2dcc58d45ed960625b4581814716e62c1a12fc25f12cd16ce17d932e84bf2c0496993a0836303b408d825f0bda06c44b5814722d22dcc17b8b0a8363046c076825f0bda05f42d9864512b225dc17b861b162243e415f81b08c8b051c8b48b73161116ce0fa811b00a203b412f85ed0b66051c8b48b7325f517b612f892f14863c7451d425f949e07a64b38b0127162c9a0abc2d50916446208dc1f501da0c1c0ab811b0d22509c3138165028a097c0be81e925fe066c831878b09b6034c2048b5483d3097ca1486270c62151c0b2814f22a61274a138137060e07a427780d305121f3c590859708124e7c2f646118f9a420c11f425f94a6034ca138a430d46292208dc15703ea03b408d825f0c2218ce4b5886516e91846581896d16061f9c3c686331bd64c7c5ab411b81da055c0fa805104be189c08d92ff22d225aa08dc11b01a616ce2d987c112c21a8c4ad45b392b6257c29fc2f7023f2b9426a411b82fa12240a387e722d214fc8d8878d05ea0bdc0698847109237ac3ad90b10cea173c3088ac303222c8c08f811b1101097e529892f09121f9c3c68deb0eb642c412f861101a5097e3f3878d1bd6290ca048a4882af07d4076830702ae097c3489153093a509ca148137060e189c0b28631029e07a45b684ef01a60ea614487e883d3189c3e691c9210607a456c82d105560bcc94a826504d648e212fc3070d222db44b38b2705ee43d46f087a90dca16e408c910908a61a6489e908282af293c076c1570d0e03b447983a902ae1a2c0ab867f01da427447a88e504be034c2c8d0f903c21c9a1d4c05101da23b20abc0ed00a2055c1d488ef0a9e448c08c81af11c915f634280d28753055c0768051075215f40ad88e5020e23ca2bec8f31136097c3fa87f70f2906c615891be82af03b40ab81b0867b19dc5b741b181da07d447a80ed075206c4313815102ca012431383030cea19f40a8816511ca034c47986a311d20cec2be910883630c1c0e6867d01a6239447986a303620cf4474457da14615c6315818082cb04dc0b2942888233bc431843a981da23ba0b2d4272535055e33b88f481db01440ab80ed0d161a1c0a183a902ca06f46bf93010742355c0cb80d30ae22d1c17c93a90fd60c7c9e3896282cb01440ab80ed0286355c343868b02c90ea60a181bd1aae1a1c345819707524c046bf83f701a610442b8cb2b16be2d545a482f9251a0c7a208c635168e0be49d487270e7a1d543f581e1061a198c332831f21f2116423285dd262e2d021d4cd5702cb2d3c0698b6728462d62076c15700a2153c0768165255a0c941d49123023210440d7895a88234ab41928967075305440da836795da2bba104c20900c506be17c863b190e43e20b2c54f035e05940a881b515da0d9c1d4886915dd0ea60a881b515da041c4258aee86cf0c1c17881b5106a1c0c58041af8a9e18dc0b2c96712b625ac083c63505f22b946439437020e1faa076c05102ae153c07681650fce1e346f59123023243e48af92ad065606bc0ad83070752219c3f3878f20961e2c869848921f61eb4332866305b2187423286850c622a3406985470ad2177c1b38b1e8753448c95680450232206421d84d1028a11f48c887b705b218c4546855b0ac247241cc91c482cb153c07687e70f1a37ac0d7878f222a1e2c869848902b60c1c06d83a908224e6c069884716562a3442482d90f2a0bd40d9814502ca01a403891c108562c7a208c7e70f2e44bc3c690b11bd61e2c39792fd15361b6454643a98cbe104460490ed0c3a0bd4331912b0c762caa0d7c49f02f644ea076c54f01da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9544a1828488232db49648b0108222c9a18cced106323f420d6c3a9035910466c7887d285a1f6415c8db287531a1c071868f07520f7a207c87d16f50ea60288b3b06621a2c1d4837a87d321f49d343a982fa014431a88e701a64acc59885970c9e1f8c36f805122d6063c84e8b3481c7038c34483a901c50e469c68b7881c70e4434780e316010f1e08c812322122fb2071c3910d1e2db407183910d1e293c1e38b6e87cb0c049f943c791de18d46428bed060206ec93b815b078e04ec01e91a2878f06ec5ea849f28260c94227439181c606b41c883c707bf014457b43c7878e014459d83310c6a32141ebc05116690f1e1aa8331096a014434583c701a60f5c82f88e687af01441eb88f9173a355c5cf83fd0e9d0f5e02883d71aae239a1ebc051166601448de8b30878f01441ff88e681d7103c8cd40e381c61a1c4b380eb01c60ea634381ac866f0f9423f41b780a22c72071c0e3035a259c075ca4f01cf41143f9926b036e03ac073803d016a4a9a0d6c051166d038e347805106f60e440a881b906620d54071833705ea4e5c0d680eb093e1a2c27180d307ee2bdc02883a9166a2ccc9f59228875301445bd8b790c2a47543ec8db2866f014457b8051163a0cdc59a40e38372054425a80e323020bd49cb87af172d0d560288b3a81c71a2c06981b91afe0fdc0a884b5230210ec2658051163a4e9c42890d323aa469c599861d01d6038c23f81ab06aa44921c8c05114890cde916922908b20cdc3ec437b80a22572198c05116790c4e0aa818721d90c3e35180d285bb0ca405a8181196d0a760c08284852f03bc143425f85ee31d201cc039066109661f68cfe82af45fc193815683f300b42d241e9876a16d20f0cbed13f906c609c8b64835f40ec2e240798b7601e43114195a32e05c20c8c42720ed057e1c6815e82e305440da8aed02e1055e27d85070721041e193832915750146083868b00a103b6270900880a3041c02880ed02ae064406981950cfe12d43438b75035e1d0c2df41af90d20a2454d88f3011e07e40e08fbd03c205da0cac67f096a454c0ca88f5036223720cac67f096a454c95981c1074206540d781b103d20b4c1448ec0836305f468a8fad03624d520f4ca9d011e47ac8f48fbd03c304d446941af8efa2c1a0c8c0d303221a1c52941918cfe295445e81c1032235fa0cac1c125b9055e0838051032a07a434380d30cfe055c5c38b75160a16cc4b5415782ae235c6518119065606bc0f0415782fa235c3e08119031e06c4583896d02ae2d2a0f4c0d300a2041c46b8131027204640768687194619fc0ca92d91a9a07a45c38b2b16ea25ac6f0914b10fa0b6430e86cd153623cc31892812392235c08c87c11692122c0b08069084a03ea0f4c7a9101a256a0d7c17d031e1b746f586e103621d8439e87e512da2d5c97e8597153a41541fe8407035d07860be818f11ea06c617d81e126fd065608386870329064620c8429084a06420cac0d301da041c028867f11ae04646a68a5514a616445214191948e292c8de8a4880a3041c343810701da01440c88a4d0cfe4e0c0be8b6701a62da49bf81e1031e0a24476811903f22a520c8c10700a2064433f938302fa2d9c069896516d21b449bf93ab0dca1764858935a832303b40288a4c82373f9479082b71f5d041e08386850235048682b93c4823703b40838051023604840ca8191224604640d882fb239906c633b91230232034c5838ac31bd61cf43c691f509b6135454e88f5080606be5a590f116c1064633b8190832b19dc8918119149e4b4c9568045064a0c1c5b781af025e0c140d883d711de023c42e885f16022b3c593928110fa18ec98585510dae0a5c15983a3267606547298de516b600ac44041b182fa3be49a441af96de4b4c08c8967078e0b54580412190a62d8a08dc11b0cee0484228819122a245a44b6922522d211444ad419194aa448c08c81af14850486429811b8cee2d8c5b7845104b2259a083c10701da046c47788bd0cfa07a208dc05101da041c08d8121060e072c2a788bd032206c439241e991ea2c0c47941b18092189c0ad830701a623cc30288e9036219d417a82f111ca2dc47718ae50bbe136a0d8c5cf22121f0408c922f0a7d064608388ee824322f4090817d113623740a38489281904860f488bc823703b418381070396014408d8121032222f4225865f0361064633e88f4824323b408fc137284e50a40bc91f90821041e08f819101da041c090825f05ba0c4c17d817d053a2c0c371830e862711f4a07811905f6473430e82fb02fa2db489391a685bb064412f811f020e253c17d82dd16061cd4187cb05061a0b4c54d42dd929e0a761eb8fad16d9097e076811f020e04840c8825f0cfa0c1c17883051a9a056c2e9829d041a023c2b282471ba63fe416e836506c60d647fb8ff5084e420a14ec17d0dc60c342248b0684bf19f45b7420b8b1a4e1c24d81f5a0a2441a0c8c0ed020e047c33e8191149d06a6213843c8323064452a8d4d14a628ec31a83df0351064652a8d4d14a61594318861d0ace44ac2438a46824319f4090415f87f246ea090c1210bda097a090c3070392293c51d892f0912048416a87e716e6057c3c5878d08ce01a43b48deb204a41f45258491266d041e0fa80ed023e19f4028829d026e509ca14832b04160c3c083819116ea) (ReplayFast.packedGroup 6 0x19fc3b9868b024e06841ebcbc503732e0427d8789081a1ea20d0d10d0cfe1dcc96b88f10896165c32787d920c644e48d9412794de29cc53883d714ad018634787f50ee61a2c33f868700c206f48ee8143130606e44c240618fea1a3c3b987ef00c102ae4b7812710fa25f43ec87d080c31fd488684d30cfe038c343868f0ee61a2c17980611266260c4c38985034225f2030d10d0d1619fc1d084d301c61a1c0bc91e102ee1c6c9ac82c90266054c318806102f204cc25c8027020203dc05582651fc21bca3f7c1c112b91f2e34788e68f7b0fa43c488ec8eaf15243ab8c2c8ef312140918765a5e243e2367c17d14ad191e32390c089f72f1427d8a708a9f29ac17e8b7a827304e43b987ea827304e429ec4d308d319fc071441185fa275a0ced2770f9504e609c819c881f1a3c208440da13a2ef20cec6870d1e1dcc59d41398d1e103c47881390ee619fc3f992b3081a2572093d2b3096e0e8c4b7887d07d21f644c0935b024e163c29e897e824f202c404896f1b1e0bf443e85c5024e047436b87ef249a1ba4440819c881b050c21284b70a9e10342f5817d08d22cbc59a848b0f7a44222f5c143148910363e0840c8a9f29cc0be8469177e44243e08119174a063c2458bc288d3051c26480a70246456c367915e881b18d42638425096e10341d480a716f62ec40d7c1af0c950ea631a84c714ae29ac0c18123075243e2230ca050c6a27ac2a7864b0dd61fc42e2866526f627ea207c77313b104e609c88f10ee61a3c33f8b31081e27640be81a1130e23fc0e0811f02f22efc08c813300c217ac5d241a18fa21f64831872f21a60ab458e80098c6a05f417e85c527da469c33282e508d2187c0d093d309ce0024468440f881e2cc2225cbaf092a2ddc9c983e9169d103e2cb89d902fa051c96b864f0fb21f8c36f86d3031e456c08c88d7081e2efa09cc8f102721dcc347867f089606e44998a7314ce07043e8811f02f21f8c535811902661de4929806114c906e60dc8d57130e25f4a11897e88971a3c3b988c10372227a09cc8f10ee61a2c347867f0fea112c09c8a4487af299c3e887e30dbe18d42638193274a29aa09ccb3125ae06f46ab83a10b2e0e4432784b511ae11846bf8ca326021f8c09c83f70656412490b91930eca0edc27b84f91b9a0e349b88aa887234b5c6ab85970c9e1f641eb839117050f5e6ab818307ae2edc5df84350a090f5e263819307ad112e4d289f9140a355c2cb935b0c6a27ec2c6844b0fb11fd634787f38ee6239a3f5c68f13b11fa602889da8fc301444e447738efa0144345867f0ee61ebc4f48143084a4acc069805101f6037c48b87d580a226844eb87d513bd1dce33f877d0d161ebc06987e10f5a01444ee863500a21f44a1187d921a61fa448b89a113be070417d841901be505c3b947e980a2268429f89d68fc306f48d147db8db6355c028942313bd1f560c287d38b764eaa3adc32b0eb642c482a47d18b2e4d6a3e7c05111651df6343877c8f871a1c49446db80a2277207cc0db01f1029e091817d031e1b6c37087750fca1f4405341b9837247723dec11921ed1ede5028b83274e2ff407d47b580a226823d7c051114d1eb602889e88f5701444e247a780a2245a3caca7122ae2e023bec05113cd1dce1f8849b09c51d86016822d06ca31e40fc475d832e07223a1c25d20dd142e28587428bdb17b4487474f82260a8a3a1d0091bae0d8c80046178f26183481a4567978e159a194c15527850c9e19383290c2d1cf600b82a28337061493c819a8e071c0c68146dd842e086c7eb42358dba3e447be82351b6d08961128f071b6e08b47c847358fc247fa396c1c91dc116e602b87d4812f00fc2a6837f0866025c2dc8bb4893b127485e4729893a472a393c49f23ed1c962918abe8e4336d4696471f8e3e48647a8471f8e3e084c7438f1e8e3f36741088dc68a17142c80183651ba9142e1ae835f1bb105b604e850a803705b423f40158036005404c4577a10615dc83f41b389a22ce2060d191036502f627789c0800702f400180c08e07003c61146fb9aaa35142228c5e8dc741ec9e546dd8dba37641178fd68dbb08cc1188dc6844b08946ce82331e61089611382251bb10d0e1ac8342805f0d8c01746d98bbe034a2dcc0550b711a8e1bf80590a76025c213856a8a9b0dfc2a646338bca1a94147871f256d07f610c81fc8c23044c23f4605805a2a7c0fc45f586f2420a2a6c5f50b6900be017850f00161e9c2a645ed921a24222dfc0350762487406041e9806a0ed40f49071018116e607880968b6b14d411e89508b4b169420489028b670d741d8850f0171142e28583b527e11696484840b12011646854909a8b1b4d5c502458993b235744eb456797922f342038bd28aa328541968a0c8a9f4ce44f582fd140914fe933924321e9125624a8baf05ee2e2227dc2fd05f62e0224ac2fb05fa2dda230c2c9220d113e2c4864680c30704048842900c10e465bc839108970ff485c4449a4ce21f43ec40a7886a218c05384948327048c21a818324ce1f643f187390dbe1de40c983ab10c50ea621a86d70db61b8439c87750fca0e2c431920d0c9d06b60288a8e81c7038c1d4868f1601038e07181ad07521a3c96493a08753038c0d683a9066110463438b3a8753014457b8ba1274106b60d683a901c61a242088b6e887b)) (q (ReplayFast.packedGroup 6 0x1eba072c09b060e039417941178b2a247a072c09b0f5e026c02889d7013601444f380db0606189c23590370cfa18e405a862700a2245c06989df0912100c26c8d7d0f2e163c89792fd136a078c132825504ae49fc11f937104de190c33a409b8d0219f4234885111ce026c55e40ad89022ac204dc0ad0b1a026c0b28b3b0c4e171c33585cf099e002427785350b6e151c072855f0a1210fc30680630586034c5998403273e3d4c34f8421166103962a38abf17461484a148b1d09b61e3c825878d2162439c59a8b3313b22cbc240834b158a0602056c58d01360bcc07282f502ca133c3368b3b015a0b240f782c303da096c130862b022e15ac29d8283250211040a79256822f156443780830a12053c1cf8026815b02b41678295022d02b608c80ac822f045c4378d5b028a066c4f58b7f14ae2de44169212833718e40cd8a6f134a29a434c8b52822f2c7431c8117030a0b8c39990fd0dd22a6208bca6f134a299434c86c481cb189c2678675095212c4321820901ca0b0c0f6829d022e4a02104c133025a4a0421e8209050d060687c8deb213e2cd2072c2cf055600740a793fb184a0a5c0ba409b813611a2056ca45239a276204dcb1d02ca02b4313858d099e002415682f303c6311c0c081cb27f64c4c338863111f621442ad820d013605dc040823b004e095414180e508660d5c648847e8137056c23d8153004e026c12a876f08663ba47698ebf25de1e8c16f4181815a0bcc0f1858d011e28e414c823f04f209ac13b81070302172ca078119058a04b431580271852482c07d857f0b1e0fdc05984db02f61e346f590b1031e49945014181811e078c0a780f702d203ec13282cf07ee163c1558623252902b6313863105ba163417981e3188e23ec00481650396189c94e855b10a2443c056867502e60604162860c815b054c238855b03c6311c98993fb023e189c94e820d0012443c33a81810c1a0b140bc823b068a189c2678027221e095433a827f0b9e02a421980ad1d623b9c72f8eeb0746111419942dd8c4e163494e808f05e6078c123823f188e156c16e8ccd281e443c16285710ce90b7623d869b0a0e0b7234dc627221e19d413781810b9e099494a8ba30b1e188ea1389d910a612045f78b3a82cb2c740048b370b1a1ff444281510c4e059431182f311fa1ff445581830c722214819878b0f1a1cbc6f590b121f2193c08c858f060634248cb862b059e07b48f8829c8c474564476458d8d0200242c68b368bd7127ca09458d92ba2cec33e89d9163a13ce24484d90f1a37ac87c84f3023244242448bf9166113ce3f3878d1bd61a6c42944c9a0d620ca14ec1ef04b60a7225cc05108c11216028846980122cda230c00913c51166175844b80122b3a224c32d07f23b9a207c63903061ce2206c3a1122d0fa608c912309e10e8616a89c8872318d431d89f2838b06144f541b980a20a2a093cd4d1795029e2c68a0080af3124142400d80ae016c82e400991e21a1c33f8127014e00241d0800d037201443e18a271362355c0a18a19142627cc1fe85bb00a20be431d842321721fb439d876d0c46282c04989c105b245ba0dcc0a7037201444f481430fb506e6053805100122682093c7af014f103c3f584d308d21f2c05380090cfe19242e9868f0372049c1c881bd1aae12d4980906d09ea13dc98e84eb0e4506e634785ea815712140918160814f0e8405340098cfe002405581b907d2071402889d70a7e27721f4c77d00110716004805113d200240068425096e138c0778051032e1f544eb93e9030a16dc9d541b987421e9c00440ab80120e8434380ab03721f3c004868f03890ea63e889ec838b0144206853f115906e6004868f0742065c34381c501564c0c1d481b90f9d0ea602888ae837301440dc8185115106e602887d3116902ae0288896814f1a3c4ae40098d0e0e843478009123612e44f588ab0cfe28142308448801319fc3478197074200340348009178a261c5c181470752499c3bc844b177e1f0446b8ba50232122c3b240098d1e0e8427982f1055a029c055898512fa25bc3e887d920c61cbc86980088157065c0dc819708960ea43e840a78d1e065c1d0800d00d2029c4c28b81028e1e543c4887d08b22ef4366914911ad029e21284b709920e8434780ab25ae029c59a83e9163913ce20688ff0f7a227a1d0c68707421a3c17843a187421df41d0840e89731a1c50143a187421a3c33f87ad16790e8625c81c127f613cc347864905e600340e0807b010e023c32f83a1060a1bcc1d080f1087b10f401346f3a50203f22a7c68f0f562b22224c44913f113ee02889d689731a3c1eb448f94d601444d5440d8f5e2c721ebc8a7034301444734061977e18d40304139a4a648fc3ba848f0fbe193a030cbbf169e2ec42dd94210fa100363b9868f13b21a1c33f868f0d161fd40d081bd09be138403081390ee6003409383a907ae1dcc96b88f124c6112a1d4c17d0fb21f8c83186df24d2063c08c812311ae153c5df400d8742134c071800d14e22f145c08789081a2ef2006c3a109a6038c0068a73081a0ea2006d2d70742134c07184c9014e00343db8bbe801b00345bd840d91ae06c4098936e801b363c32582fd10fa0fa40ae86e50dd61f645dd86990fe24d6c00685d70cc906863fa868f00c2468c0d0439187222cc20d0c687221a) (ReplayFast.packedGroup 6 0x25dc439887114be048c43b886302fa46cc0a3883f0c1e00d444093a302120a6c35b406f8c6a40cc3c690b11bd61e2c86985bb08061dac22b91c3014a1244191838f0c42187c2a592370022201449880c50efe1ae4037883f1a1600d405d427794c209dc4bc446989020044819878b0f1a1cbc858819f06ce0b3c543827713350b3e819878d0aa637ac3c590d3030600448c1863b127a2a1441d883d08ae21dc431818d0b761dac1c785190cc20b3c310861f0efd0d9e04d84690411067e819878d216237ac3c5872f09022b4c0c186390412046461b82cc823b120400890330f161e343c790630aa64454056897514ba048c43191b3241202740a4803501cf02ec42a80c8815b40cc3c58011101e24e443e8990802301440738011163901be08e91948023039c02888e70022205400881b5033e02b431b806f016a05441b340ad81ce004402880ac834310ec95690570c61067e0cf80e703410f6e3178ae2864b135420585491f69067e1ed80510022039c24781b502a247740b98087064a33440c3819e864b009419292ad0281123e428915887b7004407384d307b50f7e2ea8fa481cf039c00843ada4de00420bdc629222d00460bd805111ce1a241d6801109d21a341d6817b00220f7c3f3878d2162122446f88e30412499c1e388e087bf3c7447243d5a4061f421d6c17b11350dee094868286ab1cbc6f590b1156d06ee2828455086101be20d806f08f605541ea406f81ba2bb4037417b837605ec02883551e3a2c721aac01107bd06ee1bd817b8d1206ec0088bd502f61f9c3c68deb20fa211457a8301101e2fb20ddc0110376036c07e83f712d6256c401895522ee0cc61808bec831f026c9634011891e063c028835509de2c7404d86770022448c3f3918f0f1900460c187e70f1a154c6f5878b098601440088331086a0634431863b0e720cac1d5940516610486290812086ab063c02884ef09e62c743f3878d21621e2c244848f031e026c02883550c72408c40782090c9e004408c910908a62cc42c784d309860ecc1d6840f1902351c0e6842b25e513ce0c781b709de063c0288b3b031e014427944ef831e0dea247c0511592063e346818e8523026c31c87e70f1a42c43278deb0f161cbc24482090232408c0c184c300a20b3414a82e7013e19e439583ad20f6103c38782911a010c060dd83010bd62f52242c7312162097a234c46908eb0464235c295059911a60c186390c9e2fcc173446182320bca0c7c0d30d12063a22fc3fd286108ee11d86a281db0024076445b81364a5a025d2cb009511660049096889700248494437864e4a1a206c05108190e8602883a08867026c071439f80560b6a017c233005d0cce04d92ce8643026c676431b80a2357217ccbed091d0bde04d9140859b026c16642f381360b42165c09b05950bc604d82f085df18fc8fd42ed81362fea175c09b228d082e27b820a80f30ff403c42e388820c8216fc03d10490b7623a85c0859f02749dc42c980124342162c21b213107ee0fd8c1884c31a74361418f831e098213cc09b2655063e0c788f311ca1f9c3c690b11bd6499c87c83c711d1098644d818f860206ec0c7425f8c6a026c0c1935b17e60b920c7c31d0137063c04d82ef0f55063e04d82ed05de2b22056c0ad036a060c0a884d90f1a37ac4b8818e8303460c595409b8302014404d89e68303026c1628b3a82cb255c4f941578b52109c3934145828a2cda04dc0090136278c04d84590909052e4d9805114e5026e04d84fb02961a3458e809b82ae026c3d6809b058a2cf40abc15704c206020abc16503021ebc0a8814b036a4fec0b98133059247740a88051106a2bb413c807b187a252c2ff815683030b144ec825f058a060212fc165058a239c0a881b5102a047c0b980ad04bd059604d82cf02ca0b74028892b281626ca16ec09b02ca0b144c382cf05ba29ca0b2c2cf244a0b7c02882f902ca245216fc2c503020b3e167809b0f5a0b3c162809b16790b3e16787af059e0b1447342cf8c72052c2e982df00a20be40e990b70d2e0b3c9ad85130f4e122416c84d922561e2c30f862121a619942b7828f0e26207c40e879a85bf0b1431c84c302960ab44ae8489248e13643c5878d21a642c49ad851313b22134427880f2046082459a81192212441c598849b0b260eb4207845f086e198430c85b70f8e1ec43c085bd16650b7624484d90f16418c87a8b3c859f1f6434987e2858b1a340a542c3890a118214eca6d00a226b214cca4f24d2259a0a5c14b08c2052c24282eb0896052e0a5829906aa279a14cc14b05d62b4a14bc92d091210c410483c7146d09e60a8883515da17ba130d2250f69052e130814b05d62b1a13bc17d0fce1e346f5915515860464884885284c3052c13c826105d60392130c0d305d60a5c13b826113890a5e17589c505d62524244820908620f1c565427981360bac56a42778636047a0cdc9e9033625b2130c6c717d9097e08c8209a30e13620cdc18309121f9c218878d15d237ac1e3818e830329148c189d88297002404d869081cb27148c18a328137039425c809a828b01444f140e58cfa026c028814501ca279c02889d702b61ed4069861b04be061417b863922020a24831872f215e0b8c22d814b0d41059602894071341051604d80e509f6014448b940b13410396072809b0ffa))) (q (q (ReplayFast.packedGroup 6 0xf560bc806904be1a0418e868f00de47ac05e877705a230049dd93fb17da0bd40b283ab82f247ac0698861168a44d4940854904aa3b7c3928c2a82cb097c056848102ca0e9e1c880d3074e11944ed854909aa102c27643a7a4aa4a7c1fb88270de505964158a25141a1bcc2a484d50816104c3c786f7143501be5f686810d1e0dec1c780ad00de059448b406f815a27cc03781dda44a289a0b2c16503ba1f9a1c7c2ed01c60c7c4f7913313a50dee12f831d23d61be40bc8173029e041e9bc825504e209cc083913486cf09849344355922e2684a0389d6869b156c9ba425f8d12097a19dc4a90946495c3c9432393aa004458c431f81c62492187d28f04d10c0648b801112cd0bfe23091f285db038c51042cf8bc23e4214dc813214610e214bc08118090a462fe85f107da167213bc2f3021e0b2a0e3c9a1038e27a2130c1470dce4454055416582ca272a12fc68f11de02b4453420387b64f120e3d22513ad02f640380ad017901be540806f1361067e541806f1365066e39e927c831b02b407141818c72245c6428bed10420c020bed333134105964ea9225133d058600880e2823b0bf44d04109895e127c1e440e58b4a23ba06cc403115d03161d983a71bcd02b634080a5815a2cac07280ad014a0314346806f0022036452d8a6314be18d42cb8bf1117e193c52e81bf0fc643f45ff84d514b1036606c8b89173210242cb84db0f1a37ac0848ac281b32c8406c80d2818b03140be8160814b02b403780a5023e06fc47240a58d1a02b40088a43015a05f44ad8489028e447c3f391b101860294596410982321d6c22940a58f160bd403780e5087618d4590884b01a6029422f8ac705da16dc591828502120a1c12b863127fe14ec0c7806281b310241ea40ad81b2047405680d98d1a039406c9183061e2d5a06cc0e50d1a00440c080d91e3a034c0b287a1030600440c68a7d119206ec2188a7f090e2ffc53c418d8022292445e8bf10862292c2438bff148d06060378011030205943d0811e830318e40c184890fce08243c5878d02321cbc6f590b1059a0a541738607052105960088c11126d0396340868d01c9058657a8ded12b503960728b2d01ca01bc3e087dd0412121c5a540e78fba0822072c16101ca460c47281bf17d601bc58f91090232034c91784d481cb05840c0816101ca05f48c18af51bda039a072c06f106e034c037910902321f0404d81612306039419d83a3163e121c26a840b24121e2c3c7904b02ca1324545911282cb434c243863502fa130c233845d08ca0d2c1a691b10e72198404e80c90aea09820b0c0c501ca00440b28a5300de12ec8a9801102c2066c0df88c511760634461419b81a601bc00888bd0d9212ec3bb8a47090e1354205878b17de434c2c7930526e644240978a4b25020c7c52882f50879063624384d50412491c3c5878d05720d520b2c06f002244243e081190412121c244893481cb2b540729183158d03960088a35002203920b0c69511790526134826703de1c1208ed18316e9042623c86290c4a116c0f781e32226095c3a493c081cf460c4ad40d9802228ea056c01114a502963c8844d0f16434c8e1919f0d3d01be346868100dd028615e8e5880df01bc05280ad01422fb2056c0a500de2fb42408011147a298c916868914c102960378bed014a460c1bd8b06814b2fb4008837b147501be5f6806f015a2394344809b165a03140be90330f16434c8318b2b014a080a056c689015a2fb424090330f161e3439790b116ea0d9c56a40ad80de2fb42408011230640cc3c5878d0e5e434c85880ad118e0d9c45c40ad837e02b406c878b0f1a1cbc85891830136004452980e5179e0bd412f40d998024fec8c18bed0902004426b83f701ce20e406c80fc81cf120426b918300224a4420586cb149102b6069918301360044525831f014b0bd45e7406f8d122fb42408011014a01bc05690330f161e343c790630aa644540738a6112f205940a391b310c60584061806901f6104c20b8b8481cf2fb4008806f015a40cc3c791150f1a154c6f5878b20c6029424084350986039c531897b02fa051c8d9812310c606340b080c322be01a439c80fb0756104c5c440e797da01bc05690330f1e44543c685530f16418c1e98481086a130c31a895b0246218c062817d2366482439c8149013a00d41d580e6818b004452140ad802202b4819878d1bd603140089183101e24f2056c481101e04244cc9033015a066a084c80f090200448c1893b20660a5c056c78b0f1a1cbc858836680df2fb400880ad021201bc08e8a6103022e6a08ec01120661e346f58481086a0474531897b02fa048c8af93e2823b120421a801117e218d452f817d27c5042600890330f1a154c24084c3023a25d45c88a5d171e2e34091886302fa18d420487990756358a056cbed090210d40088183015a01bc81993e30f1a18ec31c8deb018b2a1c9a8899a814b004426981c7014a227445f9169102e236a052c011014a2284463891305fa45a2052c011101e226446788a280df2fb4008806f014a25cc9188a5a814b1204819819f0f161e3439790b106ce0b3c5ec406f97da004423480a500de09da052c01120661e342a98deb0f16418c0288a6312f605f48b491b310c6063401a93a30d661cdc17f406f802240cc3c685531bd61e2c83182ad00de) (ReplayFast.packedGroup 6 0x24c83f45418a8a0cc228cc2550165144e10e8f448a1b189431483a906aa1972187d1d70c61029618780a4816b02d405241a983520292284c5410149063e0c780a482af055c052443388660292218c43101490cce19980a486430c840524411882202921f6c3ed0149141e54580a48a032b04052427984f20292279d33b014913be36a80a489db4d3405244e9910e0292148c2910149134e28080a48993501405244c1a4160292251d3210149127e51580a48923169c052435586aa0292247c5a1014912262cf80a483cb079405241ed83da029212ec25d0149096e12d80a484af095c052425584aa02920f1c1e3014912162d480a484cb099405244758b5a0292234c5ab0149079e0f380a483df07bc052426384c60292233cd8f08ea220a232c7090149118e2d780a488c31d7c05241498292029222fc0e1016511761ea845787ca18c2226d0a90dc510f628692988677161c198401980320cea0a4c019029103a600c80e8832b00640ca419d80320672219c019087910c600c8616836700640d940c1803203020b8c01902e1104600c846287db0064326433980320ce21f2c01922250b7600c82dc87bf00648c843db80324eb21eac01918510f1e00c91c4875b006495343ab8032414a1d4c0190f250e9e00c9134872300648a242eb80320baa1c7c0190c590dee00c910e86df00643ce4355803240d2198c0190a11009e00c8026864f053c23f4317827604fc02292ac84d309a405242d781a64c6459d42d3862e0b4c16b895c863f299c02889a6863b0d642b540a181420c7415d8858863b3b5c1608eaa814302847314319800a06b60d689b485db276416989b485d3001417842d185a232a469e82b71a310b46168876319810b4615782bd1a510a660028690852b0a5471182b71c3d0a5615782bd1c41099e04d89c8845308a41338fb305723fca133c229057e0ac47e6425f84da03da114cea71d060acc74641dd8bda242c0ee8403120d0776485890483ab122416a92a0820b1cfc88a873b21a6418c368810522c5071e2c1820a8387006491e41bfa056182c32e40259b623d5c1148efe804718d461a40198032001600280a4803f099c052401980320094011801f10a2014435341bb8e2e3b42052c54f159e27140288ac90d021a24052411f823e05920cfcbab00a228420c6c051141d06061cc85a282fb05f47d08fa70bae3ea20bec17d0bc2176c7d5417d87be3e8a0b2cc930bbe1794814411f8bba179c81340a18142396a08ec2b71d55041e07a80ef064e49fa05ec489090e247205ac427181500163468004815b0b5c48b406f9eb23e24107821904363cac6e893b71fdd001634480ad00de097c1d689e7000a097c03783ad0136272412f806f075a02d40c080b50d02097c03783ad13ea208c48c82e9066102d612f926f00df01bc056c681000a002421989e280df02b44f380050d0202b404d80b513921a0405689d700de034c05e8185134102f631c825f037e1a0405689e9017a0a544ed9177090e4a9494f8bed08621e3c30e846513ba412c26440bd81222fac8da89dd0376277a037c11d13d1001612f83e5017a097c00281c316da02f412f8005038601bc0df8681031a2dbc46a8298817b02b4037c06f04be00140e189e280df02f412f8005037e1a0403789f303ba26c2037c06f0912041c037848909b21e34858878b023e21f41d489f0823f122426c878d21622854512926713e9041e4d1819f135d02f612f8005038606fc0b28681017a2a045ca8be71326192c37587f1172a2f9c31d8a8105fa2f8c2e2866526f62f7205ec25f000a06fc0e18107023e059434088d512ce0f1c05e4165815a047e12f8005038606fc08f8a1f124a28844d689ef0c721a04511864b05fa06bc3758a170fe24df208fc681038d041e12f8005038606fc340818d020e0e3c18f89d305da27bc5118a1f135a2fb444182fd035e21f425d8319142e1f641598652820f1a0412f8005031a06fc05ac17d06aa02d420889a2816b05f44fa406f92322454912892a800b0c7405a800500de046417a86810d1e0dec0528b6d017b0a644ca87a9150502d6002831d05ea1a04347818d06f500160378005026e04bc09a825f02ca097c18e8a51020e03da002c25f0d0202f4052868f01c630049fd800500de059408f8023016a0c9c9df84130982323a08fc25f27f630040b280050eee009c52880f704aa3434131920b03de047c7f092b117e9047e12a8a8b0732444c05986310956080a05ec68f13c6097c08f8c0127f61ddc18e82f50d021a3c5f6825f05a202f40b2c0df03a902f612f8a5101ee02f4034816485a32ffc04880b5262905960b2836e823f2fb403781190d1e278c340825f023e0e444f38caf1391047e08f8a26852b034c20589da823f12044ea8a252712154c3c6929109aa28545f58a0c80df0c7417a86810d1e01bc08f82d1014a038c88482cd052a2db459393ed05321cbc5eb941d17c90dee1aa89e285a3047c18e868f074e278a0cfc431134d047e037811f06f501be168806f063a0bd4340868f0756278c0cf8b6d05332c9c24286e50531067e5f689952726067a1d5c2d1015a0c741d3c2f506a90b460378bed04be0c7417a86810d1e4fec9dd8c0123d605e41688777017a01a41ea83ab06df097c0568481074e12045128a0d0aa2152426a840b06dd)) (q (ReplayFast.packedGroup 6 0x26c12484c106b211b405f8279070a0e0440d85fd1fc109e6272805f114a35146118c031aa6310c01a809f045e4bbc610800a827b11bc31882490982139409e837f013607a66818d2d1846333c6a98d49042e145a09ec09b1a06308c6678c031aa6027c10c8c30817f019c04d8d02812f019c04d870280d701ac6114067812e001409e817f023e24fc033908108da0e141ac856905a6420405f413d927e019c840813c80cf24fc238817500ce04f621d86fb0e42167a033c46d070a0e0c49f8009000a05fc12d8067023e0d64238817505a602fe21d8c5d183e34e469a84f100a207a2033c0050956129c220846d08e2079411c81750392073403380f30165025e9db81de8107025c49f84a709320f3c041825d0002168420e83a3087630546468c97189e027c05f40978106129c24c83cf04ba00142d0841d083e10842388279012e05cc2d24097887611042378471027a05dc04b86308107129c24c83cf087e0fb400285a1083a10842368083077615641c240838b421084002841d0396129c24c83cf087e09740bf846308761104041845f0aee0aa462f8d550572347222fc05100222f04587920f1771020e00281cb039a12ac253844104f2020c22f80268b4b07342538499079e05fc64145a1894e12641e4459f97da260402889228b3b0a5478945958e9e11fa2c9c10f004d036606c88b08b1b18bc9ee45778fc227322bac5fb04d1155e3f08af68aa31f843468af6853709dc14d414d890e0532296c2ad0a59153e156829a83e307c413145178bbe4afa218c3f90e8908060028200862311a42184097847a025a148c29102910416082831089fb002421c8813027e043c94544f384e618020e1c055038513a60f2826889af118c1e544b9802226e2257c55726e90cee29a833a888b2cdc00889d8884709d407e4295902605fc14a8264881b160c1984295852a204c00280d308171a141784295902618f4111817f1e32176478d8295042e09bc77a429584ea38e4139826f1e2e3bd4184885a8447204c15e82af02fe36b428b82950066102c2068f690c7a088c2ec92c51f9e1bd437782750d721c4472381b905b51036409817f04920992205c295102605fc6d682af057a3dec019851704464b1437a86b91b2a102c02882db1c8d102e28b8223258a1bd435c8033000a00246ca80510612000c7678fc10766028c7e243c387860af41578d2a8787330c1598ca6852b0a541e143ff9a7e0adc65543d9800a25721e3c3c707b23e147bb82b11cf50f661ec83e3056239f42ea8e7887c73e0c2ea8f8687b33de42ea8f74878f0f1c2ec85e31d463f241588fec878f3fc41e382b11d42177475243c79f8e17747e5409986b202621e1ce090566384a1ddc16f03990e9e79d83631b490ca61bd8674860f0c1c8e6805114590c8e1ae850f0b7d0c3654f8e0a860f26740b889b885ef0a9c168411d9dae047476540bf806a001486284450ea21aec59280be858313341f142bb87860eea14fc09b022a0a8a133c2671cd63d0415f8f2284cf099c74f82bd1d15099e15d82c11fd107de29a853b0501076600288e68353038c4ff419180a200445bb8baf23060c7a0c6c5f101a5060602889de82fb174c2048403031a05f20bfc65905d105f68f28403174d05c60b884b909f64894028867713d105c618382f082cb04bc013416380a224aa08fc005023e0144133411f81362bda07cc02d03b1019e1ef8067004d02f620689d880b70ca41d34017800a016c01f8017037a109407c401782fa005408f805b008e4ab40bf8043002e12fc0b8829f013619640b083cb079e0fdc1c580d302ca064405e892503ca060205ec161017a1e5c89781f7035224740b189ce835305843c587970ed244bc1ec85bb035105960b289ff13f627dc05392a325b50a7e00a811f00b6011c26441f79242058c4e841a98646058c4954191851206440f289be8323011c0bf8191097e0a2423181e5079e270c1c58cc7136d06464fd828903ca26ea0c0c181142e28244df817b0ead06060c08a17080228220c0c40b0806281a0bec015023e016c02384ee82f7288c2dd8a1680b7005408f805b084212fc00a84d108c613bc27983cd030214a406984a7072e0f7c1f2817b20ae050e2e880b4823f050c348405b80b6005425f811f08c613cc0be83cf07960e2c257839901a605840c883f701b605841ef80c103560bd40da81a90e761d0486990fd017a27bc5118423142d06a6206830c8323034c4f589ff140a331c4fd40bd817a135a0bec4bf013647ba0b2c1e100222ee20abc43f08b9047e2318ada80b7016c0678107831209549b6405b802a41fc1ff869107be016c08f84bb08c6041c24e82f72149047e25d85290782041c852809b05ee143400c8630820f00740f188352511016e83f801507fe1a4488484bb087614a42688339004e07dc0c3810f05de016c22e40b582fa047c2f1816480b713f41cb83c6802b134421380db090a134c0ab93070a9e14a407d80150322041c03e8093047a0f7c220857720fe02d425d8583053e151200ac0db084e03ec98381b509a614a42a784d109d2005483f809907be12ec02d81a9072e15161f2905a89d3121426990a50136007c12a80db084e134c19a84e9090a026c00f854f02ae09cc0604191884e06441e580fb097615122a7c03f01f5152e00881448a8b) (ReplayFast.packedGroup 6 0x448c04d8161023e002417a826b047e4aac07a84d704ce045c16181d513b1028608f8009039a028206cc0090926083a058c03100420014178865905e20bbc1ea825704c900c60108005023e026c174865b0cee0364018810b02aa15b40d482a30236049c1548295055e3cda018c021027e036417486570cb6001431781ad023e026c00481410062088c074810d040611fc2b58177069e0dc40d081cb0f9213bc25980b102fe0992018c141004204fc06c811905d2195c32d800502fe06b404d810f205615b427f803102e605ec56688b682f7047c00481cb193231b415e8c7e82e700240ef8719060d00c681584ff0ad6140c31782030342415c1ba87830f9200c20a0c02101b206b431782e901361344074810d0ad62054033413f823e026c17b410d823e026c27f925720560b42074c317027e11040d093c481b306b400280210c5e0ba432d86570cee0434069811f0136002489182b5054e05040b984d102c2080c92b81750ad6433482b837504ce0364277817d022e28740bd81251d1e0b540744173800a00840a0809b023e0ad415382e92246034c0d68009041e05cc0ba81cb2556080c07a886f09ae13342b382668283047c15a811d81361d3a086c11f013614d408682b5054e04740cc874f0281066608f82b50136140c152411d823e0a7c15a410d957e14d4174809b033212ac252810d0ada0a7c08e81a9034250040d387c883530544182411d823e06a40b4811c8353129425582e9023e026c00481a120ae0dd486694010f92135c0da816103ba16241768fde8333026c851811f05a247ec111840c82ab05540a8856c80530a74204831e8043026c010819b005100c61e5838308e60d3c93040218ad2026c01482a7053e00c40f2823904b64edc00280090c5e156c2b286910cb6195ca0182a50e9e0a8c0ba8503003a00840a0819906ae11fc0d98aa1060a07246444199899a11fc1f38282828317442668337096500c633b82e880530014178809b0052010c9da8239276606b40bf825b276e001432d86570c5e47ec34286770ab615a41ea803109a206648ee815108fe05042c183eb034e09fa0a0c20b07360b8c0a04199a7664e740e3813e8063034c04d8043276a47ec1ea8569047205fc12d93b7023e0c14093879f0e8e17642f280310352406a018c25b02fe010c18281270062047c3cf80d30e8e179404d93b3001216140cc907f0f920f3c2c184cd085e35620ccc30502fe002409781f50b4606640e580f304fd06660bb829708ee009c0cc80a9017703dc033403181364ecc004939d027e07241058c8b0b0500a60bf825b023e0ba4324824d04521e9404f80bb00a2448c014872b0e0e1c2c83d86af0d7200c413c4029823e09340bf822904b61e9404f8573056600a415883158ad241fa159c035056500a608f817f0452096c3d28573049a027c04d90a5276a00a415882b38a2a0ed483a42b19fce3a2415c8fb0835300242b483d5270e0e6c21740bb800a02ec004844481770ba405d809b000a002433b91230352094c4d292251409094e08f818304a629ac819904722d5094e08f8d0715b907ee02881fa817705fc12d809b276e047c12682290f4a027c2b982530e0e1c2c386907b0e961abc35c87b3006209e46c68e910056166c05d8e8907460ecc2fa8e8a84f3047c0bf822904b61e942b9824d013e026c9db827905620acc6c5822f00560c52158c891005602ec1d183b3076a224c2fa8e9c8063047c12d87a5049a027c0bf822901364edc3dc803106aa09e415f82b11b8a3f0c117815d214a01cc11c804f1e9d0d5608f824d006205fc114825b0f4a15cc04f83551fce02ec1d183b30bea224a1aac031013e026c08f82b91ee23ec4852820d062b02dc028925085bf09e44c5424d849a223a111c3c305bd047608e82a904463ad2107c11f0012072405041fb82e226820d6c0050aba047c291809b09f20c54815863d0a3e13d431785610abe0d540fd820f03590b7e1ff8d1a841f0b4431e820f1e9a2294160c8b727b907ee08f863d06aa0b4404d8cab1e4e018c7a681ad03f64abc2dc843d05be034c1ab85d90bca3ca41608f5286ab0b4415483c3052a0bb403182af00a2251c780411b860a049c08d431589f2148c04d811f054a0ad204bc009137e025c86f89bc85a7154406942a9857a0acc2ce427984f20afc1588f7a84f339fc1598e74849b093471082b11c45093615f82b91c3d02be057906083d3473452241df955601444df41d9800e314a0b6c28911cd04f611b881a81d328044fc83fd13f502fe0748258812f12e455540839b6e385c7c98f911c8a05b47c6406b9b6e144c7be40678f5e076201dc24d023d000601d846f00020df4318400180d600ec0338743000210ec8f1843f07da0f04852809b08da0e1c272853b03d1019e033803a80d711bc3e64067862a077a01dc0670136340c033809b1a5a00ec118822f042e352c66788a5180500ee01d813d017e019c0f18005010611bc0358aa70b2e4254556406b86b2019c04d8097027a02fc696858f00a20c246a28d410a2a13040358c23017202741388c428077019c04d809703c604f4696800500762abc02889c0807708bc601803b190504f625480670136126432e843f06aa15640ef40bf827a02fc000413d80ce026c12e8d4e817f019c04d8d2d0106019c04b81e3027a)))) (q (q (q (ReplayFast.packedGroup 6 0x1182171c0090dfd0b7e004865083e300240f842dd8012204a16ac0090a550b460048e5c859f002421c42c380124c9a15ec0091a8d0ae60048e14856b002471542b380123d7a158c0091e610abe004900e855300247fc42a780123ffa14fc0091c4d0a5e0048e4a852b00247e9429380123fd2147c0091f190a360048eda85170024801427f80123d6a13cc009200109a6004865c84cf002472642638012401a12dc0091aa5094e004900c849b00247ca422980123772111c0092025084e0048e2e841f00247ed420b80123b8a0fdc0091e5907d60048fb883d3002468141e180123fda0efc0091f6d07760048e9483ab002469641d18012374a0e6c0091bb1072e0048f90838f00247eb41c580123f720dbc0091e8906b60048f06835700247c741a980123d720d0c0091c51066e0048f2e83330024720419580123d420c4c0091b5505fe0048ec282f700246c9417380123f520b8c0091c2d05b60048db682cb00247274161801237da0aec0091ed9056e0048f6e827700247b2412b80123612086c0091c91040e0048f7c81ef00246e340e380123f42063c0091c8902d60048e24812f02d4086407780124022039c14f004d014e0048edc807700241314039836e275a017c0091da100ae004871e802b00141eb800904d200247c9802b1ec205c4004802f1ca2014c7c98015202a4b9c38086b10d8204ac2ef900b02ca00246ed802f1ca238b407b809d051a001422c80c702b61d72015c02b00120054071812a805708e40048d4f1aa2163200ac009002a025c7b0401580120054770401f8226042c1664015801200e471680f51bb600ac7c98219005e394404e801f04d200ec029801502c2002c039835902b61c940f184e91fb2057474b807705161c3c0e88103027501de004807682c31ab435886b50e2a06e41cf4039801200ec01780151a9e354407d8269003e00fc9db85b50a46161c1568359012201fc1bb837d06760f94301847f007209541ef925882570054069403b80123b8400490110076376c7c9802f1ca2075c854870f043603d4095900a80ef0c241398ffa807700247c9802f1ca2075c38086c10d62086c02980691c5a03ec134809d275e088414680c706b240140ad8197210610940b6402f801205cc004801f20163e4c00a82750db2405200ac01502c200ec03b40158012005480281611bb617fc80885f71f2640540178e5102e703cc770401582c201dc00a803b801200ec00f401580120054215908304d10586004816102cb03d4770416182c2271c03b4161801201dc04bc26f003d01de00480151ec205846ed8097200a3bc48088f93043614bc2e986a500ed025e0048f6102ca002480881611bb63e4c0b98e5101de03c404b801e82e7143c2e982c482cb00242ff8f611f2638b4004900b0ba60ec401a85f3202a05940b8c2171fb10596859828f000e368c38941618012058410c8f9282c3174c004804f267e3e4a03bce5101de3b8200ac00909460024345801502c23e4c03b816c82c3002400a868b09a605940b09011255612ec8a9816c82c300247c9801f084e174c2a3860104ea39446a1816082cb00247c9801f084e376c9229341001205942e985f304da40547b0859126510596004821902c901de004815b084e402c1d185d30a0238b4106808f1bb605c4808836500ee1ab435886b50e2a000c028829282e3002410685d304723d84027933e82db0024002872c82cb09b47b0416184de3d820aac0090a1500862378020828300246a4413f80123b7a09ac00904d104a6004801e8073002474b901700724012092d0c12695047e8ef8ab4823b00cc18640178392005c0e6411b89fe13e41d48464821f3e3c5fb8f94819b049c2a585888197032c00380cc81d303a42f282ce81d340242f18f8e81c73e4c80885dd2029036e16393468137478c56f907e812f108c300405b852e02c201dc26d01f50086236843f0a810026174803b0d1227640fd803b0012096c34486590042047c04d86770b12036c79a805b012e0a8c31e879f0bc615f206dc03b0012096c010826b00b5025e136903680b7252c12089b4807719dc0288689023e025c08c81292246043a004c67701c60024344805b00a2162427d89e90c7600ec48b405b83f6019c0a880db036a2bb402d80f681c7002433b80e90d12025e04d80e302c2049c0f440098d12047c04b800907d103a634489d88013047c004805102e2046c09280e882370464028912313c1043e04d800903c22dec5dc816104a5025e08c91230d12025c4f080091649025e08f812901361a140698677021e046432c82650d12196c0108589012e079c187863102360f1c8fc8305034e0b7204bc11f02521a2433b858901361a1406981192246043c32c82650042066c176811b060a065404b816d05bd046e08c8e9b0bc63e6c15c8f72822f036c033410f8232196408f82290042026c187410d8c02034a074c30112290396135903681b303640c186ce81b307144d240b1826a0592050c515076a16648398002811b084c6e74031862a4292010c005081602c408e800505e202c4018862f0042001404d86590cb6195c33b808d21460362046c09b214604fc268847f0ad2156c05091ff02ea20d41ab808d01ca04540c4802681cb047c00484b328660f840728266814300240508265053e43b406d81ab0142) (ReplayFast.packedGroup 6 0x12722c3c38106ca0e1a1b7c08b00fe0dba2c2c3950201160e0e48052868301041a04577811a35fa2bac0df0ae50b2618282c88ae70d3c20b83f28adb17e49db81348ad7034406b8390857f06f408b80ba852b0afc14a441d885610722b4c42b01a5159e0e084250e390d4e1a9847e82ef023c0bb4563811e05e21a8c351070115861a783f28abf03ec03381170391157620984fd81be03ea17fc1e305fe10b610e863082030d3c1f740678202019a07fc0ff00cd10862108066882f105c033408b8116019a215c42b00cd024e049806680ff01fc03340918122019a213c42700cd109621280668827104c033441b8836019a20cc41900cd03ce0798066878f10b403340f181e2019a07ac0f500cd0226044806681bf037c03341bd837a019a03ec07d00cd035e06b806681bb037403340cf819e019a03dc07b00cd021e043806681a3034403340ef81de019a000c4a700010d6615684fc867f0d6419f434586b20d121a0c35906810e1e1c383c687030e041e3438387060f1a1bcc379078d0cd619a83c6884310841e34417882e0f1a045c08b078d0dce1b983c686e30dc41e345598ac60f1a049c093078d13c62ac83c686ef0ddc1e3437d86fa0f1a1bfc37f078d01fe03f83c686a70d4c1e3435186a20f1a277c6db06e913a63d383d887d70fac22c44c989520144490449589d2014450a416382c611ca238c7ad09f511a62778051103910a62788051103d064e31c8192880701441ba43e3928a13ea1d4c05109450e1626a83378f820f1a188c12d004d08762b483c6842301441c2831e811b0f1c2148066804b00940468da5043a3ca2046c21101190b1e02883e709c9023e047806681d303a400a41a78752011c0d391c92149069e8f180470a52369c88383a921060b1c0d38269066e156418841a7a1060ea429481a6875314a40238da707510f0e7f883e30bb2178c7f640fb81f6019a1d4c3370c610e261658d9105e50d961c4836502690e26778846907110d96778852906ca0e26244845686cb01042948da71de209a4320845686bf195424e42a787120f1c153835f092a36f21afc35d06ca36ea153c389054e0f1a15bd3f506090696342854901a5068e0d181a4854f3e846df835f1f3d069e2ac83a8834b06940d3836e843f1324201847083f7279c02883c28383070403341df854e07ec15b81de8437095c01d41b7843606dc10f81ca89e7097427941818302128a2abce0f1be2075c7034247848e089418c45538a7214d41f944e59342014423243eb80a22452120c24107d500062368001197d09361268014892b3e741b18fa084b7125418f419f957a0a620a0c1e9028213942ef825a82fb05f40cf83fd093312640288a168a9f17fc069441f883e0f1a131c5e300290936131824d0bc6088a13fc16d04fe072a122c245063103f607e80668a5f17f414c425f84be019a10ac52f042a49ea2a5c62705310bc617885e50bae0932178c1ab0bb2094a117c22f005d087e17882b2836f08c410f81b68437071c081821b032909fe1b1828e84c717642ea81ca845308a41318363044506260c4827f06c60aca215c42b078d150613183b10425026e6bf809a8a634edc1e881748a5b04d495c803a810b02141e3452ba262462a1a7c34f078d038e09380e28a4f43341e3451d87ee101c1ff451784ea00ea0dcc1cf0a3a1bbc08e87110371145625280511351144e28f86308973247c0288490819b286c02884b8800b00140664017800a005a014c00500511436002855681b3001406c450b800a15da18fc005063d0a76002829c82fb00140be4191800a064205ec00501790b5e00282d6833f00140cf414b800a052a053c005014d049e002812680c300140304509800a162224ac00509290c4e0028312814700140514507800a4b5a282c00515c114060028c1c839300140e444fb800a2cf2278c005109d13be002884c89d300145d744d3800a299a264c00513f513060028bb0897300145db44a9800a25fa252c00514d1128e0028b32893300145d94493800a2efa248c00512f911ce002898688e300144ff446f800a2bda232c005148911860028a6a88bf00145394459800a24ca182c005060911160028b36887b1e1c1218318816312ec83b80b08873170c2aa8600885f10ec000907e88470954094409181220f1a0aac155083b0e241e34185830a20a204ac095078d103693483670dca0d7c2a98862881714141fe82bc87ff48141e343eb92960c621f4c00508020fe45d643e7800a11121f0c1ed026900e6002803887af04a401d85270b610f3e2cb8014878f1fa41e342fd8b6e02fa011c64b05fa008a1e3c005165d0f0e0028b3a85db001417643bb835605b41af828e876700fc09a41b5836a019a183c3070aa10e7e00289d88737095401d426584de09921c2c00513f200440cf4375800a2cc2096c14f025a05d20a2c00502890d5e7cc8db906c63e5a0a1c14301a5046e2988b6e8013002408d410f8012043a074c00901d1020e004808280d7002403541bf801206fa1aac0090ae90a6e004829a85230024148433b8012124219bc0090a190c5e00484c8862b0024232430f80122daa0ddc0090375029600480a4861b002429643078012153a0a4c00902910c060048eac85ef002428442f180121b7211ac00904690896004822485df002428342e98012)) (q (ReplayFast.packedGroup 6 0xc62055c0110cfe00e400880ed084a01840e082ef024602ac0d888d701f215ac07d40f987ca00341ed822f013102ae008801d0d16034c09184c501da100407c842501560d1402080fa824713d427c8475029103e60c18011096e109402884d707920f2c0fd838b0b1e141c32782bd24bd02ae02580610022070400e868b01a603b42008425055a030c07780ab03fe048c038832b0632078c07c40ed80221a2c0698425003a01840e0804b028e082401c80fb018602ac0c28123065603b41e541858ad60ada055c05108b2058c055903b0309048e008868b01a6064c17c812310c646143bd4193835e46cc8348192828f004434580d3084a051c1e5837d01d1064e028847310c6124a0a3c061002200740e0804b01db118c0fd858f00221a2c06980510072036431c864f0fb21f8c86986df21f2046415b867f0156455424981af08c102ae02884590b8a058a00ec01100c20704274801100c2070400e81810156037c20c80fb096a1f5c345868711ae0ba4651813103de3bc405f85c908ad02ae06f8419096a161482c80fb067208bc166401d83020824008841901be098407d80df00221a2c20c801d0116161403f8561069e17242e683ef095a0e7401380ab0702478c9a58134815702ac34393fe8157052415091fa803b0184034820d00221a2c06980df083207040258549059a0b5c04c801d04b216dc2e682bf0156163c09a81ef063a03b2055c05100720afc0c985e9028e1eec3e2887d0da602aa16bc0110d16034c2a4848b00d2012c02881ed076600ec01c82bf0326051c16b83f306920db43a9875910fa1aa4055c0ab09250b5e10685cd04de16645ae42cd896e41641ca912d01310986008868b0832082418c826100d2022404982cd096e0e5487083c908ea0d12166c0d3009600e40c981270599064e008805108be0be426984c703260b52166c01100a20d9c249868708ce07ea15fc051080e134c5a7825b0819098600880df083203ea07cc05103360eec6c380f880c3004416a801100c21094201801100c210641d4801100c20f1c069808d0832098415f867f065a120c2cb83f7071a46f41a5877108622b5c0b181190a92158c18c42bf81a6004402884c10cfe46f424942618022018421283c704c2033a155c0d30022014425491bd0cfe11ca130c011096a192406981e3043614cc1e7406180ce018404980ce80c3019c03480fd0186044c03080111afe012c15f82ab002235fc0288261169e13041fc805284c3014416682d704c246ca16bc0510922112426442cd894a0e4c26942bf8682019a030c71d0021012e1668011084a13bc008804b078e034c1e782d48097004416684250d0e07ec1e380d30cfe106402884a307ee163c02580390a0e060c32780610fb210d48fe84ee809712d498e8ca3084a012c15f42d58d0e07ea166c011022e06f407e42c7837a138c24d80dd07de11ec1b542b7866a3132108c6870021082633f801083ab1a2c008c05107ce014406c8039056e08440fd863900a200442228481206608249b2878b0b1e1cbc0ea42b7842207ec008805108de419c22242098022120410442ab811e033a104c119041200e213ec25504ae009c19882a1059909a622084a7095614640134133826607b4179423b8bf614ec18e4231a7f6009c099808702f1085e9fd8027073607bc12a823b056e10ca108c677042e00e42389225058d0066004831508b619040f7801908ad064624d84ad04d1039e87c8038818b054c1a94011842e00e40288c070306064433e868503f618e4073801121f2493408c8211018a1e2c3c6872f2162439c327858f025208c4124915d05cd031626184d909b6115406242118422460c24a40118d0a07ec31c81830022130c02886d71bd61b843c687e509b2136c3278455081e0e94108825b07c50646069827d03f619dc891811921f237ac3c6838527de064213ec0d301ce09f46f5878d09aa136c9f7817d0322173c2ba427da1f2046422980e70c721924069827d002a4d8c3278525090e1f8c95890fd09b615d40be427d8c92014416b42318aa20756094824908d60b9a073c03901ce121c19b40f7846a040c07b81d50c5e08649ee8194845f0954190421780a21112101c3c1068505ee29a831c82d7024c0334159843a0c62089c0df01f9033e18c805582fe08bc0b5812902fe08c40bd816b00764edc282803f0a3e0aac2ce820d0406085c2a685350af603f418e83e500aa0ddc048847f019e09f416a40cf8226009c0678158842f167415580d30602167c10b8ebb0bbe3ae22cfd32d1da90c060bd816b0b3a03c41414203840631ba13ec54d04fa03f2155c23102d617e4094416b8b3e05ac2ce830082d716740b58c6f18ee080e10b8c7c82d708c4106803f276e148c28282030b4a4fec2d3831d09fe495c0b582ab0599169e118803f276e141410185a527f6070c2ff80fc8b4b08c410690b50131080e11893b70a0a00fc291837f01fa070c2d2810b0405169611893b7007e0dfc07e81c30b4a044c16645a584624edc2828523040708c410685590405168e2dc80988b3f167c0bf441b8836034a118c23102fd16760bf859d0b3f08bc0bd459d914a08c609f8231005d166e2fe80d285ab0b5401c4355826a0d542ccc51f063916461a78417070516362ac80d286a313c41a84589883e1214300449d890a) (ReplayFast.packedGroup 6 0x157c00e8017017a14340238009039206ec1688ad11d950026023801d002e0024852842f09a200dc14c80490c4e18c48e4821d077e0ee43a68030806f007400b80bd001207ec28690a5041a174c2ff85f7038e040c0e2820f0c2600dc8654031808e14a41a19109068900be00b801d214a011c11e803125820f0409480bd00960724017404b884e03d407880d3075609cc1e14031802e007401880bd02e500c600b801d017a14a400b90a5046e08f4004820d008e024c1a1819f074612140948097002a0654081863304ea0432011c47f096619cc0d7401d802e429400e85290046159417784568047005c852801d00460ee41df83c100960024217819f006204a4884812f0532140402480af0966016c0da818a8047005c8528023012a08742168479070d008e00b90a5003a01fc2948047068a12ec88480b1010201940548503004502a6294842f07ca029e02e80fa80ff012c00e80170a52011c00490a5085e121424783c5077a01fc1a2910907ca067c9db8501053203ec02e8049075a12ca03fc3e50859019625083cc8097159c00e402380960f341cb8330803b005c85280472392008c00b90a50a52011c1a180950c62007423c84e1070d008e00b90a50a52011c1a18009043a067c00b90a50a52011c1a1821d012a18c423c842b070d007604a821d23c218c2004c009034d005e00b91e3003a454c09b8529008e0d0c0488175025a473c0a984f1004e09f40688926803b078c18c801d00460f9c00c4023803a078c18c8019002e069c294804723c60d0c00e802300ca17d40cf406583c613bc01180d306320a24032865f053101960698065081206aa032c5050156189c0d5817d069e037421b905a8047110c33e847109d207ec0a2846908522ea401c401d802e078c18c8529008e0d0c8f1867f11ae046434580d30aee06f400e802306ea12e424a831f05120192011c529008e005c8f1834303c60c6434580d3003a15dc0de88d7023219fc073828908960ff401184c90a2a0334032c2fb0209008e00b91e303c61a2c06983190a52011c1a181a703f6007407382890aee06f404688d7026219fc0118163029614fc01c40238c6a2a8c17e8af2803b074407340198392015200bc0170d16034c00c803903c6019400e83190d0e19fc0fd80230512029c16c83eb1652058a011c68b07b2119427d802300fd029e34580d30512040a011c023069e03aa032c0170d1614a4023801903c614142178065063a14ec29c85350a6e1a1c33f88f70b460c640fd868b01a600e400e807f051201aa03fc3d908ca029c01184fa80cb019400b81e3008e0064212831901f6026402c81b680cb005c2948047068a15ac46b401d884a06f404d4017803202a40e48117003202a400b8627003202a40e48107008e10bc00c81e30a0a00742d180a903920c641ef81b300fe068c03280fb1686109c062407f808e006405481c907be46dc00b401d803202a40e4801703c6045c21083350632011c21780fb255601fc1b981a3019e0e640598743003a025a067c1b30cde0302062c42f024102a60f180ce80c318c41b8847e803300640ea80908033159c05484b1095a07540d881ef003211f4294806106be0de43184061853218c4278837a803310bc00c806106e2067a054c1d5036207bc0238505085e02a406283150a9502a6282812d004e0e6425980a9084203ea0eac529008e07a20d8c1ef0a52011c282842f090a06c40ff834503aa04b401380af025107fe242841f03fd07be1df83c5097607bc2948047068a02440ffc12901f609d42ac858883df0f142118529008e12ec1a28091097e12dc282842f025a009c2a580c483d3509c1a241d582a6410a0e8c2d909d106c6213849c835f1824227419383a20d8c149418f802a058414b80a18ade0282007c00f043d0476007811c8143003c0504083801e020a0c2c00f064502f600780bc8307003c17640ad801e02b2053c00f014d051e00786048173003c05c4143801e16ca091c00f0a1103e600782da816f003c05b4003801e000a076c00f13c103a60078a1c81cf003c1cf40ab801e288a052c10f00ee177412940618cd20a62028c27501f5012e21c80d3009614d4074404b8872012c069401184de0902004c0090022429418b4011801e004416e850a8013118c18a864100120c5c09a852908b9004600482a4801f003c29e8010801f02ac00784ee80970bc400a400f8022003c478401d84de06da007c04b0022003c04680ab003a07ec46b8ca30ad60d9407d401d803a0ff41c680110096165c46b811919460cac1db87670dc2039a025c0110d0e012c03080110382007405581fb001e0234028867f0072036434580d30816014426984b9169e096c9c9400f83aa03b4069854900a2007405583e9001e163c1e9801100c2070433f868703f6048c616904b0f7e17a42dd84fa801f0824008806109c2137c1f080ab042207ec076820d003a0f4c0e084cb00a21a2c06983e9014a03e40f7812300e230b40ff8755013237ac094929304ae0f9401c85b9249a003c0f4412380a20aac24840f9802201841f080f8814b0294651834309ea13dc275814281f307041c440ed863203b42c781e3003a02ac008804b00a200ec12480f903f60cec1f4867b024e0b2207cc0510096036401c80110c72193c3ec872f05ca19fc09340ed831e))) (q (q (ReplayFast.packedGroup 6 0x20cc01280190a1a4edc05d81c900560d341ea81570e6a1834036859480570c64013c18301ed006609a8009084e034c21281e307c20c6400c828900d603d403d8216804b00e431c844501b22e4c952401f8c920a62009c64900121094297851f05de00242138421084a133c009855b07aa055c02d837b0c560aec18181150f0a08bc15140138a3e08ec18e84ff00260c3422d850c80270c6412e81f705060c0c05180d701a203c400c823107a205e2008c0b5055207840c28292801f00640e4816b0631002600483a3008e121423180d3003a00e4008802f04ba055401f8013053219c42e7800f04f201dc0ae81e10342143c170809f000602e40fa86b70a921d2c18c8833055e43140478d9103b9003e007801f03960aa418481c6803f179c14781710276027c0a140138012011c24280d3002200bc0aa825d0212168458982ef096e19fc27181bd082a03bc182805680230074008803a801b02441c14009801a0024009801f0abe0224009800d0012007c2af807d008e00ec2ad848f04aa121428f8463004e009407e81c9206e0c0c14c40258a2e09c402d8298803f023c052823e8027002401d8255008e147c24783e5090a0c6400f80250026024403d831d004e14e429d8aa508820c9a012c01f0632002401d8255001a011c242851f0abe006408b83df0056009402c80e5004d00ae08b827302f60dba012c00d0632006408b8047090a118c012401f863200240068047090a147c231801f0abe00640458117063a05ec29d8025891a0a6200fc087002702940154009808e147c00684850012097401e801f0026010c01f81ed0abe3094012817b0091009601282808093479c1c140258a1a060c18c820101ed007e023825d001a00240848025007a007a012c0d126d9007e28f848f07ca097400485a1162607c42828025003d00f6023851f091e0f94006846303ca08f410e855b07aa03ec2ae855f087e035c068802700da053c280847e801b011c242848f0a3e132c25b8567001a00bc12e83c91626129c1cc839507ca19fc01284e302ce00f407d804903ca08742ad83d5004e01b430891fa809300bc651851f091e0f9412e84cb08c6007c0f6805f0a1a0c640fd80ad00de1854076401f83e2009c2c583ed003e495a01ec23d01de4f74141400d808e123c28f803b04aa01241f2856700ca0d6401e850d009600341ed404b85be0192024c0a5005608fc18c404780960f2a020c1670a6a0c7403e85930ae100962dc80a6804702740dc4021806200bc0108025004601040548786804700c40128097005e01cc02e80230996133c28283070531008e0108025005e252c0188025012e01cc0238021005e086c1f2804900fe13fc01d820d00c201647f5802f04360f9402e8255093e06cc0a7811100321a2c33f8647004501fe010820d103601ca024c47b08da150c0244073804a0084017822480c300bc220849f007501762318364809311fc1b98ce50686037c9b44025805e0084024802500ba00ac018804700420124012805d005e086c1f2803b04aa08341be92ab087601841988aa50b4616e4039925680c312ec21d84ff063a0c1c28291530b450176017803b04aa0834018826d01f601641be92ab004e02640979108804b01240188047004200bc10d8ef1068e10ec01283e5041a00bc1604025809200c402383430ab2034c1a3843b1de20094010802f075e18bc7a9806100ca042c05f817c809300bc0228064804b0084018802f004a0104054802a804b00c4017821b008e008410683e50cfe132c0128343068a00ec345871d0876095418e925727ba0f7c46b804902d2017492c402586e200bc10d8031008e008410683e5099613c4198843f0d16034c1be867f007609540d993dd004a3d4c18281270bbe3c22024c305050d0086017807f00420a041438319047e01040e1827705361432011c3650a590086024807f063202540108081087601042688031008e00bc10d803b10f609541ef802324ae33942a240238062025c242801d01a5008602084d10062011c017821b00764aac1a2834704aa025c0108373010a0f141de846307be009c0c38022809300c4023804906320254020834501250256018802f0129012618c802f009200c404ac03b04e203ea024c031008e00bc020803b04e201241a1809a809300bc01d8255026a00c4023821b22124efc182843b099e0e3c2dc90c107220122040c0410062011c1a1809280ff00bc01880a900fe09ac017803a80ff025403f8031008e00bc10d8319040e0cc4040802f0436081c198843f040a04d401d825500ca4efc61c80af05c61432057c50505d6049204dc09301f502560178319012a09ac01d4095806200bc04d8095015301040524095840a0252052c03b04da03ea04ac19d0346025204dc0e104aa0a1204ac11701810206017860b03be0b2c286407f8062011c017821b05ea0c64103812300b70e3c19440478a4a148404b4031805e04d4023842b084200c4292848906f2115a023c02f05ee04d42fe8135008e011402d4065859e0bcc286405b826a14942969123067d012e0178134808f1494101403784de10f2018c1350a4a14b2017c529008e002400b802f084a0d0a017c017011a002200ec0a5021e179c2ef8222802f002404d867f037a0c14004809b037a005c00e867f017a038a004c01d005e) (ReplayFast.packedGroup 6 0xf62a38d891caa395c6fc81d9028d00de013800b044e09742a3803c805700ac2a38051003900ae001803704cd002e2c0800b0146009c030825d000600ac79f8e0d1e7209bc77d804d016238f2026c0030056002c01bc0ef00a500ae005802700c2097407a8eb3001603d42c080a304ba3abc137800b01ea009c12e802b1d5202c4700402b84ba002c07a80f11c65002e013806104ba002c0158031006e0e9a015c02700c20974001802a8017009c030825d0006002c015c0511e7d002e013806104ba151c018802b009a09bc6cc800b1b02367c6bb8d97016300d40f580f88017151c650800b1be238dc1108e3a8017002c35586ad21521ad407c8556809b018479d8da51c7e384401a823300164bac07c402b84ba03cc21e827b1d65009e12e81ad004e000c70d802b1af203d4702402b804e000c70d80311c320d8c1168c53009a37d40798e04804f151c013802b054e0144010402b804e144412e8547006200aa01ec0f30632097c121402b844a05b413f828f03b20472013c511004e027408e822b0205009e00180c701e206aa001c03d000600ac2c0802701460a3a013c02b04ba00f401383f700a238747878dc1028e001c3b040378a8e00da015c02b0029000e01e850f06ba05c41d88035065e41c400140af869e0e02051c0a30a4a015a056d2ed0239010e292804300d20ffa054c059003d005e30e862708e2005c3314013a55a03b2008c013002102061e7801080ff0204008407d80fe0042004c011001201f200ec01d0021029e0048586814b00240d340a380120d92050c1410021026e28e801080df0044004806e80db0024036801080030024000801081330044004817c805300440048028812f4fbc008409582360042049c3250021022667d8010810f14fc008407980f20042042c24f0021020e3fc801080f7508c008404b8012012c008407389aa0042024c01100120122023c0110012011a021c043002101ae663801080d3004400492e080c31774008405d8512004202dc5bb002101662cb801080af0024125801080ab177c008404187fa004201fc407002100f62f380108057178400840278bb60042012c4090021008e2a480108033006400840178c7600e2008c9110022005a00fc00909dd004600484ef0022007c20d802301fe01540298319080a024a011c0df003f060400f80c3002202ec03480fd0ad2121c55a878f20960da41fd917101ce00e418d850f0186004407e8569156a1e34858857d03f618e4327858f076a04a40b880b504d60b14701401f87f6004400f856900a5003e048800e803f047c0af401b8012366a00bc8f10289004600888f10045004600880170036009c21e818d04c9006e00b859b0269005e008801b03c60c645a1801f0022166c00b8041025209ac00d81e3063200bc0918015004a35ec6f180a11bbd00960398357046638c480e80a12031007e008802f02a9005e00b84ff005e0044039802502aa03cc00b8041025213e400f850304d6016a012c02f0055005e012801b00b2004400b402b8b360552013c02102a9009600d802500b1008e00d80110046034406b8117039204cc18840238022153c07d401f810608a40c48245031e350c10c81cc803700e400d891111e2039c05e814503a61eb200dc011036a006c4888061005e01cc0918305003d006e00882d300c200ac18c853108ee009a00bc05d046a0c62008c0ef01ea005c0c6801b01ea005c0c6802304ba0904135891102460084008401781de244409a83b3002e00f403d80250b1a18bc11e803e802f03d44888129024604d400b806b002100fe452850502920a1c21f8305036a168a00dc03b050608dc010805700760a0c5ed803f257604f40f982690a0a0d4400d85a28027174c00940818ba6067a03fc5d3063901f62e988cc80f715b40694073883a034a037c5d30a5901b62e983d680d713cc06940018ba60002030c30701a5017625780d280b30a4406940578822034a025c5d327fd01262e98fe0808f174c8d640438ba64af2020c5f701a500f62f980d28057159406940258aaa034a011c5f901a500662e982988027495c18e40098012006401180130012109c0698025027e05fc2ee820a804b00940fd80230026002421380d3084a10842db813f02fe0c3c2f1801507820a341b0803926ca0b0c22240258012109c21282988047008c0048421084e034c01285490632079c00980f5006200ac2478456805709fc13180d2804b008c004803101e603d4009842708420fdc1d180d304fe073415a816505160d6c001809d009a1adc35986fd20f61af4012812902b6163c27380c904a215e48d54025809a034c12e824d04de07f41594023801200c407980f50026109c0698421087a00ec137802504fe089415a81650562008c145402584fe1774114401f83260aa2009c01f05de00242098427084207ec0098535004a04d401d83550a3e0954137823f00ca02240204025803e07ec00985b70a8e002421380d3084a104c21083f7004a04a42c785e90f8a43f4952849906961912012c009084e007c0fd80130842148c0bd81e30a9a104c1778167006210941398275017620cc2b8874f01b60a8c0ba83130391007e004801980620c5a009c2ef001200c42098427084210941fb80130e5204d409485230492007c267838f0cea0bd4181826b04e2)) (q (ReplayFast.packedGroup 5 0x99c06586bf0de202f415681e30336146c0ed401980121392008c00103f612f4228850d255a448c01782dd008a006c0df400d8002003406f8101094e0d3c0fd80fb011610dc293862f014d003600081fb0d0e002401480df0b06024407d400387e20fcc00184cd032211ec28f80108013065c004800f01be03f407d81c902de0192004c001001202940fd4009803e065c006804d000207ec0048066801b00040fd8687032e072400c834f001900660cb81c90032007418c808f02a9007600f80e7007e01740118fa08033065c0e4852309fa03bc04780158aa601f2007c00105a9002606a800e800711b46d44001803e039c001803f000201041fb803700ce044c04880148003007c040801f000600fc1fb8649001203bc00080430ae602bc28f80688003007c0738001000607040208037002b132428a80870071002600f8003007e01043248009005e16440c0400980de147c1234003805a039c00a80090c92000c0d5801d00ba147c025806f0b020c6411c80348007002432480690af6147c03b800300d9005632480268013002401880150002137401890ff01d9005601c801f01ce120c19680590c7204e414784470232017430a831906661432004c08d0003039c00f80010c92016400a804900120174029851f0096028403485810436008400c862f00c2017c01a80550a8100d6129815d04f206840d4809f006a113435980b68013007c004800100b2005432481ab007e026402180ae8013007c0008059002a192428f804b00d215fc0d5809b0131000600f80e70002014c2a38059002a192402380570b020fdc024803b007202ec04280df00ba00240ac403b86fe00ec11e807c8003007c0298059002a192402380570b0201a402480f300760064000862700c3133c141823900c5014e324807e808f007c02c80150c92147c03f4037803e014c01b804708e201ec0c040538c920064023c02d0c4e0c0c289804680a302448ee404f812e007a023c6270cee011a026c03f00a500f600f838d00d5001632f800513c900de20c82c680670024029402d81520052015c0df07e9009e29280690041002e01f801e800f01740734003801614440138227000e00ac030800304260684018829f039e1bb485481d704de0ae2015c09d0239001e0138061005600b407880f51c6a00ac01680f1004e002c113851102c200cc08e800704de08540cc402d805600c4013800b044e018401b803d005a01341b181f90dda42a413784971c8501360158037025500b601380610016089c0158031006e00f4288826f005a35d46c18033023a001c10a402d8a2207e401686f50d6202b403a804f1be5) (q (ReplayFast.packedGroup 4 0x126400081770632001c0d2802d0679000e0da800b02a2000c018800102ee4ab418c80e9000e0054147400b800206d40058003003200c4009400b801606d40194011807a002c00880330002004401e829d000600c400c92ad05f100660018031002a006418c8007051d006600c81190ac5004601e829d00220be400a80190036009408c8515000600c4079803506320ccc0154035800201cc3c7904b000e06940498089006a16dc2c7834903220fd201ec001004619dc020803d053901060da8050807b052c01e85148047105c001401d801e008c0a2804f0f1600fc020801d08e10106238805b0301008e0078001000600c4956814501da00040018031082e006400d80150232008c18c84ed00570a5428640238002000c20b80730f1e412c00380230112024c01a858f0b6e0d240c8802a807f19dc000401f85fe007a01dc30b01cd00de29580e6800300040fd4035829a007a017c3a101cd00b603c801e8053074c073402795e6039a012c083003d007633380e680370f7400f4019a3e6007a00ac32d003d003616c80e68013009400f4003803e044c00c800d007e037c00483d30006007400d83188007000400f800d007e037c0fd80270632000c00a851f0a4609947a94027803e044c00c800d007e037c00483d3003708340da8173055e) (ReplayFast.packedGroup 2 0x3c0a28003001200040178029007100060008009009e1e2c8698007063200fc01c8005024616dc00b8021003e004a004c03f08e1001e01c803f02460024003863b0155001e001800d000e00fc05580270076025403880228013000c0048007001a00da001c4e9003a003c01c803d002206d40a8800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29588 : (runProg 6 (evenMask 217) (s29588,get4 s29588 0) p29588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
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
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h46 h64 h70 h78 h81 h87 h88 h91 h92 h93 h108 h122 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4075 u27 27) u91 91),(R Z7776 u30 30),(R u1 Z3 1)⟩,⟨(R Z959 u23 23),(R Z5153 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2055,(R Z5992 u92 92),Z2055,Z2055⟩,⟨(R Z2889 u88 88),(R (R Z6917 u16 16) u70 70),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z175,Z4620,Z175,Z175⟩,⟨(R (R u87 Z1196 87) u88 88),Z5305,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2243 43),(R (R Z6257 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7238 u92 92),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4868 u8 8),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u87 Z1606 87),(R (R Z5593 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2513 113),(R (R Z6457 u30 30) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R Z7409 u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u45 Z627 45),Z5015,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1884 u108 108),(R Z5715 u93 93),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2714 113),Z6733,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3733,(R (R Z7646 u88 88) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z7813 u122 122),(R u65 Z28 65)⟩,⟨Z999,(R Z5185 u78 78),Z999,Z999⟩,⟨Z2088,(R (R Z6064 u70 70) u92 92),Z2088,Z2088⟩,⟨(R u43 Z3016 43),(R (R Z6990 u70 70) u122 122),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4749 u8 8),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1290,(R Z5371 u93 93),Z1290,Z1290⟩,⟨(R u109 Z2319 109),Z6300,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z7283,Z3325,Z3325⟩⟩,⟨⟨Z471,(R Z4914 u78 78),Z471,Z471⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5655 u27 27) u91 91) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z6510,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3560,(R Z7445 u92 92),Z3560,Z3560⟩⟩,⟨⟨Z750,(R (R (R Z5061 u27 27) u78 78) u91 91),Z750,Z750⟩,⟨Z1939,Z5755,Z1939,Z1939⟩,⟨Z2770,Z6787,Z2770,Z2770⟩,⟨Z3774,(R Z7673 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4296,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5239,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6130 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3139 109),(R Z7086 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z4774 u8 8),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1327,(R Z5438 u22 22),Z1327,Z1327⟩,⟨(R Z2381 u78 78),(R Z6342 u122 122),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3388,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4940 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1779,(R (R Z5673 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u113 Z2616 113),(R Z6570 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,(R Z7477 u122 122),Z3618,Z3618⟩⟩,⟨⟨Z821,(R Z5086 u78 78),Z821,Z821⟩,⟨Z1981,Z5781,Z1981,Z1981⟩,⟨(R u87 Z2817 87),(R Z6826 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z3829,(R Z7710 u122 122),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4496 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,(R Z5266 u93 93),Z1139,Z1139⟩,⟨(R u43 Z2218 43),Z6202,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3232 u64 64),(R Z7185 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4830 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1477,(R (R Z5463 u22 22) u93 93),Z1477,Z1477⟩,⟨(R u128 Z2481 128),(R Z6394 u122 122),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3458,(R (R Z7366 u16 16) u30 30),Z3458,Z3458⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4994 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1851,(R (R Z5692 u27 27) u91 91),Z1851,Z1851⟩,⟨(R u124 Z2669 124),Z6620,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3672,(R Z7535 u30 30),Z3672,Z3672⟩⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2023,Z5856,Z2023,Z2023⟩,⟨Z2852,Z6857,Z2852,Z2852⟩,⟨Z3877,(R Z7743 u92 92),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4081,(R Z7782 u30 30),(R u1 Z9 1)⟩,⟨(R u87 Z981 87),(R Z5160 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2063,Z6000,Z2063,Z2063⟩,⟨(R u113 Z2930 113),(R Z6935 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z179,Z4692,Z179,Z179⟩,⟨Z1219,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1219,Z1219⟩,⟨(R u43 Z2249 43),(R Z6262 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7250 u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z429,(R Z4879 u8 8),Z429,Z429⟩,⟨Z1630,(R Z5604 u93 93),Z1630,Z1630⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6466 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3522,(R Z7426 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u109 Z659 109),Z5028,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1889 u108 108),(R Z5731 u93 93),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2725 113),Z6745,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3756,(R (R (R Z7650 u88 88) u92 92) u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R Z4172 u78 78),Z7843,Z35⟩,⟨Z1003,(R (R Z5196 u27 27) u91 91),Z1003,Z1003⟩,⟨Z2093,(R Z6072 u70 70),Z2093,Z2093⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7003 u30 30) u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4757 u8 8) u78 78) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1305 u81 81) u93 93),Z5375,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u109 Z2323 109),(R Z6310 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,(R Z7293 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z478,(R Z4919 u78 78),Z478,Z478⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5659 u27 27) u91 91) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6526 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3583,(R Z7450 u92 92),Z3583,Z3583⟩⟩,⟨⟨Z758,(R Z5066 u78 78),Z758,Z758⟩,⟨Z1949,Z5762,Z1949,Z1949⟩,⟨Z2776,(R Z6796 u92 92),Z2776,Z2776⟩,⟨Z3800,(R Z7679 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R (R Z4471 u27 27) u91 91) u93 93),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1042,(R (R Z5250 u27 27) u91 91),Z1042,Z1042⟩,⟨(R Z2177 u46 46),Z6152,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3158,(R (R Z7128 u30 30) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4783 u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1350,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6358,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3417,(R (R Z7340 u16 16) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4954 u22 22) u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1784,(R (R Z5678 u27 27) u91 91),Z1784,Z1784⟩,⟨Z2647,(R Z6578 u30 30),Z2647,Z2647⟩,⟨Z3633,(R Z7506 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z826 u78 78),(R (R (R Z5115 u27 27) u78 78) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1991 u70 70),Z5791,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u87 Z2829 87),(R Z6842 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩,⟨Z3845,Z7724,Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4508 u27 27) u91 91),Z141,Z141⟩,⟨(R (R Z1147 u70 70) u88 88),Z5270,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u43 Z2224 43),Z6222,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3238 128),(R Z7193 u30 30),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4841 u8 8) u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1492,(R Z5487 u22 22),Z1492,Z1492⟩,⟨(R u49 Z2495 49),(R Z6410 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,(R Z7385 u16 16),Z3465,Z3465⟩⟩,⟨⟨Z592,(R (R Z4998 u27 27) u91 91),Z592,Z592⟩,⟨Z1859,(R (R Z5697 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u124 Z2674 124),Z6657,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3680,(R Z7586 u122 122),Z3680,Z3680⟩⟩,⟨⟨Z923,(R (R (R Z5137 u27 27) u78 78) u91 91),Z923,Z923⟩,⟨Z2038,Z5871,Z2038,Z2038⟩,⟨(R Z2861 u64 64),Z6869,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3881,(R (R Z7757 u92 92) u122 122),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R Z7787 u30 30),(R u1 Z18 1)⟩,⟨Z991,(R Z5167 u78 78),Z991,Z991⟩,⟨Z2078,Z6018,Z2078,Z2078⟩,⟨Z2963,(R Z6943 u70 70),Z2963,Z2963⟩⟩,⟨⟨Z185,Z4708,Z185,Z185⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R Z5354 u27 27) u91 91),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u45 Z2310 45),(R Z6270 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3314 128),(R (R Z7255 u92 92) u122 122),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4899 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5619,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6478 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3546,(R (R Z7432 u88 88) u122 122),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z5041,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u45 Z1905 45),(R Z5737 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2736,(R Z6762 u122 122),Z2736,Z2736⟩,⟨Z3761,(R (R Z7655 u30 30) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4207 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1007,(R Z5209 u22 22),Z1007,Z1007⟩,⟨Z2097,(R (R Z6096 u70 70) u122 122),Z2097,Z2097⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R Z7011 u70 70),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4763 u8 8) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,Z5381,Z1310,Z1310⟩,⟨(R u109 Z2327 109),Z6320,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3357,(R Z7301 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z495,(R Z4926 u93 93),Z495,Z495⟩,⟨Z1755,(R (R Z5664 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R Z6538 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,(R Z7456 u30 30),Z3591,Z3591⟩⟩,⟨⟨Z775,(R Z5071 u78 78),Z775,Z775⟩,⟨Z1956,Z5768,Z1956,Z1956⟩,⟨Z2781,Z6803,Z2781,Z2781⟩,⟨Z3816,(R Z7690 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4476 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5254 u27 27) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R Z2204 u108 108) u122 122),Z6174,(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7141 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4794 u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R (R Z5450 u22 22) u27 27) u91 91),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6368 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u107 Z545 107),(R Z4961 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1818 107),(R (R Z5682 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2653 u60 60),(R Z6588 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3641,(R (R Z7522 u30 30) u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5120 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1995 u70 70),Z5816,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2834,(R (R Z6846 u92 92) u122 122),Z2834,Z2834⟩,⟨Z3855,(R (R Z7733 u30 30) u92 92),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z161,(R Z4537 u93 93),Z161,Z161⟩,⟨(R u87 Z1188 87),Z5275,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2234 107),(R Z6240 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3246 128),(R Z7217 u92 92),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z386,(R (R (R Z4845 u8 8) u27 27) u91 91),Z386,Z386⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5499 u22 22),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2500 49),Z6426,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3491,(R Z7392 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R Z613 u108 108),(R Z5003 u93 93),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1866,(R (R Z5703 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u49 Z2687 49),(R Z6694 u122 122),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3707,(R (R Z7633 u88 88) u92 92),Z3707,Z3707⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5144 u78 78) u93 93),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z2046,Z5972,Z2046,Z2046⟩,⟨(R u128 Z2868 128),(R Z6886 u70 70),(R u128 Z2868 128),(R u128 Z2868 128)⟩,⟨Z3886,(R Z7763 u92 92),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4120,Z7798,(R u65 Z23 65)⟩,⟨Z995,(R Z5176 u78 78),Z995,Z995⟩,⟨Z2084,(R Z6044 u70 70),Z2084,Z2084⟩,⟨(R Z2970 u60 60),(R (R Z6975 u70 70) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z191,(R Z4734 u8 8),Z191,Z191⟩,⟨(R Z1275 u27 27),(R (R Z5359 u27 27) u91 91),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 Z2314 109),(R (R Z6288 u16 16) u122 122),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R (R Z7263 u30 30) u122 122),Z3321,Z3321⟩⟩,⟨⟨Z459,(R (R Z4910 u78 78) u93 93),Z459,Z459⟩,⟨(R u128 Z1661 128),Z5646,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2530 49),(R Z6494 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3553,Z7440,Z3553,Z3553⟩⟩,⟨⟨(R Z746 u16 16),Z5053,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1925 109),(R Z5749 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2757 u22 22),(R Z6781 u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3765,(R Z7662 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4240,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R Z5221 u22 22),Z1019,Z1019⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6112,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u45 Z3115 45),Z7071,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4769 u8 8) u22 22),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1317,Z5417,Z1317,Z1317⟩,⟨(R u109 Z2358 109),Z6330,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3378,(R Z7314 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z505,Z4930,Z505,Z505⟩,⟨Z1772,(R (R Z5668 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R Z6554 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z7468,Z3613,Z3613⟩⟩,⟨⟨Z810,(R Z5078 u78 78),Z810,Z810⟩,⟨Z1970,Z5774,Z1970,Z1970⟩,⟨Z2793,(R Z6821 u88 88),Z2793,Z2793⟩,⟨Z3825,(R Z7699 u30 30),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4491 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z5259 u93 93),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u43 Z2213 43),(R Z6186 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z3199 128),(R Z7173 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z333,(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91),Z333,Z333⟩,⟨Z1430,(R (R Z5456 u22 22) u93 93),Z1430,Z1430⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6378,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3452,(R (R Z7362 u16 16) u30 30),Z3452,Z3452⟩⟩,⟨⟨(R Z559 u91 91),Z4987,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1837,(R (R Z5687 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u124 Z2662 124),Z6608,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3660,(R (R Z7529 u92 92) u122 122),Z3660,Z3660⟩⟩,⟨⟨(R Z904 u22 22),(R (R (R Z5128 u27 27) u78 78) u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z2017,Z5837,Z2017,Z2017⟩,⟨Z2844,(R Z6851 u30 30),Z2844,Z2844⟩,⟨Z3873,(R (R Z7737 u30 30) u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4572,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1192 87),Z5284,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2238 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3292 128),(R Z7233 u88 88),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4859 u8 8),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1576,(R (R Z5589 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u113 Z2508 113),(R Z6450 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R Z7402 u30 30),Z3498,Z3498⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z5010 u93 93),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1875,(R Z5710 u93 93),Z1875,Z1875⟩,⟨(R u49 Z2700 49),(R (R Z6719 u70 70) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3713,(R Z7640 u88 88),Z3713,Z3713⟩⟩,⟨⟨(R Z934 u81 81),(R Z5149 u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z2050,(R Z5982 u88 88),Z2050,Z2050⟩,⟨(R u128 Z2877 128),(R Z6898 u70 70),(R u128 Z2877 128),(R u128 Z2877 128)⟩,⟨(R (R (R Z4004 u8 8) u27 27) u91 91),(R Z7771 u30 30),(R (R (R Z4004 u8 8) u27 27) u91 91),(R (R (R Z4004 u8 8) u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4076 u27 27) u91 91),(R Z7777 u30 30),(R u1 Z4 1)⟩,⟨(R Z960 u27 27),(R Z5155 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2057,(R Z5994 u30 30),Z2057,Z2057⟩,⟨Z2893,(R (R Z6918 u16 16) u70 70),Z2893,Z2893⟩⟩,⟨⟨Z176,Z4624,Z176,Z176⟩,⟨(R (R u87 Z1197 87) u88 88),Z5306,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2244 43),(R (R Z6258 u16 16) u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3298 128),Z7244,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z406,(R Z4872 u8 8),Z406,Z406⟩,⟨(R u87 Z1618 87),(R (R Z5594 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R (R Z6458 u30 30) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3517,(R Z7423 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u45 Z628 45),Z5017,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1885 u108 108),(R Z5716 u93 93),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2718 113),Z6734,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3735,(R (R Z7647 u88 88) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4148 u78 78) u93 93),Z7833,(R u65 Z30 65)⟩,⟨Z1000,(R Z5186 u78 78),Z1000,Z1000⟩,⟨Z2089,(R (R Z6066 u30 30) u70 70),Z2089,Z2089⟩,⟨(R (R Z3021 u27 27) u60 60),(R (R (R Z6999 u70 70) u92 92) u122 122),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4750 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1301 u81 81) u91 91) u93 93),(R Z5372 u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,⟨(R u109 Z2320 109),(R Z6304 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3326,Z7284,Z3326,Z3326⟩⟩,⟨⟨Z472,(R Z4915 u78 78),Z472,Z472⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5656 u27 27) u91 91) u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2552 113),Z6514,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3561,(R Z7447 u92 92),Z3561,Z3561⟩⟩,⟨⟨Z751,(R (R Z5062 u78 78) u93 93),Z751,Z751⟩,⟨Z1943,Z5757,Z1943,Z1943⟩,⟨Z2773,Z6788,Z2773,Z2773⟩,⟨Z3793,(R Z7674 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4312,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5247 u27 27) u91 91) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2155,(R Z6134 u30 30),Z2155,Z2155⟩,⟨(R u109 Z3143 109),Z7088,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z300,(R Z4775 u8 8),Z300,Z300⟩,⟨Z1338,(R Z5439 u22 22),Z1338,Z1338⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6344 u122 122),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3390,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z511 u78 78),Z4946,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1780,(R (R Z5674 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u113 Z2617 113),(R Z6572 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,(R (R Z7502 u88 88) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z823,(R Z5087 u78 78),Z823,Z823⟩,⟨Z1983,Z5782,Z1983,Z1983⟩,⟨(R u87 Z2820 87),Z6833,(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨Z3830,(R Z7716 u122 122),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4497 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5267 u93 93),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u43 Z2221 43),Z6206,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3234 u64 64),(R (R Z7186 u16 16) u122 122),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z341,(R Z4834 u8 8),Z341,Z341⟩,⟨(R Z1489 u30 30),(R Z5480 u22 22),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R Z2483 u108 108),(R Z6402 u88 88),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3460,(R (R Z7367 u16 16) u30 30),Z3460,Z3460⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4995 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1853,(R (R Z5693 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u124 Z2671 124),(R Z6624 u122 122),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3675,Z7552,Z3675,Z3675⟩⟩,⟨⟨Z920,(R (R (R Z5133 u27 27) u78 78) u91 91),Z920,Z920⟩,⟨Z2028,Z5864,Z2028,Z2028⟩,⟨Z2853,Z6860,Z2853,Z2853⟩,⟨Z3878,(R Z7744 u92 92),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4083,(R Z7783 u30 30),(R u1 Z12 1)⟩,⟨(R (R Z986 u81 81) u91 91),(R Z5163 u78 78),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z2066,Z6002,Z2066,Z2066⟩,⟨(R u113 Z2937 113),(R Z6939 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z180,Z4701,Z180,Z180⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z5340 u27 27) u91 91),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2251 43),(R Z6264 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7251 u92 92),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4884 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5606 u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2523 49),(R Z6468 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3524,(R Z7428 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5030,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1890,(R Z5733 u93 93),Z1890,Z1890⟩,⟨(R u113 Z2726 113),Z6753,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3758,(R (R Z7652 u30 30) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4188 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R Z5197 u93 93),Z1004,Z1004⟩,⟨Z2094,(R Z6076 u70 70),Z2094,Z2094⟩,⟨(R u107 Z3037 107),(R (R Z7004 u30 30) u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4758 u8 8) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1306 u81 81) u91 91) u93 93),Z5377,(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R (R Z1306 u81 81) u91 91) u93 93)⟩,⟨(R u109 Z2324 109),(R Z6312 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,(R (R Z7297 u16 16) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z483,(R Z4920 u78 78),Z483,Z483⟩,⟨Z1731,(R (R (R Z5661 u27 27) u91 91) u93 93),Z1731,Z1731⟩,⟨Z2575,(R Z6528 u122 122),Z2575,Z2575⟩,⟨Z3585,(R (R Z7451 u92 92) u122 122),Z3585,Z3585⟩⟩,⟨⟨Z772,(R Z5067 u78 78),Z772,Z772⟩,⟨Z1950,Z5763,Z1950,Z1950⟩,⟨Z2778,(R Z6797 u30 30),Z2778,Z2778⟩,⟨Z3810,(R Z7682 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4472 u27 27) u91 91) u93 93),Z88,Z88⟩,⟨Z1062,(R (R Z5251 u27 27) u91 91),Z1062,Z1062⟩,⟨(R Z2178 u46 46),Z6158,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7138 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R (R (R Z4787 u8 8) u27 27) u91 91),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R (R Z5446 u22 22) u27 27) u91 91),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6362 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3418,(R (R Z7343 u16 16) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4955 u22 22) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u43 Z1789 43),(R (R Z5679 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u60 60),(R Z6582 u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3635,(R Z7507 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z5116 u78 78) u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1992 u70 70),Z5792,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u87 Z2831 87),(R Z6843 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩,⟨Z3847,Z7727,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z149,(R (R Z4509 u27 27) u91 91),Z149,Z149⟩,⟨(R u87 Z1185 87),Z5271,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2225 43),(R Z6226 u122 122),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z3239 128),Z7196,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4842 u8 8) u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1556,(R Z5494 u22 22),Z1556,Z1556⟩,⟨(R u49 Z2496 49),(R Z6414 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3467,(R (R Z7386 u16 16) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z593,(R (R Z5000 u27 27) u91 91),Z593,Z593⟩,⟨Z1861,(R (R Z5698 u27 27) u91 91),Z1861,Z1861⟩,⟨Z2677,Z6658,Z2677,Z2677⟩,⟨Z3682,(R (R Z7595 u92 92) u122 122),Z3682,Z3682⟩⟩,⟨⟨Z924,(R (R Z5138 u78 78) u93 93),Z924,Z924⟩,⟨Z2041,Z5962,Z2041,Z2041⟩,⟨(R Z2865 u64 64),Z6870,(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z3882,(R Z7759 u92 92),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R Z7788 u30 30),(R u65 Z19 65)⟩,⟨Z992,(R Z5170 u78 78),Z992,Z992⟩,⟨Z2079,(R Z6022 u122 122),Z2079,Z2079⟩,⟨Z2964,(R (R Z6944 u70 70) u122 122),Z2964,Z2964⟩⟩,⟨⟨Z186,Z4720,Z186,Z186⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z5355 u27 27) u91 91),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u45 Z2311 45),(R Z6280 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,(R Z7257 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),(R Z4903 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5626,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6480 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3547,(R Z7434 u92 92),Z3547,Z3547⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z5049,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1913,(R Z5741 u93 93),Z1913,Z1913⟩,⟨Z2742,(R (R Z6770 u16 16) u30 30),Z2742,Z2742⟩,⟨Z3762,(R (R Z7656 u30 30) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4208 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1008,Z1008⟩,⟨Z2100,Z6102,Z2100,Z2100⟩,⟨Z3105,(R Z7053 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4766 u8 8) u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1311,Z5391,Z1311,Z1311⟩,⟨(R u109 Z2328 109),Z6322,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R Z7304 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z499,Z4927,Z499,Z499⟩,⟨Z1756,(R (R Z5665 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z6540 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,(R (R Z7459 u30 30) u122 122),Z3595,Z3595⟩⟩,⟨⟨Z776,(R Z5072 u78 78),Z776,Z776⟩,⟨Z1959,Z5769,Z1959,Z1959⟩,⟨Z2782,Z6812,Z2782,Z2782⟩,⟨Z3817,(R Z7693 u92 92),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4484 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1067 u22 22),(R (R Z5256 u27 27) u91 91),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R (R Z2205 u108 108) u122 122),Z6176,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7150 u122 122),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z330,(R Z4797 u8 8),Z330,Z330⟩,⟨Z1424,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1424,Z1424⟩,⟨Z2435,Z6370,Z2435,Z2435⟩,⟨Z3437,(R (R Z7356 u16 16) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u107 Z547 107),(R Z4965 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1819 107),(R (R Z5683 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2654 u60 60),(R Z6590 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3652,(R Z7525 u92 92),Z3652,Z3652⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5122 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1996,Z5818,Z1996,Z1996⟩,⟨Z2840,(R Z6848 u30 30),Z2840,Z2840⟩,⟨Z3861,(R (R Z7734 u30 30) u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4539 u93 93),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1189 87),Z5276,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2235 107),(R Z6242 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3250,(R Z7225 u122 122),Z3250,Z3250⟩⟩,⟨⟨Z388,(R (R (R Z4847 u8 8) u27 27) u91 91),Z388,Z388⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5505 u22 22),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2505 49),Z6430,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,(R Z7399 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5004 u93 93),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1867,(R (R Z5704 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R Z6702 u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,(R Z7635 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5146 u78 78) u93 93),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2047,Z5974,Z2047,Z2047⟩,⟨(R u128 Z2871 128),(R Z6887 u70 70),(R u128 Z2871 128),(R u128 Z2871 128)⟩,⟨(R Z3976 u8 8),(R (R Z7764 u92 92) u122 122),(R Z3976 u8 8),(R Z3976 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4128 u78 78),Z7805,(R u65 Z24 65)⟩,⟨Z996,(R Z5177 u78 78),Z996,Z996⟩,⟨Z2085,(R Z6050 u70 70),Z2085,Z2085⟩,⟨(R Z2972 u60 60),(R (R Z6976 u70 70) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z194,(R (R (R Z4739 u8 8) u27 27) u91 91),Z194,Z194⟩,⟨(R Z1276 u27 27),(R (R Z5361 u27 27) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 Z2315 109),Z6294,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3322,Z7267,Z3322,Z3322⟩⟩,⟨⟨Z460,(R Z4911 u78 78),Z460,Z460⟩,⟨(R u128 Z1667 128),Z5652,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2531 49),(R Z6496 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3555,Z7441,Z3555,Z3555⟩⟩,⟨⟨(R Z747 u16 16),Z5056,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1930 109),(R Z5752 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2759 u22 22),(R Z6783 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3769,(R (R Z7665 u88 88) u122 122),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4245,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z5235 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6118,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3121 45),Z7075,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4771 u8 8),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1321,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1321,Z1321⟩,⟨(R u109 Z2360 109),Z6334,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3380,(R Z7317 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R Z506 u78 78),Z4933,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1774,(R (R Z5670 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R Z6558 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z7471,Z3614,Z3614⟩⟩,⟨⟨Z811,(R Z5081 u78 78),Z811,Z811⟩,⟨Z1972,Z5775,Z1972,Z1972⟩,⟨Z2795,(R Z6822 u88 88),Z2795,Z2795⟩,⟨Z3826,(R (R Z7703 u30 30) u122 122),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4492 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1126,(R Z5260 u93 93),Z1126,Z1126⟩,⟨(R u43 Z2214 43),Z6190,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z3200 128),(R (R Z7178 u16 16) u92 92),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u87 Z334 87),(R (R (R Z4802 u8 8) u22 22) u93 93),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z5458 u22 22) u93 93),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6382,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3454,(R (R Z7363 u16 16) u30 30),Z3454,Z3454⟩⟩,⟨⟨Z565,(R (R (R Z4991 u27 27) u91 91) u93 93),Z565,Z565⟩,⟨Z1841,(R (R Z5688 u27 27) u91 91),Z1841,Z1841⟩,⟨(R u124 Z2663 124),Z6612,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3661,(R Z7532 u30 30),Z3661,Z3661⟩⟩,⟨⟨(R Z905 u22 22),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z2018,Z5843,Z2018,Z2018⟩,⟨Z2846,(R Z6852 u30 30),Z2846,Z2846⟩,⟨Z3874,(R (R Z7738 u30 30) u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z172,Z4592,Z172,Z172⟩,⟨(R u87 Z1193 87),Z5285,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2239 107),(R Z6250 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3293 128),(R Z7234 u88 88),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4864 u8 8),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1582,(R (R Z5590 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u113 Z2509 113),(R Z6452 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,Z7405,Z3500,Z3500⟩⟩,⟨⟨Z618,(R Z5011 u93 93),Z618,Z618⟩,⟨Z1876,(R Z5711 u93 93),Z1876,Z1876⟩,⟨(R u113 Z2708 113),(R Z6723 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3715,(R (R Z7641 u88 88) u122 122),Z3715,Z3715⟩⟩,⟨⟨Z936,(R Z5150 u78 78),Z936,Z936⟩,⟨Z2051,(R Z5984 u88 88),Z2051,Z2051⟩,⟨Z2878,(R Z6906 u70 70),Z2878,Z2878⟩,⟨(R Z4048 u8 8),(R Z7772 u30 30),(R Z4048 u8 8),(R Z4048 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4077 u93 93),(R Z7778 u30 30),(R u1 Z5 1)⟩,⟨(R u87 Z968 87),(R Z5156 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2060,(R Z5996 u30 30),Z2060,Z2060⟩,⟨(R u49 Z2902 49),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z177,Z4676,Z177,Z177⟩,⟨(R (R u87 Z1198 87) u88 88),Z5308,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2246 43),(R (R Z6260 u16 16) u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7246 u122 122),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4876 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z5596 u27 27) u91 91),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2516 113),(R (R Z6460 u30 30) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3519,(R (R Z7424 u88 88) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u45 Z634 45),Z5019,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1887 u108 108),(R Z5723 u93 93),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2719 113),(R Z6739 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3739,(R (R Z7648 u88 88) u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4152 u78 78),Z7834,(R u65 Z32 65)⟩,⟨Z1001,(R Z5189 u78 78),Z1001,Z1001⟩,⟨Z2090,(R (R Z6068 u30 30) u70 70),Z2090,Z2090⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7001 u30 30) u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4752 u8 8) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),Z5373,(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,⟨(R u109 Z2321 109),Z6306,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,Z7287,Z3328,Z3328⟩⟩,⟨⟨Z475,(R Z4916 u78 78),Z475,Z475⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5657 u27 27) u91 91) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z6518,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3581,(R Z7448 u92 92),Z3581,Z3581⟩⟩,⟨⟨Z752,(R Z5063 u78 78),Z752,Z752⟩,⟨Z1946,Z5760,Z1946,Z1946⟩,⟨Z2774,Z6790,Z2774,Z2774⟩,⟨Z3795,(R Z7675 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4424 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5248 u27 27) u91 91),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2175,Z6138,Z2175,Z2175⟩,⟨(R u109 Z3145 109),(R (R Z7109 u30 30) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z318,(R Z4780 u8 8),Z318,Z318⟩,⟨Z1339,(R Z5442 u22 22),Z1339,Z1339⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6350,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3403,(R (R Z7338 u16 16) u88 88),Z3403,Z3403⟩⟩,⟨⟨Z512,Z4951,Z512,Z512⟩,⟨Z1781,(R (R Z5675 u27 27) u91 91),Z1781,Z1781⟩,⟨Z2626,(R Z6574 u30 30),Z2626,Z2626⟩,⟨Z3620,(R (R Z7503 u30 30) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z824 u78 78),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1986,Z5788,Z1986,Z1986⟩,⟨(R u87 Z2823 87),(R Z6837 u122 122),(R u87 Z2823 87),(R u87 Z2823 87)⟩,⟨Z3831,(R Z7721 u122 122),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4499 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5268,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u43 Z2222 43),Z6214,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3235 u64 64),Z7191,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u87 Z342 87),(R (R (R (R Z4838 u8 8) u27 27) u91 91) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1490 u30 30),(R Z5481 u22 22),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2490 49),(R Z6404 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,(R (R (R Z7368 u16 16) u30 30) u122 122),Z3462,Z3462⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4996 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1856,(R (R Z5694 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u124 Z2672 124),Z6634,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3677,(R (R Z7569 u30 30) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z921,(R (R (R Z5134 u27 27) u78 78) u91 91),Z921,Z921⟩,⟨Z2034,Z5865,Z2034,Z2034⟩,⟨Z2856,(R Z6861 u122 122),Z2856,Z2856⟩,⟨Z3879,(R (R Z7746 u92 92) u122 122),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4084,(R Z7784 u30 30),(R u1 Z14 1)⟩,⟨Z989,(R Z5164 u78 78),Z989,Z989⟩,⟨Z2076,Z6010,Z2076,Z2076⟩,⟨(R Z2942 u122 122),(R Z6940 u70 70),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z181,Z4703,Z181,Z181⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z5352 u27 27) u91 91) u93 93),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u45 Z2306 45),(R Z6266 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7253 u92 92),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4885 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5607 u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6472 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3525,(R Z7429 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5034,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u45 Z1892 45),(R Z5734 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,(R Z6754 u92 92),Z2731,Z2731⟩,⟨Z3759,(R (R Z7653 u30 30) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4204,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5198,Z1005,Z1005⟩,⟨Z2095,(R Z6080 u70 70),Z2095,Z2095⟩,⟨(R u107 Z3042 107),(R (R Z7005 u30 30) u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4760 u8 8) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5378,Z1307,Z1307⟩,⟨(R u109 Z2325 109),(R Z6314 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,(R (R Z7298 u16 16) u30 30),Z3352,Z3352⟩⟩,⟨⟨Z488,(R Z4922 u22 22),Z488,Z488⟩,⟨Z1742,(R (R (R Z5662 u27 27) u91 91) u93 93),Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R (R Z6534 u30 30) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3586,(R Z7453 u30 30),Z3586,Z3586⟩⟩,⟨⟨Z773,(R Z5068 u78 78),Z773,Z773⟩,⟨Z1953,Z5764,Z1953,Z1953⟩,⟨Z2779,Z6800,Z2779,Z2779⟩,⟨Z3811,(R (R Z7688 u30 30) u92 92),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4473 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5252 u27 27) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R (R Z2202 u108 108) u122 122),Z6160,(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7139 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R Z4788 u8 8) u93 93),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R (R Z5448 u22 22) u27 27) u91 91),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3432,(R (R Z7344 u16 16) u30 30),Z3432,Z3432⟩⟩,⟨⟨(R u43 Z530 43),(R Z4958 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u43 Z1793 43),(R (R Z5680 u27 27) u91 91),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2651,(R Z6584 u30 30),Z2651,Z2651⟩,⟨Z3637,(R Z7512 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R Z829 u78 78),(R Z5117 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1993 u70 70),Z5797,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u87 Z2832 87),(R Z6844 u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩,⟨Z3849,(R Z7728 u122 122),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4511 u27 27) u91 91),Z150,Z150⟩,⟨(R u87 Z1186 87),Z5272,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2232 107),(R Z6236 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3241 128),(R Z7200 u122 122),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z348,(R (R (R Z4843 u8 8) u27 27) u91 91),Z348,Z348⟩,⟨Z1558,(R Z5495 u22 22),Z1558,Z1558⟩,⟨(R u49 Z2497 49),Z6420,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3488,(R Z7388 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z596,(R (R Z5001 u27 27) u91 91),Z596,Z596⟩,⟨Z1862,(R (R Z5700 u27 27) u91 91),Z1862,Z1862⟩,⟨Z2681,(R Z6682 u122 122),Z2681,Z2681⟩,⟨Z3684,(R Z7599 u30 30),Z3684,Z3684⟩⟩,⟨⟨Z926,(R (R Z5140 u78 78) u93 93),Z926,Z926⟩,⟨Z2043,(R Z5966 u16 16),Z2043,Z2043⟩,⟨(R Z2866 u64 64),Z6871,(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨Z3884,(R Z7760 u92 92),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R Z7791 u30 30),(R u65 Z20 65)⟩,⟨Z993,(R Z5171 u78 78),Z993,Z993⟩,⟨Z2081,(R (R Z6038 u16 16) u70 70),Z2081,Z2081⟩,⟨Z2965,(R (R Z6950 u30 30) u70 70),Z2965,Z2965⟩⟩,⟨⟨Z187,Z4732,Z187,Z187⟩,⟨Z1254,(R (R Z5357 u27 27) u91 91),Z1254,Z1254⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6284 u16 16),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3318,(R Z7259 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z449 65),(R Z4904 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1654,Z5631,Z1654,Z1654⟩,⟨(R u49 Z2528 49),(R Z6484 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3550,(R Z7435 u30 30),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z5050,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u109 Z1918 109),(R Z5745 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2745,(R Z6773 u16 16),Z2745,Z2745⟩,⟨Z3763,(R (R Z7657 u30 30) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,(R (R Z5211 u22 22) u93 93),Z1009,Z1009⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7065 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z256,(R (R Z4767 u8 8) u78 78),Z256,Z256⟩,⟨Z1315,Z5406,Z1315,Z1315⟩,⟨(R u109 Z2356 109),Z6326,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,(R (R Z7305 u16 16) u122 122),Z3373,Z3373⟩⟩,⟨⟨Z500,Z4928,Z500,Z500⟩,⟨Z1768,(R (R Z5666 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u113 Z2602 113),(R Z6542 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3596,Z7463,Z3596,Z3596⟩⟩,⟨⟨Z808,(R (R (R Z5076 u27 27) u78 78) u91 91),Z808,Z808⟩,⟨Z1962,Z5770,Z1962,Z1962⟩,⟨Z2783,(R (R Z6819 u88 88) u92 92),Z2783,Z2783⟩,⟨Z3820,(R (R Z7695 u92 92) u122 122),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4488 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1071 87),(R (R Z5257 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z2210 43),Z6178,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 Z3186 128),Z7155,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z331,(R Z4798 u8 8),Z331,Z331⟩,⟨Z1425,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1425,Z1425⟩,⟨(R (R Z2456 u46 46) u64 64),Z6372,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3439,(R (R Z7359 u16 16) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4979 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1828 107),(R (R Z5685 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2659 124),(R (R Z6594 u30 30) u122 122),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3653,(R Z7526 u92 92),Z3653,Z3653⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5126 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2006,Z5819,Z2006,Z2006⟩,⟨Z2841,(R Z6849 u30 30),Z2841,Z2841⟩,⟨Z3866,(R (R Z7735 u30 30) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4552 u93 93),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1190 87),Z5277,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2236 107),(R Z6244 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3263,(R Z7227 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z397,(R (R (R Z4848 u8 8) u27 27) u91 91),Z397,Z397⟩,⟨Z1572,(R (R (R Z5587 u27 27) u91 91) u93 93),Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z6434,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7400,Z3495,Z3495⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z5005 u93 93),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1869,(R (R Z5707 u27 27) u91 91),Z1869,Z1869⟩,⟨(R u49 Z2693 49),(R Z6713 u70 70),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3710,(R Z7638 u88 88),Z3710,Z3710⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5147 u78 78) u93 93),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z2048,Z5976,Z2048,Z2048⟩,⟨Z2872,(R (R Z6889 u70 70) u88 88),Z2872,Z2872⟩,⟨(R (R (R Z4001 u8 8) u27 27) u91 91),(R Z7769 u30 30),(R (R (R Z4001 u8 8) u27 27) u91 91),(R (R (R Z4001 u8 8) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4141 u27 27) u78 78) u91 91),Z7809,(R u65 Z25 65)⟩,⟨Z997,(R Z5178 u78 78),Z997,Z997⟩,⟨Z2086,(R (R Z6056 u70 70) u88 88),Z2086,Z2086⟩,⟨Z2999,(R (R Z6979 u70 70) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4740 u8 8) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1278 u27 27),(R (R Z5362 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2316 109),Z6296,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,(R Z7276 u122 122),Z3323,Z3323⟩⟩,⟨⟨Z466,(R Z4912 u78 78),Z466,Z466⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R (R Z5653 u27 27) u91 91) u93 93),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2532 49),(R Z6498 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3557,(R Z7442 u122 122),Z3557,Z3557⟩⟩,⟨⟨(R Z748 u16 16),(R Z5057 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1931 109),Z5753,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2764,(R Z6784 u30 30),Z2764,Z2764⟩,⟨Z3771,(R Z7667 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R Z5236 u93 93),Z1031,Z1031⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6124 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3134 109),Z7076,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R (R Z4772 u8 8) u27 27) u91 91),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1322,(R Z5433 u22 22),Z1322,Z1322⟩,⟨(R u109 Z2361 109),Z6338,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3382,(R (R Z7323 u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨(R Z507 u78 78),Z4935,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1775,(R (R Z5671 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2613 113),(R (R Z6562 u92 92) u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,Z7474,Z3615,Z3615⟩⟩,⟨⟨Z812,(R Z5082 u78 78),Z812,Z812⟩,⟨Z1975,Z5777,Z1975,Z1975⟩,⟨Z2804,(R Z6823 u88 88),Z2804,Z2804⟩,⟨Z3827,Z7707,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4493 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R Z5261 u93 93),Z1128,Z1128⟩,⟨(R u43 Z2216 43),(R Z6194 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3209 u122 122),(R (R Z7179 u16 16) u30 30),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z335,(R (R (R Z4826 u8 8) u27 27) u91 91),Z335,Z335⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5459 u22 22) u93 93),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u128 Z2475 128),Z6386,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3455,(R (R Z7364 u16 16) u30 30),Z3455,Z3455⟩⟩,⟨⟨Z579,(R (R Z4992 u27 27) u91 91),Z579,Z579⟩,⟨Z1849,(R (R Z5689 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u124 Z2665 124),Z6616,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3670,(R Z7533 u30 30),Z3670,Z3670⟩⟩,⟨⟨(R Z906 u22 22),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2020,Z5845,Z2020,Z2020⟩,⟨Z2847,(R Z6853 u30 30),Z2847,Z2847⟩,⟨Z3875,(R (R (R Z7739 u30 30) u92 92) u122 122),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z173,Z4596,Z173,Z173⟩,⟨(R u87 Z1194 87),Z5291,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2240 107),(R (R Z6254 u16 16) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7235 u88 88),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4866 u8 8),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1588,(R (R Z5591 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u113 Z2511 113),(R (R Z6454 u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,Z7406,Z3501,Z3501⟩⟩,⟨⟨(R u45 Z622 45),Z5013,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1879,(R Z5712 u93 93),Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R Z6724 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3716,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5151 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2052,Z5986,Z2052,Z2052⟩,⟨(R u128 Z2880 128),(R (R Z6907 u70 70) u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩,⟨(R Z4052 u78 78),(R Z7773 u30 30),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4079 u93 93),(R Z7779 u30 30),(R u1 Z8 1)⟩,⟨(R u87 Z969 87),(R Z5158 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2061,Z5998,Z2061,Z2061⟩,⟨(R u49 Z2908 49),(R Z6932 u70 70),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z178,Z4680,Z178,Z178⟩,⟨(R (R u87 Z1199 87) u88 88),Z5312,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2247 43),(R Z6261 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7248 u30 30) u92 92),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4878 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1625,(R (R Z5597 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z6464 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3521,(R (R Z7425 u30 30) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u109 Z657 109),Z5020,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1888 u108 108),(R Z5730 u93 93),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3741,(R (R Z7649 u88 88) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4156 u78 78),Z7837,(R (R u65 Z34 65) u81 81)⟩,⟨Z1002,(R Z5192 u78 78),Z1002,Z1002⟩,⟨Z2091,(R Z6070 u70 70),Z2091,Z2091⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7002 u30 30) u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1304 u81 81) u91 91),Z5374,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u109 Z2322 109),Z6308,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R Z7288 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z477,(R Z4917 u78 78),Z477,Z477⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5658 u27 27) u91 91) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z6522,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3582,(R Z7449 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z753,(R Z5065 u78 78),Z753,Z753⟩,⟨Z1947,Z5761,Z1947,Z1947⟩,⟨Z2775,(R Z6794 u88 88),Z2775,Z2775⟩,⟨Z3799,(R Z7678 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4469 u27 27) u91 91) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5249 u27 27) u91 91),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2176 u46 46),Z6140,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z3153 u93 93),(R Z7126 u122 122),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4782 u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1341,(R (R (R (R Z5443 u22 22) u27 27) u91 91) u93 93),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6356 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3412,(R (R Z7339 u16 16) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u43 Z519 43),(R Z4953 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1782,(R (R Z5676 u27 27) u91 91),Z1782,Z1782⟩,⟨Z2628,(R Z6577 u30 30),Z2628,Z2628⟩,⟨Z3632,(R Z7504 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z825 u78 78),(R (R Z5094 u22 22) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1990,Z5789,Z1990,Z1990⟩,⟨(R u87 Z2828 87),(R (R Z6839 u30 30) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩,⟨Z3842,Z7723,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4500 u27 27) u91 91),Z139,Z139⟩,⟨(R (R Z1145 u70 70) u88 88),Z5269,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u43 Z2223 43),Z6218,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3236 u64 64),(R Z7192 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4839 u8 8) u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1491 u30 30),(R Z5482 u22 22),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2491 49),Z6406,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3463,(R Z7377 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4997 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1858,(R (R Z5696 u27 27) u91 91),Z1858,Z1858⟩,⟨Z2673,Z6638,Z2673,Z2673⟩,⟨Z3679,(R Z7578 u92 92),Z3679,Z3679⟩⟩,⟨⟨Z922,(R (R (R Z5136 u27 27) u78 78) u91 91),Z922,Z922⟩,⟨Z2035,Z5868,Z2035,Z2035⟩,⟨Z2859,Z6863,Z2859,Z2859⟩,⟨Z3880,(R (R Z7752 u92 92) u122 122),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4092,(R (R Z7785 u30 30) u122 122),(R u1 Z16 1)⟩,⟨Z990,(R Z5165 u78 78),Z990,Z990⟩,⟨Z2077,Z6014,Z2077,Z2077⟩,⟨Z2952,(R Z6941 u70 70),Z2952,Z2952⟩⟩,⟨⟨Z184,Z4704,Z184,Z184⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5353 u27 27) u91 91),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u45 Z2309 45),(R Z6268 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7254 u92 92),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4894 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5612,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6476 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3545,(R Z7431 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z5040,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u45 Z1904 45),(R Z5736 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2734,Z6758,Z2734,Z2734⟩,⟨Z3760,(R (R Z7654 u30 30) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4205 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z5207,Z1006,Z1006⟩,⟨Z2096,(R Z6088 u70 70),Z2096,Z2096⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7006 u30 30) u70 70),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4761 u8 8) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1309,Z5380,Z1309,Z1309⟩,⟨(R u109 Z2326 109),(R Z6316 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,(R Z7300 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z489,(R (R Z4925 u27 27) u91 91),Z489,Z489⟩,⟨Z1754,(R (R Z5663 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R (R Z6536 u30 30) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,(R Z7455 u30 30),Z3589,Z3589⟩⟩,⟨⟨Z774,(R Z5069 u78 78),Z774,Z774⟩,⟨Z1955,Z5767,Z1955,Z1955⟩,⟨Z2780,Z6801,Z2780,Z2780⟩,⟨Z3813,(R Z7689 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4475 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5253 u27 27) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R Z2203 u108 108),(R Z6170 u16 16),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7140 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z328,(R Z4789 u8 8),Z328,Z328⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R (R Z5449 u22 22) u27 27) u91 91),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3433,(R (R Z7351 u16 16) u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z542 107),(R Z4960 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1815 107),(R (R Z5681 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2652 u60 60),(R Z6586 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3639,(R Z7520 u122 122),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1994 u70 70),Z5798,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u87 Z2833 87),(R Z6845 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩,⟨Z3854,(R Z7730 u122 122),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z151,(R (R Z4512 u27 27) u91 91),Z151,Z151⟩,⟨(R u87 Z1187 87),Z5273,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2233 107),(R Z6238 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3244 128),Z7216,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z384,(R (R (R Z4844 u8 8) u27 27) u91 91),Z384,Z384⟩,⟨Z1563,(R Z5498 u22 22),Z1563,Z1563⟩,⟨(R u49 Z2499 49),Z6422,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3489,(R Z7389 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z602,(R Z5002 u93 93),Z602,Z602⟩,⟨Z1863,(R (R Z5701 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6690,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3686,(R Z7600 u30 30),Z3686,Z3686⟩⟩,⟨⟨Z927,(R (R Z5143 u78 78) u93 93),Z927,Z927⟩,⟨Z2044,Z5970,Z2044,Z2044⟩,⟨Z2867,(R Z6872 u122 122),Z2867,Z2867⟩,⟨Z3885,(R (R Z7761 u92 92) u122 122),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R (R Z7792 u30 30) u122 122),(R u65 Z21 65)⟩,⟨Z994,(R Z5173 u78 78),Z994,Z994⟩,⟨Z2082,(R (R Z6040 u16 16) u70 70),Z2082,Z2082⟩,⟨(R Z2968 u60 60),(R (R (R Z6973 u30 30) u70 70) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z190,(R (R Z4733 u8 8) u78 78),Z190,Z190⟩,⟨Z1260,(R (R Z5358 u27 27) u91 91),Z1260,Z1260⟩,⟨(R u109 Z2313 109),(R (R Z6286 u16 16) u122 122),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,(R Z7261 u30 30),Z3320,Z3320⟩⟩,⟨⟨Z455,(R (R (R Z4909 u27 27) u78 78) u91 91),Z455,Z455⟩,⟨(R u128 Z1655 128),Z5637,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2529 49),(R (R Z6488 u88 88) u122 122),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3551,Z7436,Z3551,Z3551⟩⟩,⟨⟨Z724,Z5052,Z724,Z724⟩,⟨(R u109 Z1924 109),(R Z5746 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2748,Z6779,Z2748,Z2748⟩,⟨Z3764,(R Z7660 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4236,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,(R Z5214 u22 22),Z1018,Z1018⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6110,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u45 Z3113 45),Z7068,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4768 u8 8),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1316,Z5410,Z1316,Z1316⟩,⟨(R u109 Z2357 109),Z6328,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R (R Z7311 u16 16) u30 30),Z3375,Z3375⟩⟩,⟨⟨Z501,Z4929,Z501,Z501⟩,⟨Z1771,(R (R Z5667 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R Z6550 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3606,(R Z7466 u122 122),Z3606,Z3606⟩⟩,⟨⟨Z809,(R (R Z5077 u78 78) u93 93),Z809,Z809⟩,⟨(R Z1964 u46 46),Z5773,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2787,(R (R Z6820 u30 30) u88 88),Z2787,Z2787⟩,⟨Z3823,(R Z7697 u30 30),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4489 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1072 87),(R Z5258 u93 93),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z2212 43),Z6182,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z3188 128),Z7164,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4800 u8 8) u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1427,(R (R Z5455 u22 22) u93 93),Z1427,Z1427⟩,⟨(R (R Z2457 u16 16) u46 46),Z6374,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3451,(R (R (R Z7360 u16 16) u92 92) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u107 Z556 107),Z4985,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1833,(R (R Z5686 u27 27) u91 91),Z1833,Z1833⟩,⟨Z2661,Z6604,Z2661,Z2661⟩,⟨Z3654,(R Z7528 u92 92),Z3654,Z3654⟩⟩,⟨⟨Z883,(R (R (R (R Z5127 u27 27) u78 78) u91 91) u93 93),Z883,Z883⟩,⟨Z2012,Z5831,Z2012,Z2012⟩,⟨Z2843,(R Z6850 u30 30),Z2843,Z2843⟩,⟨Z3868,(R (R Z7736 u30 30) u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4568,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1191 87),Z5278,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2237 107),(R (R Z6246 u16 16) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7228 u88 88) u92 92),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4857 u8 8) u93 93),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1575,(R (R Z5588 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u113 Z2507 113),(R Z6442 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,(R Z7401 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z5008 u93 93),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1873,(R Z5709 u93 93),Z1873,Z1873⟩,⟨(R u49 Z2694 49),(R Z6716 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3712,(R Z7639 u88 88),Z3712,Z3712⟩⟩,⟨⟨(R Z933 u81 81),(R Z5148 u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z2049,Z5978,Z2049,Z2049⟩,⟨(R u128 Z2874 128),(R (R Z6892 u30 30) u70 70),(R u128 Z2874 128),(R u128 Z2874 128)⟩,⟨(R (R (R Z4003 u8 8) u27 27) u91 91),(R Z7770 u30 30),(R (R (R Z4003 u8 8) u27 27) u91 91),(R (R (R Z4003 u8 8) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4143 u27 27) u78 78) u91 91),(R Z7810 u122 122),(R u65 Z27 65)⟩,⟨Z998,(R Z5183 u78 78),Z998,Z998⟩,⟨Z2087,(R (R Z6062 u70 70) u92 92),Z2087,Z2087⟩,⟨(R u43 Z3011 43),(R (R Z6982 u70 70) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4741 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1279,(R Z5363 u93 93),Z1279,Z1279⟩,⟨(R u109 Z2317 109),Z6298,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3324,(R Z7281 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z470,(R Z4913 u78 78),Z470,Z470⟩,⟨Z1678,(R (R (R Z5654 u27 27) u91 91) u93 93),Z1678,Z1678⟩,⟨(R u113 Z2549 113),Z6506,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3559,(R (R Z7444 u30 30) u92 92),Z3559,Z3559⟩⟩,⟨⟨(R Z749 u16 16),(R Z5060 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1936 109),Z5754,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2769,Z6786,Z2769,Z2769⟩,⟨Z3773,(R Z7668 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4284,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5238,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6126,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3137 109),Z7079,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4773 u8 8) u93 93),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1323,(R Z5435 u22 22),Z1323,Z1323⟩,⟨(R u109 Z2363 109),Z6340,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3385,(R Z7326 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R Z508 u78 78),Z4939,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1778,(R (R Z5672 u27 27) u91 91),Z1778,Z1778⟩,⟨(R u113 Z2614 113),(R (R Z6564 u92 92) u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,Z7476,Z3616,Z3616⟩⟩,⟨⟨Z820,(R Z5083 u78 78),Z820,Z820⟩,⟨Z1980,Z5778,Z1980,Z1980⟩,⟨(R Z2809 u23 23),(R Z6824 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3828,Z7708,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4495 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R Z5264 u93 93),Z1130,Z1130⟩,⟨(R u43 Z2217 43),(R Z6198 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3211,(R Z7182 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4827 u8 8) u93 93),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1439 u60 60),(R (R Z5460 u22 22) u93 93),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u128 Z2477 128),Z6390,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3456,(R (R Z7365 u16 16) u30 30),Z3456,Z3456⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4993 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1850,(R (R Z5691 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u124 Z2668 124),Z6618,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3671,(R Z7534 u30 30),Z3671,Z3671⟩⟩,⟨⟨Z907,(R (R (R Z5131 u27 27) u78 78) u91 91),Z907,Z907⟩,⟨Z2021,Z5852,Z2021,Z2021⟩,⟨Z2850,Z6856,Z2850,Z2850⟩,⟨Z3876,(R Z7742 u92 92),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z174,Z4616,Z174,Z174⟩,⟨(R (R u87 Z1195 87) u88 88),Z5297,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z6256 u16 16) u92 92),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7236 u88 88) u122 122),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4867 u8 8),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5592 u27 27) u91 91),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2512 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z7408,Z3503,Z3503⟩⟩,⟨⟨(R u45 Z625 45),Z5014,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1882,(R Z5713 u93 93),Z1882,Z1882⟩,⟨(R u113 Z2713 113),(R Z6725 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3719,(R (R Z7644 u88 88) u92 92),Z3719,Z3719⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5152 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2054,(R Z5990 u92 92),Z2054,Z2054⟩,⟨(R u128 Z2883 128),(R (R Z6915 u70 70) u122 122),(R u128 Z2883 128),(R u128 Z2883 128)⟩,⟨(R (R Z4073 u27 27) u91 91),(R (R Z7774 u30 30) u122 122),(R (R Z4073 u27 27) u91 91),(R (R Z4073 u27 27) u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29588 ok29588)
