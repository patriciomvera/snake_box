import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s33295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 1153035864956862502) (lf 57349)) (node (lf 12819095707) (lf 954876383787122766) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 7822338308443889827870) (lf 8523341883) (lf 8523341883)) (node (lf 876645) (lf 1153002877594271752) (lf 876645) (lf 876645))) (node (node (lf 110510650499207) (lf 3375433) (lf 1153049059767681072) (lf 110510650499207)) (node (lf 101716705222823) (lf 954842291477413904) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107668971721) (lf 109955995140148) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 7674584201973245181964) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113809185431687) (lf 3506559) (lf 1153052362060709992) (lf 113809185431687)) (node (lf 12819243179) (lf 9297996766251510611992) (lf 12819243179) (lf 12819243179)) (node (lf 53331750412365) (lf 927853679867445324) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260282928) (lf 1153022669206519822) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83418980840616371454885892) (lf 94568939257900) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716797751741530132) (lf 918836583665713180) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023575) (lf 1062965521945559082) (lf 2023575) (lf 2023575)) (node (lf 16980599021) (lf 8560054952304818077732) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597579) (lf 3227941) (lf 8560118005998136262698) (lf 1597579)) (node (lf 1400995) (lf 684626310076760080) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 837761893963087912) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 6494019600652427411464) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399556) (lf 3424599) (lf 1153035865762168882) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 1134986279256850448) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634004080183119200394) (lf 138546787385396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 8707628891700623392780) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 774708756306296856) (lf 44533509398543) (lf 44533509398543)) (node (lf 16040583335) (lf 954846690329395224) (lf 16040583335) (lf 16040583335)) (node (lf 53331750363153) (lf 950360685572194312) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566549) (lf 6494019607249497178132) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 13086752820) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 927853678659469340) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 1044951123972915250) (lf 1007709) (lf 1007709)) (node (lf 141304358953151) (lf 7674647265562168016932) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074084997) (lf 3309873) (lf 1153051258388316202) (lf 11074084997)) (node (lf 1026915284114751620) (lf 6346391609265000529936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 954857684640104492) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 7674674271766769500168) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3342691) (lf 8707800052675719594040) (lf 42333143932939)) (node (lf 15772115115) (lf 6346391613663047041048) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323589) (lf 7822347331036307374138) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 7674674273965792755724) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026940559) (lf 89620801110044) (lf 14026940559) (lf 14026940559)) (node (lf 4362477609) (lf 1134993975837704220) (lf 4362477609) (lf 4362477609)) (node (lf 1990867) (lf 950349691261059092) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 8707664924895688933396) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876937) (lf 954865381221621818) (lf 10268876937) (lf 10268876937)) (node (lf 12416516248) (lf 774706000816341022) (lf 12416516248) (lf 12416516248)) (node (lf 1728667) (lf 1062965523690389572) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 9002893903664964468772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 7231979457584931782704) (lf 11208351879)) (node (lf 57728185999399) (lf 774698307187736592) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 7822338316140471222316) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1153055654153191432) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 3449251) (lf 1153035866970128452) (lf 95117487743109)) (node (lf 130303739125925) (lf 7527046284777389129752) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 954876376337989696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 1153051256375050252) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 13087014940) (lf 12013707411) (lf 12013707411)) (node (lf 133053390676130) (lf 927836086473162780) (lf 133053390676130) (lf 133053390676130)) (node (lf 729159) (lf 950360687451242532) (lf 729159) (lf 729159)) (node (lf 17114833147) (lf 9003074038853966594068) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579275) (lf 13087014976) (lf 10671579275) (lf 10671579275)) (node (lf 16845856939) (lf 7379535385880762466334) (lf 16845856939) (lf 16845856939)) (node (lf 16980353237) (lf 6493884492663606050824) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 8707628905994274553894) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 6567833617236861780010) (lf 155659)) (node (lf 10671562897) (lf 116559172075604) (lf 10671562897) (lf 10671562897)) (node (lf 12819325087) (lf 927828391100006430) (lf 12819325087) (lf 12819325087)) (node (lf 876611) (lf 6567779555349635563528) (lf 876611) (lf 876611))) (node (node (lf 92918464454789) (lf 3457357) (lf 1153052358302613552) (lf 92918464454789)) (node (lf 128104447402121) (lf 7527172381168909221904) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 6442975284) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541313192) (lf 9002749775282748817420) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10671480971) (lf 107212047613968) (lf 1153055660864077932) (lf 10671480971)) (node (lf 11879637135) (lf 927825091357048856) (lf 11879637135) (lf 11879637135)) (node (lf 5436465225) (lf 1135019264605683788) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 1153051256509267982) (lf 7852679219) (lf 7852679219))) (node (node (lf 83572884127876) (lf 918828887084392492) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228325415) (lf 109955995140124) (lf 4228325415) (lf 4228325415)) (node (lf 5973385289) (lf 140752455024682) (lf 5973385289) (lf 5973385289)) (node (lf 16980549869) (lf 1153014974101405732) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 872488965) (lf 3162407) (lf 1153022671085568042) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 711647907975233552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 92365419708456) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1153014972222357512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3318163) (lf 9003074055346641010738) (lf 9597722763)) (node (lf 8560118009301034107016) (lf 756688302966538264) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162573) (lf 918836583665762362) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 6567833600744187363340) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 878304192119652376) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176731369638) (lf 1143997876692320280) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858316945) (lf 950349690724188172) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852433461) (lf 9002776801278559600660) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 10939531316) (lf 10671546503) (lf 10671546503)) (node (lf 466969) (lf 954876376337989660) (lf 466969) (lf 466969)) (node (lf 1007691) (lf 1099000916571226162) (lf 1007691) (lf 1007691)) (node (lf 9445881521099197104318) (lf 9002812838871671652388) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 7231925414389403238448) (lf 13221601413)) (node (lf 11342766215) (lf 7526983229984559317008) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 837764092986343468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 7674701293364533772296) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3342701) (lf 8707908139066776682552) (lf 42334217707533)) (node (lf 26941055131661) (lf 7822131139562495524888) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 9371900854828492554298) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598604) (lf 9002839847275296391180) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114908697043081) (lf 10939170844) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686313) (lf 92363272028188) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 950356288330924052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206715971502136) (lf 7674674278363839266836) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 119307280490633) (lf 1135009371618508858) (lf 119307280490633) (lf 119307280490633)) (node (lf 11584834533905444192282) (lf 7822194193255813709854) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956932425629850) (lf 140751447679056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 9002947946860493013028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1153025970023153712) (lf 1122313)) (node (lf 57727649128485) (lf 954842291477315600) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 9371900847131911159852) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774698310208405636) (lf 3219847) (lf 1153055658179723332) (lf 774698310208405636)) (node (lf 11879686309) (lf 9297933715856727310360) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644899552838074382) (lf 1135023662652096576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983758) (lf 6567779558648170446862) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 139651063988252) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 1144008871808172060) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996333166321254422) (lf 1098994318561935396) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 17114816755) (lf 6494001601647080685604) (lf 17114816755) (lf 17114816755))) (node (node (lf 837756402512576650) (lf 139651063988288) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 2064570) (lf 9297996769550045495326) (lf 2064570) (lf 2064570)) (node (lf 778319) (lf 1152998479547695112) (lf 778319) (lf 778319)) (node (lf 3244303) (lf 7674638259462424887334) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 8707655929791062081578) (lf 1138821)) (node (lf 10604445840) (lf 1144030862041055267) (lf 10604445840) (lf 10604445840)) (node (lf 139650796044446) (lf 1134993975838244894) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990885) (lf 8707601867903835865096) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3440975) (lf 7674674294856513683506) (lf 110511187435657)) (node (lf 101716168319113) (lf 9371864802941729341456) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 954875276826345524) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 6789149493632830849036) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892837519) (lf 107212047908880) (lf 13892837519) (lf 13892837519)) (node (lf 16040468623) (lf 1143997876692058136) (lf 16040468623) (lf 16040468623)) (node (lf 5436465169) (lf 9371900865823608832078) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 6567779561946705330196) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 1135014320024813612) (lf 116558232961156) (lf 116558232961156)) (node (lf 1396149973103820822) (lf 6442975260) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 794713) (lf 950367285326413872) (lf 794713) (lf 794713)) (node (lf 2089087) (lf 7674638258362913259556) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 8560226092389193351210) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 837748699420655632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 7822338313941447966760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3473761) (lf 1153055656971763762) (lf 11476787339)) (node (lf 10994736881380184383522) (lf 83567178907672) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114947084) (lf 1135009369000771642) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 8707655913298387664908) (lf 8389501005) (lf 8389501005))) (node (node (lf 79724190736521) (lf 107212584779800) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176328683662) (lf 86864908501020) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 941365585509941392) (lf 950360685840629772) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664461525) (lf 7231916391796985692180) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028832560988180) (lf 139648916504628) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639465) (lf 116554675683356) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 1044951124375568440) (lf 1827037) (lf 1827037)) (node (lf 17249059068) (lf 7674674287159932289060) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 1153019372953288752) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 6346436645261274316816) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912860231) (lf 927836086473326636) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 9003074058645175894072) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 6862945483724127797272) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 954873077803057216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 1153029266142167052) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11879456905) (lf 10939269148) (lf 11879456905) (lf 11879456905)) (node (lf 97318323159184) (lf 92365419511836) (lf 97318323159184) (lf 97318323159184)) (node (lf 121510330671253) (lf 140751649538068) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 1153022669609173012) (lf 2056315) (lf 2056315))) (node (node (lf 14564139161) (lf 112163272884288) (lf 14564139161) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 86865713987614) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389402717) (lf 1099008066416705644) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 8781713118765142343716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 8560226095687728234544) (lf 40134926016521)) (node (lf 31339370061833) (lf 837748699823554576) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455614661) (lf 102258876825652) (lf 114912455614661) (lf 114912455614661)) (node (lf 860261) (lf 8707529812508821061644) (lf 860261) (lf 860261))) (node (node (lf 918828891648401540) (lf 3441021) (lf 8781713142954398154832) (lf 918828891648401540)) (node (lf 15906250925) (lf 954846689523826712) (lf 15906250925) (lf 15906250925)) (node (lf 131405532717199) (lf 1144052852273938496) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944145) (lf 6789167509130851991566) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801122323) (lf 107212987432990) (lf 46732801122323) (lf 46732801122323)) (node (lf 64324987412517) (lf 112155286732828) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 950352991003951142) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 8560036937906308562980) (lf 16846250171) (lf 16846250171))) (node (node (lf 1279072873654468620) (lf 109964249792584) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564735) (lf 927828389891932190) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 7674485120582419595272) (lf 2089183) (lf 2089183)) (node (lf 3490065) (lf 1153018272770555942) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 8707664936990316838954) (lf 1138823)) (node (lf 352291) (lf 139648916504672) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 774711499179786280) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 6789149491433807593480) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 3424597) (lf 1153022671622438962) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 9371873810140984098832) (lf 128105521225897) (lf 128105521225897)) (node (lf 15772262603) (lf 113256140750900) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 6567806579146423091212) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 1135014318145765392) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819193999) (lf 918817893310365720) (lf 12819193999) (lf 12819193999)) (node (lf 6510223437) (lf 9372081013107238862932) (lf 6510223437) (lf 6510223437)) (node (lf 8389566579) (lf 9002749779680795328532) (lf 8389566579) (lf 8389566579))) (node (node (lf 2080579607) (lf 107214866432052) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 927851479636181020) (lf 4362543157) (lf 4362543157)) (node (lf 14564368585) (lf 828760193541537842) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 1153018272636338212) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 9003056036550084984874) (lf 4630683653)) (node (lf 774711505958748292) (lf 927820693310242832) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713432342661) (lf 1134999473396383784) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 6789203534629336137736) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 8707746009480191049784) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 954846689523630104) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 9371846811632964010042) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824868412175078228012) (lf 8707664920497642422284) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9731956873) (lf 107212585041944) (lf 9731956873) (lf 9731956873)) (node (lf 35737416605713) (lf 918821190502694940) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 1098994316951322636) (lf 696403) (lf 696403)) (node (lf 134706416615636) (lf 9002803822876323872788) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 84122774184073) (lf 900827140340645946) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 1144052852273938460) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 1099000916973879352) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 9002839860469435924516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 8560118009296671146032) (lf 4764852231)) (node (lf 31339370061863) (lf 774698304234946576) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512007) (lf 1144008871808335916) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1153035862943596552) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 1153035866567475262) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 774702702281457688) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 954875276826345536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 8707908114877520871436) (lf 7449927759) (lf 7449927759))) (node (node (lf 7674638247921714299016) (lf 113262784528412) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7718002739) (lf 837764092583575580) (lf 7718002739) (lf 7718002739)) (node (lf 8117540287063797563540) (lf 950356289404665892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615675) (lf 8707800032884510294036) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 116559171977280) (lf 3959660571) (lf 3959660571)) (node (lf 12550824107) (lf 86867861471262) (lf 12550824107) (lf 12550824107)) (node (lf 8389369933) (lf 140753864646772) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 1153052357497307172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 1153035865627951152) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 9297996761853464100880) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 954865381221548084) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 6272631652368769122316) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 1153055658985029712) (lf 9961376916589078724614)) (node (lf 130303739076749) (lf 7379535382582227583000) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 7822347338732888768584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726385) (lf 9002812826777043746830) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801155093) (lf 89620801650718) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 138546787024924) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 950363986388828202) (lf 1728663) (lf 1728663)) (node (lf 1711436586065690716) (lf 6567806592340562624548) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10551960982613777399830) (lf 954875282128011340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1144001175226941470) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 6567707497755597504520) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 8560118003799113007142) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 1153049059096592422) (lf 90117)) (node (lf 10671546511) (lf 113262784675918) (lf 10671546511) (lf 10671546511)) (node (lf 69823216705567) (lf 918821191845249054) (lf 69823216705567) (lf 69823216705567)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647))) (node (node (lf 92919001325703) (lf 3424585) (lf 8781713125362212110384) (lf 92919001325703)) (node (lf 128104984289447) (lf 79171280175120) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 112155286831156) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542568) (lf 8560027917512914272268) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10671497359) (lf 3539327) (lf 1153055660595642472) (lf 10671497359)) (node (lf 11879669903) (lf 9371783742546483036184) (lf 11879669903) (lf 11879669903)) (node (lf 5436465229) (lf 954875277631717452) (lf 5436465229) (lf 5436465229)) (node (lf 1657385142991847472) (lf 9002947934765865107470) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 83418980840616371656237060) (lf 107213926957100) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363716797751741415444) (lf 954865381221548060) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9076798002143725928598) (lf 1071972721200316458) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249050869) (lf 8707628904894762926116) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1597587) (lf 3260709) (lf 8707691958588081111082) (lf 1597587)) (node (lf 1466531) (lf 6862873421732043227152) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 837761896110571560) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 6789167505832317108232) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3490135) (lf 8707908135768241799218) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 1143993478645809168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 139646433230900) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 8781415867995595816972) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175837705) (lf 774702703288090648) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040386703) (lf 9298113859841822457880) (lf 16040386703) (lf 16040386703)) (node (lf 5436416017) (lf 950373879711924232) (lf 5436416017) (lf 5436416017)) (node (lf 8389566517) (lf 6567806583544469602324) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671562903) (lf 109964249595956) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 954875276826345500) (lf 4362543129) (lf 4362543129)) (node (lf 761883) (lf 1062965522482430002) (lf 761883) (lf 761883)) (node (lf 141304358887615) (lf 8560090981101837107236) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 1153052357899960362) (lf 13221568645)) (node (lf 1368103) (lf 6862900443329807499280) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 94564442865708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 8707691939896383438856) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559941) (lf 3178861) (lf 8781587028970692018232) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 6862900447727854010392) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 9298086856935755857978) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 8560117989505461846028) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559503) (lf 86865915133980) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288670225) (lf 1144001175226662940) (lf 3288670225) (lf 3288670225)) (node (lf 1728659) (lf 1004392886789505044) (lf 1728659) (lf 1728659)) (node (lf 139654554599654) (lf 9002812830075578630164) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 12416393365) (lf 954870335869190202) (lf 12416393365) (lf 12416393365)) (node (lf 12416516248) (lf 774706001621647390) (lf 12416516248) (lf 12416516248)) (node (lf 2056395) (lf 1098994320709419076) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 1153029267752779812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 7674701315354766327856) (lf 11208417415)) (node (lf 57727112241161) (lf 9297933711458680799248) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 918828888426643500) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 6789041407241773760524) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 3506553) (lf 1153049061109858372) (lf 112709673787525)) (node (lf 11611234445) (lf 7600833261072361553944) (lf 11611234445) (lf 11611234445)) (node (lf 100948774286038799349235726) (lf 113256140750912) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718439) (lf 1153052355886694412) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 138549404860444) (lf 12013723795) (lf 12013723795)) (node (lf 133052920774802) (lf 954857684640038940) (lf 133052920774802) (lf 133052920774802)) (node (lf 729111) (lf 1004403882979688484) (lf 729111) (lf 729111)) (node (lf 16980599027) (lf 1153051256911921172) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550660251) (lf 138549404860480) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 7600896314765679738910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 6789032397843495747592) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 1153014974235623462) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3440925) (lf 6789194546121779052586) (lf 548875)) (node (lf 10604445840) (lf 116554675683395) (lf 10604445840) (lf 10604445840)) (node (lf 17114325179) (lf 9298086841542593069086) (lf 17114325179) (lf 17114325179)) (node (lf 106994141370981130044981282) (lf 6789140484234552836104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3490125) (lf 1153055656837546032) (lf 110510650499205)) (node (lf 101716705222821) (lf 900799096754339856) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262138234951729288) (lf 138546787123252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108407095464) (lf 1153011673955860492) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 113810124955787) (lf 878296495001272336) (lf 1153055660998295662) (lf 113810124955787)) (node (lf 16040468647) (lf 954846689523925016) (lf 16040468647) (lf 16040468647)) (node (lf 44535523123217) (lf 1144026463994642508) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 1153055654555844622) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 918841537910636588) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228276263) (lf 112155286831132) (lf 4228276263) (lf 4228276263)) (node (lf 729173) (lf 950357389721616432) (lf 729173) (lf 729173)) (node (lf 16980549853) (lf 6567833613938326896676) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 7674728333653995716650) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 756683904920027152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 1144006672785080360) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 6567833598545164107784) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3375457) (lf 1153051258925187122) (lf 10403029131)) (node (lf 1400875) (lf 774702701744455704) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 927843783054721082) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 6789194529629104635916) (lf 7315742797) (lf 7315742797))) (node (node (lf 10035389073414974177288) (lf 83567178965016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071953479747289230) (lf 9372080980121890029592) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858284177) (lf 1004392886252634124) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329169461) (lf 1153014973027663892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 6442999860) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 113256140750876) (lf 35737953542185) (lf 35737953542185)) (node (lf 614427) (lf 140751649783858) (lf 614427) (lf 614427)) (node (lf 9445881518900173848766) (lf 1153019372147982372) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 8560090987698906873904) (lf 11074183301)) (node (lf 15503532199) (lf 7600770206279531741200) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 9297996777246626889772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1153025967338799112) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932933) (lf 3285391) (lf 9003056044246666379320) (lf 42333143932933)) (node (lf 59926672416811) (lf 711652310450946072) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629957) (lf 1135009369001033786) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598572) (lf 1153022669072302092) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456909) (lf 13086654492) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 918826688060915740) (lf 11879686289) (lf 11879686289)) (node (lf 102762089264516544363790356) (lf 950360686377500692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 206715971371064) (lf 8560117993903508357140) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 119309428007061) (lf 1135014320964337722) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104751532957909034) (lf 774706003769131038) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 1071984268823871592) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1153035864822644772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209159) (lf 3408193) (lf 8707746005082144538672) (lf 40133852209159)) (node (lf 31338833158153) (lf 79171280076816) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 1135001672419639340) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3375485) (lf 8707908152260916215888) (lf 918813498284261508)) (node (lf 97318390243469) (lf 9371720692151699734552) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 1144030862041055296) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449976937) (lf 6789140487533087719438) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944596496403) (lf 878294296917508126) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638579221) (lf 102258474123292) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777875) (lf 1099000915631702052) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 6567788577942053109796) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279038238836817932) (lf 918844288233209928) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16912957612) (lf 9371783745845017919518) (lf 16912957612) (lf 16912957612)) (node (lf 1040479) (lf 5460875831733246869512) (lf 1040479) (lf 1040479)) (node (lf 3293455) (lf 8560081975002093977638) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 9002803834970951778346) (lf 1204357)) (node (lf 1245328) (lf 1144030862041055299) (lf 1245328) (lf 1245328)) (node (lf 35738356228145) (lf 1144001175227203614) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876163) (lf 9002749773083725561864) (lf 1876163) (lf 1876163))) (node (node (lf 110512261177481) (lf 3457359) (lf 8560118010396182773810) (lf 110512261177481)) (node (lf 128105521160357) (lf 7822347307946563190800) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 112156629106740) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 8707610877302113878028) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600770206283894702214) (lf 900827137522073616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819194023) (lf 7527172385566955733016) (lf 12819194023) (lf 12819194023)) (node (lf 53331750395977) (lf 1144027563506270286) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 6789140490831622602772) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558434312324) (lf 1144008874291871788) (lf 116558434312324) (lf 116558434312324)) (node (lf 1396146674166186006) (lf 138546787123228) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 6510288921) (lf 1098994319367241776) (lf 6510288921) (lf 6510288921)) (node (lf 1720444884832075870) (lf 8560081973902582349860) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 8707800044979138199594) (lf 2483134469)) (node (lf 95119098552453) (lf 79169132396560) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 918826689403387944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 8707655911099364409352) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3490145) (lf 7674701319752812838968) (lf 13624270987)) (node (lf 10994736873683535806474) (lf 900803493189877784) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114897932) (lf 1144016568389730362) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 9002803818478277361676) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 900827138058944536) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 837756396002066460) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 950367282910494732) (lf 114912791199888) (lf 114912791199888)) (node (lf 1135041812513980628) (lf 7674638249566820237332) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330573028832560988168) (lf 139646432993332) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 1135023662652096540) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 1062965522885083192) (lf 1810643) (lf 1810643)) (node (lf 17249059068) (lf 8560118002699601379364) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 7010591507102250238000) (lf 1006706695)) (node (lf 31338833174565) (lf 756683906530738192) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302181895) (lf 954857684640202796) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 8707800026287440527368) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 1153051259327840312) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 756688304577249304) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 109957605818432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413527748780) (lf 8560226075896518934540) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14026940553) (lf 13086752796) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1134999473395925020) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 140752454844436) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523849851) (lf 1153025968144105492) (lf 8523849851) (lf 8523849851))) (node (node (lf 7969822186296669536392) (lf 113260637044800) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325107) (lf 900806791724957726) (lf 12819325107) (lf 12819325107)) (node (lf 6510321693) (lf 140753326932051) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 9003074047650059616292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 8707800048277673082928) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 7379535378184181071888) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147973) (lf 900822184887795764) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 9002677717688710758412) (lf 7047258185) (lf 7047258185))) (node (node (lf 1171471) (lf 3506557) (lf 9003074071839315427408) (lf 1171471)) (node (lf 130304007577741) (lf 83569326587928) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 7600977402648716738632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944113) (lf 8560081961807954444302) (lf 7449944113) (lf 7449944113))) (node (node (lf 15944596496389) (lf 900827138461597726) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412501) (lf 113254932578332) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 950356289807319082) (lf 1777815) (lf 1777815)) (node (lf 2072701) (lf 8707610890496253411364) (lf 2072701) (lf 2072701))) (node (node (lf 1279072873654419468) (lf 1135017070347386952) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592315) (lf 954849988058808350) (lf 4362592315) (lf 4362592315)) (node (lf 1826975) (lf 1152999579059339272) (lf 1826975) (lf 1826975)) (node (lf 3522833) (lf 6789203551122010554406) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 9002812842170206535722) (lf 1204359)) (node (lf 417827) (lf 139651063988320) (lf 417827) (lf 417827)) (node (lf 175926223028272) (lf 774711501327269928) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 7674593206973476683784) (lf 1892547) (lf 1892547))) (node (node (lf 7379454313395251101828) (lf 3490133) (lf 1153025970157371442) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 954842292282884112) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758980235) (lf 116554675683380) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 6789167508031340363788) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 1144021517400522768) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040583339) (lf 9298077831044803428376) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395921) (lf 1144052852273938528) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679253) (lf 1153011674492731412) (lf 7852679253) (lf 7852679253))) (node (node (lf 204823) (lf 4295393315) (lf 204823) (lf 204823)) (node (lf 3825639465) (lf 954873077803057180) (lf 3825639465) (lf 3825639465)) (node (lf 14564368537) (lf 950360688390766642) (lf 14564368537) (lf 14564368537)) (node (lf 141304358985975) (lf 6789203550022498926628) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 1153049059365027882) (lf 4630814725)) (node (lf 1026915284316102818) (lf 954842291477118992) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125908377215173) (lf 837764092583641132) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 7674647250169005228040) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3195235) (lf 9002893914660080746552) (lf 1155085)) (node (lf 15772000427) (lf 83569326391320) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 7822338323837052616762) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 9002812825677532119052) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015049) (lf 1135014318682636312) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477613) (lf 927828389891653660) (lf 4362477613) (lf 4362477613)) (node (lf 679955) (lf 140751649472524) (lf 679955) (lf 679955)) (node (lf 1135041812513980628) (lf 1153018271562596372) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715094462613) (lf 918841538850160698) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416516248) (lf 6346436652957855711262) (lf 12416516248) (lf 12416516248)) (node (lf 1827019) (lf 140751649833016) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1153022670682914852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 8707691961886615994416) (lf 9597689991)) (node (lf 26940786663433) (lf 774698305040252944) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 7527172396562072010796) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 1153049057083326472) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3375481) (lf 1153055657777070142) (lf 95117487743115)) (node (lf 11879686315) (lf 6862963498122637312024) (lf 11879686315) (lf 11879686315)) (node (lf 8707854109071898083468) (lf 112156629106752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 1153049057351761932) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 116559171977244) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 94562295316508) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406036) (lf 1004399484933111844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833459) (lf 9002947938064399990804) (lf 8523833459) (lf 8523833459))) (node (node (lf 2080595987) (lf 116553870237760) (lf 2080595987) (lf 2080595987)) (node (lf 12550824091) (lf 1134993975837884446) (lf 12550824091) (lf 12550824091)) (node (lf 6241755165) (lf 140753864745076) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 1153055656032239652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014209030) (lf 3227973) (lf 8707908134668730171440) (lf 79791760605869320014209030)) (node (lf 101716168335525) (lf 900799095143661584) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 102261024309300) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 6493992581253686394892) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 8781713156148537688168) (lf 9961593089371192508422)) (node (lf 15906218125) (lf 7527109335172172431384) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092016033906830) (lf 927851480844189768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 1153019370671587342) (lf 7315529777) (lf 7315529777))) (node (node (lf 46731190509573) (lf 107212987695134) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987297813) (lf 139646432870428) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 950367284923760682) (lf 1826967) (lf 1826967)) (node (lf 1711436585663037532) (lf 6789167521225479897124) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10551960982613777399822) (lf 954875284275494988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 7600959365160463040542) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 6789068426640514777096) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293461) (lf 8707691956389057855526) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3522841) (lf 1153051258119880742) (lf 90119)) (node (lf 12819095695) (lf 1135020368882270286) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 9371864810638310735902) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 6272631650169745866760) (lf 843843) (lf 843843))) (node (node (lf 110511187370119) (lf 3375437) (lf 9003074054247129382960) (lf 110511187370119)) (node (lf 101716168335497) (lf 1134986279256588304) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769540) (lf 113254932676660) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 8707601870102859120652) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124972175) (lf 107214866432035) (lf 9003083094431732973676) (lf 113810124972175)) (node (lf 16040468651) (lf 900803493190172696) (lf 16040468651) (lf 16040468651)) (node (lf 44535523155985) (lf 9298113888429124780108) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657384043480219696) (lf 1153035863346249742) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 117108257235091) (lf 918828887084204067) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228325427) (lf 102261024309276) (lf 4228325427) (lf 4228325427)) (node (lf 1777753) (lf 1098994318964588586) (lf 1777753) (lf 1777753)) (node (lf 17249050861) (lf 8781415881189735350308) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8781478934883053535274) (lf 7158066364012550996100)) (node (lf 1351717) (lf 684626312492679184) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 900812289283194920) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 7674611221371986198536) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3359067) (lf 1153049059901898802) (lf 2885787659)) (node (lf 8560118005452542083208) (lf 9372080975723843518480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 1144052852273938484) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 9002776796880513089548) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 878296495538143256) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040583311) (lf 9371900836136794882072) (lf 16040583311) (lf 16040583311)) (node (lf 6510223377) (lf 1004417075240370184) (lf 6510223377) (lf 6510223377)) (node (lf 7852564565) (lf 6789167512429386874900) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893319) (lf 113262784528436) (lf 10268893319) (lf 10268893319)) (node (lf 532537) (lf 112156629106716) (lf 532537) (lf 532537)) (node (lf 680011) (lf 1062972119552196658) (lf 680011) (lf 680011)) (node (lf 9445881521099734106334) (lf 8707664933691781955620) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 1153055656434892842) (lf 10000375941)) (node (lf 6912532487) (lf 711647910256951312) (lf 6912532487) (lf 6912532487)) (node (lf 7822338331541218279556) (lf 1135001672419278892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 9002839845076273135624) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 3244397) (lf 9002947957855609290808) (lf 24740957921293)) (node (lf 1417261) (lf 711652308303462424) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 954865382027067450) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 8707691942095406694412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731940489) (lf 107212987154460) (lf 9731940489) (lf 9731940489)) (node (lf 4362477585) (lf 774711497837576220) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 950350790772703252) (lf 1744981) (lf 1744981)) (node (lf 7852597305) (lf 1153019371074240532) (lf 7852597305) (lf 7852597305))) (node (node (lf 14563877013) (lf 102265520914490) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 7379472335485979164702) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 140751649931332) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 8560226089090658467876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3211583) (lf 8707718983484380266544) (lf 13356032135)) (node (lf 31339370061861) (lf 837748699420852240) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 927836087681400876) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 1152999579327774732) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 3539321) (lf 9003074065242245660740) (lf 112711552868493)) (node (lf 15906218155) (lf 7822194189957278826520) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644900102929465358) (lf 1135020364117164096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1153055654421626892) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 138551552344092) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 94564442800156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680007) (lf 1062965521542905892) (lf 680007) (lf 680007)) (node (lf 16980599019) (lf 1153055654958497812) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 138551552344128) (lf 12550627475) (lf 12550627475)) (node (lf 16980074669) (lf 7822257243650597011486) (lf 16980074669) (lf 16980074669)) (node (lf 138553297895628) (lf 7674476113383164837896) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326221) (lf 6567833615037838524454) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 7231916403891613597738) (lf 77978150488493595035746308)) (node (lf 1294488) (lf 116561319559252) (lf 1294488) (lf 1294488)) (node (lf 140200551866527) (lf 954849988864278558) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 7674584199774221926408) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 3539277) (lf 7010591508201761865778) (lf 92919001325701)) (node (lf 97318121808009) (lf 7600977371862391160848) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 139646432968756) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 6272640659568023879692) (lf 1925227) (lf 1925227))) (node (node (lf 10671480967) (lf 837759150552727568) (lf 10671480967) (lf 10671480967)) (node (lf 12819243151) (lf 83569326686232) (lf 12819243151) (lf 12819243151)) (node (lf 6510223439) (lf 954876377143345230) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 6272631656766815633428) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558434312338) (lf 954870334929666092) (lf 116558434312338) (lf 116558434312338)) (node (lf 4228276247) (lf 113254932676636) (lf 4228276247) (lf 4228276247)) (node (lf 5973385241) (lf 950360688256548912) (lf 5973385241) (lf 5973385241)) (node (lf 16980484317) (lf 6789194542823244169252) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 8707746001783609655338) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 774698303697944592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 7822320299542938452008) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 6789194527430081380360) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3408225) (lf 9003083062545895768114) (lf 11476770955)) (node (lf 58827831861259) (lf 83566373601304) (lf 58827831861259) (lf 58827831861259)) (node (lf 100344827939109294114947140) (lf 954865381221597242) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 7231916387398939181068) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035389090457605750796) (lf 89620398735384) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1071961176731369614) (lf 756691601501437980) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912724066449) (lf 950352989259120652) (lf 114912724066449) (lf 114912724066449)) (node (lf 112434676543674628493180980) (lf 6567833605142233874452) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 31337759285257) (lf 13087014964) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 1135020364117164060) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007643) (lf 140752455090226) (lf 1007643) (lf 1007643)) (node (lf 9408965512754617893054) (lf 7010591500505180471332) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 8707664940288851722288) (lf 13221666949)) (node (lf 1035920284480454790) (lf 7822131135164449013776) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 900814488306450476) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7674728314962298044424) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3441009) (lf 1153049060304551992) (lf 42334217805837)) (node (lf 24741897609229) (lf 6346436649659320827928) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1144016568389992506) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1153025967607234572) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026940557) (lf 102265520603164) (lf 14026940557) (lf 14026940557)) (node (lf 11879653521) (lf 927833887449874460) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 950367283447365652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206715166064696) (lf 8707691946493453205524) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 12416393353) (lf 1144016570873266234) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751532957909018) (lf 9297933719155262193694) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321749) (lf 140753059340392) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 8707908128071660404772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209157) (lf 3440961) (lf 9002893910262034235440) (lf 40133852209157)) (node (lf 57728185999397) (lf 1134986279256490000) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 1144008871808598060) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 860263) (lf 6567707499954620760076) (lf 860263) (lf 860263))) (node (node (lf 918828891648401546) (lf 3391869) (lf 8781695128555888640080) (lf 918828891648401546)) (node (lf 130304007577765) (lf 83567179104280) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967755) (lf 138546787385408) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976913) (lf 9002749776382260445198) (lf 7449976913) (lf 7449976913))) (node (node (lf 29139004465171) (lf 837759151492251678) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864371) (lf 4295393308) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827033) (lf 140751649669156) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 6789149506826970382372) (lf 17114816699) (lf 17114816699))) (node (node (lf 10478164980977407000588) (lf 927851487487967304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16912957612) (lf 900806791725056030) (lf 16912957612) (lf 16912957612)) (node (lf 778271) (lf 6051171642093026263048) (lf 778271) (lf 778271)) (node (lf 3375377) (lf 8707655927592038826022) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1153018273038991402) (lf 1335429)) (node (lf 303139) (lf 1144030866671910996) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 9372080983420424912926) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 1153011673687425032) (lf 1876131) (lf 1876131))) (node (node (lf 110512261243017) (lf 3490127) (lf 8707691962986127622194) (lf 110512261243017)) (node (lf 128104447385737) (lf 927820694518611984) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 1144026463994478644) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 1153012773467504652) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 918841536031588368) (lf 1187857) (lf 1187857)) (node (lf 11476983951) (lf 900803494800850968) (lf 11476983951) (lf 11476983951)) (node (lf 5436448841) (lf 1135023662652194900) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 7674584206371291693076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1237015) (lf 1237015)) (node (lf 1396149973103722518) (lf 139646432968732) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 729161) (lf 140751649767472) (lf 729161) (lf 729161)) (node (lf 1720444884831944766) (lf 8707655926492527198244) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 1153035865225297962) (lf 4630618117)) (node (lf 125905692598437) (lf 900799095143366672) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 927833888658145320) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 9002803816279254106120) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3514795) (lf 9002866893062316474424) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 918817891967795224) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724082885) (lf 7822320309438543102010) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1153018271025725452) (lf 7315497005) (lf 7315497005))) (node (node (lf 97316511015053) (lf 918841536568459288) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416605737) (lf 86865713807388) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912791167120) (lf 950373879980359692) (lf 114912791167120) (lf 114912791167120)) (node (lf 138554908754148) (lf 8560081965106489327636) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330573028832560971784) (lf 102265520652346) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543145) (lf 138546787385372) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 1062972119954849848) (lf 1810635) (lf 1810635)) (node (lf 2105598) (lf 8707691955289546227748) (lf 2105598) (lf 2105598)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 7231952435987167510576) (lf 2617319431)) (node (lf 22542605918217) (lf 7600815242275805528080) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912794631) (lf 94564442964012) (lf 6912794631) (lf 6912794631)) (node (lf 9003074085041038983332) (lf 8781587002582412951560) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098442) (lf 3178869) (lf 1153052358839484472) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 7527028270378879615000) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 1135017065582231616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 8707800028486463782924) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 109964249595932) (lf 114910844559497) (lf 114910844559497)) (node (lf 3959857203) (lf 1144006672784883740) (lf 3959857203) (lf 3959857203)) (node (lf 134704470204565) (lf 950352990869733412) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615731) (lf 9002893894868871446548) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 113262784528448) (lf 1269787) (lf 1269787)) (node (lf 12819325099) (lf 918821190502875166) (lf 12819325099) (lf 12819325099)) (node (lf 8389369941) (lf 140753327775852) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 1153051257985663012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 8781587024572645507120) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 7822257235954015617040) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 918836583665713204) (lf 128107132035271) (lf 128107132035271)) (node (lf 860233) (lf 1153002877862707212) (lf 860233) (lf 860233))) (node (node (lf 17043571204103) (lf 3539325) (lf 1153051260938453072) (lf 17043571204103)) (node (lf 11611185293) (lf 1143997876691959832) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 7822338331533634011208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449747505) (lf 1153018271159943182) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004497941) (lf 927848736225869854) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 116553870114844) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 950357389318963242) (lf 1728711) (lf 1728711)) (node (lf 1711436586065756268) (lf 1153012775078117412) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1302559) (lf 1144024269602144328) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 86867861569566) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 6051198663690790535176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 9002812839971183280166) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1153019372550635562) (lf 1597575)) (node (lf 1351843) (lf 1144052854756982908) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 92363272126504) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793297612932) (lf 3539285) (lf 9002893911361545863218) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 9298113855443775946768) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 1135023662652096564) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 7231889365801174908940) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 107212584484888) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040419471) (lf 9371864807339775852568) (lf 16040419471) (lf 16040419471)) (node (lf 5436448785) (lf 950352988990685192) (lf 5436448785) (lf 5436448785)) (node (lf 7852679221) (lf 6494001592850987663380) (lf 7852679221) (lf 7852679221))) (node (node (lf 253975) (lf 10939269172) (lf 253975) (lf 253975)) (node (lf 3825639449) (lf 109957605818396) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 1004403883919212594) (lf 14564270233) (lf 14564270233)) (node (lf 141304358985967) (lf 7010564478907416199204) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 8781713122063677227050) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 79171279880208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 94562295382060) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 9002812823478508863496) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3228003) (lf 1153029269094957112) (lf 15944059559947)) (node (lf 129204227498123) (lf 1134990677302804504) (lf 129204227498123) (lf 129204227498123)) (node (lf 112713566560397) (lf 918836585008037946) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 1153019370537369612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059465) (lf 1144021517937393688) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288702993) (lf 954849988058529820) (lf 3288702993) (lf 3288702993)) (node (lf 1745107) (lf 140752454778892) (lf 1745107) (lf 1745107)) (node (lf 138554908639444) (lf 6789203541226405904404) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10268893321) (lf 927848738104918074) (lf 10268893321) (lf 10268893321)) (node (lf 1515688) (lf 756691603112132638) (lf 1515688) (lf 1515688)) (node (lf 1728715) (lf 140752455139384) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 1153025969217847332) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 9002839867066505691184) (lf 10134560903)) (node (lf 57727649128487) (lf 7527046280379342618640) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 7822320301741961707564) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 3408249) (lf 8560226106682844512324) (lf 112709673787531)) (node (lf 11611234469) (lf 774702703086764056) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 1135019264605519936) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 8781713105571002810380) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 116561319460892) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 900814488306286620) (lf 133603213598867) (lf 133603213598867)) (node (lf 9002984002601856041108) (lf 950357388916310052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523833403) (lf 1153035863748902932) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959676955) (lf 116561319460928) (lf 3959676955) (lf 3959676955)) (node (lf 16845856947) (lf 1144001175226843166) (lf 16845856947) (lf 16845856947)) (node (lf 8389369885) (lf 6051162634893771505672) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 6494019617145101828134) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869320014209028) (lf 3293509) (lf 8781695110963702595632) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 918813493921579024) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 1135009369000722484) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 6567779557548658819084) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956875) (lf 3441023) (lf 9003074085033454960744) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 7822257240352062128152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 954873078608461896) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 7674674275065304383502) (lf 7047094321) (lf 7047094321))) (node (node (lf 46732801187861) (lf 107213658521640) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 102258876825628) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023623) (lf 950373881993625642) (lf 2023623) (lf 2023623)) (node (lf 17249050875) (lf 7231889378995314442276) (lf 17249050875) (lf 17249050875))) (node (node (lf 10551960982613777367054) (lf 112163273048140) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 7822320294045380313118) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315920) (lf 7674512142180183867400) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375385) (lf 9002839861568947552294) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548871) (lf 3375389) (lf 1153055656166457382) (lf 548871)) (node (lf 8191210140077751713934) (lf 116554675683363) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11732696719620923932702) (lf 7822347315643144585246) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 942187) (lf 6493992579054663139336) (lf 942187) (lf 942187))) (node (node (lf 110512261111943) (lf 3391821) (lf 1153051258790969392) (lf 110512261111943)) (node (lf 128105521160359) (lf 1143993478645547024) (lf 128105521160359) (lf 128105521160359)) (node (lf 7969930299079227113608) (lf 116553870213172) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 8781388846397831544844) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13892722831) (lf 139651063988259) (lf 1153052362329145452) (lf 13892722831)) (node (lf 12819243175) (lf 918817891968090136) (lf 12819243175) (lf 12819243175)) (node (lf 53331750412361) (lf 9371900864724097204300) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 1153049057485979662) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235077) (lf 918828892922937388) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623079) (lf 1144016568389681180) (lf 3825623079) (lf 3825623079)) (node (lf 6510288981) (lf 140751649718314) (lf 6510288981) (lf 6510288981)) (node (lf 17249050845) (lf 9002776810074652622884) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1089541) (lf 3326245) (lf 9002839863767970807850) (lf 1089541)) (node (lf 29140078370853) (lf 684626314640162832) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 954855485616947240) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 8707628889501600137224) (lf 1597603) (lf 1597603))) (node (node (lf 2885804043) (lf 3391835) (lf 8781713126461723738162) (lf 2885804043)) (node (lf 8560118009301034123400) (lf 711652306021744664) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535388872717) (lf 900822184887844922) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1153014972490792972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398541) (lf 107212584681496) (lf 44533509398541) (lf 44533509398541)) (node (lf 855780697633505422) (lf 1134990677303361560) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858317001) (lf 950340894631034892) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852564533) (lf 8707628896098669903892) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546515) (lf 116561319460916) (lf 10671546515) (lf 10671546515)) (node (lf 466985) (lf 1144026463994478620) (lf 466985) (lf 466985)) (node (lf 1007699) (lf 1098994319501459506) (lf 1007699) (lf 1007699)) (node (lf 9445881521099733975230) (lf 8781451909986754379812) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 6789203556619568693296) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 7379409277394614468624) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 1144008871808237612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1153022668803866632) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3309933) (lf 1153035866164822072) (lf 42333143965709)) (node (lf 26941055131685) (lf 7600770210677578252312) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 9298113878533520130106) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127393965) (lf 8781478918390379118604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316510998665) (lf 107213926793244) (lf 97316510998665) (lf 97316510998665)) (node (lf 11215908654132547092496) (lf 837761893560287260) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 950352989795991572) (lf 64327135043605) (lf 64327135043605)) (node (lf 206715971502168) (lf 7231952420594004721684) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 101715094446217) (lf 107214866743354) (lf 101715094446217) (lf 101715094446217)) (node (lf 67623924949035) (lf 7527046288075924013086) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056347) (lf 1062965524495695952) (lf 2056347) (lf 2056347)) (node (lf 3285391) (lf 8707800041680603316260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 8781505959779352690736) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 79169132593168) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 954857685445673004) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3187075) (lf 1153051260133146692) (lf 112711552835717)) (node (lf 130303739125901) (lf 774702705234247704) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 116554675683392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 1153002877996924942) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 139648916504604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 1135001672419213340) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 581655) (lf 1062972118612672548) (lf 581655) (lf 581655)) (node (lf 16980598971) (lf 6272640672762163413028) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 139648916504640) (lf 12550627467) (lf 12550627467)) (node (lf 1523884) (lf 837756398552432670) (lf 1523884) (lf 1523884)) (node (lf 794719) (lf 8707493781512778776584) (lf 794719) (lf 794719)) (node (lf 3211535) (lf 6789194543922755797030) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 8560081977201117233194) (lf 1106053)) (node (lf 1294480) (lf 1135023667417153620) (lf 1294480) (lf 1294480)) (node (lf 17114325151) (lf 9298113863140357341214) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349))) (node (node (lf 92919001391241) (lf 3359055) (lf 7231952437086679138354) (lf 92919001391241)) (node (lf 128104984289445) (lf 918813495263854608) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 109957605818420) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 6494001588452941152268) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 89619861864464) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040583345) (lf 1134990677303099416) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412305) (lf 9298113889528636407886) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 6493992585651732906004) (lf 16443662515) (lf 16443662515))) (node (node (lf 954846693886673028) (lf 107213927219244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1396149973103820838) (lf 116553870213148) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 6510288969) (lf 950363986791481392) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131228) (lf 7231916400593078714404) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1153029268155433002) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 79168327090192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 900812290893873192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 7674638242969750470664) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3440993) (lf 1153052358436831282) (lf 13624254603)) (node (lf 10994520700901422022666) (lf 837753097467166744) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344237589254090412032012) (lf 102261024358458) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 8560081960708442816524) (lf 7315693645) (lf 7315693645))) (node (node (lf 10035389090457605750792) (lf 83567380529176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176731336846) (lf 774706000279355420) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912791199944) (lf 950357387305697292) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104664576213) (lf 6789194534027151147028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330428896601853558792) (lf 138551552344116) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 1144027563506122780) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 950367285863284792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249059068) (lf 7231952429390097743908) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 9002812845468741419056) (lf 13221798021)) (node (lf 1384489) (lf 711647912404434960) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 918828887084367916) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1153029265873731592) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 8781713129760258621496) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 756688303771942936) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 927851479636181056) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930401964) (lf 8707745985290935238668) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114910844559501) (lf 107214866432028) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318390276241) (lf 954855485616750620) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704738771093) (lf 1062965520469164052) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693417238545760312) (lf 9002839851673342902292) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14563877001) (lf 109964249595968) (lf 14563877001) (lf 14563877001)) (node (lf 11585104751532957843482) (lf 837756396002246686) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321741) (lf 1099008065611399276) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1153049058962374692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 1153029268558086192) (lf 40133852274697)) (node (lf 57727112224777) (lf 1143993478645448720) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 9372080991117006307372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274569) (lf 6789068428839538032652) (lf 7047274569) (lf 7047274569))) (node (node (lf 918828891447050372) (lf 3416479) (lf 1153049061915164752) (lf 918828891447050372)) (node (lf 11879686285) (lf 900803493190074392) (lf 11879686285) (lf 11879686285)) (node (lf 131405666967695) (lf 139646433230912) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976881) (lf 1153011674090078222) (lf 7449976881) (lf 7449976881))) (node (node (lf 46731190509587) (lf 89620801388574) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 109955995041820) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 140752454975524) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 7674593222366639472676) (lf 16846315707) (lf 16846315707))) (node (node (lf 1279072873654468628) (lf 954873085252239432) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 2064556) (lf 918821190502973470) (lf 2064556) (lf 2064556)) (node (lf 1827023) (lf 6567680476157833232392) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 9002803832771928522790) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 6789203553321033809962) (lf 1597573)) (node (lf 319523) (lf 138551552344160) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 774711498374479912) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 6494001586253917896712) (lf 1925351) (lf 1925351))) (node (node (lf 6198790635083801870468) (lf 3391829) (lf 9002839868166017318962) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 9298086833846011674640) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893214411) (lf 954876376337989684) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 6494019602851450667020) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 107212048171024) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040419495) (lf 7600977376260437671960) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 1144030862041153620) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 8707601874500905631764) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 102265520603188) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 918844280247222300) (lf 1515577) (lf 1515577)) (node (lf 729113) (lf 140752455073840) (lf 729113) (lf 729113)) (node (lf 1720444884026638398) (lf 9002803831672416895012) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 8707908131370195288106) (lf 2483200005)) (node (lf 125905424130181) (lf 918813493921284112) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840344261) (lf 954855486422417448) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1153018270757289992) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3539297) (lf 1153025970560024632) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 927825091356753944) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 900822186498523194) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 6789203536828359393292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059469) (lf 89620398997528) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288703017) (lf 900806791724777500) (lf 3288703017) (lf 3288703017)) (node (lf 114912656949392) (lf 1062965519932293132) (lf 114912656949392) (lf 114912656949392)) (node (lf 138554908754132) (lf 8707655917696434176020) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10268893333) (lf 107214866481210) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 139646433230876) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 1098994319904112696) (lf 2056413) (lf 2056413)) (node (lf 2105596) (lf 8781478931584518651940) (lf 2105596) (lf 2105596)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 7674674293757002055728) (lf 2617368583)) (node (lf 57727112241189) (lf 756683908678221840) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 1135001672419377196) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 9002947931467330224136) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 1153055657374416952) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 7822176175558769311768) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 927853678659469376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960527) (lf 1153035863212032012) (lf 7449960527) (lf 7449960527))) (node (node (lf 14027202705) (lf 112163272884252) (lf 14027202705) (lf 14027202705)) (node (lf 7717953587) (lf 94561490010140) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834406084) (lf 1004396186398179364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615723) (lf 1153029266679037972) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080612379) (lf 116553870213155) (lf 2080612379) (lf 2080612379)) (node (lf 12819325083) (lf 954849988058710046) (lf 12819325083) (lf 12819325083)) (node (lf 6241820701) (lf 140753327874156) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 9003083054849314373668) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 9002947953457562779696) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 837748701971038224) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 927843783054671924) (lf 128106595147913) (lf 128106595147913)) (node (lf 860201) (lf 6125057699778824273932) (lf 860201) (lf 860201))) (node (node (lf 43432789811215) (lf 3359103) (lf 1153052360450097232) (lf 43432789811215)) (node (lf 15906218149) (lf 837753097870065688) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125297806) (lf 918844281589432392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726417) (lf 6789203537927871021070) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 6442876956) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 950360687853895722) (lf 2023635) (lf 2023635)) (node (lf 1711436586065756252) (lf 6494019616045590200356) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960965571011592206) (lf 927853686511222860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 1134993975837982750) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 6493920521460625080328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227925) (lf 7674674288259443916838) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 7231952432688632627242) (lf 1204363)) (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 175926222979120) (lf 92365419610152) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 1153012773199069192) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 9002947954557074407474) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 9371900831738748370960) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893197963) (lf 1144030862041055284) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 8560054939110678544396) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 774702701744513048) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819161231) (lf 7822347312344609701912) (lf 12819161231) (lf 12819161231)) (node (lf 6510223433) (lf 950357387037261832) (lf 6510223433) (lf 6510223433)) (node (lf 8389566565) (lf 6789149498030877360148) (lf 8389566565) (lf 8389566565))) (node (node (lf 188423) (lf 4496818228) (lf 188423) (lf 188423)) (node (lf 466997) (lf 1144024264971190300) (lf 466997) (lf 466997)) (node (lf 761931) (lf 950367285460631602) (lf 761931) (lf 761931)) (node (lf 141304358953199) (lf 7231925407792333471780) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 9003074050948594499626) (lf 10000343173)) (node (lf 1026913085091496068) (lf 1143993478645252112) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377247941) (lf 918828887084269612) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1153019370268934152) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3309923) (lf 8560226100085774745656) (lf 42332338626571)) (node (lf 12550758539) (lf 1143997876691763224) (lf 12550758539) (lf 12550758539)) (node (lf 130305886871693) (lf 9298077849736501100602) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 7231952416195958210572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11879456911) (lf 86863767650332) (lf 11879456911) (lf 11879456911)) (node (lf 35737416572945) (lf 86867861291036) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 950352989393338382) (lf 1728707) (lf 1728707)) (node (lf 17114783987) (lf 7674647256766074994708) (lf 17114783987) (lf 17114783987))) (node (node (lf 12416393367) (lf 954865381221548067) (lf 12416393367) (lf 12416393367)) (node (lf 1515672) (lf 756691605259616286) (lf 1515672) (lf 1515672)) (node (lf 2056403) (lf 950373883738456132) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 8707745998485074772004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 1153022671488221232) (lf 11208302727)) (node (lf 31338833174537) (lf 7822194185559232315408) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 900814489917128748) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3424633) (lf 8707800059272789360708) (lf 112711552835723)) (node (lf 95119232770189) (lf 7379472332187444281368) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556239) (lf 1144026463994478656) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718443) (lf 9003074034455920082956) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 10939531292) (lf 10403094675) (lf 10403094675)) (node (lf 102266595197074) (lf 918828887084204060) (lf 102266595197074) (lf 102266595197074)) (node (lf 9003002017000365523092) (lf 1004400584444756004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255266875) (lf 1153049057888632852) (lf 8255266875) (lf 8255266875))) (node (node (lf 10671579283) (lf 10939531328) (lf 10671579283) (lf 10671579283)) (node (lf 12550758555) (lf 837756396404949022) (lf 12550758555) (lf 12550758555)) (node (lf 14832804045) (lf 6272523563778688778248) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 6789167522324991524902) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92918464454791) (lf 3342661) (lf 9003056039848619868208) (lf 92918464454791)) (node (lf 128104447402149) (lf 927820693310537744) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 1144016568389681204) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 6789140486433576091660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956871) (lf 3473791) (lf 1153051262549065832) (lf 9731956871)) (node (lf 11879669927) (lf 837753100017549336) (lf 11879669927) (lf 11879669927)) (node (lf 44535523156041) (lf 1144024264971386952) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260479568) (lf 9002839848374808018958) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 83418980840614172431630340) (lf 918841537642201128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530148) (lf 900822184887795740) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1630359) (lf 1044951123436044330) (lf 1630359) (lf 1630359)) (node (lf 16980599029) (lf 7674611236765148987428) (lf 16980599029) (lf 16980599029))) (node (node (lf 10671579279) (lf 1144026468625399884) (lf 10671579279) (lf 10671579279)) (node (lf 4228341791) (lf 900806793335734302) (lf 4228341791) (lf 4228341791)) (node (lf 843877) (lf 9002677715489687502856) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 1153022670817132582) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p33295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46048e6d19b0569460e72983ed230638ba8e5c2f51bc9472610e804f0ca608fa8e3c635084600d425584330e561ae28d9ce5307da38bc10e823b2307191c8bec6f91ca1297672983ed1c5e087434786911caa389416e9187047239340238de509aa0c742558a5c930b0fb43288e531c5e1be488b8e51117b19743414357a2fa38ec1ab8e41238e0bdc72983ed1c5e1be4728827f070e386a1abc8bd05ba22f48d982931ca209ec70d865922fa38ec1278e2523560d5c41987bf1056091c00389851ca618b4460498585ee22f68d982931ca209ec70d865922fa38ec1f68e2f043a47240088013004e011c0278237009637947268dfd084618c41b98e57130a38948d2918306ae20d425184ab0f86394c45e87890c161a343684985a39a39346f28e5309aa12ac4c251c9a3660a4c728827b1c3619648be8e3b043a0904307862b0c9a194c3288e531c9a395c2118709118238944c480ad239520b63e1882c9313087412086531c9a193472983ed1c5e379426a84ab131123068dd86911072182c3e688c0a3670fb4717821d058a47248d98e24a3930b1413d8e1b22fa38ec10e91c9239e090430791caa39f4724162827b1c3645f471d83ed1c5e08740238de505ae394c8e6c69b23970b0c1ea838b1c91472616283ed1c5e087400880ad0482379432682d71ca5471e10e836b06da37f472b804b0ca209028e2c2cb23870f6471251bb8d220ac28bed17d1bfa087402591bb0482184488851bba2fa37f4127821d05ba38948dd8e4104f60a4c70d8e51235619648888833106a1c1c38787bf0f86395c41588bd0c5e091c003860b23831a4417b8e52a37746ec1f68e2f05ee0f4c7298e490df2394413f91bf8712386a8dec6c90d2f1a5c34c85c8a3570b141f691ab1c5d46ee8be91b99bfa058410e835ea2fb45f471291b785ba46d610e91b50c1e18441ec8365003e0b0a8dac21d0482004400983d906ca187c16151a9808e379400883ed1c5e087416b8e530ff70f643fd517d87da38bc10e91a922fa46ce16482cb1bca394c023864d048145f68d491991cae0de472082931ca20fb4717917d2332395c317821d0482004c0138047009e0d8c6f28e4d0c3e108c8c184a30956394c36887851cb146a61f68e2f235246c672082931ca246be17b917aa35b1c3c39a51aba34a0ac46f2869105f2394a8d4c23506f2395c3878e59234f1e0c39a51a5814a0b241575199843a1c3c328824100260d8a8c7c8e910650fb68c7827905d2461c726821d04760fb411c4849871239223e3c7c71091463e70d82e9231e39048cc8e3b071245e472451a3a3361f728bcc21d22f14686212804f0ca6111a8cfc7a30f694676212804f0ca611223fdc69b05851f2e3e587faa337239c418519985d2463c1c38e40a32f20ac422c8e91089136e1c38e3a89ab136c2da84d4918f1ae406b88c70fc722a43f151958fc2464e46c887aa3231c3c1b2518f851608748c38e4d231e08ec1f6c04b1bfa011c6f280270026108c10e86110c56191c32686511ca2394c72b84ab0a8e10cc43b887b0f761f0c41888b9118a464471282190d22029416882b50d720f143b983eca3230c1417f8e551c361a3c32b82170c161c241b18e3aa31f0a2c8c6c21d0471461e10e804f0ca608f24c3c8d91041261661f898706d60dbc7208e0d230e090411d8e2f05262614728518b8d4a02dc161518982c21c3c1ec8364a30f461c6fe91891c820a2c11d82390c1e19440088e5705860dcc1ec8e3aa3130dac1bc8e3b1cae0f64328870f06ca004c1205187809608e4120828b0c2219447208e5706da38ec1ec816106c926264c3917d0481261661f8985130e26240098027008e013c0258de514ba39346fe86312306389418e91858de639528c1c0a523021eec41882af06aa0f141af8e3aa3031f7443b80d702fa10ca8bfc7c3117a182a8bec64d22f71be4729517987a645de1af8361002618441204a5d9bca0ccc6f8815902322972369c2fb0d9f1b3c30786d2a2eb086402b8246a2e723e440951718cba1a028b7c6450d0145b6325878ea2d7015432c8246a2d302dc2e45167883a2f4e46f88e110d91a2e33a8bd28d131a2c3068688a2cb09741288e0e9beb37d46ff836f1c2537d61b983711be9458e2f7914888fb3e542528f9088e711f42398582a2c3458437e86fb2191458682c86f720b5457e34e86e8891f1dc43b7862883c344dc10381e100491226247856f0911457621285550c9e112a34fc7a10f691a7634f869d0b91456e2ce81d2a2b322b444bc8ef112d455e0f080b8a2ab07b444c88e11015454e2e981ed0bee4546404914f91de22b244ac493095d1f3e3e78894997310242078cb8a29b17bc22b84970a4e13d28a5c2b906920cb28a4c45709f1451e3b687a8a28b102457b5143902623e43fe51418f2a44fe40d88b5120144f60ec83cca2771a942e4513987be02d41615137834e077c10351358c861a02899c3af083144c635d86c10c5144be1a2851d018e04b2896c5ed03ae447a895c6bd0d8618a2894c39907e6449e1aa8390a24b15f42b880950915448e1aa8380a243165c1d4874aa23f0fe488d511d8bce161c2e685f8a23706740fc51198b9e146c25751179caa394c3778e2ea22b179c29285930bf9444e2c985f4815702ac05785c8a22305841b1510f842a08b2886c04501d5) (ReplayFast.packedGroup 6 0xb1416382c31c491efe0038e0d0f7e1f7e16391c28f7f0f140038e0d042a0ac48e14607800e383441888291c3638bc10a8603048e001402b8df10c0e0f148e1868f842a0b1c157460782c237f400f8e2f04460d8438987110e1e395c3038e53000e38341bd80071c1a08543468d250d1e389434982c71caa0abc1928e4907e6100464687a70f0a0fa2347c2e50585181e348868f1c4a0c7472a46058c0e386c40e80071c1a00cc72487bf1ca618e4887824f04a618123dfc7bf1cae19241c58e3b04461c3c39a83e506c11f0e2cc85828f7f001c706863d221e09441788e2e8c0f20740038e0d0066087c3038e510cc61efc71d87c30fbe443c12788051c9a45e4729824f230b190434151798846001c706881d0066443c12788c310ee1a4425591c7085e395c22e86430d0920160038e0d100a395c1de8e4106ea37f40b088c9809a15540c848058c8a198c10f80071c1a348c692837b1bfa093488880630e2211cc34247df800e383431586390c7a18fc7298e571c9a1c3c212912b0e691f0e33180071c1a08543e147bf8c0e3944331881d000e383401982150f7e1f0e11882290c56093c34147bf8c0e394433180071c1a0da41b88e411cae0a1c3ddc6430d05181e40e80071c1a00cc319910f049e09b4302c3bd1c810fb6026915c870b1c3c8884357864637c2003c80506ae001c13f8e5107da0e121abc805000e09ec72083ed1c5e181472484130f760d5c61e4605800e201413f8e5107da38bc190918489b70acc005860a8013079c0f28024800f1eec1ab8007001230f2003c80507da001c1498e51070b46bc7174009801245e41c283ed0f760d5c7178e49064e0fe45e08103068a2962004ce3b1c36201412783851c4a0fb400382931ca2196400488330f7e20ac1c58e4922ea37c471783252309002670d8805000e0a4c7288659070a38943dd824f06ae181400483c507cd002610c82b1055e181c0028009048e465c1ad40079c36390400384da8c0b0e1471291cb23ad001e7208e1b1092001c8bc42ad843220a44188247000a0aca003c00707da0bdc88b4007870a389410c80072356181415691d88c0b0e147128219000e4702122c8e90fbd001e4028007070a386c712824f10661efc41591751191001e72083851c36389410c86030c0a196c72a91d5070e09141c48e3b1c92476441988350f7e1f0c41587c105ea001c6f2815b02c2029400680311bf947661c28e2504321eec8ec51cb814a472a8eace1b0cb6395472091db008e47541928848a3b7087440283ed054e191c12051d98566029c46451d7870a389410c91c18f76470415948c1906a20b48ba400785ee394c40283851c3638943dd824f043a0d7c1b183c507a61c1c3878e491cae18d400386591ca20a4c8d840078432091c00388c0908704641a3438585ba08741c286470482011c8ea8319108639228eacde50f760d5c1f68e2f1be2056408c8a58908720141c2827f1c36210c8d8c3891c810e1616e88431c8220141f68e51054e0c4c72483851c7646643a28e5693130e2402b8e492362091a421c2dd23aa1a8442183c5100a0a4c72887bb043a0b0c00880ad13111ef63de800ca3ab47544024843900a210c8eac2931ca20fb48dad1851c5d210e4218e3b0f760d5c18e91b507b230ea8e2c64d0d9546d66f8835707da38bc16f82b91bca056408c8a649087201413d8e1b0716392416e87bb06ae0f5461d47bb900a0fb4717821d058a1eec307864d1ca60b5c1658de51c4a02b416191c507aa38ec72491b51c8209ec42151b587da38bc3dd864d1ca60b2c712860f058a087416b8de5015a0b0c8e291b51c7546c632d91b08f770b1410e87bb004e09028dac385070e39241898e1a8f770b141f68e2f043a1eec72982d7236946e646c88c48f770b1410e87bb236b37940238240a3671e343c080aaa3531094266844aa2ef108c31d854708651eee16287f51bfa1eec72b89858f120fba421c38b1c351fd610e804b04811eee16283ed1c5e0b24712821d0d361eec12044cb899612ec2e447bb87da38bc1648e25058a0d5c10e8011009e46a41618e4d1c760f14211863b0a8e086c384815d06b6210c3dd87f510ee06040668432900b08744c282c522ed1f463e88804a3630c6c72a5183884a112a8bdc65d0d0926161f68e2f130a191c326917a8473087402382f5047126164c28e572392393431d8423043a08ec11f82dd05ea0bdc013804b1c4a37947298dfd0432029434884ab0a8e0acc219883111ce21da52ec8e910792616328821d130a08ea1abc3572362297472b898585ee261252ec357043a460c11f804b1bfa011c6f2802723620b148e48e4d084646d431d82dd05ee38947298a5d014a12ac159919b2301460e3269182a2f745ec72851b186ae08748bbc23b0c9a46ca1abd1d51c7646c48da8357078a08748bb51b187da38bc8d891d51c7646d41ab83c523ae395c1bc91b8a3af475471d91b506ae0f1410e870f06c147568da835506ad474e3dd88310565474672a88c9864a37c23e6c7cd1191473e4738828a36b086471282dd043638ec10c91b51c490d5e1f68e2f043a0d5c8e782c5047608e432680471ca60b5c6f251cf86ae08748e7864d05ee08ea8e7c35723923934211821d1ca6261472b863514ba46cc16e8e25230608fc0138047009637946fe80a50956)) (q (ReplayFast.packedGroup 6 0x38bc0038e0d058e009c7208265042a348c692837506ee37f472b87df045608b440e88e7106246948dd82b11bca394c34687b905f61e2432486d08457001c7068d231a4a08aa114c0271c82001c70680f11c5e099411440f18c0a0f9c1e98357060247046f28605000e38346918d2507b20f741ed8e25059e394c3dc814b01db03b400880f08603181418080271c82088c0038e0d070a132e61e83a1182d0c0672480271c820c048df422b8c7e18e47268e53009a132c8ae4229800e383410a822b045218f43ef8e568603093c1808e2506ae0f140138e410446001c706821505063944319830b1caa1a4c158883511b22084115838586ea0ddc6fe83851cad235e05282b28603009c1808e409093009c72080071c1a0dd41bb8dfd1cae195e11186568e0f39546f886930c1118163838e1b05b6389418386048e0f0b6c71282c5004e39040038e0d04a618141868df10bfe0dd41bb8dfd1cae1a3e38791788bff015c10a868f048e17fc301822b22fa1822347c215105220ac47388e9103a20cc11586010c11181616280071c1a085417882ef1ca618146f2465782c24642304c0a705650c0617f83011092386a0e5c423095610ca031c04501de46cc1f740278cae001c70688d71ca6009c16791c2804f235c72980071c1a1c1c8da8e570c7a195c1e28063042a009c6f2803307b2389434880a5056a1a3c41a837b11b237f4410822d049e1822013c06305de1c1c32b8223000e38346918d250396009c01d80371c9a37f4888871307b60fbc0c885e1239b172405591d483971c1c8da8e570446001c7068d231a4a47348e9837b06c637f43898045032206241f781cb0bc21724055855723ab12f407751d3800e383438391b51cae18f432b82150462470c40e88e71062235c72980071c1a195c1e28215237547361ed8656a2fb466c40e48d78cae45f41ed88d6a36b088c3878362a2fb0f7432b48d78e0e195c1e280630446001c70682151a46349446b84a309961ee47268de5007646d48e083d907a60bc41b183ef1c4a186430f87110f1a1e142e487a722fa125c08a86e901a639543ee86932399472e454887ca383001c70682cd238546d605280a31c4a0c0c6f848d780c60bc446b51afa39e20728bec0071c1a08541a8824f053239441578633106a261c11648d78e0e088c1b188058c22187c36647078cae001c7068d231a4a007c00981650e0e0b141ec83dd1c4a0b341678de51ca603bc3dcc4bf099e1722383c0071c1a05846fe80370cae0f140318215100a0f64712868f06f6395c3838e53237620d446c8821045a093c1de470785e22612347c0071c1a0854118881d11ce20c415882af0d26029c72a83111be1195e03183578446001c706821508960d841af86110c4a1c1c387801302c2395c6fe863d006e0dec11888211046236446588c511ae0f9c1f482db05e21dcc7128e530e5a1a442a285470d720d5c72646058d2202948e986048c13070c1e1460782c21546022818889b712f42e4444b858a0f9a1e0c6910d710d5e251844a8377116401240f5814a035a032c4230a8e10c2031ce2f000e383407a82511c36093c11182691ca2198c126806300ca006c6918d2506c6184438885830782167434340f59c5e088c0038e0d042a06ec07a83c50f72389416386070c120934143880507ba394432b86250e0e0d743878e570aa22074473883111721a3c26d80a706ae39522a8c0071c1a08546918d25045608b41bd8027007600cc6fe80251c9a379405585510321195e0038e0d058e088c10a91110cae37f472a8037064608b46f8881d014e239c41882ae8c13001c70686190cce198c72a8e510c66195a303c3c51a463494007801b00ca018c03086091be21c4438785830c0e395a3dcc3d901e9195e11180071c1a08541638693056220d446c8821045a00dc8888dfc8c13088c00d83628c0f001c706863d042a0b1c05382af106a2364410822b06f637f40e5818881eb088c30380f500360d7a303c2230c320d8207ace2f0376088c0038e0d042a349412682871ca218cc3038e25058e0d841af87070e1e056c0b2816302c2395c6fe803706f608a440e881f11ce23a43dc8831117220f426d8e5506420c8c72482071be2029c159868f0c1200341f9834701ea2f4226dc6930cae136a303c1bb062e46d472841bb9c5e088c0038e0d042a348c692860711ce20743fd8805045a009c01d8037006639346fe8de5084a05840c48191039606ec2a891790c221c4c38880ab0b06009422c8447097a17241ed835ea2f3088c8884805800e383431e8e570e1e20123fdc223000e383416282d3058e0b546f28e251ca602b43fd4805800e383431586391ca61e2439a47df800e3834013803b006e39346fe855502c20642156c65b0d260ab23dfc0a30232033a303ce1b1c5e088c0038e0d0c0e0d7c3ef80071c1a0f1410a91c3106220a415882af0c06001412346079062386c7178223000e383410a801f0026008c0ad816302c237f401b86070f7e0d8430886190c3e1c1c388870f1cae18f41bd822f1046232c46b880522f20b0c1728e5322fa1cb48d5c77307d145f66918d250a8a151c726844908e645f28bcce25055a196472880071c1a00dc10a837b0c7a08bc41188cb0ff2001c706837b006e348c6928681077e11cc0d58e4d0a8e05fa402c0071c1a) (ReplayFast.packedGroup 6 0x14446c6905f20b2415c3c187870d12120423c905d0aae1ca4633527194a249be2f3926a919f2344467525198aa179c61e8a51073610249378c3d14a20e6c0f185f30346081c1048a5b022204240868c510a1e179c4c089830b221fec2fe8c53116614f42f0859b116a238c3a5871724a149be56e817503364842936c5e30f1d49ae917834124cd49a621d8556a46b21b420f43a187421062909c5f32426081a2c6c58d2469493645a88e32499499e45988b510e2107a932c74d04ea06ca931c5f9116622d4471859124c30e9c926c6770e99481e2f692069be31d2c92688ec8da70fd40cc84190da637c292fcdfd10d549768ed81b094bb17ac52e431f8b2e0c7a92dc5970bba14e40bb87210a9a496691f874aa4af1d4c3918848a43f076490f5255818e07b2929c4970b9149462ad8187030a00923fdc591223a1ca43fd51b38bce17443a991b2863f06c418f874aa49f05f42eb872910f9493647788dca4971d648a0c7230eed29768a081f8906720cc52e8346a49319d4381524783f21b4c20e52458da2106a921c16903dd49062f38829245d48fe44b88dca47b0ebc91dc7290e9521262f385910ba221228f8c391079a446642a8e5191de217a429c8f910a5306e36f8c18913f23e444f856898331cfc3a086288e0f0fe438391f0982f16b47284bbb8b36156a439c87510e52d1647f889391a2224a566d1190b5607c2528cc19074a2d145dd8c1b18320e945a285e7245e22cc45a887114a230645a283a50bce0824566819b242205d460b52378bce48da528ca5124730d1420f5237a45e22cc45a8871074a106291ac1770361482e2f68405241548ce391874aa24f0e7c8935231874a1f4a917c5910ba617e290ec5eb243948b62f3875d080246ca915c3f30831478e1d283fb0bd616442e991e2a4531654913c6750e9917d62c7851f0be94896082914ca44715042e452218156009290fc17503dd48762008794a437191c11d520b8ea6482c88d5219820e453290bc8f911ee394a90ac5d31c99484e081821297771f4c5dd485791c2215a908c5d30b2639340d8920f915e48364708800a36323e48d8520ba27e3942904c75d2409204e434887111f222d440988b303f2168c2fc52078e0e07e2902c3fb1c93392472946d18da223da901c869082d47961fd85eb0ba647928a1c19b07fe164c2f381dd228607e2900c76b0ed218a28ffc0450312007c07747158a821da438a51fd91f2204c89651fb8be21db420687aca3f314f42ef855aa3ef14f42ad51f5886a155a8f9c529092e134a8f8c19d1be147be2e885e710d222ac475841b0bf61bec3bc51ed8a7a155a8f5c8b5116547a634a8062a3cf05841af51e58b26478e88b85f8a3c3066c0d851df83b207ba8eec1ef23b720843ff460583ae066430281f8a287450c0d840a187e2106a04fc09f001e02821f5c76d0ec20faa8ecc5f1081e1e9a8ebc3a30831475640988f910d2106a8e9c65d23a3190434251c38dbe1b8c314487d8a7221f28e0c7590eed46fe2f591b2a36317ac8d851b38bf222ac47c91b191ee1e528aec3552279216e43a885aa29f447488bc419222322cc45a88709cb322ac72bc8f911ed39563a98e538bd60fec3ca4d2582fa3492728c5eb080a1e52726c5930bf1392647b88f910d21062717c1dd0eb217b40ce835507fe0f3442f88ef102a07e2712c3fb0c45386e22b848c9bfb23bc4764df18bda0fd40ee81f8913323c444c854c9bcb22b488e489991c22262692c5d71a4714e42c3854d22b244724c4c8ef11f5188e2f587530c4623b447788fb0f29235e20587a690fb153444c88e1101607ba424c7770bf220c68a788ec903722d440d4829a2a207ba410c8ef10111fee3a587df916622d447147d387f244b4383c4190da7204c368c8f910d1188e3a987768c0b07bc40988f9100d08b601d822c8bff177c21a8558899f0edc2cb81b2870b01dc41488e70fa50d9630f862302ca0d921abc04501dd0c7e47182ad916a200a115c2b907dd08a632785550e7903c6331918480c71904366402785f6018a005c0071c1a08540138e4101e238bc132822b10920d5c114881d11ce20a40058e1b063e39241568e25063226246f842ad863e39240058e1b045621241ab8229103a239c0138e41000e38340788e2f04ca0ab42ff91d0863f002c70d80272361002e0058e49045621241ab8229103a239c41880071c1a08541898321063e1c1c712400b845621241ab8229103e23a441e881d11ce20c40138e41000e38340788e2f04ca085420983470016379408c8df106460c5472a8e250d26235a005c00b06af03c43fd8e2e801703c4717822b004e39042098849000e38341328229103a207c41288e711d222a4418883d10fa0d1c1ab8e25070a37c4191800a870b045411588490452207447388310446001c70682151a46349405382b30d22394c17d80ed099e0e14074801f01561c4c1b343858456088c009835e86af08ac0788223062e445c180c69b015a0b9c161400b9c5e001c70682c7042a395488b86930de60acc7288e590006002c05286630c821e146f286810da6117425184cd1c9a18fc217422ba3860f4c72480f11c5e001c70682c7004e390420983c504ca08546918d2507ba0f6c1158229103a207c47388e9106220f48d291bb068e379472981150f720bec076422b81e2))) (q (q (ReplayFast.packedGroup 6 0x1532961c49309c54b062d584e2a57f17dc8ac854ca57b069c0b352bb8c664ace4c3910e95bb2b741d48b5b15ba31540cd8d23115e48342cb92b303614ae63e488a498a316642ae847118a14ade1d4858ca56b191422352b382ea30f2947c3a924e7228494752698cd619d42448c4ca45f17748e05211815a03ba420c841068d46ee0278653048146963ef85fca30322bc2fe516b9142489a8b2c7610f49454e24984e09a47174c93448f9895a16a43bc48ef892e13d2474c03f00861562473c71711c305a42ae48df8846460243ec5d710f9204e2f392108c0b179c40945ed8bda18120f0c5f303c123662f3915291a3173469148cb874a49ca45fc591245922ee1cc9122845b18fc11648b98bce48ba304c2170c11072e31b81ca916b096c8b248a984c645aa453c219234921d610c91ba83f717b40fd45fd8bce17f21adc21b06b5091e10b82468567086415942af84320aba15ac21905690ac610c82b0856f086415b442f884610ba218c423086110ce21184328463085411844e38bd2138a2a6c5390a99152629c85488bf7179c2fd47958bd61e520fbc5ed03ed07f62f681fc8f2717ac3c947998bd61e62274c5e909d1139e2f484e689c317a427044e58bd21392117c215045d214643a88508f8b22d43e247f1916a1fc2407c8b5101d1f0646c87c08fef23643fb47d791b21f5a451c8e911451ef647487bc90f323a443c481f91d2207a444c8d111111fbe46887ee8ad323842b448a191c2237a443c8ef114121fe4778886909b23bc42645af91f216ba42ec8f910b9219e433887e8fd722a43f547d991521f623fcc8cb0ff1182e47388b90c15229645f860a914722ec30545af914a16ba450c8a70b5d15a645085688f8b228c2b4400d8f8a00323e0c7c1001917d62f385f4a34f190c8d352af833a07e62f681f8a4d3164c2fbc5e70bed39362cc85df1c991e5e2f58796a23f17b488f51e78bc249a28c8c22323cd45de01c9176a28f088c8c851398be2451a120c21d048108fe10e823e888710942214449884a112271dc2212271059e2a181668477087411d423d843a08f2126c21f0499157e29e855e8ab314f42ac455d8a7a1572250c429094111162128444888f109422344f58bde13d2161c221058513de2f784f689e717bc27944f98bde13e227dc5ef09f51eb62f887ac8f4b17c43d247a98be21ea2706c0071c19002e0058e3a86cf088c1b3436384460d8a1afc22306bd0d8611183608f4f17c43d347ab8be21eaa38ac73f0e290c061108300a31708848c551378be644da103c5f3040d31469588c51091a122c296842b255e313a958c4570a561232935c50d24d6041c62852af8d624ab624984aca227164c2f381b3241e444a955c49709ad4aa62968486a54f186434152698a7a1cc493452a58bde115c2c152a39ca22052950c5471b25226639588989893262462451b986861c0a43dd1b910f54a7e2ee91dea417075c905529d91e6222e45a888a913314e42ee8898a537075c0f752998ea617743bb52978be6068c0f180f30812081a44cc77702fa226246bc5f10eda235a90ac5e7242922ce2c88677116617e62f385f8a52b1d6442452938b8a1a9a476c7530bba1c8c3a588dd11de23b43bb5291876a19dc947c5970e994a362eb817723bd48d61da8677068248d290dc21d24350cfe19f83e6882b0fcc20a528b82d247da91ac41f10da238446f92348da31b4420b47658eca1d8c31452898a521342441c8e111054a1e90781aea50b22dc8ef881190ea2042941c5d702ee06bc8ed91dea43b075c88d52178bce1d742fc92171155211e46c884691ef179c90a88ab11f223dc4c4c75d2439217e4c4885ea37f174c3ae81d9080646fc940c56314b949fe3ae840122b9498e9318c54916722cc45a88e32469498e2c885d30bce498a440c557110145262f99148a4fb038c0125149822245222a5c5390a95493628d8ed69137493420f480191362002923c5ed248d49ee410886a88df113c23752798aae1fb292ac5db24a9233646f88e1119949de0be81eea4eb490c0e9526b8a32147c2868c4f189a4534628487d82fa21f219fc33f14a249ac1da87d2a4df1c5c5dd47c9801a22a43e44bbb8a7a17845dd51fd8bda48bc8fe88aaa23717b4202911a84ef09dc70a4809915a23bc40481f0a4d731542c885d3067e17b4931d26314a119ee33d9235874e1d32560cf3b0386417a520c8df1137238491a488f916a226a3f9c8750fe5156e3f788d110de107a2abc8f9111d132e34e865d0dd106d601e80e8835f06d42b181ae867f132c5e58bc114a22f0c1d585e70b2248bc45988af116a238443888e31002107c19f8a410ff61d2c3a68bc90e2e19ec13a82690a7a17845e285570b32156c56081690369155e29e859b0aae461c04883bd1c1549962d685a103dd49461b981eea49b06c4906886ca3eb14e42c5817d0e52175c2a64e4d8a7a47d2401c0c70a0a04b22ffc53d0bfd01c633d859500e2113c285846e89974944528926f1006132c6218ad90b22179c2e9819b1c9a22cc45788b511c221c4471880124ca107a401c3ab24d62b9c2cb8175033606c49268802a4e70fec20c526b8bce0eac93552718bce48bc8889132a4df49445289271099649bc621527183460ef492881e30be629441d592710812081c1048a61067e044463283510cee) (ReplayFast.packedGroup 6 0x227c2d2853b095e12b435688a50f964d6a9d9c42d0b9a225443f88d2a76315cc2bf848a88b744843ef92148203116c08084f4a75f46bc12353ad9cae262455f53ab8c3e1ce29d4c31d040d234639588d0a5a3173496853a78dc210ba95ec1df25794e960cc91b0a7471b1c26c539f83364e7a447d1f502fa223a9d0c19b23614e7e0ba85d324bb497490f539d89de14ca9cdc03d01d54e662809397892613929cac717063d493e2c5924ea70b4e049c29322a727170c3d453918db61e5a964c1a925914e3e0be85d70e5249629c6d27f1ca223ec4c452598b1649623e2c7c50e994cbe2cb932ea7131ac49c4538b818e176c0f853898eb21de298ec59726394e060ce9380a70f12842e45385903621629c1c72325294e061ff9126a6ff261c3f051238d6e1de2447c88f224537c63918df0a6fb1c8c3908c9aa6f7012c9bcc651048112062c88480a6ef16842fc44818b16165c5904475890211d42c153758cc2197c2c1537384320b1c1164de59bca17da9b8c64d05f209029b7c5cd24b14db60cd912694db1ca4536536b8e964da63ef85f6a6cf1c448bc5365814e0aba9b1c5a31207168452e485b90b6240a9b0c85111c9223e447884e9be337c4925511983360d54200927f22320e429afd18f10794d76390858b0e954d6e0c080c10f914d660ec85dd03e14d5e29285faa6ab174c56ec59115b94a6e2e9929a8c0b0fe40ce860508314d162e9934511714cbe90692daa36305d4409515982ea4cba6f2d1b1115515368ac91f4832720846f2418d8326004c0c643818a9a2274428838091b3146c06388d8a6a705dc4095351822245329a7c5d7268a44729a6c7210eed4d2e0ba839d10254d2602380e8a68f13bc29a51c58d3647129a2c8ad10424a6a414c82924294cce1d987faa65f0e740d84ec18e2e3b02994d11b11551ff642987fca64310a42e453198e422122989cc170bf14b162e685f6a27f44fc3cb52698b02081a60bc3ff03ba22ac8b992ae91fb216442b881b11fa305a931c0470481460633e867f0c5145ae124829e9d8322848904e818d2a18a26e9c8a5239610ba62acdfd0baa1dda629c26720bd1b8643388268dbb1b8436e8628888f192c22347c58f8a238a627cec106ee3a02626c643226a30f630c87349787126c26c4b5ba5362b768a885f894b747ac2fc470d8e1a1cd24c1c0a901d12606450874a8e9f1db43d6445f98aa2b746e981c3036e0704629818708be260c39882410aaa1c5c5ad85d30b2217e445788a11156395c19f8c3d1302296c1cf874e94b719ac93481570551260610793211301260e62a845f18a6178456e8dd302d22d6c2e985910bf222b42cd91ed1306313c28c842b1042174c56e931914b608245e14c4988ae13ca4c1cc5316b631542e985910bf222bc61e8e4d189a0e7c8b549819302260c15482a51892092418481e09ba72b74629845f0bc2166c62a91f70e2e16446e98c4d0a3e19d499791809ba7315422f8c530b22178456e859b23ee1c5c61e85ff189e14642e785f7115e228462bc39f0e951b3e33b83b10e9d117e62a8c5708be05a45ad8c3d0ba2164439185f9115a12ce4108dfd2589117e3db8c5518ae174456e8c530b36179c5ad92630b2217e445688af116221fc45088cf0966313428f867526524d0c62786cf0d62374c87a86ff0a5e14dc36a808f0ade397c999814108be4c4c27d5343a3f21c5c3a344b396b6315462b85d10b2217e44568dfd10fe2b7493187b718a6166c2ff8095189e1b3c28c86b121ea12cc38b877a98a316a425844b395ba166c2ff8c4f0aba10ac23c84b318a2031c52d5341a3d617ea99fc4930b5d4cf60248444a677113c8a952cd8b9a161c289842d25994b46968854ca673112432584d6a66f081c99ac109021a0092999cadd03a606542b45331915e4cbe4508746800f118c3358467000d4cb612480668adf15bc2bf81d2a65704541075329872e489a993c65323054c9644988b098a7314c9928b5a97874a6c5e1532598aa161c2e685f9115a225c8fa8c3ca6470ffc0ee92aea64319ac3a3531f88ae14ca907c6950d99348e9078d22a63b01bc96d531b8afa13ea98cc0c725e94ade0cd92b6a62f1b9c3da53158092111a5a2c4e1168a1e4a989c49109594c4621581690ab14c3e2e184d8a61b02ec26c530b81e6081a8ecc76123b1026602d8098a6131d4c97d53018d624c02983c09900360622982c40f26071db43d35301818e3b8240cc89310311d963b285c8a5ff13bc3d652fd87661d2a97dc6db0f254be6335848aa5ef010c01e84d4a5eb176c410887f03da4bce2d584aea5e301140745131a262126426852ef8b521e4a88dd1731cae305e60b911aa5db1c5c8fb52eb8b2e0ecc47652e98ea61e4a973c1e3040d4b9600f8188a5c7155c2734add95ba084a970c75d0f294a2e38b928a89e31a7427884a0a5bf0ea43a652dd8936134a96dc19b075206ca62cc44f09c5001e00382a89893103c2048c4918b14b6632486caa5af12642e452d5815203ba935c7810b9107de2e985f903ae22ac8b981f695bb31549358adca5a7395c3c952d1912e22b42fc52cf90a6449a966c54b112e234e45685f68f9f138437f87cf11a54b2e1d481b0a593069c01252c78b8a13ea962d2650eed383605c80248e7b193c223400b80160da470647378e7a184439b5259a4b2)) (q (ReplayFast.packedGroup 6 0x235a91dc58b247550f628e85190a062a524adc8fb1ca20f3203ec95b12ba009203dc07b000201f2311c5d90e46188a5a2c75d0db62d128b6c7610f4e11842b8916ca86b1cfc1b147cf8d6219d428a8493089e1f3a8b0c1070dce13e22f5c5eb1cae227c2d38794a1834584860536f8b224dba0f9c35503e54e262ec9388a2b3066c8ac52278b1e489aa18c2c9286950662869430a7fb00fca0c52bf8b9a4afa96fc26728794b6e2cb92dea2af165c96d43cb8c9e0f2a24fc49f22ad4ece05693b2845b01049fe4215842a08b20e5c035039546261119188a3cf16648f354a18eba0fdc3ca534f82fa4d3aa4fc5f50a3e22c446787048f8714f43e144f18a0e113c27040b38b9202cc278549d83c617cc3b385e30b9152662499432a84b1d74a124dd1884a109c30d86130b3252624d3cdd1134e1c844d7549b8c36184c3414dd18e521c8c5074da59b4a359c1b88dd0a933121424380930d05524e3909102a83b14b4a4950ed884a1894309859b0e6a47b20dcc1b90b053c6604a94989c6343ac83886ef21d938767888f4f06d23c62701c5cf283922d67018e31116a3dc41338e1ca9331094213859d0915525e1b4949593ee408c16a900a93ef0b1c167905a93db27dc280851313d927de4fb850713d5524e21284270122167424354919d563b141658e9a9c63380c7188f9304aa3faaa47c5cd10124b12a46c0cd03d5522e4ff89f5085a28523bdc3b727a10f2e2aa844887930f2c2d683c88eeb1dd42d0877aa91310bc22e8534a90f30ac2028bbca353012432591a880ff01fc8b5548593d227849948970915333ac673932917e5085e10b88a8a907051c1a8548180be025aa35c57b0be615b4a35547fa4ce447269ecd89059a34f2a3ec7850f6151ee384835aa8f3014c03994778fae20d2a33cd971a7a0b246c447f78fee20d2703c5951c0d08f63238295008208f2144c28928cd51d6047820ca8e720943ec8072a8e30fe45974c5b8956316aa2ad455064d51be333824c8907120c342546d83860832a35c20f028a074aa34c6630499516e331868287ff516c1ff8bf8a8cf198ca32c05f0499518e34882b2a8c3045c0298072a8bf163c668545d87f617c42f983f307f22faaa2dc40508022f7a32dc0550cb50ffe1ff8cb2a8b3029c15954578be21ed2a2ac6670dd1514e34982b2a8a3015c123465b8cb6091aa27c6bf0c51513602b8659048d512e0e9820ca89317ec2fe859f0ac2138a962c5872589511e40485faa88b17cc1075443814e4d7e9af8346a88345f4159543f806a10bc8ca80d0a87b0b1ca1dc02d221d50e6019910ea6bf4d7c159543790ce1f6aa1ac0a5056544661ce9118a867113c28384e293f327ec4fc80249e2b3c547a48fb106de424278acf151e7e0dd47d04f1586d20dac78a4cf38a3233caa18c5030a1233da679c50d0a3e33caa17c6950d91507e7ae8fcb06ea431a02ec05d0372507a8abc10b22ad1d962f18764a85b11fc3228043089150ae2c785070bed50a62c785fca84f2c147268b06a84b143436d94250f254c9699284e0a84b23fc480889323d613842b085f6a847174c88b85f8a183430482b86f9217d4ffe34d864d05c21b329d9c2df008e03ba70bc67512a9381e28993b29c07381c134825d04ea380a703ce0704de095c70b4e07a7fe381aa10c01301d5507e01f809ca83b164428c936aa83719d44f854198382025aa0bd4150a3e14644f5541593e2142450152bf8b0e4afaa09c7f3116d5046328823a87071ca41c1540f808e46329f5c6950c9a4fac1204f1f86e63c7aa06c0ab25e1502e828905f06da0dac1b4908b1e764dec7cc516d8bc21cc48b691ec91a7076443e48519042234a1c1d1f502fa22744288382a8133e1c7e982cb1f2d501e7448fd305ae3e5aa02c3711ec9500e7cc8e8b05ae3f52a00d0b706d23ef29b4d3690e994ffe1318f68a7fb0a348c653fba0a23eac16a90aa83e707749c083ff03e54fe69fc93fb059e0b3475c53fb9f4a0b4473e53f9a0323de416c8e98a7eb4fd49fc904d058e3e929fcc2cb059e3e2a9fbc01f03214fd680c900905aa3de29cfc591273d3d0e05593b701d13c469fa8f431f520de47884f4386ee0dd47a153f5a12e3cf41bd8f9aa7e74fcc73e82c71d514fce16682c91f154fc674c900905a63de29f7c64d04754fb60228190a7d7005400b8c1883e7215472883c883d707ac2d181f2a7d3197c3a153e7890a0a7424353e58ba24f8e2c885f8a7c305a42ff53df8b9e17da9eec5cf0a3217da9edc10f021600929ecc049015203aa566c8ad10fe20842e98acca7af012c2af53d58096013c2ac53638876122a639d1a518e54ca60ce8591080a4d8c99485f8a5172284906928aa34b164428f91a5244d086e10b821b072516962d284e0a7a717442fb53d18b2e06c2945c597251644829e7c8a124514a2e94581b0a79b1c3c9e5c6490e694f0e8f693c323ed4f261b087130e221e9a9e3c7350c9e15629e2d1f723da05849e1c04d031144fe202913f24394f0629a85ff0a654efe27c84f70afe4ef62e282068bff16642ff53bb8d3212829dcc6170d014ede02280490ab14ed632082a2a6e30924193535b98321eaa900c0fd01fe0092044c08900fe0092691c04726e1306e691858c8a774804230c7a718361ea2015c5130ba2164c2f39113036200ac230806b08ce) (q (ReplayFast.packedGroup 6 0x13ce26484bf09e5312624b8527189156ee2058460a44718a42479222a47f1ca48fa923f0e9156e62868ccea44315e40d29220ab6f0e7c9e7454d8a9a4472adac71718ad2d6e2e98b5aab671b6c5c655b18e2e380aad7c74d0e8e0de40f755ad8ba622caad5d3c50e294a3e05580eea2634a3c457467d8bc614b40498e4d086a1cbc244867d22624602ad4c45325710ee61dc8ad307622bb21dcc3b307723072ad3c7172a3d56960168639045d568e7249583083156860b0959f80960642acec42d13f9091e8e78246ab37167c27043cb809a0f2aaccc33b0835565e28f85fca673236c99c88e2ab2b05a48ef473d8ab21cf48fb4a5b94b621c2ab2c5e301ca1b1cab2559380964632ac8c2271f65563eac38418ab1b0ebc1da83b7159d419e834879f20cd561e2c89586ab170d2c15c8326887b16740c3843cab13490c8fb558790d221c499cce5723d64ce226dc5e10a7a1d9c3c183db09b647b2ac2c6e70a5d560e435882124c9560688b85fcaaff096c32d557daa6e2afaabdc3af0b2218128b0c67706821c0a22bc45722c11c0619d86d50e0131563ac8c5482030404004446d889e13fc2365579865a55de030824caaeb192c32491ecaae705a494d55718e46315a3e2c59707521f12477c52911dd55be38b855ca55b14649564cf98a3e143467c556daada238a34dc69b1c7555b68f593e4aad71aa4a4882d105ae402aab4c72125294a8e95183ceaacf016c012467b8b2a19eaaaec67515654dde20d927b03e14cf692294a0a6734ddc3ca52478b6e0f8a8cbd33909a5206e261933c8e0f0674923460b8c1623521adc5db019a07c20edc7070b22555445b8873115e2284455885322e60e941fc819d1036557488f83950e9a10740fe871903b6015c32c825d06b6465c1235565892e14a426b5525aa4a22b2ab1c341169d5586439841aaabf162caadc7212a3d4cee06281f0a3ab0cec20f4c518e12205a444d3b701d510f621e88e9276e4f5402841f9a3aa07e2406c6b10bba031c28e81f1101a204444488f518a1459e27f933a90b3459c3a44707874a1c1a40dc19d10351a9e24c82c10d4d206e1c8885923d6206caad555daa3e236c471917323d6556e88f85a30bf1556604983c2887f1cdc2e185b70e1a10fc32484d0aaaf16a42cf9140aaab17442fc5325889e141c99255538ba24dae2c8936aaa871ca43a4520787f2481aa63c3af2a860d0452052078e460ebc20c886d11425544a6385a3240d55462b1874aaa9f1244258554d874a107a47cc5d911f1552e15c82fc9303158c4c055498b02528a43ec58b0e5221f2aa3d1dd0ef521f60eb887ca587140496155458b220e943025543876254caa94c4932a5154e60d284589deb3ad471b81171de94df6a9c937d1941110e3258442aa83115c29594a4aa7f06ec24551238bb2448aa9ec4112a77426c7a9836f1f7954e69be87291a2954de1d79208aa6b0cec380488d8a3a0324446888687fb06741fe55338cee1d22a98d1670e9554be35284a0aa5b141444a552b819e091403955298a0a138aa93c67525b506ee21381baaa4b37f43ba550d8e465432446c12d0fe62232a91c6751901548614c83c2848b09143ea54c5a98a2372443c51d01921ad425845658aca221aa8fc3a50e9554763208680aa3321b4384c3b71142483442b92db22421dec2678391072a1c240ae9518870b085c02a8384aa371f6403b551986b6465c10b4845905621141ad5517883254562cb886910da214c450920d072244841b981b0aa2714ac8b148cd8e92233437f4c3d8c1a30f2a77c6130c4a1cd2a5cc60d29dd1d0e30d86250e8652e2a88c6130c361a02a87d3750d0154363908c9e8c3b185430e8682aa17395c3cb5327809e4c9aa84c4450886468402186450551541e025823e91fb23f42028390aa0b012ca6d550382c20d9aa80c5ef0dd153fe868905d0df2432aa7ec6b5067a0324758445988b21f0aa7dd18b0b9153e634d82c2a9ef0aa414f866322694ad623c92b4a9eb192c34c86c8a9e7193411f54f1814a4d7aa77c6170d9153b612482a2a9d703dc27154e9a9c24f2aa73c05b012d539637990cea307193c0249182a1ab417c86a86f3219915b62b685c8a9c71924325855ea9c3184430f86c8a9bf162c2ca8cfca99f1c8ca6754dd8a024f7aa6dc64d048153660839162a9af194411f54d585720cb2a69c5ef08ae1f0aa68c40325c1444e03491128d6f1adc06484b0a99f16442fc88af11424bf298fc48b263e1222a66c4f709f6115c29b54cb8b921a7437384a0a757183c9d554c9873e1fea5f5c3fb07e62faaa63c419240e21ac2d694c59bfa4502879c3410676294286fc339083d0ff61fe92070b5a39227acd0f31eb2151c86f4c518ef2168462854c38e46228e35887748d5f1abc35588a2a9830fdc36894a0a97f113c5a254bda97a1c8c3908c86a97b322c3948ce8a9770b0c3078240a973109c29f85828e031ad438054b78b9e17d2a5ac5f10a7a17843b080aa81b7036c0708024a9670c2c18387aca9630a4c23c8050a95f42f486984ab1d955026a0494af05aa0b1c81f54afa10a0b3c8095039a0fe43f41659038a95b3acc2a38e6aa01b403416b82c92059403683582d1201952ae0d0816680cf0694033532d88b24cb2a54d3ef047619443c754a788b2019aa52c48d090e19148c154a38f6e) (ReplayFast.packedGroup 6 0x5a1600c80eaad07142c62c56818bb6031ca96567f83b24e2ab3ec5e10b9158160d1840925cd490e92185fea827504c2fd55bf883e04bc1cb95be814303cc08c80a1040d1fc63f88870a74710e40458486a2eb178c9d146098c625812301d1cf233645d43018608acf70a6434248038926200c27156798c821b22365c4352cf2134c34a82fb0d9559e62ef843509a1170e20781110f5a170c2e384fb0afe081ab3bd5ef22f21c4c2e45287a50e17e292cc729076649628dcc677237159d688b9214ace748348ac56718a66393429a566f86d242a2a20c69115020294a2050f38be21db487985c8a59f468c1594bdbacde2f6a879c40b0eda15dcaf7874f060a0f8a6f8c22304420f8a4c0c54106cd21863ac8723075e0d5443085a3228237c44758563259d21861e691f113022182529d0f308be0cdc19e8a52a4430e7c4d04bdba4422f6ab37c7230e52303ab2ed19501ad532e233943ea4431c845eb4f7785a23dda536ca6d03b506860d092208f3b17c43ce94ca89db1a7427684a094db1c84536465f8cbe11cc34455dd81da178c0555469851e486a3e9c3990fa549de2eb9276a6270a1ca3451b383a206fc2c1513d8516597254dc2e904592a0631c82d9287129d639190d683b7076c54046b38bba1aca414c1751051256e3ae840106aa256c4c44a5f8ba64c4a51dc7592279076e1d28a9b147616442fc88b710e6076c20c841f07e60cec53a83e514bd28ee54d85d314752a7e2c891b2953b22ac72b8e5483b72a740ed8a9f15271d4c534c3a52409293619d95dc83b72a6c54e85d103b6293454988af114216449198a6883b7076c54d566d8ea64a0296bd2d70c5159ae1d6817507f6568ab34c8732c9b0e9491553bf8ba2164c52d964c952717ec54984fd277d599e97788aaa42f164490b52cb83364b2a940c3a3240929769408a5d115556061d685932b0149a693487aca4bb05d41d6925caccb20841ad56638b264562383c3990e0d23a6474873ca7bf037c07380249ba714049ef92791155108e2118dd2918323043045661a9c6157c8fb84cd0b324c52b2fc6450891516634894588d9b0b14366565d85d208eaa2dc64728b5596e05296598d220ad2b25c47f2c95595e00c8011013559562a38fdaaca700dc01d8f5682ff05740bf56518c7a0dec01b822eac9f171c10353bf881e1b9c08893beac9b0e8c91551e187464782b25c6450d0d59262ce81bb004a021424352dd812216742ef84350bfe14b421e8487030a06ec06e92dcac8f0b3c1e05645ac8a0dd41b79098ac8b3d441b48f44a63f4c7c29b56438c861cd2b20c6f30df2441ab1fc15f03d158f636d92eeac77173c9b44d098bb6177468453698b224da2b1cc821115a17eaaa9c7232aa558de2c881f6ac6b4cfca09d41302594ea620681e3260644e42c093a8a86f18c4233807b286e10ba998c5910cea4cc42fa55a988a256a2b19c0412c63191c11f562f8a8614f40c8526b8f1a49aab16d62d21021bc483c562d8dea1bcc8774e078192381ab15c70f06c121462ec80c710a24d62b14c0530052045c03b56278c62085c21788791055589614b9623839a025a44ed1f502fa227440881eaac4302cc93446a38d460b0ab0fd5ef1b5558762c885fca5df155c72b92eeac37165c1db874aa78f166c2ef93c723f1586616e83d92c120d9c00f94baac2f09a4a1c427d80be09f404e56159f1a3ecc12e8f6c9e273c4c1b98fb8a67f173c28d85faa4f317a42e7933e900749e440156138bc21d843c74f659eca435c1ba8fdaac23057c0c4473b8a7a150439d560f82060d2c1038159226e06a406d52efa5de1392b06c8ab1cae5284457819b07f61c22b05c76d0f491ef6009800f06c6186412640bf884620ac41788790f7a1f6421780bf00ed5826009801107b20b74161861f06cd237e31b84ab11bd581e014862d09565816233842eac070454aeb852319a558061fc819d03ae07e2affc34524ce4d5aafec7831c99545e0cd9516abf706649a5528183ba1d7494085fcab871b6c65941fd8ba217ea0fdc50f03fa22ac0fd532d8ba255ea043c08726592fae1fc8beaa9bf1644a6f54f5897653d29a1c59526854a2e1d4928a9e8714f47a152fd8b2e4bf246fc03511bd53ae98d87aaa9a31744ae14a5d9cae534240cc19d14b907ee07b850f2bf617f42d1859f0ac207ec40c94ea952717ec88e8a92aac3558445b45218a4250a219ac3350756107aafdc50f0bf607f4455400b80163902afcc3990c0957de205874eabeb1d4c1cc9204abe7192439d55f18ea61de2af7c5430a820d8aaf6c6e72b9957ae2c983a30c0957a615f80b8ab7345341888c48a583147cadc407f869a01fa0fec55722e603dc0fe81fb0ace4b02af3c5932aa957961d4839f15d94ce62c8933888af14ac22b55e38b3a4ec40e955e1874a0fe420e55df81e650caaeec3b7083d2a4e2868a92a64314fc99055db83820a9aa99c3b52a65576629285fcaa17542c4554ccf94f6143c66755d78a3e149453d55d589b2135424b8534aba73e247ea82d11d155746290850714fd573e2a087388d9f1b3c61055cd820e572e29495c9892e13daae3d12118ae2bb2ae2c72918ad570e4188778aaf71d64359c6b30ef1019e124806683b755ec0ed5233875e48caae0d4a30f6156fe03481d2ab7b166424252538bde494a220c4410ab1))))) (q (q (q (ReplayFast.packedGroup 6 0xf1e4d08a010bc6053c5068cf9078e17cc4f78675078a109400b84290046008400e87910ec249e4990807d03aa22e42e988ad1162208446781f10dfe4c321e3ca0d078a25dc1fa8a5d142a17c4ad6414f934225640a789f10a1a3114962414f8a72268450094df2a2225646e489610b9a141c2fb88ab1162233c94a92790be6395ca5089590a0e178c1e285e9084a10a431086250046008433a86ff09b21344072814f026e25a44a382c30ec20cec9909249201e3bcc1b381d509be412c1e385ae8dff188401086a90d8e527c37f82c306660cec36a8c1b132949e62f18425002e10a4010853524f14a564d0895912c2141ca6f85f7116e21cc4a283f52266252a6e4cdc9134143be310861b12b2286c37487b521db1b6c8804dc99e26537ca0a941b0bae2564227964d10d621b441088a11106477c23585472a3d2806312861313421edc50087332a223724a0d8a17292628326e4c6250c2626843db8a010e6654446e489f30cea269c8814dc992b226843db8a010a1a537c2e88c450bed280621290ed1402177c60b8dc90eb243bc49c94ef134543be2ee88b9252a22b438b88212b2a157a6e4d6c9127528060ec951112b214bca0b8dc921de506c33a89f313d61d6450050edaa2243b42ef89611c2e27b429790eea1db5b1c876891ca9df544439194ef22062124a0d56c9876e285c8d289f293470edc4d691a513455b1e1db8961234a25523e2c19b0f895a760d18742a493142492455bd9faa3b841669040ab5b1d840f4531d859e3622789cc451171306e20781030659305e2ef90ec934327844d0897d2b5a254a4d0c9591342244460d893113c214342c8820912e2305c2fe4c1b8752306c4ac89e10a1a3c4c9b44c1b934224444ac8425084e19ac33a89cf01262784245850d0b3227740cd83a91836254a4d0c9590a2227844a9931d12622684997c66b0cea3c644e749a18b22174c2fb88af114222b441081d92b5e268298ec95313c216444ac85110ba617dc457920d11420454212842708b64c7495b92db0e2e273c4ee866b2ce256f293cc4d309a21b1c0744f138ba6254a788d32f115d387670e8f1106da0dc47894c558b8e1e3a502c7590bba4d6494f8779006202940698a03a346518a500c50124f222ac0fe49d586aa0fcc84649bd8b2e5a74b2649a58ece5b0a4acc959140525d69ae872118aa23724acc9d512b222e445b887312ea59344de497592b222e445788a10b2225d45029571134925d64ea8959117222ac8b9876714025b0c4ba56c58b361562b61c5f303c64c82500c959117222b444b85e1140247d44d24975a25a25d2920c1d90ba6490270ecf111c3a0dac1b78fb8ac670a54b1956c19cfe3a6c1678ec4a617075498556b185d25042b34c5e123d95996b3288ac80031f8c3f580d3000203e2b33c62f08ce0192a5dc2dd07b252eaaa4c4c301d5511e292944691033aac73f82c71d3511b6227842d092611b444084e2a98347ac0fe52d38eba1e5492cce5927c5215642a837ca14b09947f85003a14a43341c39002a407178c9295057a3225ac2637c6db25a531ae28686db2ccd216e200885b1311312e1fd9132963b21b41d28b1c980b0d141fd8b45240510e61d4819b07f6530460241bb891a122421c81ba96cf05d42eb925895d3094c82c47998eba1e62531cae914c6083242dc85b26d92ba65b38a6315d2117c1d18c6b242a22dc439922b1896415c63791e5881a078caa49212a0af298c57483a323c9182e305872c988b59a445b4bcda0ae4cfa531c45f18d62f345318b670ba63114b5fc3992bfd5af6063933f22a207aa9b7c729073e4dba5e6cbcd08bd5aee1d2874ca56b013495a4bcd98d60824aa28bcc968b395c9c848fb87f2117a2b2c6db0f262d142b288faa67b1d74534524587ee4cf2602cc0508391e669228798a35f46bc10b525b876e496a89dd3d526f12f1633a8bc491a7161c4695057a2a24e2a7fed13b07c53fa67fe8f6d06e23fca7b7cf6f20ae3fdc1288fb09edf3fa47c882591edd3fa612982651fd15ae62c09125012a0fb48ad4e199c5a38641288e0a90ab213442a56b790a644a29cfc39d273d4c1e01f9306ad6b02a4886488f8e520e7c44751db8746066c94691db0b195ace39f83608c1300bc3044ff99ff209a47f356b186aa0e6c848418f807e063a0f4c021004607a49904863a4fe0764431880f24ed1a1e30c8686ad5f0f4c1b0567b88f259eab56c4c32569473602491ccad57053c26180ecad53166c8f656a788ce00bc35a962680cb00e403256a58bbe4f5aa3dc15d28f55a8e43387db00f15a861ed8364aa33473c10b4d0b858a03b264ac3dd0e260d9a602d5152a312c76a8a870895232e9c6028d0b15222c745d381751929342e5488b1d1a162e9cb4fc8b9115e48342cb91e0ad3b21b490691e0aa2b066ca8a4a91974e08245488d0b2d3722e445b88732a9b0d14aa65699a66a0782b4bd1870ab95a565e9951e980b48c4602528b83364a2aa23c5d303b20314a2356938c7e10c4370c6e104294f5e02793d6ad23084c10781a325cd5a3e96485828d6f124c35b5667acce4b126e5c6ef0df2372ab46c5d3018a0ce4a09568b82ee152ab44c5d323bd542ea859214a5a31c84968529da53a1de2891c35b0b5a448aa67c5dd299d5a1e0f185c88ef70edcaa8877aa9d71b9c9c9d39329d5) (ReplayFast.packedGroup 6 0x1adc05096c30ea2269453489dd2632279235bc0a12d861d444d284e7143e25dc42440a18b96139c0f189590d6e179425180a10e66241c5498964920f241c5498a0e920f22e44568dfd112e47d44d39299135d1cce4ac81e309ce172c35b85e5094602844ee89e50ea64c6235bc6b70ae6078c4ac84290a7e527439989d113ba10241f292130412117c2ce89111c0e273a399c4290a7e527435b85cb09ce2564399890723c6255a483c9590a0210a429f949d0ae615c40f185f3084e0e941fd8409242646cc104859d0a6242ca399c4290a7e52742c88a1513fe25a4249850129ba22ac45688af0aae21fc450920d074a4adc3a6893d0b3a522c4fa84ad0dd6459a35bc4e70b2217cc4ac86b70e6628544ff94dd115e48344b4874303464adc49e47338d6e139c4ac85910be6005c0118021003a1ccc483895700fa537445788a10e86068cae2960d1239241e8f187338b2217cc4e8895313ba5374457920d0e86068c95b8930814327a44838a15143e25dc4b4873303460284104891a8d6f1adc214853f293a139c2f989590e86068c36d873393d2285450f896924b624f235bc4290a7e527427385cb0c42186c37486250c261ccc3d8910b12ee4964974879707f62792273c9130eda5b0c2e585910bf222bc45084e712ca55c44a544e7926a1db4b6185cb0b2217e445b8873122625644ae86b712161404273490b921627444ee8c171261242e1d289ad23ca082448590df03b6305c48a490b931a305c4c546b7922610340f1895913ca24ec0d18209040e03cc4d6891889cf1db4b6185cb0b2217e445585571226128c2f284e7115a257443f8959121624c410489110d6e26b422f490b8eda5b0c25185e50b9616442fc88af114222b46fe8821084a547c89187170aba05a4b5e89ad23ca0824485495d922606ac8f248e7a242239c96544e78eda5b0c2ef840d03c615c42b9859923f6081c36a80f309cd24d63b696c30b9616442fc88af241a4adc3b696c30b9616442fc88b70fe622bc4508913081a078c4ac8935126227940d1820925a24d74103891102d20e5c07989ad2946143c22f8571018a074c034812a926b1db4b6185cb0b2217e445788a1122624d4aad893a926b1db4b6189130b9616442fc88af114210340f189590346082410380f3135a557c48cc9911232143cb4649138eda5b0c2c884290a7e52742f0891313a2255c4fd88b9115e228490683a5256e4984913874d126a25fc4ae89ea92271db4b6185e1081a078c2c889590a02537445788b1241a233c48992e724d2068c36a89ad12d625cc95b89532a6a251a4b9c9dd2a6a26324b5c9312a6a2492489c9590b22537445b87f3115e483445585570a021db4b6185e1085214fca4e80f329324e5c36a91fb0ae225ac4e789ef12aa4adc89789330412244a4b5c425084e25ac0a08139090d25ae29989a30425139e4ac89ed272e139c22789ea90030e941fd958e8eab1734394936a8a9308344ac897b0a1a15244a285d326d20e944b845498cea25cc33586771e3225aa228c3a310024782211c09122b502862c3850f0bf622dc43988ad1bfa225c45585570a924afc3bb8775007216b42d487570eaa18dca4780a12866138c2288422935b1db420681e30c4a008c15c836307c5268e2ce8425084e12142438095293526862c88a5e878f05a438b83c68acb17a43ae8564932b16642f08425002e008c0c4855892ef28543908a1e89bf0a4ca834415868a10720a7c14f1342256420a84df1e2614341f98977123a56044a54977874a1094213859d0122507424589570cd658ea26fc9a1029e1054212896109be28342cc8977127226f4b26816910da3b042ae44df92c2137c2ce91db1271137e26f893912ef48c4104897a89bf10942138994882b268420a84df12ee245a4cac3b7251a4a0c405927300d24be24bbc9610bae07642c5842508520d141d283f32a624ddc39080bb018e031450b89fd22ea263a4aec66b1e31249eb4a841e8ef72284a8f44df882a258420a84df14191bfe1f9937689bf10540a78959002e008426f8917142e1edc28886ff0e2e3934b3889fd01d6031c76b46ff83b248bc1e388f302d2203c2ff938b13f9137e0a789a1082a166421285e10ab247b438b816909be2134435964c89bf22ec4d64415829e268420a8f130b22257448485992bb222b44578dfd1142137c4b293890ba2470438b8e4d12ad137e2c884250bc2569c8f64415934225642e68f13121214341a285fb116e21cc1d28414878f177494f881111ea47020a7c9a11402053c2f08425078e166c2ac91ed02d21c5c26f85912a3e2374471884d23d622e445d894a89bf28040a785e1084a0f1c2cd91ed0e2e15640b489a1283626b41d7874911ba0fd642688ba878f2684500814f0bc254441e28425078e506c87785f10ec207a41fa85590abe15c43c191d887eb005c0118188878f25642c8850d0bfa22b441083c702d20fd4b44891c87eb0edc8d2968912a90f1e45785e1084a157c38b83f5076e4f3c457920d11421dec1e3895487eb24cc49383af279d0f1e0ba89a2829f053ca0b852f1342537ca8883c713e20e941f9942312a90f1e212867521ba0f1c26f83f527b9137e00b8023004200744fc92c507eb22bc45083a5244d0f1eace8a0c829f54444ac86210c36053c4f78675078e1ba43da90ed1429)) (q (ReplayFast.packedGroup 6 0x15ac034826b035a074c5678af118363614b288547104a35ec3ec8cf70cc60a0c3228d7319f218a46848d2d02460b4c03d8ad908ba1afca844d099ae608946c082d505fa2b6267cc53d0092597cb56845d1afa04a403d4cf79b0a31163a28d7e983729742b5842d072e15e403481d31a8e06b41358acf006e297c6b882250c923604ad288250fb2306c6968c451a7e014c03c8073023e04746be8d7305de0a0cb558d7f08ce35ea622c0690612150429e89ef0551306e52e826b0c923604ad288250fb210b46a381ad017626bc69f8c1b0c9e1cec61fc7831b0d10b652e853d0a862ba469680330322063401f804d035634746bd826b0c7e08bc41287d9135e34fc2168c1b9af629746968a5f1ae208942de85b31b02136416c84ab187e0c2417e442d94ba14f40c681ab0a86064401f8d1d04d601346bd863f15d234b4019822f104a1f643f1842d07de2a063c28d86885b26bc69f853d058a0bc46b9812300e601ec002846501a635f42168a8095d30114b1746498f12192252fca5f070e35d42a0854307a60d9a0c5c53d0a8600fc0c54a818282076a222c5bd0a7a16cc2224a69822e048c69f830d1ae511168cb844494bf0e246bc4a5d86d2287eaf78d74942f00f429f85430152559a0c5c1c1031515b62b5856c942b55aca4882c92045283eab5905a940b281416982d705923e0a502ca011d0a0b1c7504a0185960b5473c49ff85a60b5c6b249fd86ee59ba4fdc4ab1b7d1926324873a93f312a46e049f587a638724f9c9f30a3a146454549f39512149467b49f193e23b4487084a921cd27c64f890f5094e3b824f8c4a509563b5a4f7c6430e7127b63e686b893d752b475649cba9a217f2440c88113963e341648f7a93970b4c166900a938f3964974406b867a01aa218c4670861270e3b695ba937700bcb1349b9805e50da428c51b10a1244e01d8912935f00a4a3042c385ba0b0a4d6c5972595019e0418066934f00ecb49499982a258924c8c6392c8d263e1699616926718fc499498d85965162170c2e12389262eb0494ba92ff0dcca3d40658c76019213ec04104f925f6385964292ef174c684469b85ca1a6a4b9c0b72a5d25aea8f95c6911b0cf4446495d873e54524acc29d296123f60ce88fc927b162cae2493b8b1e565a1dcd58d077124d60258188926700ec219491b8542073415149198a3658d248bc03d13052456a089696922718fc9d3821490671a4c41982b09217242c9bf8a80921700cc254811b01a5241e1ed8165228d1a76b50869c920b096c12c8e1891cf0dbc1b98fda8883177c2204261920a239cb0a825904c23e4a482c9051ff209941368fea920b3db47b482731ee1239e128825715d1212672382551f751e6ea028f1a858708ec8c6860f00220b0a3bdd09f1eb60dac86246ad9c8a37fc1b58e3c8ce739bc739836d1cd919be31c943a8bd758b487b45cb8c224a9a2e1d3891409152620786e702224e4c2e1879b24d1133e37381a3081e04442e182070afa4b1a210c5a123e105ee2eb80c302f607b20cbc1f50419053e391894a825b5994a6e406d8db644fa015c02b00da04b49188960825b2784036c02b03ea2564106850d00da254c2e988b312fa4cbc050d22126d101b6aa2802a80d70314096402b829e01ac01589c680d700ac035854900da258449c86b7141a05dc214853f293a27f42cb92cb0ffe20841f2948d131d01b62a4802b00d624e450b89e12cda479450d406b805601b450d854900d627840d18959085214fc1048961122e028450b949d13fa1414063840907ca4b9c4c780f3067204b43f7886f1195028601589e100da2a4c50d406d8a9201ac0d1802b12b210343b6820925ce5b0c48b89e112c203cc4d6898f0672028450b83a500d902863b696c30b9610a429f949d13fa124c446406da1be21ac43688211bfa2284891935d13fa177c506406b8056053c4e3402b8a9216440a78959084a109c05089b70bd624a41db802b00d601a403685f9115e065c4e18599091619ac93941978142053c494859100da17e4457920d256e253a036c5d3129d01ae4a783b70b2210942e988b9250e22bc0b48177114248344e184cf0b3255bcaa8402b937226dc49488490a0e50a445788a10b22547c4a785d30a0e24a4a1488ad112e16443bd84672d16270c457920d084a1c5c015855f02d24b2a015c5d30a0e50a445688970b22119cb4589c300d601b4339866f115e48344508dfd10fe22ac2ab83b7120a10842f085df139626ec919871911f2124ca4c84af00561ab4051819725712126283913128511dee2838f11285117ae2f585488e670e948ea45eb8142053c4db83a50142053c4db894f117222bc45085912a3e02840a78717084a266439187fb1396270c2f096a889cf1dec45740a18be6139c05085eb13d21ccc49886b713ca078c2c8842512a6485454f88af07e2228490692130ae6239a2f5c4e70142078c2f58969117222dc4398849127a0edc20c83f1120e15cc909490792d222e449e88af241a22842c8842511cd17ae05086b709ce17cc2f585992d3a241c45593e511722592483ce570be61d0c0ca8e5512ca24ec45c934b2c1921262f987328bd7028427385f30bd61cce0d1859b0e8517ae05086b70bd627ccb3689328d6f17844d245eb92b2141ca1488ab089e16440f18409242606541fd85ea8143) (q (ReplayFast.packedGroup 6 0xdc0218999007635fc6b982690c3a060452e8d7081e304ec098809d8c920bf202fc061013a04e404e808b058a00dc01d8d7f0c660dec118882523960184078805f1af6019423181531af9017e030808b0b8216f429f8543008606046b8821f00be036c70640f18502027604582c5006e00ec6bf863306f608c440e91cf00c20a0c6bb809d1af605746b88181052e03c20c0c03b1afe196412b8061008620748e7808b044a14f46b994511a7e0604224847b19ed060630a864b142e0bf2078c03b1afe196412b80f128a234fa078c06100860a0c0788d7682bb018402182831aee0a1402f9622813b022c1628037007635fc319837b046220948e588230ff220748e78061050635dc2a0853d0a86151c8bb806503b6117404e824f050a35c432c94511a7e060c04c803d1a5a031c0c0815d04ab0d8c6ba4183850635dc0308285052e00ec112891a813b128c29e818303b500ee030808b058a0a0c6bb853d053a50b46bd803b0c7e02740c58d471b7e36142a381db06f608c441291cb0f9645dc03284a308ba060e04f96570356060c063939b1a59062e0c5806081e30734a73409d80c2027429e942d1af608941418d77011601840c78d471a5a045401d82c502a6054409c8d7d05fa34fc253864901463614069919522ed02760a2806080f3151c8bb80650a262ec2037c15502920bf2030c09d04aa01e46be8d1d01e234fc08f80530aea16f427a80611ae60a0c6bb806f053200b430e8a5514ae2094283951a84ab022c030834b1ae503c668e80611ae60c246b88255005a03c203cc0611ae634740168079061235c412a80f080f3347469f805300de01846b982831aee00b404582c50b8216f42ba857905e6027430e88250fb210b46bd807908ba14d427d830f040e083a03cc02d0b8216f42ba857900f2244c0d584a3042214cc103830f09f510b62de857508f21914b3d85350cba13ea179c06102ae35ca04ecd1d04aa35c40308d730b7e15dca5987b51b0d01be68e802d1afe09bc30e88250fb2027408a82f308ba11a40e3806f1afa34b44d78a691a7e16fc2bb8d870f6a4bfc29a42f39afe027468e80611ae6022c2df8577085a360c3758d871b020bcc3da8d2d14d21eb2216cd7f013a045468e802d04de187441287d900c235cc2e08579085a34fc0298079035608441878206885b01846b98d7f1a3a00b413780f18c3a20748e7842c813b3474016826f0c3a20943ec87e300c235cc04582c5187e35f404e8d8301e2347422e81c71a5a206c25180d3014634fc0a19346903711740ab8536813b347401680611ae609bc30e88250fb230fc6be881d239e33e440d809c99f301dc029842d1a7d30fe23480f180ee014c02a8d3f061235c2030c0611afa03c437a8d8281e301846be80f10dfa35fa078cd1d00c235f4094802d04ce187441287d90a7a19740788cf9043e00546b8805500ee1174232965f1af503c60308d7d0df63602030cd1d005a099c30e88250fb2018469f8053023a01cc0d58283077e35da030c06101e211742778a1f828214d2078cd1d0666018461f8d7f08ba287c6c140619a3a00b4133861d104a1f64199808b050635dc1128ad91a7e018469682fd024601dc02a8d711af203c46bf40619a3a099c016861d104a1f6456c8d3f026e37fc567939d1afe347401682670c3a20748e782831aee360cabf8d7100c24c4a078c28701e12b3e04582c5159d37fe133802d0c3a20943ec8ad91a7e20748e786f31b060c8c10b8d709af329746b94c3f811608940e3881b05f92b3e25184c3122635ea50fc02d04ce187440e91cf050635dcabf8d71050e198c8e88ace903714f422e84671af61304221461d81160b14887863d0c6636146df8d7e885b0c441848d830cb635c2140c34b011508be3228486838f14f440d408b850635dc21681c7050235c414c8d7f0c3a347461f863d005a022c50f91af045d071e6c38dff011629440e38d2d0c3a34740168c3f0c7a10b46bc822f103a20948e787d91c0e35c42df857729661ed2703c055042e35fc344835108ba045403b461d811637fc6c3842d050635dc14b8a51038e520c69641c785b21e146c0408b838e093c6c3842d0b8216fc2de853f0a8615dc344861d0f6a0d44a598d7104aa3474040813b028e022c70641c79bfe361c3c28d81187e0a0c6bb85bd0a7a16cc6bf825704de35c468e818f1a8e071c01e80431a5a35ec26c82d90a8e12ac63041c7850635dc02f89990859063e29e8543038e063a6ffc7b71b0d372623389ba987f361461f83ee9b8310241f14dbf8a8214f44f74d098296084a540d5191ae110b629e8a81085a3612540cd731a120b4c16a8d2d1b022a046bcc37b15d2351a540ca810ee60fba540c53d235235ec5748d470a8e2a0464e4d099a12287e1b88a1e9a1335cc6bc8a51050635dc22f8d091afe0a1c6b88c430a7a31042a0854306c635d41c5914e9a1335cc6c38d0914c61e1460d4d098e4634226bcc26904a2099c6bf8d7105123472684c53d0e42310267cc5410a7e1904740409d8dd6360204bc03d0aea15ac04e80970292121267bc6fd1af9306e37c8d809037117423384691af6206c6be4ad980a6047403b4acf8dde360252ec6f30646360a141c2831a3a297c6b8853d051233dc216cc3f0e6d0a0e2168d4714ba297c6b8821f072e150429f853d0af2) (ReplayFast.packedGroup 6 0x30b4736ce6d05b23dda736ce7b059e3a5a722d4951c89396674482c91f0d39167bd82cb1f6935ee6a382cb1e2d206eb22881b1e3514fe1aa853e8807100c6bd4e19a236201a074c01f002603a2706d015059a3ad2703d08705b23ad256ecadd03e137fe00893f69bcb02b41ab4dc786da35726c6ce8b1f320b247c44d8782c236160e0803f0311360e16b8d8c9aab08b46aa4d8185ae3ed26bfcf651afb35f41bb83791e3535f67a8837b1f7535ee0ee92a3264535e632387f49aef19449314d75808246326b9d09506e243426b8c2cf1e6d27de4fb900a9aab241c2e44d479e4e3c8416a8f0c9a8b031444e4d3f8666500c16a82d31dc134b637187412bed1f7e3ef961c9a3b007ca104cf98b22315a67bc52d0d8e1352476c8ed04d609c47c948eda0b2099c7d947c9873e23b23e3c3f322ba08c4899400d88b60ea496d816b22ae014c00687c90f8e20bc4bfc97f042e0e4a67acb51246230a232cc65925712f0e2ef8bc29923167495844b18a3a1ac42584c5d892e4a2262dc3fb1bc931160e981a3041d30fe2ee954698631db41f14c2d940a3e5480882cd1d61222e063880f11164bcc9c54c1b8bba147406386b109624e2a43dc63713f621ec35c4bcf8ba64a1488e49d58732275258fc36906da3f6a577ce3b29f5242e16c890a95af19fc8924ad582be0642567d6c105a20b647bd4a8181560d5a2bbc5772c4129a6059820694bb2974534904f06d23e5a534c37706da3e2a52fcea906da3aca52ed05d1f1a0dc48234a558f6e44e250bc70f2d5d12ce2ee84b293f718dc01a842e870b098c014838493f3177c92949af8bbe4aaa29dc02b0a761ba24ccc64d05ee1fd24c0c5d32c7207aa258c5ab0b5a4a7425848f1a78606323b5c39f218d1da63b4876b23864d6a411cfbd06d2426a117c22f0d11206e7dd836b1f55170e99685c28ff305f40ba8b0a8f97004497247af8ec21eda334c5910e4655b462b463f82f22e3a30ec5732785185694588ae8a7f0e7c84c45078c8a190c8f644d7ace6202a23dc3b327a110b6009809a870f164c1d183f328450c3e0c38307830a4cda179c3f307f22f3a147c723228223c445092fc850705e455d42818c9a4ed212ec76d0ec20fa212ac3c904632174434422d8a8626020e3c409266d025e04b89fb1b8d063e20787b4831708140c1c141041d06062de853d0b664c9c8ce847909ad057612e944c813f1e2496c4097894e27e2045c81d23360aba030d1a301a5015e1c38d44807700ec6aa80572c6600ec6aa8057008216f42a0853d0a8616cc0458d7b012e34b404f8d8500c2063c1488d4729e6151c6c084d9095632441b9825480c300ec6aa809f00c2361204fc5410a7a194439c40978076355402b804105ea4de46c28d7f04720a443a28d76811700ec6aa8653013e14f401d8d55233a015c23d93270b7a16cc26b82f72375015e02b8d73007635540ae803b1aaa022c6bb8d1d00ae35cc2de853d0b66191c6df8293012e361411c921b2392541c0078d2d05ee35ec26c8d471b0212ac2a38c3104b64c4c6b8415d9afe060c6bf815d0076355468e85750ad646ec6bd848b08ce062c32495051b0a06046a3418b9af634b402b8d730b7a16cc6c084d905ae316a0c0cd1d007635540458d77237635ec23380571ae609d429e85472cce30b443b827b1501057602b8d73007635546918c1a8117347401d8d550af215ac1cb805f1a8e074c0d6815d1afe0604696804705ea022c0e3937915de0de46c2418182ba35fc01d8d5500ae35cc0c091bb03070bdc60d418180ae35cc68e812302ba35fc01d8d55072e017c6a381ad0ad615e40e982710aea35ec24589b908ce12ac5778d8106f219246c2415d9a3a00ec6aa839700be351c0d6856b0af2074c02b8d7304e205740c0827f1a5a00ec6aa85bd0b66486c8e482f71af613646c084ab15a9060652f8d7082bb00ec6aa80f18c8e027e02382f5048102762968158813314f42a185790ad606440e94097852658c2045c53d0aea15ac245848d09864c9a02fc53d0a86567a02bc03b1aaa0ba401d8d5500ae504401d8d5500ae09e41458d711aee0e1c8cc8d7480af00ec6aa8d8500ae017c145828f00c331146bb405f8076564c6aa40578076355402f8d7700ae35fc323913c80af351c01d8d5500be35dc14591871af6151c02b8d1d0aea15ac335846709160184a078d2c80c314f462e85bd0b6602ec0308cf509a6055c1a84061819a2e6a02fc0571a8e00ec6aa85790ad60e5c0e9805f051e311202fc0571a3a06b401d8d550b7e16f429e85750aee461c6bd854715ae097c6b88309061652cc6c184fb164a1b6c58f405780763554116803b05d2355201dc03b0316351a01dc0971a7e00dc01d8d7f00be01846b882570cb2015c9d7861c80c301840a882831aee07342e08579060e081c108405f850635dc03081cd012e34fc02f8d85006e00ec6bf808b044a35cc04e8269007a051430e881d239e51346b882852901025e02f8d85007635fc030808b050635dc11285750ad6016c078815d039a027c6b98269013a00f404b809908ba4f9c3798acf273a360a04fc2831aee01840e68d7b044a022c078805b007635fc16285bf0a8214fc2ba8577052e2664186809f012e005422e8d2d06220c2433487ad1ae2095c48984ab1b02361c89587ae82bb0a0c6bb806100b6)))) (q (q (ReplayFast.packedGroup 6 0x2c2c7c98ce68b4b17a41d486750a1248a422788db0f8a155c2d2493b8ef24b6c37c906891831774abd925f23a9227e2ce80912a811d7e00796848acb124c2b24727819a2602371c1691025169e28a850319fa115c686449ba716076a117c22f091903de54f80f702da169c5c783f3074a105424d81da84630fcc1aa8231082d10562c884148b4f2ae42d38b3d2bd62e3a2d3cb8f07e60e8c88b8593222a24ec2fe81db0a1a3e545cd423184620f320b6ccb5189603dc0b68f1308be511c688416d81ee32d46258a9f1e26404c10481db1a1e22bc45088ad104222ac29290b303b2174c2f385911166309c0f880c3017a0764363840f03de05a40f880bb099e33841a4855710ba276c4eb89dd13b2068c2f98c8706aa0e7c62b95af02da48a438e87270cda334404a915b09c60f4415582fd046a09ec19483270daa1b8c8e180f303fe150427284910ec9138e2d3875f2572067c229889e871f0e7c1aa915d224e0f241c785a90ebe159c46084e2a16733ac4c4890123d6343c688c20903b5343e2e993569983031419c9376996b32d407b45c3904237f42e14cb59e2632764d08bf2992f46fc6754c4b81ee312c9cf8387190d312e52d80f69883076499d4a5b9e262c2a07bca5b01ee2e0c5c783a50936076caa28b3d03c6068c204820702222ea42878c912c39126e104841daa8a2cf207bca5b153e03dc656859111720e9445788b7114221cc3a6841d1882076c1a290dd18f110761fd849b0de61072620ccc90ba657b4660850d0bf622ac8b9912d17cb08245f24c0f868a55849ab449b8ba644fc3cb8be51202126c9a04bd7ab0e232a24dc5250a3e14340ed8cb5244a330207ec25904c1037606e849b03ce03f4af440f794b603dc5eb4c07867a504a5fec3a52bfd2f5e2e98bd703c6068c10484092d22076c079811117fa14942fd968d116e21cc3f98c0707ca0ae462594a3186215c439f9179068a56fa603c5d32d7e31025fec0f30412076c292901307ca22e422f88b70fe601aa5ebc5d3153e2fcc5eb83992bfe076c5fe88b710e62f268ea8bc907ca303a5fec5f50bf62ff42869219180d312e2e98c970a1e17ec4578c4b11423464a8690b2992f325c68895f51a1d312e45b88731156395c72a8c4b193943761d7841ea1671644a8f50a5859e421a808d19b11bd3fae07286c505f903de52d91fd03ae2a7c0ce90112c6e03cc7f58ce101ee076c45c88af114222b441085d31166309c1a6808f190e0e7c91481f119a202ec04e5013990e19a46745011a65233aa7fcc4fb0055303e607866917ad3fae24b86e7263657da479d4c111e5341e1f88d0703dd3e4e67494cf190d341628692ee99b3037493e4c9f981e44b46744c698afe4b9a5d9d33b0b5a1aca52dccd914b62dd4578c6691765296e52d8cd9242a22bc90688ab1cae45ccb318c79193a321c8968e5517ae479464f4a5b99b22bc43348b228da30fec1d185930da121161d18a5a8eb70f94634465b8eb6096c422865a99b32a7c66c8d0516ea2e3c5c1839d2bd62cf48d28b9b1f26149428681db1f2b48945d44f93873a587445b887323aa0f945b14a5b87f6164c20c8a5b2501341666c9215115e4834b318d0518f1341e0ea92129a0b485445b8873115e4834b318c870746340e8ea83e51881336655c8afd16162bc42e98399090217e445b8ae590e647541f28ae499774ef4a6646d18da2107452dc5a114b52e8e46d8c56882b57648888414953f2e8c54f8cd88aef1db40f185f3081a4c142bb91388ffb05d40cd83f3224e1ff423d4c6187320fcca11922b1803158cb5b8868953f340c2e983a51802341454f95ff03b5300645c88b710e63c4c65d83a5083e0f9419d8c60953f340c6008a9f1a0d30066818f9318024f941d288b710e648ac65d82090ee63e4c8f28c00953f0fec54f4c91868a499a628c09119211b4e3698c509f2748c45d146d19ca60e8c3684f8d87be24ce4b985c88dc31b8449947f98be60d8c1af95ef0e265a1a31fc7f90c7e2ac27c1c2d11c853c7e78f8ff295a70e641ce8ad29eef3cbc82e8373208d3dc63b38dc0959f2b3c81196c1059a3ed27b6cf6527d9099e8458fdb04ce3982757ceaf1d1e0b544fe4eaf86d20db4a034eada3222c7e58f90991f560ddc8584d5d86f6413a6a0cd411aba0dcc6b44d439abe350c1b98d6a9d1f39f47c582d71f491a1e3088686963f2c7c7dd837121ad39669f993f09103220452e836906da39626f0cde11d1e3ab4b538eae81df3b7c1b98eb88033003c00c80ee870b119c1c24c5384fe198cabb425984b2314c1448f6d20be09447ff4f6d84a6429212ccfbb1f3209c412c8e1505123dd27b4cc531f763e641388e1498a7314c72382651c6d314e1358c529ecb007c00980ee9af735ec7874f5b8a7a59f2794d01505aa4102722cf891cf23e624fbce4513ed06e60e4962f03713c8e00d800f03213c660be85d722aa47d2788d0471f360b5484a49f793ee3e32779c045008e3872616c59b1d81100e3ae8402940b28146164ec18bc246ec89d96688abf17842af4e9785ae4022740ce811e4a409c1b990169d033a04794836b20353a061bc836d1e4539ee1b68e6a9ce33c8416b8e689cd7404c75282d7207d285650a82c905a23cda50ace6b059639c2507ca15141d39e616382cb1fa939ce16382d31d4d38367068f98985b) (ReplayFast.packedGroup 6 0x13fe27f8c58937746d440d4441830e110227ac409022231a427a47ab8f56332a4c0c3a3236205aa368c1e308121b423e3c3f30f8e560c8994777a67e5af45e6895d115a05a42d6842b1bfa55bc3bb495d818e2b3499f493b8e2a10e2406d117267d1b466f893368cb7123c96b44b1830a061c99a4395818e12c4406433f87ca0cfa0b5d215115e48344558e5710a6164c1fd83a303361b44b4f83951ca6542c1c881b302d6196a48cc5b903aa56223acce510eb123e629e95752379238602784888b8725dc2e18b18825f04bc470475990d610622e1cafb16362c5c0ec83f30eb214348f785fb10ba22b42e183ce91df13d401548e18a321ac44e588f924ca10ac47043c78bfe0f1c72648d591aa0e1eb4f8175070d23565818c6115e9162610f8221064d0e1e1c38c7e88db162427f846c91a300ac90047c1819a2a3a22ac5730e3d067e3e0917f033e11542b448bb875a4e82454c4b901d92296535938d14ed228e1d6841e911b06549a947ed8a2201ac36d92ef0fd91fde2f191f28fe30444ae447eb822258123d7d3352c091eae9c68ca08eaf1fac07c471f83c6102490947198d8a513a382c60b0622159a381c64b09111c0689b83628dff0d342e546d9827e084a36bc7850f6d15962b291fa8da71eac3d787ac8ce3459435e8c188c17103489c45a78f561ea42c0964e8acf4c142b2c40d0b024b9a2b1c40d03c60f8a263c4b9098e172221cc6e70056470a21bc3450682295a1c0c35511760e0442585632d6d08c61cc823083f30fe40ce81f8872705f4468438f868a11421acc6c724d90ab608295ca851f0414477412f8e2e228a096c5dd051d03de09682ad018603dc09781db068a031c1ac838f123203ccb02820e871f076c2ed8c0d074a102438f96911a2a03cc08883e51a1a319c249888c86b3076c06383450bb60e941ac95ff19890d660ec86fe825f10e445c88b710e604bc10483a5179104be21c8f1317c903de918812c818704b415680f70726076c1a280c31a2e49146629601181a068c0f18409040e03cc0888d0d0db61444977886921ba326a061c39303b606ac9188c0d0346133c2078d0d0a220e94061812f198a0f949738c6701e647543f8806a825f1dcc1d28511068a282c50383f32c9a21a4436886f10a62284467812f186e19dc930953322c21c142b186d90dae18d4893839106b2182a097c3a52c9a21ac41088690aae217442983f30a220d14127812f19361f1c894838f0b52159c36c84e0825f076462085a10462326a061c3a5081e0d145048a0d153e1edc68a923910da21bc45087ef119e48a467e80c3198a4b9c89c89c301e60c8c36a8311086e04bc7f88703137641ba061c3a5247221ac4108dfd0eae21a442e85dd03b20fcc3ac929f24964d6451d80c3079d10e61048c0c872708249188c0c825b339c07b812d19d616449ee88b70fe6146421c82ad1152068c10481db072632b40f1840907ca081c24dc45f01e601aa1c9cce70b224f744558e57094614642e981d925c215943ae83f119c21e4c08886d5197505fe2069690825b339c07b859127ba22b443f88210ba610e4156812d099e082467081db0926221c22f83e52cfe32b2096cce701ee16449ee88ad104210e45f981d709362fcc673859127ba22b443f85190ba61d8464e8cad081622cc0ce8c272c6e03cc09686e70f5a452c2be845f09f61ad4066954e825b2fcc6738c9d195a0674b1b80f30ba622cc613834d0816075c2c893dd115e228445688211156214c6708c87073e315c928839304860c9c15c812d08bd030e3bc80c3014a518c3fb817e8873404c67343a983ae0e8c0cd87d3223e0fe436942ad87521c641568b21074a22e452d88b715ca2bf2156c21307520e8c0cd82ad09021c643388439242a4d2c45b88731a0510e638c83a909020ab4338820d03c61d9c1d183e50812040c633833b23aa10e44378d17119e49a42d387008ce3066c3388387269631e2338c19b0bb6331492e8c9a855b12041d48719153e03dc5908671078a066c10682ad1a2e0fec1f28b1d2b32319a156c40d04262c845048a0d055a33f4409c52d03c6484c06e85730afe4e8c96442adaa4e238c1569159193519c61d480f716420edc24087190ee633140cd867087532c2c1d4819b19ce46c464347c59cae208493292fa8e5b16e4909471fa47249ec60d47198e322c8c3e2923115922c8424087b701ee146478984a30d622bf42f289cb0aee1d4c5924659833617741db81d90eb248ac1f989bd23e221a4435886d02e605ac1ac885310ba20846fe88a1241a0e541e79359245e1de496d915700aa029438f86910cb11c663e28719102519c61f9964d12ba091e434886d10a62284906839507224984a8f92db22ae01541ac866d0ce21cb412388d49027066c1db87b71a2a03dc90a91b1070e128c455960d198e17948b98d190aee327a3abc5dd17651c6610987c5102617741db8597127603dc90a85191c0646949b486b1115a1c7c38c866d1396208443f8dfd0ea61d5c93288f91422284c452493bacda345a409c8131183479410648138f6e17743e283b70b2e0834207819b118203dc90a845b0a320e1c40991a526d21ac4456871f0e3226fc4e0866d139621fc6fe875711f2229645291cb00c923062ee83b7198a1d64460922b07e6319c435886d069637f4450893a8f8b)) (q (ReplayFast.packedGroup 6 0x22e445788a1115a20842e9859103463c4ca8f89cd0e2e246418791f6825f0824097847107ca120407b88b9115a225c8fa85d317fa2962240c40903c61db46f887eb00561da43c1839488e3528c39f85712c0a08240f188b9116e21cc45788a10b2208ac8bc969b074a1d2c38b8a6d0aba4f1c9ec847114c619a452c447183c610243b68df10fd600ac20f83330f6e11843258a06825f22e445788a10b2204bc1f28993074a547c38b83950eb64e3c62343958fd600acb02859b0bc212c48fb412f841222e445788a10b220e54238812f14de48cc5524471943a19a44d84395917222bc45085912a3e5434652893d1a3104beb0287eb005622e445788a10b22166c25895a723f21574548842b12b901c602c812f072a0164104807114ee29ac240888f0b4e076a038c3e7074a48e41d2840f099e068c2f9886910d621b44298821112e228444183e900e20d2433d81d927161f1c07b858b0bae493c8ef8c9919260fcca8f83450a221b1c914874d1b1e414c83190650a8e323c0e886eb20c2419c23885828f8f22841d285e10b3607649c583f30f8e26a4649834524521b1c4098c8e8cf70e94267802b138a31ec8fa922901ee32dc2cd85e10ed2222cafe8cbc80e319ec0ec938b00e203dc2c5924f24c2307a038c3bd074a166c2f083f315fa42dc64c8c1f19261e0c0388e4d191d19ee1a283a518f6308c33d91f5148248d465b80f70e2e161472685e1111632f21cac059025e33341ca84e984122a8a1cac05919460764b26886b10424e2c5488dfd072a493c68d8d170bc6166c57e412f8fd608240f1812f14c22a8c1f283a5294608ac5508a6b271e1cfc39181db22f24f1c54787b7278250f435890f9279643d2097d54d2c0a03cc3f5820910d621b46fe88a1025e298454a83e5074a2a84535872309d21dd43758748825f21bc3f7886d1142581407987eb005610240f183a5025e1db46f8892518864e3c914912f01ee317c6318929896217fa492c40903c61db46f883a50fd600acb0283e5294608ac3db85710e7e1184305917906220c8c4928235123619ac33f8c4d0c8a1d342ae94de924b0ef41a2905e825f0e9443688a110d631b465183e5271e48a468d8d17025e33fa3e0c0c50f81248e07685df1e8512062408a6a92433c4c63f491f8386576a283c5070d0521662ca8cb6902711042cd85ff1c9a025421a8169030a1c5c0f588590d5702ec3358bc32a7d169e2cd85e115f9120653b886115410e562ee924a825f17741ca872315224f842594059841a01648f1812f15fe4cf402c412f80b2478c2048213025e016449b8939074a232c902886b0b5a20841ad8b1910262c8458a412f80b204bc8f18ae680b301642408b030e66169a240c0590e66016419d8b2911ae120407b8b170e522bca2b2c5992785152e09f856680b304bc57388b9115e2284456889710fe22ac2ab85d30b22247c491892512422bac10983a51e26547c3a68adb0c5e19ac0f1840d116648a43368a5115be040c2a4871f11ae204c049856515c64ec407b8ae10daa1434215871b2732454c2498895095a152c02c803101461aac0b792b88e6722e445b88730e65170e36d8d04825f170c0974589874a1052097c12f074a162490483e515fd170e45c88b710e6232c097458995262c9a23ac4750d0104be1068af50b863c4c1d291a515f225d42e988b315a2024c45c88af114216443a6866b2a3e1c5c494834b1646103c0818589226e22dc439812f077e0d7c20f82a9054e1c5437c86f3046a092c8958439219d25d657a85c30ba60e9478995ff1445170e5918af524622b2c2d3c40f0426040c89b8aff077e2bcc1af89d4825f2bd40cb812f15862b2a097caf50f6e2c8c4ba923707e2084c08a81030b4e1b9c1d28975117222bc45088ad1bfa21fc41085911e26547c8d28b010e2e1c8457c80f71c9a166409785c292eb2c9c57f83a50bba5934435886d12ea20846fe88a101ee477c9c4922902d22c642ff8b1496472c0c57ac3e511820f9457a4ac39e262b0a581cb031e262ca2274c86910d621b42ab8dfd1142555c274856124652bd657a8b2b0cd22ca2590d22917a6475258ed26117a60e8258dc3a52a6129061da8a412a652c5e1d2892695fb5934434886d10a622843e3c3af07e61f1c893816925da554257dc7671d161e2477082cf1f1a3a9a572c3fb1196066c58e44d789ae07aa566c0492a9113b62de84ec8d4f1dc43534ac981ca33da52dc2cf2881280673682d7140128ee0998982886318c4218490b8146242a48ad5931229158e3b6856293f70b8c6f24917895627ea098c131122d263e319898e8883166c220480380925ab2384c19b0e111b2e2ef86ca817f00a405f45b5875e545a282c505100506862bd81a089db16d4276402795d2009a430c3f310c1284e0558888942317fc54841af80d206ba08cc1191be528360db9374825b0edc391812d02ea16b42598c3f11ba5542505c40f08c1282696486d08457102c1158c30940f194caa5488b818e14742ed923910d621c4410888b262207aa4edd3b727aa0bf227fc49309fd275e21384291ff1272e3b386d08ed3103c8b644618ed2118246bc71f034e16042b991e511ae17843c193c28e0f0fe4383448f891e3ff431449c1a16a3eb41b8908c8e4f146439349bf87a646424dec1db179a05b23e9c7d31945) (q (ReplayFast.packedGroup 6 0x22ec0bb4195917222bc450800d00b20edc0d5871f032a4d4cb0d80f70e2e089c2f083ee82ef00341f3821b001a01642cb83b70356091c5ec8c4311ae066c07b81770676226a123c00d048e0c3c02c817503561c7c0ca847b0ffe225c8fa88d701ed086e1e2805904362b94651421b80b205d410d83b716ce03dc2f082f32cd6304a179c1ab0e3e15cc0ca81a7272a4f0a123c05902ea165c228421b801a0fba096c5f314d100360068f13043604b2115c1a703be484a096c12d0019086e3b9800d00b2165c1db87fd0336476cb2683f3048d04b602c83b70ffa066cb26886910a6086c02c8ca113561962006c12d00b20edc0cd800d11724d2c9a988af01ee1784945859907ca31ca006c0590752003409683e517ce103c02c83a917ce066c2cb83b7035631ec0ba915916ce0c7c1c787d101ee1c5c53b88e50bc2040ca9391370aca32da096c00d00b206ac0cd812d11724d2c457870907e2083402c81ab076e066c9a980f708b61c5c45c88af0f6e08ac3d385710b021cb4945422b80b206ac2db85c7044e484a096c0590456332c0968c7a845701640d588c0844f01641db8573032a1b8c8fb4173917222b441085d300b20edc0d591b124e205d40ca8d06801b003402c819b02e64d2c4c083e518fd05ce02c83e5199a59ac63d400d80b206ac0cd82271302235411382b900b20edc0cd88b91156214c10d88af241a2284b4f817313024d2c1d487b103560efc18389b32052084c0818f01014e0032113c059044e3284b358d1a844f0164096966d194507a61a6820e80e34f3440d4059844e22e44559173225a01c41158227117222dc43983a5083251745f5825d05e60cfc456889723ea0fc407b85e103d201642cd853d083e0ccc45788a11042174c2c88f132a3e1d344b687172bfe489c3358bbb123259a45218be1232201340c285c9087639346288715240225cc21c832c867f089c0388f130cd22fa2115c227117222ac8b9912d044e22e445b8873119608ac11388b9116e21cc03883a5083e0cfc19d83e517810cfe1138071074a164445c88af11421d34a8f8717045622dc439841f115a225c43f88210ba601648fa80f70b362eecb34816908560f940f785ab23aa2f1437e86f91c9a12b45e3422b844e22e445b887300e20e9420c83f1115e228445688210ba61644183825d294615c439f874d0e961c5c5ed8919045637c41b19179004615748fc87b722721184373843b0ca61a2c679852f1eba0dec7e5430797ba19a460a4227a4620c1c0388bd907420cfc02c807117b20ebc183938f181a166c113879107f6083c1a687b507ca2f2c760833b20d2417c7cc83d509d240543c490a4867f01c45ec8307067e30421d0d53717cd089e0388307177e0ed43c8805917b20ef49c6938f17ce30342cd833f18220f945e58ec1044e1ed47dd433f8bba1c8c7124307a4620c1a187c33b17950c1e187807100b22f64183833f17cd0c1e187807118260c1c52783a1069a2f641d2897b12f20164205938f181a166c8b6850508e20cec1f28bca8a0b102c8b6878309d317842cd81c323ed11c65ec83e50dae1e0c5e58ec114ba0f644fb43a180e22f641de8bbf08e22f9c1f983a118022c72238c071177e0c3c6098307149e0e9402c8d2d08e219dc9c78c0d0b361784283905906962454ac88bca890341441b78f9888e30d045df430f860e11c4918848106660e94038805912f225ec5ec8a4f18221c8c187938f0816528c60685710afa1edc1a0833b138644e45df8bcb046a1b54373808f057230247f58c030a061ac43e788cd17fe19ac9b14481ac020e94038805912f225ec5ec8c110e460c3c9c794a3181a1edc4e18b17298e16545df8bff08762b5a238c0710fa6304a19fc88f0b4e3032187cc1117ce21845ec4307a65601c603891e300e2016410483a507f60c1c18787eb0832392443485ad0b42395c660939115290c1e1048307061f0fec1d288a52412106472495a318f621ac43685ad0ea605a43d5938f10422284662938b0b3617848fb8559197a1c5c21a88590e950c1e3f583fb074a10243c884191c9221a443585ad0b421d4c72b88210f2e07c436a8307067e0f9415c8349061e1ec45508329216e048c1428e4a867f31946028a60861f10241f283490f6241a2183c791077a42dc19f87b080e301c4399807100b20c1c18781c7041229ac1d7938f03b6166c24085e115fa29da187c05900e20c1c16283e7058a031419c83ef074a133cb02848101e603dc44e8c990a22156c035430789d20314651889d1a2e166c0e385e1060e2bf46664307818a227468b83af0672286c50c87eb2c0a0e5468980f309621c5c49385610b2a14145088cfe838f0b141f7412f83c6071a038c05900e204bc1878471099e00ac2078209117222bc4508591074a3c4ca8f87172d3648a4539859d121a22e445688971042174c0d18a6523ea076c2f0891923ee10f41834471825e0c3c20784cf041222e445788a1115a225c43f88210b223c4ca8f87170bae11c4532957114f1175e2eb8c7d0e4231e22ebd1f52ae2331a238c02b0ba6068c2cd8919040e11c4334899718ee12c42ae91f908565a0463a44718b3600ac4e48cc3096215748fc842b2d0232fa187c12f117222b444b830f08e247d449044719e263322187c3e9034617cc2cd85e10e86248493883f10b36) (ReplayFast.packedGroup 6 0x912179c2c905e51c0e1d295e48bd304543814437805210da121c333048513b62dd84ec8b4f13342d344e38bd2138a482c3331d5d06e601f81b88ee31dc47fe40018146000243dc4ab10f5090e121890493bf0444015933493ab149c95549cd955e21145c3446b8a1a161c33a844f08d6151c99849c9869a4dc21e8d3dd07a127164b0800d13c126ce5a1800d17f126c669f8e07280526b67068e731b1926ae75382d91f1126a60068bb6932f2fd40068b3e932732c4b0287eb01e633a46358ce49303211455e497b82222a5a4bccab51566486455b43d1960e0f44582497584122a1a2d7cf3720d6151c84245698b0e517a24ac2230442158c4da43cf8a3e14341e78b0487a3343c2fb8a250a1a0f3e9128b08871b47744d6419f90ba16bc24a819f106a0acc1e883cf071a56a42b4496d88565a04654495f820e53aa4aececb20be0b5c869493995ee4e145624937935a2bb2499cee71df60dbc77749259bda37ac1b78dee92434e1459a49198e522e3a117c57d0ae208ba48acdc51baa12ac69d4119823237a2474c1c111d107760ee8b7c921b00341a34903975a003467248fd97ee00345a048ef814a4b3a1ffcbeb07fd1e6676690d9024e41a21fbc3f70f31235ea2a832c91ab024c5aa48cd89a20bec26948cb97e6003459e48c194e2003451848bb948a003451448a597da003459b489b94f6003451a488f8766320a446ccd909a9222e1ce8b6c910b0e74558486f83ae2f7a3d5c39f16f11e5e3cb87aa90c3183c9dc485b814a280a0b5c16b161d0a9618482a490b3076c3948a6690332ac45ca8b6d10b62df22eacdfd0ba9204e38c8629046a552a3ffc00d06820d1451547fd87c224ca1d0c6b107411fbe2058c308fdb1444b1e47d38ea6531491943fd875e0ff23e8cde31f06388a3e7c0f7171d17562ea934c8f9337746f382cf1bbd1f1e7e290eb05b23b4a3cbc797059e0b3476e47aba07a3a8c16c8f848f2f3f441688e868c5b146453e41998332164c0fb4431805e10c210fc667043e1b9c316465f8cbe257a2e3c6e7005608842e3468582c60d7a21dccf30875197e00689de888b109c21488ee80bb0034671404388fe010c342844500ba197a3adc57903a519c636186708e8710d48b742df815a0b7c9a442eb85d64d22016c02d28e619ba399c70b27d119ee02a867a8e5b16dc9874721841e1c260d18206823f18942148439023d1c0e29189f28b8f0c6c23045838146045c2e341bd839e06f42c146e38c8e22f2345c5f32d1d0366964820680cb464c03240d581aa000c06c467b805201da08fc4271ff103d616680f481f7014c08f80fa8cb303d49bf943881eb00cc07a42f3814a0bcc06b4079a32601e2122c029014658a412280d08c5b0c8429d45ed839a084a2ecc4792341129e29284a68b5b00d4b2e842e894f14642d6446388c6129a2ebc1550a6d129e2538631287d171e31684ab299516b628f8a888b4f192c98a456586822d2a2adc6c92cf21c0a283cad928ee4d92282c1cd077510de0518117019d0d0e21b8345068630a221bc437150513a62c58b1a88f756cc5ca447188e20fcc1fd8b8686a30b141a8447196fa10045ca44519576216c5bb443ba83233ec28a8d00876f145454743b59c5e33b21b2c3650b910ea610d8cec87431764af84395976a1ac45d242f3a346514a10dc6b119b505de6bd8d47058e35c2036c00d191205dc036800d19de00340ba839d058a0f9c1f78b6719ce1784006821b05e62fd210dc40504350c3e1698d80819b166c8dd913b2d5101b61878177001a2c3403680cd04122fd40068cdb03ae38641ad438f8e2e06560b48bba819b083c0bb806d001a0654673800d1912336c066889c832b0c3c0ca800d02ee2c34036838f0be60b142cd8ec10bc214f4076800d19b603344ef83950fd61e0c57d406d8742083c0068bf503ae0e3c6448b0d061e493c673806d12b632ba036c00d13be110429e85e313c21d9c080806d19c5040629484970202494a1d0c00d161a05dc1d0800d1912339c1048d4515050e860bb800d161a0824541838f0a7a0c3c0ca949d092e338c94b87ec832b00340ca8c88871f071c0bb43879d0a0dc475c433f82c24fb2123c00d018a033453e421b8332075c48185ec82ef05dc10d800d061e32240ba8246861f0034677424783ae0c3c88d880724c9086e0068c8902ee075c1238177001a33bc586833f1912166c1cf85e1001a075c187911b227e23f42d085a911b6201c442926524a205a410d87490ab21654375842b19a617fc66d86f109590cfe0068ced241633ba18fc37306f20e42187c40510310c1e29e8a128437446c5d14177801a3224006845f02ee003410d4227ab8632aa0bbc177001a33b464492eb19dd05de0bb800d044e117a123d24f19cd089e0068c89043733bc1f2819482ef05dc0068c8919de06569c68cae82ef00346768c8913be2fd458689e119de08243f596050e4605cc3e48a8319c603cc94c8ce70ac2165447584b119a6155c2ff952919b505ce1cf938e82d71ac4583400da462003202cc8b710e64752006c00d00b20edc0bb88b9116e21cc0b58173043647545e04173832a05cc45c88b710e601641db91d5001a3c4c61d419580b20edc0d588d70e3e223407b416b82ee05ac02c83b72cea0fec1c3416b82ee01641e28195043605ac5ee421b80b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac0b7812b010e174c00680ed19c205b4249933f07ca22b422f887f110d03b6095911d115605bc0ca8115010e1e44060800d0a661ed41f2960508be03b407980c5249a1fb466b4195894605b4095911d044e021c45b87f3018200342928194844f161c3c8800d0216278c3a988991339041604380c10fd604120cfc17d2599043e060859b010e064c3b381150f2217cc00683e508be248c06287b51dad04160878115001a04140c985d30bf622dc3f98087018206561f2849b2c09064e2e985fb1156021c3c880c1001a042c4e9960501e6170a087c08701821fac04381930ece078c06085f30ba600340958f5b0412124453d8a7f285622ac2ab95df2c09031e104890e810f03041e380bd001a0654656819f0bc210f463885d3021e4f8c45788a1115a16440d18525010e534c2208ca9018e0f4438b874726d61b3c33583972d71021e29293e31162233c45589b7136a1e446558227168a170c8dc83f101e6308404381e088834d441e34195817a00342e993e3115a225c0ca43c7817a00342e983c718e10f462cd8bbb2cd205a421592f4878f329c1cf877883db02f400685d327c622b444b8cad032b47d4638412b8baa00340ed8a6710b23492085c00d021633c43348c8c8217065406081a30be600340b7859b033e078cb0287eb01e600ac258810b19ca22e428788ab115a22dc2ab887f0fe607b466a85ff19ba031c96196810256113421580690f86122c4be855c83db14f427f943303da3372085c0c12c0a1fac01584b101e6078c2cd85f3001a4f9492b88ab0aae32141e38c810bfe042c64143c78a7a13fca198c8303db12442ef93c70ede17220cfc0bd001a32c492b8c7082df02f4060800d1326003492b816f190d0656060800d12ea064e060800d04122a1492b8a66821f02f408780c082df1d4c1e8410f84122302085c5d30eed0416ae88cce817b16440ec80c10ba600340ca85d5017a042c2fb88ad115e20846fe88a1020a492c0b7810f179a477c66e816902f749bc62b410f83b206542ea80bd0ba6164400680c1021617dc4568821115e22840828dfd24962a140878c5682df174c92141058ba6164400680c1032a175405e810b0bee22bc45088ad104207640d18a67288e498422f8c1d012a0414641885111b2322c0b48bbb22b61c5c1cb8e02820b00344ce859d03b217fc21a8e4d08820f1c0b481850e2e322c0f687470d8e1aaa05ec5d5032a16440ec80c10346174c00680f70ad2343c082858d115a22bc43f88a124c2307404a80bd1906031c46c816922b60e5c3a584cf0a8e54b464240bd832a030407b85d50ad204140068d0f115e22842c89261183a025445688210ba616740ec81a3017a0e5c93a40bd801a0414ab48c8b0bc6511c22f86c703b2343c456882102f622bc450899b133e22ac29285390b22174c2f3874b26d21c6c392866d032607c40b780bb017a067c4ea8c84833f138c0cf4569801a05cc533410b8a4a18b42ff8441030a042a1c7c5190a1a274c96e8cd6832b16442e9800d0baa575c2fb88ad104206540b49688832b03042b480f70baa065433a85d30b220034aeb85f7115e22840d1862f0bc24f3c1cb838e8c5f0f141f445698baa06542e9800d0b22575c2fb88ad112e47d42a28569115e220c0ec80c1032611ac2678c84832b174c2c8800d2bae17dc45788a1115a37f444b88210182320492591f518ae335407b8717032a477a1c7c59b03a64d0c474410f871e07ba085c90f0a1a18b40858a7f021e4532085c4fd0a4a143431689a314fe0094085914c8c5b149431645d5841203022b4c1d90ba600342b4858d020a26f22c6d22d1919064e2e981ef032626f2256c6eb20e90306060821288b714f44fc43d19172175445643a1a26e4f0a0b5c8f30741056e99d930b00d504160be8bce8183116c38193a10e06116c0b5800d02e62c2c060840d02b604149738567226e15cc2bf828f0f6e2c1c2f0884682b7003458480c103c6116c0b98b0b0e0605ac12e85f30ba61de42868b052aa64dac2cc8b0f0e2e17847ad93c51c9a25cc2b140c1801a116c0b98b0b0b2224c4496870302d6174c57b9383161e1784060810507a21de44578b05114216648f3951312d61b7438b95aa8183003457b8b09001a116c0b98b0b27062c3c2f0835503b21644497892b077e1c0c2e983d10ef2143445588ad160a4da49b5887f0b3218bc33687170e3a59a49e293c3284e10ac6cc815b0926374c25780c10196138a22dc00d15da174c90a88ad115e21fc450920d126e116c8ab92db256e05a438b80690cd6321ca9184ad0b324ac464244adaa4614347268599190647dc2ae84930bc210ac25686b119150f3e0818409065905ae0b58593242a22bc90683cf22b2040c90a88af241a22b46fe88ab1cae00340cd88f718e21c7c20485730d66322c381858d190e178494546b3801a1d4c35992e908be1b541a594d4879f00348ac8c8c83fb178c147857524a505ae0068aed1622040c9c68af7228a1c7c89b85730afe05ac1f2845f03fa05a431f87b5077e178476089bb23ed07f600681fd16120a3c3938b0683fb174c28685fb11561f14456416b801a174c587875302d60f3c14781fd161231bc4554847ab624f0a3bcc51f0cea4da20b5cb0f02d62c1c3bc851911e50f462fa83d0905b211c416897e91d3166c4744245822e) (ReplayFast.packedGroup 6 0x381203ec349001500ae473879a80470f940054021a0be40a416590d2803b32240068b76802f008400b800d12e201ac4e240178042007400b85e10056109c4a98945134a253c011828f00fa255c4e28955296e22ac72b94a1018a25a2011c01d002e17844a9842507ce008cb54894b0e2e0ebc29c89c48047254c00e814f002d00860fa801700561094010800d041e01f44e7850f0fee27442ed851500fa273c33a80a113890086010895300460f9c05e414f932a5b1c22f40bd8852005c00e802b0bde1d847ad81d503f1008e21e802180424ca44e2402193d200344b440178046188430d86130d92005c03e86810042273c4f289d10cea1ac43db90fe80430034309801700fa008c31086c912ca255c35887b7004101f600e84410055008630d86130d02385c87f4017938a005c0068965029e06ca00bc7b7086e005c010802301d6184c31086c913ca274498089528047007460b85df00561094214802309a614a410940238046271400e8c1708be165c0158427099213cc22286d501e601f44b295551156395c97486e712d101f6006806b033225c2011c01d0bbe305c015842518ba084a00ec023001a007405e94848047007405e8969128a4ca44b0401d938a02f400b802300420074035896900fa1734035859112a600ac88e9217115e253c450923d2c1a1fac48e40bd817a031631286270c2610e400b80230c4e277c4eb40bd817a2584011801d002e008403e89530c4e251488e88b710e603141f395e0817b00344ee858b0c4e27140358971033a07dc07980bc86970d2c005454989562a7a287c14d02661112273c17727ea0dcca04445f9262003448e44379212003448844159f163e5c1b98f0e87cf254c1a2890885cf0b9c90841fb87e60d540fd8418879b16441f9964d06aa07ee434887110ba47ac1e685f88367164427393e483631be4866400b8d560f9c22f94710016117c1f383f316b207ec55583f102060e8c5b2859303360fec5b481e30eda49a420a85fd115e48340d9806903622284456887f1156155c429854916c24b9c2bf85730daa1694b5d951f16ba19ac41693b1091a1f84215852d16be173c9cb8437112907ee1f381fb11f62cba1f3cb6507ce117caa28b2f082b002c28685190a3e2d845af922516b90f9e1f385930bfa22dc43991d708bd0f362d185a107990f9e22f8aab03f6551459741fb8412002e1078b65001617fc2e683e716d222fc5ac81fb0fd6084a1f3c1fb099e084a0ddd2f7037507ee22f8a2d16c22d940fd8b2f0a1e2d94b0e800b115e17fc450893d16ad07ee1fc81fa80171aac5b28a2d00162d7c99f88af1142084c0d18b570b22251c3348c5714c61c5c5dd8185030e272c1f3400b8d562d5c5168b650bbe117c10983af019a002c5ac83f30829002e0f1859b0b2228b42f9853d0cd2298c3b3949d08b6248c2488b610a1e17f445588af0aae228462b87171776126c72681c3038212d45ae8c4f0016045cb4146ab801a117a15fc2bf141118be43488710aae47aca2445ff88be00345b14569866615a42c345fb8f663e221c7c6b50bd101761c785e90a0601745d545e999b600345d2438f8a1a0e3c28c85e7801a2e822eac06b12a1170e4ce800d129116365de800d165912b6256907120f61bb483e44ad895a1bdc3789082895b12b483945879c621bd437d90fa8ad31bcc37e90f08a731644493452ba6aa0d6a09ccd3d1add02260a98139088a022227fc2d12029138e3239170894f164c2c78ab28937177cb5444958b264f4a228c5191701113608388d0888314ac6e8443d8c4e03121dbc5e9094e0edc545442da9565922203cb7b00d6328a1e8ca3700d62a3a0d7c169035d046677a8119023a048c73243c79ffe387c1358f74844f3fdc85f82631c8107b66ec8dc50a8e3542041c08322d506565db84511709064e1298e1482df3f3c866826b1cb505ae035806c82b7172c4f7412ba0d2392c0918ecc823f398472785471c01043e60c9302821718441b14105938e22e2076c50d0a4a28e2062c02b020e02f2060c51902d5006e00d842c817b184c08f4087a29a227a035c0c1020a031c076820902fe03cc00685d300d60f9422f80c50a4a301a035c0c70182133c06380ed0f6e4c1439f860b00d60414060820902fe10340f18087017a07d4006831d18620d8c8bc801f00264f1c9e0831101d61e642038865231e149481a9079114e3b5a035c00d018e0304076820902fe03cc082852501ee161c2e985f7116e1fcc035845f07ca031c06080ed0ba60414292820902fe103400694bd0f6e1cdc86d860b0646401c1c4936a820b031c06080ed041205fc05e800d092a22e445788a10256299c082859104122444258817a820b19a454240ed818e030426780c103da166c05e800d0baa29c468788af114222b443f859119560fa463895b7194e56d4726896d2cd1031e04380c1034602f42e9800d13ce32cc08580c70a4a343c45688b710421fcc1f2845f0812056a063c087001a25d4060408781820414076816f0bc210f404386b70ece031c08a81a3001a1fac36881850bfe4f04316810e82df031c04380c10a4a1fac0c940c781da0304082859d010e1e442e9800d018e042c2f0843d0d6e05bc2518195030a08248fb8a670e2e0e7c316936a832b031c3d7416f8d6e031c1048a7d12525812076c0c1010e)) (q (ReplayFast.packedGroup 6 0x461c9f7940f0a4d097e12f8f791f0e0db47bd476994ae01ac5154387801a30a41a3806b26550b4e1698386857f1a842bf4017802e0afa216c01708591d9600b8a088e8f005c9ef4743802e4f6a087c017021d1cb600b88128203005c080468b802e1a2a06cc01701b1196e00b865a8e4f005c505448f802e123a38dc0170ed112c600b84b08e33005cb4c46fd802e1c62338c0170ce11b3e00b8cd88d6f005c99b412f802e04ba230c01708c11ad600b92c88343005c0d046b3802e270a358c0172c1d19f600b867c81b7005c06d46ab802e45b2314c0170ec9002600b80088c43005c8c045fb802e30620f0c01703c115fe00b8628804b005c0124277ab7a574c16789aa84df2dc40358bd484db50244fb836d27e905be0b7827704da09bc723427784ee3eea293c72d29510fbe00b888c875306240c6804d2cd10e6e2bf857325510ae615c800a872b0e6c56942af97de003459c419f872a00341d4408ba582334c2848ce280e3067c04583ef05ee1b5c03841e5876e507a0cfc08b07de0bdc36b8d7e8227003422d8c29184e067c612408b83ca0fbc17b808b02261ecc39b9367163d044e39f86d7055d022e0f283ef05ee0fa404587b70225116e00686fd1851044e981873707a62c7a045c3ef05ee1ecc17881e502261cdc58f8161032200fc7b482a907d21acc1e282e505f60b1422d94e10946022c1d285fb185205ac37e445b85ee0abe39b82ae83cb0fbc17b86d703ca5384a7482ae811743347dd90291d96263c052808a87af1ad46de41e58dae0fbc17b81e527960abe8bc8b1e83cb005c1f786c50dae0fa405e89c307de0bec17b86d70d8a1afc1f4876f03ca18642ef811305e21ba415783d70e1e155436484d30b8a4354b16862106d242ba1ebc61907de1afc17d82f70dae1b141f4876f03ca1ba42ef811305e202f458f83db07ae53d438d90d487af005c3b7861924461adc6de42af8c320fbc35f82fb05ee1b5c36283e90ede079437485df02260b9417884b709820abc58f849b02c21fe410642af87d21dbc30c853d0e1e1b242e481e308260fa41e283ef058a0f5c35582ae83cb005c2ef83e9017a125c22d83d707b607940f1810f0e4a23242698529041d044e1f782fb0c82044c32e8695285e1ac437484970d9e177c3a184d30a4e5472367c0170226197434a86b10dd21ecc05e86410c5250bc1f782f705e21cdc58f8161032200fc2e5951d053e0c8c8a646b1802e044c32e80bd0c821a5431483e90e7e528a2fdc39907362d22241d5d72c062a0a089c3e9022625f424187b72c15120e36781130e1e53841f4876f0c3219041f782f705ca0bc417d848308121b3ca7081130c3202f489a8737041e4b7410644838f66104c1f483c507de0b141f185b90b8a07940f188c9119a0abc12784831ed1104e7cc905f06d24142157c7b308263eec8148ecb217a0294157917d26e5104e3d9820f022a17ec1b4909b215e1ac480e41138d9e5384251861907d20f141f782f705ca0bc417d82c50e8e093c39387b30e4a1acc1e981612a3a11746248e4d1e4606346ff8191012a01348a587990eee04540958113082605ac5c886690f551e667dd891321791dde3d985fb06ee244c87445fb8f6617ec7de86b11fb11c9e3b7873f0e4e1c523a3c61923091c9e1e987ac8dfb00340b6934f17791b3e8bc83ef05ee0fa437e8a550d9d1c963d98b1e8e375aa438146fda2f20fa41f782f708161b3a36ec6d11ac236dc1b88d9a8da31b446e38d688da30da41bb8da68d9f1ecc9e58b1e8d9336f46b783691b591ade35a85c91bb20ddc6b646b59ade0ddc6ed46b39f32417c1bb908a8d63104c41946ab849e55e4130465f8cbe3b241b88eb68cbf0da41bb8eba8c4f36449508d488c4b172492985f10dd118866b68f991f9e172437e84b71f95186e01d8d95059234ea309cfdb059a3b921e3cedb1f9e0b3481d4365845a0d9212fc25f204e0da480d425f86ee0dc480b4193878e212412f81928bff283c2ea82cb05a2297a2f7c5ef1cd60f942a38e708bdf0b2c16889ea8bab3a5c74c45c39bd20b5c71b45a58b4a283a287c50f0b8642541b990d08b87143c1bc836b215116962c5836d210a3b7c164903e8b17413475c82c9203114e67b1836b2155143e7b08f4106da3d32279c3792811117e1bb837b1e9911162228f0c888311047c344459e2e0b4473344419fa60b44744443d9aae359c1658d5a886f35644ff8d2885a70b4c16c908506e241321c3c437070e0dc416a8ea8886f3b7c16a8eb2861f29744828f11061e3b241b88e7e88533e847e4836d1f61109e4408e58884b50f4212850d0a222a3a212d43d151a149468043e79fba0b5c74643e5a01a3a72111cfed20d6372483d41f9a052434c1688eca83330b347dd40bd817a197c4ce8199125a0ecc4a8806b274a25ba0ccc0bd0cbe175405e896f0332278c32f8591133a25442a688b913b222b44578821114256d4ab98bba833302f44ce86690cbd02f632f800d0b8602f40cc859103f257e44a041f9869200340fa822104460fa40fc8966869317442c887d2851f158c1f441f98ac625020ccc0bd001a258a062c785163d02f606280bd001a197c4b39329128103160068221044603144a681e31ee1053e64895d8817b02f4062c65f079a170a05ec65f001a0884111894d0ac655144a040a184c6) (q (ReplayFast.packedGroup 6 0x34672a8bae8003027c3da80c70daa0ab431485d1020611ec03c84a301a2254c4b08f05038e163c2fa80e5069622bc0ac90792c5a220c1a0829500022d32068c09f018e1b5415686290ba2040c23d80790946117410480d10a1a1b6c0e38abf01ca0d2c0cd83a322260562068c0dd175d031e0638b9101a2147c2868b8924322e32068c09f018e2e442e88b95043a4ba448091eb0bea12549628b8915624b745c740c7818e034404f95f516ed034604f80c70946034428f850d041203764bc8a9d2bcd03463da8079013e031c06885d10ea608242538c5a81a317443a981030a5a071c072834b20f205641a0809301222aa42c98c5a818f040c3da8079176e031c5d7850d01a22e7c29681c701ca0d2c83c815906822352068cbb700f2027c0638baf0a1a174422785f51156155c27085a9176e17442fa88ad1bfa450420340018696040c08a81f520f23b5c0ac800100d20824417846f04fa057480040c78a52125c27a83e8813f01e44a68bb5172608244a8407981ba178c3b987b5022a17cc25180c7001a01e436380e511d20ba406891c909b207f4122834101aa4054843906f0fca1f3404f40d180f21ed406e82e911d2039436380c7001a178c3b981150946093c0fe828301a23ad4843885b01a90346127800d022a0bcc77080d5014a1f748cd82b328a61a3488380d10dd10bce08a86ef0d221be41798ee311de0352179c11502060bcc76d8f0701aa468c4c642f3820617cc0c0827f0cba0c9c100915e8507405482086fb0df21bbc81a903b208614b427141fd81ca17cc25184d90b7a171412281fd202a410437c86ef2076132c82141fd801a045406a87dd233602940fe946321cd09162e285bd1d6a3b8437c86ef1db6132c77141fd8b8a16f408a85f301aa00d43ee87e50f9a027c84382f3220e457c068c667020640143018f08813f18dc1e04079818e003406e85e30f6a0454251833b111a149c225876707360d3480a8eb51b2a41bc1688035014a527484380d1093212dc4288859013e1f8483c8f3b21164f5c03c40c7818e01b45c840c78bc61ed4251806b172a0a0c2d085a90ea21d745be81e3004607f44468527171a093c286839b0922214442c80410f12157c063896718d6047c22e852d048a3b5a248c06b0bc613543c7852d0e2e4cc45c4439b91ee348c93642838bc61ed410e839b111a149c14188651a461834307864718ba1ba42b4428380d61fdc141439b80d62e542f186c701ca23a40118b8d16fa14341cd91c911ce13645c48491297d0e6e03588e9043a0a0e2c88b9508f62e343c9850d11fe240444991eb258a17dc5c7859f0cfa13c45c440dd8bc6040c16e87b50a4e0d34225820903c610249098579293a124406e821d01b215cc9ea822b126a253c27e888d01120e6c3b381fd02d6259c4ab85ef1e760a0c5d845ef82d617bc45b887312ca258c55988a316dd258e0b588ab116e155c43984f10db6258a4b3c0c717222e345c4847b264a4b124b2cab711462dca4b1c40711462afa4b0cb9f0db62e624abc33b0682255c1198b5092af013c02387f712ae178c19d83410d8e08cc26c8b4f16aa008c24885cd284a2d1a4abcb8d06760d041198b4c92ab254c5d585091739254e28f850d173118a65db86db175517be25385fc8b5f39ac84282d11d65162e804858b05a23aa22c3c5ef0b5d15a60a5814d0959031e5c780c719cd12b625685690df2161a30bc617093218a24a8c9811771253e023804102b12536006806b19d9252e75e8e7506e63b924a4cf3b20a20dcc8454947a8ea05623d7d11d0e565492162c2c50f5d06d616281b48a4f0b142934747858a503a005c74700151cb6396800a91530b144544945858a47a23fac2c50fe9033616280cc92830b146164937858a4bc2498d58b001524beaa5800a925b276c00546fd8dfa002a338c67100150d661ac800a92570b149474929858a4b52493c2c51ae9248e1628f6c923b0b147b24019858a0062489cfeb0015244616295dc921f0b145404909858a503247dc2c51af123de1628d7691e70b149a44131858a04c2474d5650015239e564800a81d30b1407448d9858a2bba04fc2c5013d23461628a3a80df01bc00548cf858a294a466c2c529f122fe162959291630b1490d48a7858a5042031c2c500c5227e162898491330b149074895858a4732446c2c523752206162946890cb0b1493143eb858a0faa351c2c50d451ac6358800a90bb0b149bc4859858a536a428c2c52a092016162880481b7036c0054849858a52a211ec2c50479211e16293ea90670b14a05482d858a260a409c2c527dd1fe6162937a8fe70b148ff4357858a0d5a3f6c2c523151f4e16291988d7f1afc00546bd8d7a002a17bc2f700150be617c800a85db0bb400542338466002a120c2c504810bc6178800a85d30ba400542fb85f6002a17ac2f500150b8e171800a85df0bbc00540e781ce002a3e2c2c51c750b96172800a85bb0b7400542bb8576002a16dc2db00150af615e800a81bf037c005423b858a08ea3e1c2c523190bf617e800a8d8b1b1400546c38d86002a11ac23500150d3e1a7800a81c3038400546c78d8e002a072c0e500151ebe9788ae91bfe177c05547ab8b921a5c250479ba0ee3ccc1bd8f90836b051c0da479986aa2e123bbc4312a3221da141c28316ed1dbe1aa8a308a4f) (ReplayFast.packedGroup 6 0xfa4044805929c201c4af983bf04121fac29987b726fa43e2044c16d064a17a41ad8325024e0344060808909fa148c2888391055a31245ff4391801a1fc45d5435b864a049c00680c114790c961928127001a030407643258182022427e832522920444ae483b6864b05b409380d1018202242038c490a4a29220b6c12701a2030404484fd02da0c9428d835b229222ea1adc3250a02146c093800d018228e2192c127001a030428e8a3c82db049c00680c102da0c9428b8b9c864b0304093816d001a28f20b6c51b0a26226a093c089018205b4093848282db146428e8a82824f049c1e08c490c59049e66d8c490781030604480bd0182049c1fc816d19b61b1435f8b9107d203f4036416d8182049c1fc808905ca0bc4068816c824f030404484a3024e003406885030a2a0c940818bab2a262e72192c4fd06b653645ff416d87d20f3c4cb41278182049c28a8cd2824f030404484fd0a06536467140c18a32030207ec5fb2bed030607e808909fa0bec178805900e20304ae683a30722040c1d1850d12061aa405e8059041a1ebc96e816d1751030602c80fd00e20fa404484fd05f60bc419a94b9020e0564060828528c903f604484fd017a008c36387850ce2146428f8335084a041c8b18b96811313f417d82f10daa03f4093832507fa022401186c70a4a109451b810707ee0562212c00d00d632a466f91bf055d0fde28f8451172e2e2c5d383f701261592044c3fd064a049c27e82e505f60bc405e805907d201c4292851f084a041c0ac81cd041a102424f913701120eea212c89b084a22ec0688a3314fa0ed436284970d9510969a883d0880f149428f8a4687fb0c9407e812709fa0fe403683e90bd22e4424b80d109ea265a1fcc6c70bd10c9609380fd09fa146428e851500da0c940118a3d172203444cb820903290c9603684a30d2a0164b3c8071147a2e742ad8c512ab1049e07e8127064a0cd628c850d0bce0cd2192c5e900da140c5d5421f81a22e42093c6c709fa0bec1788059024e0c941fc8159043e0e8a1fcc3fd069310241f4412781fa1a5417282f111ae0fe41e0800d12aa1a5437483fd0782003436387b305f60bc402c8c3d1c9a0d249be8ee52116049c51e43498a4a14344bd834915310ff61e080d1055a14942868a4a87f30b9407e869505e2235c37486650cba1b1c27e810306820fe42ce820c87f3016410f848c81fb1b5c07e43c399ea2efa1e0c3c119c6144454143c18a4a143453f42ad865e144415643b580b24d3c0b643a3811600344aa439b866a0d6e1798503065d0cd628c850d19ad03f6373869509fa016407e86c50d860cd421d8425043f024c04883c300e103f637380bd0d661c9c2308325043e03f41ad805907360ed4657439b8a1a33947178caa86b72fd42868bf081fb1b9c05e872706821184192821f0d6613f417d82f100b203441ad832f0a220e6415680fd07230564048955886b713f4292850d1496302c5f1815901224efc5634341811603441a0832f0a122ffa1a0c51f0a1a2fea10fc4fd05f60bc4363843b084a0564048820c81fb1a5417282f705f60bc405e805920be3b2c814812701fa1b0c03840fd9f7600cc82f8461043e03f41928fff1e02180c3ee883b121a1efa19ac6c50d86156c21d432f9812034467142f39806034466d42ad949e0344541429582e62cd2141c2831f020b6474f4283859e0b44741427da04243241688ec284df0d341de42458b22053a0fec3cd00b107de88e9111066a01620eac2bb0afd05760c2802481a3034400680592a8a481c9c28105976a008c5c240d1aa8a01641cc800d017a03440e3810508962edc20591d510da228491d922917622e74afe86aa820b0cec0e38059073206741fc800d020a17c4225840b0bd24754383886910d621b40ea85a30b56214c43f88a10722221c914923b06a628f45ce8bb11862115c29e85e10ff904164d480d187fa0162060c32b07aa0cba02cc01d00b203440fa820f03fa016405e824500d6174c0ae81d7041a16441378c8b038e4f9445588ad22e6208494d81f102d202ec3db80c1191a1db40ce88b3255e07dc60e83f101e601f4047895f26061ea469682b90d6624c44a389c90ae2160439f86df046a074c396892f262614bc3259124818301641378c8b27ca22ac72b8245020a4c2406086d5190a5734641426f83fa008c02c8591048a01ac106815d03ae174c45c88ad115e2084441929b03e20d6c0b480bb190609bc646819d116607dc60e80f32bda0d344a38c850a5a3204998846b0e2e2eec643426f848a01ac994815c848b01645b641fd83fa016463889a116d907f602c80d182ba01ac5b640598b220e940fe805907d200341d2859101a22deca5185810e3e08240a78a2e81a301640068a9316f1016613780d100460e94006824516ea016488e4245848a09bc0688023074a164400685e1029e0cec8d28a2f083e2dbc104886d0b324a2c556426f848a07d41d28591001a0fccb26914f10da21c45ba88a123d6547c2fc87170b9e09bc726922716dd09161d2859103fb18140aecbd1001a2cc206ec5fb0f4d03465b5800d18e1031e657800d1709027e1d2888b156101e60ab84d4800305ac04f8079018e1b54156847b0c521744000852d12c217d445588b71cae21cc06886db07d2040c204820902ae0cb455f8a4d0571)))) (q (q (ReplayFast.packedGroup 6 0x55670e84a309560552129c2851c1105562548f9f256a10a2019c39705b62974001801b1f4a1bbc7d3831b062e3e741c48f6a80070e5c1bb836905ce006c4fe863900060b94019815520360b6c52e82650dde50e48568825103e0c743f1883d1df21efc006884282ab0e5c172801b13fa0da41bb8e1d05560bf41358e3d07f23be41428155213e242c3768253215a0c2c7fa43f986d20ddc52d825306123fd2135c01b04d627f2180c3c5235509ae1358a5a80070b9c00d89fd06d20ddc001839707d20bbc52e82e30df61c9484f8563029a083a001c37706d20b9c00d89fd072e0bbc52e80031de61b4437d90b1213e1df43c380ab029a03aa001c2e7003627f41cb82e304be1a441778a5d04ca18e4251830107d21dcc001899086030e5c072820f05c6008c2b1872485cf0da41bb83970da20fe4779841114ba0b5416390a920360b9c34d830107c21ee2208c37706d20e5c70e83f90da2071c225876707fa27f4167840920361e1c1ef89fb060a172425c90ad0dda427a204c78f24da101e2f0892287fb0e5c1e743f986d20ddc1cb82e505b20f3c85443f787ee0ddc1b48da887ef35ac1b68d5e85cb197c17243cf818a071c00d43c39b720dc46b14003918623148cd8987221e000c15943918cd2016218fc1d70ba620a402c419d80b2067490e8815102e208472888a110ae49fc1c8831f19f201b21c8c1d7001a07bc94d85dd018e008c676435b80b205b41e1800d1842234c6134349a16e208c02c402d80aa00b2196c151028a0bf2192c0232c550bee17d86f50df6441a17dd0f50dde43da17bc6f3214d0bc602c8bb52bea2eda172ce7d06da3a22156cfa706da3f5a139ce0f04e6382a142c1c104250a0640e943884eb206c02c424b882a092c79683711e71092e1b78d5c840701643c487850055077e7c48f2b06f641120c1cf991e760dec845411380b2044c0b6cb2d01a22d2207ac0592c3e35b41b88dd881af00cc07a40c3806a45dc2a388670fca030c06b40f5814a03d43f087dd130e466c8878601056501460e183be8037006c02883be811336b46b783711bb5014600d81c30111006e00d86c700a1022636b801b0d7e1b1c17b8089098a12dc0b6818303be18642a087130c4a05961ed816506bd077e00d8089098a130436386c505e20bdc172816d030646b402c8d7f096e02f437e96af0cce19743728665064e0d841df83db07ba15b40e6848b143d060e26284c1030601620b6c01b0112131426086c705ee01640b68183903600ac39b85590b360efa0b6c01b011212dc26286c705ca0bc40b685410e26077c19681830b920f6c1f441838be6060a0b6c01b0d8a1b1c17282f705e202f402c86fd0e6a35fcb57816d0651022600d86c50d8e022417b80591f963d741bd836f21f246b485041df87a60fa20b6c24b077904be2408f3a80e30ffca9e401b825e01c417b805900361edca74805100d3070c015401b80360832015c02b1f5601a4858412f80e2006c17b80bd00b21e240118785025e0ffc20890db1f7a0dc484d412f8d8624ec338407180360bdc05e805900e208b4b15835f23220d8400f816529c21c4c3c6878502da0ffc208812e832b09d4476416d8be219c437387aa825f436c7de837b1ea501c600d808905ca0bec178805900460f6c1e983dd29c201c4107820d039a07440e195ef06c6007c3db94e9077a05b4143812f065a05042f5412fa9721a54a1783230c96251c2ae84ed0bca04bc2e4416d86520a04a17412f8be2540204dd0911f6202361b890c48037006c04d805907d20234038412783c60fa204dc09b0036022417282f700b2040c088820503fe14cc02883e9042630c40e1947d021b3f2c7ae836f2141026e00d808905ca0bc41f4840929c245e41b1801f04561fac04d85e5024e0c92046d605077d014603880588037006c04482f705f60bc405e87890f021e3401186c30f0a1af4393806b0be602f402c805104260234116835f23220d8400f801303be35fc38885c903a21a2c25084eb01833f2c87c837b1eb902361098059163e02342f681c30ede37d44a581231291023658f90b11f56070c034c37b1e890146035847100b2082404f88190832560443493ad155d006e00d86c3017a1e143938023018e01640288195001a2c3488c8cee80a3006c36180bd0f0a1c9c011878905ee031c02c80511776070c756405180b201440069537176d014602c8b9119ce218c677401b8406082410181a3018205b422182f705f602f41a483e90bca5a443f5810900d2026c0978051011a006a04dc1e30be6150c95e869707ba4e1a034c059038601c200dc0c104060bc417b808902da0d241f487eb0a625a4408680f300b201a42f6801b1b0a026c1428f150f7a3dba142cc33185e30dc2368c3484070a1410183e8850b03040b6844305ca0bdc17d82f1017a0fa40c6840903c61c7cb4882850d62014435a849f0a5d0a160d483e908120cb4193946f00b20a14038416d87d203042f982e5017a10240f182ad2c0a12c42cd816d064b166c009844729d21572156c1e3081217cc1729213045615cc0b642038812078c101921282db538447c8363248d03062f9808905ca0bc41f4840903c603042cc94e111f216dc1f1812704560d8a093c3e900b201c420482092c0a1fac29985ed021a156c34a832914aa4c4ca3e85ea8183) (ReplayFast.packedGroup 6 0x15e1b58056833f14f4027919d1b3e347c6d084ab08ce2c4a0a4cae9027a2a6c15f8d08827b04f41458238827b0a2c29e804f233a17042de85410af216cc09e84d900b20ba4b5888bf029206040c582d1007658641ea830305c2081c2558a9f055e0bcc068934f1715062e02c85410a860d8c24641818a82150c1b18482829322fc02c85410a860d9c1618483091a0b4401d413d90260bb205cc5410a8635246c9805906e60d8c6c54081911a0ba2027c13d0a8614f4040804f111a02e40c8854100460d9c99382f50036060402c8653043a16fc39c835909061ed421c8dca827b150c29e8081009e223405c81910a82008c1b382e900b235246c583731b261e0c6ca40b98102223417a801b03020ba405c40f19276103c19440b98f6e37346ea86f91b2902164c6811d00a61d5c41b408181e2052402f819f0082020442e88590286016418084950922349c1bc8d3881030874078819f008215d42b59633090a0b7404085c10b7a150c2bc8213010a009405c818b0e32083a040c5c10b7a150c040813d017200921c9c0f72ac62e3a11ec2930779067e2b585750916121c02f814901e208f422e853d00b2126400d82dd007636fc24f80232bde0b84241848d0c6e12ac348819f014a2a7c43d83930b59127e00d80590a82150c1f483670ee60b84241848d0d2221ea24cc6470af20904458895922b61264381830089334ffc36b861a892b0c046a783791b9d124635482d7060235241bc8d92891b349c69c83731a5d120e6a78dcf06e6368a170cdc31a9a0dcc6cf41498aea15ac54d848b11020ba2078c5750ad60524078848a829308f42ba856b2c6612140a48d0b05e908f62ba856b047a14b424182e10e8e2194323848b012a084a170c483043a16f42a085750b6615ac26c88591026010424588810c421aec17087b70c35120e2de85b305ea006c26c42f997220d1451e423d8b7a15d42d9856b09a2134c2438485047a0be2240c53d2b9d0e16091838488f7103400044798f822e940648a3c85cb0b9432f8e7e88df35b46b785c888db3e6c6af803284e7119c304802f2d4503b613980ed0a222eaa139c0ed1479042e3e1823b0026042a0cac19504e5035e16680d688d7183c30b4451859a196200bc221002d0656199819481ff03fc4e44447913e006a221c1332d6905561108154883b281417e4381801a107218dc39907010056008801483770c6c1034015802a004c0dd442781ee2e0a212cba90a162e6a20ac0ab11e510468e4874710261352203c06b16910ade34980a7056d0bde85182f720990fee6d1836b1a9d0e1e1c383f9873e01621e7cebd06d639d21c3c387038d01de10b882f0fb201542338dc929fa01da111ce3320d63fb483d822301920e121c3c783113e23dc42e8041114e0e1c13d829307f2421c1fd88f710ba0104453889f070e09ec149878307f2223484083cf20dd0ff67988f1d2d4e3cd21fdc8f710ba0104453889f070e09ec14987831c6e0fe61fc85c31cbd0fe644683f91dc2048c80290ff070a439a1fcc2d71db63b4416b83e7ad4e3a521f2c87908610f3eb538ff087133a9c1658ee0870f0e1c3c181c6870f23dc44f895c860334c46c18db2857f15ac3ad426b86760cf4021426585960f9c1f28e9f2d4e377a129c9b311960fec14a415983c6112a0aac65d057d050e1488926824b1ec478d40c5880e243a02dc2c51a15010e541806b146500ce38183970066070470e4033818a016c1cb8003008610a470480331c3a071c2258767024a0ff41628fa527f20c143768fa6824b0e5c68582e5024a091c1d78a32818b016c01980c507fa052c9fc40c580b60e5c001804308520c141e78fa70dda3e9202dc3970006010c2148e0900663ea470e8a5d00b6031477981430df63e920a1c02704e2128c2668f9f0c7600bc232842f10ce1f6c56c88d11dd103161cb842914ba109c0ac831d0dea3e9a02dc3970066387402d89371a1637fc3e580ad1c9a126c2d393f480b70e5c0198003079e3a3a021c0c5072e3874019805b00860e5c1e7844b27f20f54b4840c5872e3874019805b0006055c7478033072e03140e3405b829a016a08dc3e10d45016e49b8d0b1bfe1f2c261849a808700cc1cb80431de604dc416404380060e5c02d8a5d0066010c0588905062a23347b583d507123e7202dc0330606010e1cb80430286016c779882c80b70e5c1e793f880870e5c21393f51de61324494403380063ea41cb8e1d00363e9431a803305ca0bbc1718a5d04be1bec37786f908523e9c7d188031f3e010c704802f00b620fc41d9193233626347748137273a13bc251948880b71be47d188031f3e382401782710dde3e9c1cb814d042606ac02d83231dd2263408e947880b70a7c3ff83871691010e03782848067000c7d480330e8a3e8a019c01b017600cc17e839704be000c7d28fa91c3a055402182531f4e046c02d4253814a1a4431a94531f5620e43e686b90ee61eda02dc0a500b63e7c01a80d3022a0c44774811704a5016e322847922f60d3c14d85351c1213bc0148ee9022e034a021c3970006006c7d281550066097c05280bb05fa3874214805b0236034c01480351c123e7c14d86450085046e1cb800300363e940aa803304be02943488fa90c6a1f743f2919b0f9a596418086b880b70454092811b1c123ba414d805b27f9)) (q (ReplayFast.packedGroup 6 0x45e41a68dff02d2102caea893705dd102e02c8537076e10a419e8365073202360469090845f123432181350c8a1edc3c396a90f6a063c32086470c220164344839f081605a4243822f00b20e7c1a8839d8046016419e839d06c908be0488157045e1b4c1828acf0695102e02c8e1d06c20d8c011816308460d420c7c40b031e12421cec3eb0e520e72248c44b0696083a246c2990779121e6ff82ef029624da205c40b0f6904d632186470c220834a908135091a0634243844b081a1ed2246c05913ea123222acb510506453c5a741358e06548410686450c861904323861100b212440e3844b026a38740c684552cd104d622583d90e022b3c09a80e906c51246a90820d0c86191c3088059090e063470e86d90e0112361b08e1c890f121c1f491e70d12122e1a78212890f008c3db43e7872e1dec1bc836d1e7d0e261998d3f070a0e247708059070e2234772848b090e3b4412086110c8e586476d8ebd06da3b2c0a1827b07ce37a21c2c33305ae0b248208059070e44241c2804b2c1208621c2c2d7111a439c199838722120164164904104821f0c30886472c3243fc855836d21a6050c13d8e5f070a4012243c0590096121a245c0590f8622fc243d60912950f061658f7e81db03b400683c0890b0cec1e0445f8d6a1ada224c37706da11b221cc43906f20dac82744399e720db479644318b5e0de4203ca151e410ff650785a514be0b2c73d85d484cb099475d836b1d9109961bc83731d6d03be95e8764817f02fc1b983fd1bed02fe8248fe51c565a9c8254077a10a3cdc1b9904c807322341c38059017e099450a82cb01de3b3c76f803906f2283c0a18de707ea3a4c12d80771db20fee14988b087eb09ec0854265870e02fc44680591d4239ac734837306f23a64507814302160a4c13d8264817f016416482d7017d0c362e4846f06f63542161c3d314a90ade1a0810c843b08740b8426b80b221f407b411180b22fd459a854d119502fe81f826b1e4e1fd430888bf11f640dc08880bf06da45e480c4111911a40b40a181111c4d09ae446902d06f20dcc81190190286389c0858111806a093c149827b051640dc03b8fe081af3a941678ede8093012406b80e90213083c225840b02fe158c18894350da5035e135804906a2093c14c828b052e112c0e38397017a083c0bf81590ac610341df8311038607440888109061a1b4c3cb8bbb0f0e15f4a1a833d21e6004c1f580ed01ae14cc25094a50f8e183c22486eb1eb1035e3cb84a3056e195425a87c70dd640cc7e380d71da909ae02483510516112c0e38783041e0c340bf4049889601241c3841d01d246d42b1820e8093083c0e3844b0ece0fd468585e30be2016c02c817f02b202a441683bf11e60124b54940902ee09ac1bd8d591f1e082c901854705863e421fac3bf038e083c20e888d072e25040e1826b0b0e03dc1f5cbb1171e09140ed430d88961d9c18682771a1603a493691b507c6056410740b1816202a420e432b8b8e1e9205ac0b522d10c9e195919f064d0e7602c893d26de23741fa80c686cb01645c8936f171d0cf602c817301ed0c6e8c981ca860f01641768b49168e2d3c2e6831a8603375c6cb82d51add0626115818885e7112c0e382eb21a50bb6614800d16a10bae3b380591b6a36cc7da87830f0e434422f8371212a0f640b083db159e225406293ed0936154209ec33d067604f2170c61320890b0e0ed80f70a222ea2160c043041d04f65418a87008604f215fc45b02d9091e1bc8e348443010447040c9848e28cc0648b8a81fb088416080fc856f1a9c07e4125824a59547e1428d841e0a0e2038c2884fb0d9446c423b98562ef42018c20843b252c1689109043342ac1b98f6282e3407479583732089045e7db8fb10dda3ed2050c171022e0a0c16880a11ecd085e1f587a88417342c0e3844b041e22a4a4e4097812e2a1c0068a3e82e33dcc7e682631c21045e7418e7704c61f2203acacf04fa283c03a8a9b0fa101d605f8171141e2b3c01784670416085c16889171fbe219c13c87db00b222fc79283091de2045c029858302ea01d210bce911d3609e402c88a7117e08ec3e18ec91cde184400983732cce0c2475b88770616398c1b3919b1d8e0f1415b420b817e5a9c0b8ca0f159e05c41688081203d05c65078acf01023afa05fca0f159e408c762821900b22a6c04087d12172119c318820b21a25ac43fc824f04f23d347fd8055042e20ac05f887902e210c2105c0812172016438b820b117e042c287420b80b209e47fd87290eed07b610e865108c105262f8825d060d02661058a2100d6289a04bc097013201ac09ed329117502665198801012f1e440368a3c80af013c02b8097051a051cb2b82ea812f015c023813d0296026410940578292015c29e85bd0b66013c8ce84d9153e15d404b852f0a6e04fc27d9317009e14f48ce8914812f025c6998d37094a34d20cfc34d0425052609e80591332192436b8dbb1aa20de46ec405780ae0524324853d009e467436b81ec8293266402bd5ef027a015c6d98da300b20ba41fd836d0ff2373a02bc14900ae09e417f803b00b20ba445f96b105a2123202bc53d0a86567c54d85bd0b6614f4027919d02921364174813d057e14f4027919d00b2220402b8daf1a6234846a58db10956119c0bc8b1280af0e7402b819f1a5d) (q (ReplayFast.packedGroup 6 0x3c422587b5040324ec07e4017841208ac00b40f18f6a1edc3c1802900461df43c38005017a03c40dcc2bb0bf503c638a815505b6016401786dd1c3a1eb407886a5057a1724100963e81e31c5402c802f0dba387405e857f0cc2198c07881b9053e1a242ce8a0c84ff16742cc818c820f041c4fb4215817a016477981a0834f016430c93752a061b72027c1a7034623c2018c9970a320aba014c04f00520854b1880130f6a172c371803106cd09c61d78884809f013c3da423d91760344160404f847a1e8c3cf825d0be20854149802905ea006cb1987b709c61e1c011804f04e21a14239816523221354096915b041909c6002823d0cba00a42f882150f6e008c271804f0f3e1a1423a423d842a00a41499633000a09740188073137e0d8434286190d02456c078c40f041901ceb5987ac8063008c16140298f6e0854018804b2c6209fc00282e905ba00a43c180bd0f6a03c41064029842a008c018804b2c6209fc127800509be05a417482f505ba58cc112866b035608f4132802300b2006c1cf80730f3216440a782b304e23aac7168fe70052402a138c059073e16440a782708567408c7628e431ff600a6052802900aa54aa138c059073e1ed43c180bd0dde1bec159827112763b1a159c059073e1ed405e893b204909c634880a5056620dc3f1963b01a901ce84a90471c723adc80b8ff3068a00a402a80730d2251dca18426580b20e7c5c88b7d0b220d543a6936106f908f6006801b00b208f4063839f06aa42548238e391d6e405c091869129e108f6006805900d616442e98b5b17be0e7c1aa9369212a1bec8234031847a00c212dc7fb1721090e01a86370956231a117d0bb1e8e0dcc84740318f6a090c068800d042a08bc1f487830062001402c825b04ca0f3459f426587d20b743c182e9017a03c212dc27f28b5090e02c8215003608bc1f487830a1e0b74740869105ea039c052803105d258cc12181f5073e0d5482390971c7202140918ef718a63c7c12d935e849b01640ec824d17e644748a89276849b01649a78c968487085411783e90f0600c402c8243073e4e143fd8bf317760832121c215045e0fa43c1803100b209069c28996845f08541e28023006225f4ae041b381a2265c0d988fc835b2e441c88b9280630ba417a801b05ba58cc02c80e70a1e3a0405286912cb220d441b88392336464c3eb87e30f9a00c40d68dfb1e9e3cbc0148123238e034c7a384a3095217647a441ad80b2006c28782dd1d021a4417a80e7014a0ba4b198439035a0db46fc82710052048c11741ad8d5a00a409180d3094612a4255877b0bb23d52018c05905ba3a0417a80e7014a006c28782e92c66237c018824108720de41b58e3d213a09c409181ad239201cc13f80551fe9090602c82f501ce00c400d850f05ba3a0434880a505d258cc12086ad20ba42ec09180d3094612a42ec877a848300c405282e92c6601641b99047211e38e48e48123049e08be067800d26bd0856002805907f622040e388fb048221941c38785002204d44c5818f8a1e039c16b813788723dda09ac38700b2283c01c8430820f13cc0bb40e784ca19ca017c3f7005d026e006818f00a709ac0884005826a191432186410c8e18443358005072e0ef41df824f050e0a743db87872d520144029802d8f6e0164016808da23a22bc450954280ff1de45c4402d8356016419e8b910e5224f446e88e5109a21cc03f844b06c21e641258ff51c7a0dfc8548345005901fe8ea802280a703dc5d88b8f07d600ce1048380805f0f0c6ce4005826a016432386430c2208bc8bc8a5d0c8a1904315860f0cd6515c3da87b704ba1dcc3c38243049e19fc03f8005073e01640178d731f6900be02c844b005e5754171825f01ce037c25186dd017a1a4435c88c3118a466c4c3898d00663bac0298535098e057c3a1963e80a700bc02c84d10852125c0764033842a014a017c0590a6e0edc04d40058896093c308917900b20454002802f00a6085441287e3239635cc019825f05c60b9425580d5247e072a019cd7314ba0aac019841c80a742ec1b8908e8067085440e882723361f344c68991094a00cc09b808c80673bfc1b88ef6805f045412780590c2245e452e8faf1f6a00bc12f841d12261a4401994431dd604dc2148107087500ce02c846d001a1e640198355170100ce252963a805f01647da8fb9022a297417182e5095600bc00680d50e520c6c3f0402f9f6a0454127802f011e06342a281cb23962102017cfb5053e0c5c3778fb6800b0454127805914ba11243818033073206ac0478369053e384c7e98fc1005e0d1c41f883b0fae466c039800500a6518c776831504bd01fe3db87870f6a0974a2b80590dba008c18780c500b6317403f844907320b9ca04808b0f8a131c214407f8f0e317412e80590dba008c1878a5d017a27dc17587c507aa0b5403f84c708520fbc1a082090455090e3db813500b2191c3218611045e45e452e81690c1a1a241cf91e7031a3c8c1c9824d1fd2090c467839c84870164048820904860bb42c6934f02d9102e0b58283168e54dc5aa422f8c8e01643218e1d0c220d841ec81350c821edc011839f13ed063e2af87b6826b191432186410c8e184402c8135031e1ed43db848d045e19fc14d840b1c3a0d8c0b181d30ae21b4c1a6820f06221c02205c7872d52) (ReplayFast.packedGroup 6 0x2c4011815d0cae003c1778ae90d921e2c3bf80ab017a036c041810881b702cc00780b102ba001402c80230cae0bbc20981790c8605a405e872704120d941a28096812702f4059800f15d2001402c80b10046057432b86c90f161dfc05582ef02f2024c02286b50a9e00fe9ba87ba801f02cc058802302ba195c00d800500b2036c16d841302c600fc007818d072a15142aa8fbb1ffe52bc85e82510dc1003e05980b102ba001402c80230cae1b240bc80db05b600fc007877f0f16006c05e80930a7a02d40844093816602c4011815d0e2e05a40028259060d003e32180bd001e06a4791962f0e5e153c9ba81d4807f036c0b182db000a016405980b10046057432b86c90efe1e2c00d80bd053e00fcb1780b50d6a00fcb1786430382084c0c680930a9e543a0b1c059000a02cc058802302ba195c16d81790d921dfc3c58643003602f43318163049e09240c285450a7a1cbc2aa80b50afe0424430827108ba03f20c2c7390e164764189839f08e242da0b1c6630f75036e0ae801b05fa058c33180da82c7016400280b1004602cc0ae865702f21dcc00d8163030a064e1d880fe830b3eec86990291d9618e40528691048642f41f683cb08fe128c0c9845082f301ac29f80c682c7006c1278005016605741fc8fbb21a640a4765863908a2128c1f694ae82bb02c401180b3000a3ab402c40ff80b20ebc14140f181e2076443740f183ba2cd206dc07d0f7502c6059801b000a01641f480f101fe2c7c0b083d901620cfc0c882fd007e01341a5801b000a016458f83d905fa0f4c107816b2d220c240c9839f21ae3eec8148ecb295e18f422840b187d2001402c80ff163e0f4c1ed83d907ae0f14059801b0a8a45e430c80db041e5a441cf8fbb21a640a405882ef06123b2cb2d883514b6464c12781930396592c85e40b1800a016458f8161003602f417e80b1008a117a06dc7110c2214f40b080bd02aa0bf430380db0b36069422c950e82ab1864308834f0d0504260c3815c81ff001402c8643235a1b2405987370a9e154c2a2897d187a1c3439d822907d2006c05e8c4d0f76117412780fd00fa0ae405a892d0e060614a9c802481fb3eec4d390bc81e30fa40598005017a016412e80d7163e190c35940d782c20f4ca1a87a68167001402c8d7f013b027432183252359027600282748067110406b82cd05b240fa016cf8f1f7e0b2c7be402990be0f2200fcb9516fa100c59a4005805a03c400287b528ae1edc12e87870066008c116802900e61a7cb5783bf06be1a140b286190c3e007c2e486810b3a11cc95284a111ce103c107408d80b205d40bc83ea805300b40b287b50dce00a436b87b70f0e09740168033004608b4a2b80f1000a22f414c80b5053a197434081090cd61e74726808d083a0c7404e87b70066008c36b802901e2001445e82990cd6042401687b5233e1b9c3c3825d045a515c05a879d0cba1a04726808d083a0c7439083be811b1edc011822d0f6a0974a2b839700b20cfc07284c701da0cf43cd83eb011a0be2019c7b70f0e1ed412e94570dae00b40788029000a02f422583d907b60f4c02495ef0066197445e869d05320a1c2bf832701fe10741ae86cf016500ce05e874f091a1cfc3a09435083a196c48e402d81e200140b1802d0dae1ed4019844b0092055407e4033800a03c43da848d04b60ef4143827f081e00ca13fc0050f6a042405e893a84bf39340a4425b805a083a10ac92116f900ce05e86d303720ca2016c0f1077e03c40e180f1077a1edc0848bbb0dae058c0788397005219ac1278299050e0a7401680f7176200cc5c741bd876a075c29541a780b2096c5c7416382121c543da4109a34e1e0c38595c107d103c607881090e1e469a084c7b701e257bc084816322f246441ec80230c321df43c28029000a515c340827f0dfe107419f84db0189058e084878501e200a402c816300460f64083814b073e2b3a0b1c10901e20594af78005017a112c1b086850c321c443da94570d0611d434080930846083420786b0821303c4af78005021246441b086850c321c4434081bd0425042601494450efa1e14078800500460f6412f83510f6a0a6c6968681034e058c1ae810882c70d8c8bc81630429097e02c810700b6107210ac1d3042507260638bb72a6e2e4205ac0ab016906f68ad8477288a06f20d3c59d042502d605a82fc81e31edc3be805900521e0c36e802f0f0e03c43c282bd083a02ac52e82b30046097c70e8005017a1ed438a81a7049e0b0c10a81c90c421a3418d910d08860454104814d2c7e172424e8347001a03444cb83cd16650d1e02c839b288610a477e83771e050c6e05e8e4d08d6057c9f641c9aa1e1a040e48663053d0b0e00280290f6e1e0c3c3877d0566008c0788785057a10740d380591c3a0b0c3408663053e0cb498342c38f6e1df402c80290f061b74017878701e21e1415e841d015602f4779820d0d6a1ed470e8551031a09fcb3484730f4208aa0d3c059005e38740d382c3042a083215ec00500521edc3c187870566008c15e8059005e3874106848b05871a240d3827f009d0af63db82b30046016401487831c3a00bc00282bd034601f40d3c6830d1209fc0d342bd8f6e0acc011849085671edc3c180f10efa1e1400280bd08961ed438a8d2d12761fbc949857e81e31edc3c18005017a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c002804f000651b40e1804d0e3d013e22583d507b2016445f804b00ce247c18b82f700ea070c1b6804e80eb421487e86f32209019e0c4820c809f432482d891f062e5392012c44b009e46dc11280330f0a1e1c3c1805900ce00940c58482804b013c02c87830f0a00cc8db8067031e050c1cb83df111a1df43c380bd00ee17c42e480b704020ef413d823701de083c10694ab037e01d4012844d294d01de02780590f061e1401991b700ce063c446855f000a0f7c1ea91b7111a01641cb814300fe05ac0d383bf04121c2404b8315067201dc05f907f20da38d4b538fee80ff01fc02c406787be0f54027888d236e02f400280ad27661d1c02382df11a205340a280d909120834a5586cf00ce15bc050c39700e901fe0de81a701a2265c4d988cb04a64ce491d40758f06157c3da809b01462e3c5c885cd00fd013e01987850efa1e1c3c180bd000a016422583d907be092c0d082d505ae35046a181a9112a1954100813d0df21bec0a68fc4806700143c18785033e00cc02787870efa02841fc807481cf15cc1d440a18be6112c02c814b06a2016c05089f52d2204c415240a180ae1052027c03302b2112c3be83d506060c1493487b4809b15cc02740338896067c3c28783000a083c0ab814b03d2091401981170896083c0a5807507b204fc0a88157041a016444682ff117e1044244856f045e039c2878305022612ac1c784f9044e2a7c0fb92c0806709140f4820f02a2052c0ab819f0f0a1e0c0028059049200cc44684890762044a019c05900660ddc2248379088a05840c8804d0912044c3de80a0849307a4107813f02a2055c106844b033e1e0c00283d90492016444688bf091215bc1f3830509f20d02124c44b07b2055c0cf878300b2000c22483f705ce0c147e486ed0559091600287830f0e1e140cf844b041e055c0a5820d019a0fe408bc05900ea0bcc1ec82e505b20c1408b40a381460162088c059022209ac48c419f833e07a41de419f8f0a067c104844b2c0a1ed41818048833f067c1de41bd801a01b40de8110845b17fc03a83fd06da0b5c2d7418b8b7a14f421b888d09b2017c0c582d70c4e15246c8422980b200e42d7858b06e6101a0eec8a501a22e220edcae9008a131c261818683ab12941e0847c826f04dc1658e80835301647448d2b086e2804733837302b639f20d2c3db089506860d081a521520dbc7b041a586f60dc47a041a19fa63c5c1b98fa482bf43f40af90e4800701643c287831b4a112c175800308923f4a0c3d6112d522b520c2c33f2d52181a0b1c4670cf61ca41f287d482bf26e472e415d8f9625046ff415b87b21fb413e415588e22f5a096cb7d01fb16441d2814e81f3031c2c88399029e2302051c39901fa551405191a51149028e00687b701fa55141cc8943127e115c59d850d01461d5446540a38a1a16742c88115017a4b7415785cf27ba380c2499369115622b438b871d0cda155c43f966908564ab425786eb0d5e138427287e708a6028c07c40fd801a034459f40db873203f406d91a51135036e1cc87b70f6a03f4a2b859d01b61fec0ed87832cd103f61cc824481b70e642c8825d017a068c0fd87fb1182076c20681e30a7a17848f38435025a0f443d68e030e7e1d0438b848f22f22eea059d4c9171d02660028ab10f6e1e0c3da8abb00b209c42c8814f013202cc55781fd157502ce55d80d1154e008c206833b016615cc2cc92e71566557409f81410a3e41c2059c40d04564f0a058c1ab00b20ebc518809381a202c40638b3f081a024a058c79101a2469405885991c9a115c19a86152c3902c64528b7f1972024e38f822b0c3902461e283e90f0e01641388b91012247dc2cc91a5171102460b483c507d22e443c2844b000a0164138835522860efc8c88b35212a424c37c8677208e01f4141408780b20fcc2da4083956201ac586403f801e071c3bf878b0f12112c3218481000a0044041803f010e023c0a5878900b239144fb949706ea4fec3478176811f112c0088087010601641ec83df103608341a685c906ae023c209829f09720c5c17d4087869a26c2041c1e70156172405b8276807f01640028083041a206c007844b038e1e24008877f0f16021c01f88c902be2252043c643000a02f413b83d507be1dc4087873302b61a24a9c8108807f01640028083041a206c007844b038e1e24008877f0f16190c05e8357007e128c39c86870122052c7b482be81070014007844b038e1e24008877f0f16190c05e890707b21c3c13b87390a7a2254106803f8a7a5b142cd8187034200fa008c0590d92375c6b783d92639003e0028059016602c4011815d0cae1b24007820d002206dc0e280830a7a00fa041c005016202cc011815d001e08340e0820f0022190c38b873906b605547b44011801e001402c80b30162008c0ae86570d921dfc3c5801b041e0d3c04180112c5e02d2041c0b3001e08340e0820f069e02f4041916b0211020e059800f0162008cb1f8059000a057432b820d0382083c1a7829f0d921dfc3c5864300361ce49d585410e16172404182fd06560c4c1ff94012135020e1a781c1008a039409984a1010e53da007c00500b202cc058802302ba195c364877f0f1602f40bc800f008a2ba405586b50126093c041818d04e215142aa854f01fa4dd422e91348107024c02c80050166) (ReplayFast.packedGroup 6 0x14c5dd8169011a4d140f980c6811b00345fa924117bd014e0068052805b00b40468093015602ec05b80030046016444e803302d207ac403882110a622b445c80c72702265a05bc0bb0f0e1e0c02c816b00d622746738bbb0b3605a41cf81eb101622849148cd30412097a055c093011a00b43c3878300b22e4405580b7073e069c8d2859b04be2e2205bc00300462df45c88059172a11c4058c95b0b464b4a055c0ab0412024a055c08d0147000c011821500b1024e046802d0176000c0118075012601ac2e980f115b9024e05d8059161a165c0ba84d6811b00b4046809281430344006805901372ccca9b8b428127024c1094099801a000c01184710f06453c023801481270efc1d28785000a0534860408d805a024c0468209014502360068059011a28f406d823c811b000c068800d00460d1404c808d132d026602c80030732003401187870f06036c06383f3082e21b4450893d24522ec45ce859b04bd024e0498098804b024402c83af0f06011c8a780248133000c011800d170e07f4048409381220034001802302a902460018023001a2edc99e80c6805b00b43da40778412025a027c00d00b20d14607841b0b4616844348e570f2a08c45c34047801a203420c88712b0e47ac5d385211c9a2e7a016c047005a1e1400182fd00ee003400180230f0e1e0c02c803b009e2abc9b7812d01620052027c0590732003402c936f0096013a01dc00301a20034011803b011b07f4599403b80760162043c0a3047901de068800d044a000c0118059018e2cfc1d7879906fa0fcc425884d10a621ac9b684171576082417c4047805a1e1400182fd044a008c3c38783008e01dc04380c703b2089402c839f02e60d54673837d2d52212c427884d10a6203c46e938124522fd46698209086a0b0492a85e8810f016403585d3010e16445ad829511960e7c1aa96a90ef20df4452884f086a47ac9ee8bee810f4d145ef4077844a000c0118b7d17221e1c3c180590b220d94b54839f04ca0d5433a837d1712213c21a91eb27ba2e2a023c04700eb000c558802316fa2e443c1805900cf024499987ce808f000c0118047018e2bdc035831f17bd011e016878500060bf411280230f0e1e0c02c8047273e0ecc1c18ce727ae083403a83bf06aa019c115835f1e7901d602c83b307e20d5442a936c80bf01641d981d907e20e341aa819b0841011e0418ac5268a2c32016c0030046016401680470c7e017c0ba80831271017e3c1800300462df40488ab0808f011c3c28783000a01641d78729077e53fa023c00d0006008c3c3878300b2027c023804f010e109c04980f8809f1e1c04c8ab88097164c0fd4047808e012600689cd1709011e0068059267a0f345db402d8f0a000c01682fc80732e3c6568ce702d60932016c78302d22eec112800300460164019817d073e00e45be802d127a0d5446e884d06fd00e602c8169006605f4001802301a200e45c28b330077082406d403981a21ed41f980390146265c2c488ba807301640b4803302fa0e7c104914f05f21ca427440338f062eec07b8025171d00b648c8058804b000c0118015801a01645d883cd1705001e0e682910775000e00180330f0a1df43c3878300b20094003803b002a014427340158f061e1c3be87850066000c0028025000e00eca04841d089601640d283d3008e05dc1bd804b177600e40e6805906f610740168547002a083c465814d01a212245c78ce719a20ed428981d51f8d00560e883970e120824079882d0092082c6858097002a05ac9298b8f176210945d4862f21bd012e00180330f061e1400387870efa00941df803a808f070c303403ba812107402c810704da27dc0d2818506ee00e621e8894800f000c01987850f06001402c8007007200ec0e180468077016449a8161077e00ea023c9412b4200ee11685a48073001c3c18787111a112c025815d030e22fc00287850066000c012877d126e0614468814d028a0f8c027946d054e0c842564007911a00143c187870f0a00cc00180250efa157c0178747008e093c468804f041e083401d8115029a05140d58489007251ac49584a3000e057c19d811080ab015402c4007841e0514002814d091200e43c187870f0a00cc00180250efa01641658137034a494c0034055873e01fa003c005091200e400180330f06026c1a081dd2056001c818404f808e112c05e85f302b202ac49588f308f6036201dc24f000a1e0c3c387850066000c012877d00b2083c1068115029a05140d58489007251ac49584a30076013c02a89b9048e37da02ad06d06f23cc2027cf3506f240e201dd05920aa26e47164039841a0284107402f911a08a401c81350b5e0e5c0a183f5005e378402c82d1201a3f748078f211c4212ac131805502c609cc08a808c805f088c75840258076009402f8059005e0b2c0c0402f80be02e2012c03b00b21074a048ae902ee0dec6b282cb1ab1000e01987850f060164012844b07b2000c574805f05a610da001c02508960f7c1ea80330f0a1df43c38783000a000c01788bf009a06dc4a0891f062a081c1fc807f041e070c01987850f060014051811129fd00be22583df07aa0f6402c804d0382070c187802f1de60aa452e80c503b6242444a82d5032a122400b96a902250136106822b01ce1c7a001c02508960f6401987850f0e)) (q (ReplayFast.packedGroup 6 0x2f6a01dc00300b2376c237837b1aa5005e225803b08960f541ec80170006016417f8303007e014440d826f2d21014602880ab000601641cf8fff0716426201fc0172d620d3422583d506065a4200bc03f113e00fc1c380b7002e00fe01d844a802f02b408d80bd000601641c3801700e6071c022835715d224dc0c68f230f121e2c225800902020824028814d028a01fc44a803f09120d043b5407f80060c02039c44b070e0f6406c801707aa000c1c387370f124eac180878b07be0f64056811b112a17240399253097201fc1ef83d9015a02f40018059041e0834071842d056d01fe1ec80ad023602f4001805901de038c0978485021901ce00180591a1612844af881b025e0cec1cb81a702d601fa00bc1c7002e0e1c00187890f160c0429e80ad0236056c001805908960f7c44a96c5077e206a00bc53d070e02b408d8003038e011449b91890aa61e2422583d507be0c043b8801700a21cc422583d5000602f408787890a7a0e1c02c88330156023c19d8337290d013605e800304ba037201dc0a305ba00ec0e383d5009a070c00183e113321e3c2f0840924da05a4446800300b20e7ca578a9f00b24dbc2f4403b807603cc03980a305ba22341ef83d907aa000c02c81c727fe157c1c2894906060c14384821700a900ee1ec80a305ba01cc0798213000601649ff8385041a25241df93a902d62204182815705fe143c8018271007503ce05182dd038e028c16e888d07c20f5405e80030abe49b4326846101e6015416e83df07b20f54001805900021c2409e8303129103ce1068001042501ce05183e107b2000c02c807301e649b4691894a80e701cc05140f381460f6400180592766252a051c2b9000601641ec802b07aa071c026800307b20164051802a81db000c02c8b1f1afe0f648c840e79c7e0dbc70040dbac82421c37586f92111036600180591b5635b41b78d50817f20c49ee40b9801a0e7c1d38c1c803b0e7c00e4093877a0d2c0018059038e112c1e98093163d02de00189b08167029480882b48157000c1a440a383862c7a04fcee10df23b6a04dd0e70df2438a030d0871d6a41bc03090148133000c10c805880c300d4052965b09560182049c2390006016401183d307aa204c45f821c812311c4006806b19de1004063408b8b723152043c78d0d2d01f639787310afd01de5a9806b187101d61c38059031e46dc09a4073838e0b72033c2b907d1017e95988c48093087c4cb403b8dee1bac861403382fe0fa2001c0030f6d009600681c719e210140ce40058e4606ca001c03b00060124019808300461e0c02c80051722019c5be400580660efc024803b0006020c1fc80250046001402c806b02ea031c1aa805f0cee122c141405f80e6424a019c03b000601241fc8023000a016403a806b02e6031c01983552322017c14183bd0cee424a03ac003004a01f401d800300b2008c5be835507f200941748783000a2d241de86771f66432c849837b00e746447a5405f800601f4012403b80b20e6402f800d0092009400180230f060164039807500fa133c076803b018e0bb403b8bb1006659c41de905680ef000c012807d00760bb433b8783000a016439483bd219500ee01d805e80eb01cc04b8099012101ce001834b0049017e02c8003001a017c55d83ad004a0ccc20f886d11424a4403e8b5080bf000c012805f066651fc0068059075a0eac109834f1551017e006809f0006009417787850f0e1e0c0028591001a0ccc20f886d10e248348f585f90bfa173c27e805f153e4aac2868ba880bf13f428f8073135e017c55a4073866a39344aa405f935e2e5c2cc8e1b035e47da024c049001a000c0688b3f004a01641d78591029e0d2c45d4049841a000c01180590092090406340498146000c011878300a62eec0b49345011900b60118214804b000c011805900be009410a802d004a017c02c80d1167e0ebc2c8814f010e0832016c02500be000c0118059005a2df45ca80f112b500b6012805f0006008c02c80d10135009602f8003005a0b7415580230f06001402c807308e2024c0148025011601d41af83991381009600180730092008c01682ab00be00a4238802500ed00a6238805916fa2e541aa8029131101261cb805f00e6000c0118471005a0aac40c804901561d641e440ab86aa0162049c05f00e6000c0118471005a0b743c180050626022c1df8397123607340e188b517761152045c26105422d245aa933d168d01d618a913680e7000c01682dd00461df43c1808b077e01d402c840f045601cc3698e1d0ae20ea203ac003005a0b743c18023011600141df805f00ea0164138831d0f4644dc18b835f04c20a844e083f3168d022e02f8003005a0aac01180590116082406d80c70f3259341f982548117017c02c8b910166000c02f8b910be600b416e87850efa1e1c3c180bd00b214f45dd80b502120e7c8d28b8923ce06e4a9c405f800600b416e80230f0a1e1c3c1800500b20034049806b018e07649278ce700be2eec104828503864644154834314b9017e006806b00b2031c0ec924f19ce05ac041817500be084c04584ad0da605042b883a0811701ac063816b00b20034041817500be0ecc0ec924f19ce1b5418e86e7226e338c9e1859919a6022c33a844f24e6202c448959b243d024e01682ab041a000c011878300b2) (q (ReplayFast.packedGroup 6 0xbbc00b8041205236ec7dd905f21a63d44348803700b60fa43bf803d04d20274866405b8022006c030800321a6001c177905f00423eec00b9029078a003c43a90cd106a09a495d40418022006c010800300b201047ea83751ec50106001802100c2001c00882ef00823e6400786f91f9d0106001800700220bbc02c83751e760084030800f0df23d7a01ec639000601640108061103635fc008801b000e0bbc01e877300461e2c6aa80b501d6128c25e86b92ca6017a008c021000e0184001805900fe010402581470896071c0da8d0b0022079c3b380af1222178c162846f06ea3542020c007028a001c02d94450081016e01080610006016c02c40838be651ac108407f8042001c0308017000601646de90291f760b3c16390d320be051c020805b888e35fa020c1c70f02016a010c00700c2005c00182f51536348c010800705ea348c54d88f700e258cc00b800300b20de403f80410df20b2c81d4041800e348c54d82f511ee018400180591e760104419407f80b2001c17a8d23153623dc038837906da000c7b190ab0083071c0b08c950811001e003800300fe2a6c02096331d6a01cc00d809e80ff001c03080031d960164745837506d239d46c38ebc80e3005c001904522120b2c845404b802e000c722804b1e51018603081450bd901860308504806b005c001803480cf05141424061802e000c14b8291006b26b40334007802e02ec030801b000e0bf4038803480a3000c4998058806b00d4003800300b20144142881a80a30144030832500c200d402882130e1e0a1410780170176006c00382fd000601641f487350e6e0f1432793c700fe01f404a85d703c901fe00d8017000601648699029217a3d4434880b280fb064c02c4051802e02ec030801b000e0bf40288071852e1412028c035000e000c028805880df005c00182e080c3000c0038017017609dc4d6803500b20d4414b844700a30a146bf4035806a006c0038017065900d601a80070176005c05e8003135a09dc09d829b0c82111c049828906621a544a2865d23a656e429d4035800e02ec00b800300a2018401a80070176005c001801b05fa01bc7ea90ff027643d43198f090de2441c185900504ae180c140406780360bf2030c035000e02ec00b80032082006c028c151135900d6003801701761aa420e800304ee0d2a003c0bb00062a6c020963300e6006c03894d7239201f40528035000e0454033869100a2018403f4067822a029487f90e708c6054c87a405180060164845906f04861cac028400780fa029403891c90082535c05d8a9b00e658cc00182850106001c03383b9039e022c034855d0df212ac84580c31e75022e001805922060de47af408381762a6c0208073050a01c4a6b801b000601648848f6306f2001c033407f8036000c06a87e10fca464c3e6807f013500d601a807101762a6c2f680b900cd00d603e804100e208fc31591c929ae02ec54d8073003658cc0018115006a01860a989f0806b0034052801b00060164030809b006a034c3f087e523261f3421784330a8a01fc87f86790506116a03fc00300b21a4437c91c722050186052801b0176005c001908720de01843488035078a034c1f487e50ee627b203ec04101762a6c039801b2c66005c001903b20821be480a407390b200e2038ca9b01760a441fc806680d3000c02c90e906f23d5a033c0170006417c81482c900360bf486996330361012e00b80031c8a39e48524039802e000c1c4908709fe3ad2014c17112960b244a4401f8036005c02c83831e32089405d82fc802f007c1de801f00d2005c16e82db001e098418b80a2803f00a400b82dd0072003c14e801f00ce008c025809105c60b6c0018209012e046418c812a807300a400b82dd05b6028c18b891a803f01cc00f804b00da174c00b8067004603c401482dd0006016492788b9007222b441081ef02d22eecb158070803f012c00b806700460aac00f40738096005c0338023014101a6025801700ce008c1558069047600340b64069802e019c025802308160162025c01705ba012c16d80730052019c01180691236082400183bd04c20a3403f861106c201643ff841280d3012c03f860d00d201cc00b82dd05b6020c03e83bd04c1020e0258073002e00a416e82db1235012e18b804a80ff012c00185c680fb01642c6816d01a2075c9278c2680e7012c001807d00e6171a03ec01705ba0ef400740738cfe005c03e800300ce1d84039835900960c7417182db041e56144a3407d8006005c03380730036022c014804b063a068c0dd407380961a840338761017a000c321808e80d3012c3508067002e006c05e800300fa584a025c00300ce1d8400b80230f4a1cfc1b0802905ba02f402c804b00e60aec2fd864300d101ce00180670ec200a400b804b077a1ea416e82db0626246a025c003002e0b7400d82db001e01ca014c01700ce0834001802900fe0b7405e80590e360efc0c6881a8053005c033820d004601640b581c9041a05ac00b806700460aac014820d02d6020c02c801700ce09c401180ab00962e1a055c20d02d62114041c01700ce08340118059155e55f404140a3802e006c16d800300e5023e2fd832a80ff005c033802305ba58ac1df80ec80cf005c033407381b6440487f86ef2101014601a81cb232a033a01fd4bd01a2) (ReplayFast.packedGroup 6 0x12a000c00b002e000c000803500520d3401083b91d9606648144021838e000c00b800104ee1e24010805900522c7c22585e302720f6c005876701ae00bc24d820900a900be25d96768053000401a826f0015008600081c70006005c13b878900de04e401a85e308961d9c00380591afa080c1ed830d092e12dc25d80c1074612342444001838e002c44687f7005200043c480788003000c005844b0002071c2f185270516220444687670f1e1b0435d88510abe00bc1e980208003152c000402f8016001c0018059041a055caf1834100570f9c86340218006112c00580bd004100a600581c70006112c05e8039070e01cc36086bb10a25a9400a83d30043043c0008054802b005c001802900b1002e00580170006084c1079445002a05ac010844b038e05643b3802b07f2069c4a0859b1eb609dc3c48bbb2cd2070c25d80c91d9500ae015801501fa025a015c021038e112c3b3820f02b200540b58097042651140058017000601645c883af21be21b4450923b176225042cd8f5b04ee1e245dd9669038612ec23c8eca8043083c00a816b00b2008401181c90042008c1078015012e0244027809102d601645be80b117290086107801502d601641cf8021041e00540b580970b220e440a78b9280430bc45c840158426083c0d1800b000e005c05e800304ba0054010802b07d2158c982860b01ae15c40e983bd0dbe08d42fd402b802a002c109820f00420ba4001800700b2008c01581190086230400683cd147900ae0058213041e00540108023000608149e4802b04ba000c3d38571041e4f2400a800b04260084174800700b231140bc8169073e2b047658e472132048c3b7402b83fe068c05e81c3077a059c11989de8043000c12e80170896071c2b38563260a182c4a087d301ae042c4238311005e0a4c03a4015841e002c0018035002a1c142254015801600d41078003002a0fa401983110c1500561078003017a016400a800d00d605cc38d8ce6802b008c00d800b006a0ccc0018059073e00545c88b85083e0fcc434886d10a62284893893d2aa200845d84015841e000c011800b006a0ccc05e871b00b20e7c0d3947f0029008638b96128027020400b800305d20b4481788812076581c43387db08ce093c13c867b1fc500460038017000638a41688e5e8017002c00182f511ee348c22581c71a161d9c936400b841e02f400180130056002c32187268017083c001802b006e0ef400882ef000e0a8c00585670646182a005c01105de083c01b83bd000e01040108013017a58ac95e94ed001500de020801105de083c1098007000631140078f69006e0aa43b44041841e000c01580130e2e00441778213000e005c05e805902d2070c347800f1ed2158c0bc82a907d21c6c183402b80220bbc1078213000e000c01581c3001e3da4154828301fe1ffc82f402b812e004c00882ef041e001c00180590056081450b812f00a204740738e14806f0044177820f0426001c001858503a2003c7b482a9050603fc0a782ec8057004401080130426083ca22802b257a00dc1928736806f1c3c2ef93c72d8a008c3bf84bd1aa900ae04b80110042037c00982ef0426083ca22802b0a7a177cb628acd097a00dc01181e3087e172201bc007000601641f491470efe04bc0868f5b024204a40ff89248057000c02c87370046451c023402180260044177820f0426000c02c8d1d004200dc39b8023228e206c0e88041012e00ac023c0912a7500ae102802a808300440098213006e1cdc3bf80211a3a008c8a3800300b2206c0e891832756083c1de840f000e000c02c87a7009a2b5c321931f076e043201bcd1d0026083c10980170b3600dc0a491b50f160a3a01bc213041e00842cd8d1d0ebe004c00882ef002e025c01b80a903fe081444485b70f160fa48da83e2806f166c015859b0036068c00b80bd03c21c242dc892c805705ac02c83f100562e445d28bb70c4654dc082402b800e068c0e983970b221c5c0018059236a04bc028874b02421f7a010cd1d0ebe004c00882ef0426083c0d18007017a000c02281c50386110c9f6800f1ed207842a982a90ed20bb414183f1029203fc406958f1521004e00882ef0426083c0d18007017a000c010875f1a3a004c9f680450386110c886800f1ed200dc0f094b505521da4176828307e203fc023401380260104109800300b235fc0e8802b00423474008820f03460d7c0b2836300460f4c308861f040e01349ec816b0aba0494578937c8027010401e8059000600441778183002e077c015802100360dec31e8f6325be1a4440e919b131a004c7734041807a0164001801105de060c00b81df0056008400d80071fb6442413386910cde20748cd898d1e16004e05480eb00260ac41e2835e8043004400d82ef0426083ca22800300b200841f48127006e070c0e8802b030647e41ee80f5098e030401e812914da1bec884403d800e000c02c8e151c020dec7304037800e000c02c800f1ed20aa403e8a7500ed008600882130006016401183590ec600840e19503163d0086001805906c200aa008d445041e000c02c844b038e342c0ac87670bc60b14008802b0f1e0d4c25f961f24d5004622581c70ece083c0ac80e9002e46d46e04007800e019c00381450022001c03080828023000c02c802100c235fc008801b000e)))) (q (q (ReplayFast.packedGroup 5 0x1d2446e88e3104247ac0f888b90bb617a2009c9970ba600c49b440098002006c005801700b2004c1a7841d017603940048023002a23f44cb82af0b2202fca61401592ee003402c81d703e2208440888ad11ea22e4676821b0e461dd2004c0130002006c00b800b069e107400a800701ca038405d8009000601641f485e10032065ca3681d1029a2eec39e8e1b2c5601740864019801a03c44cb82af0ba6164440493dc802b00040058013069e00440068015004603c400f80f6802b000400d80030e6e00fc88491030df2422a009c3bd00130044000801b00160454003800300b2434c7238fbb02de0024337858d05da209445c95fb0fb222bc9e7807a802300040058007072e003c05c8009869e0aa2000c011001200041fc801280030044a368011001200040e3844b0016000c02c8209031a17842bb816b04e20efc009c017000607e4765902910a20662008c44b00220f6c0048001038e005c0018013002a186ca3389ad010e19343664015838e004c3c48007001600040088015007a055c00180590182005c004844b0ece1e341ed80290d32018c1e38469027e0f4c36688050c96538c380848900a6077200ac13f038e1e3422583d307b61d9c409864d00ae0a2c36688050d321a5c380856d0af6512a009c011001200040e3800b022a001c00b800304ee00e4446815713e21f4c2af8a9f023e042c001801704ee00e4440888d00b2093c14581f900d2022c4dc83ad111d00460048001038e112c3b3800b022a005c0018059002a09dc01c80192d620a2c0fc83cf0022004c29c4019802e000c10e8058802b000c02c878d0f12080c424801510b219341458881027e055c44c86cd04421a6427b843b0055002600580270012006447b8021005e052c0018059129201c41658098805f006400088650c2224741b140218012006447b800110ca1844001891d002e01641b181708033009c010800a8013009c0008019038e112c3b38017017a000c5748045018a248c3f980090b6216ec6c48dd7019a0b3c23740278002071c00180591a461e2401780270be651b41eb402f838e1e243c68d230002112c3b3800b002e000c02c8203007a077cb3081a5235200a405793bb09ba00bc099814d029603040c182c71dde3f0c78d80a701f6119403287e8805f071c6918789002e016400181df00163f6c163814b030500a60018059007600cc2e44001838e112c3b3800300b2178c00080291a4612fc3c4802f0406069401d87b900670c346ec402f800200a426681c70f12348c00580e30bc6112c3b3800300b22ba40c2818701121ee2014c00b0002071c2258767000649b447b80218296) (ReplayFast.packedGroup 3 0xcab887490ac216543358cd325ba4ac42f4801504360e6c19780cb0cee530c72f9041210e1bcc475850725c5003e2c8800d000201641c888b9115a22bc44b88a123ea003c5f988fd00462f7c046939f02d205ec562400f80b222e4456889723ea003400083910012065c007802319d2166c012800d00b222e4456889723ea33a42c88b5b02d222bc45080bd000633e438b86b30023194c2ae400f80b222e4456889723ea003400793851959003e1f4859116b605a40cb88b9115e22840bd80588013016400880090cd648fc000800f001603dc009834b0069004e000800b01760394009819703ae0054a368bbb0e2e)) (q (ReplayFast.packedGroup 2 0x36000800900b2034401681ac80130164006800f17ea00249c280c680130004006800f17ea065c02c81d7249e339c2cd806d00120ba405e8003078a008c676801d0e46004c46d88dd22e612cc957816907e21acc0f6801080270164006800119da1c8c0058bf5032e075c9278ce70b36006c0038017017a) (q (ReplayFast.packedGroup 1 0xc00490d31c8e40a41a5810320be3c040538084801308241df400580120034000800500462ccc02c8b35079a0122002c00900b2003459a800511f9) (ReplayFast.packedGroup 0 0xb20e7c00281f50002006c0058007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33295 : (runProg 6 (evenMask 217) (s33295,get4 s33295 0) p33295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h78 h80 h87 h90 h91 h94 h96 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s33295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R Z7556 u64 64),(R u1 Z3 1)⟩,⟨(R u80 Z753 80),Z4652,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1585 27),Z5286,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u49 Z2491 49),(R Z6763 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z174,Z3652,(R Z7681 u64 64),Z174⟩,⟨Z1020,(R Z4862 u96 96),Z1020,Z1020⟩,⟨Z1880,(R (R Z5608 u90 90) u96 96),Z1880,Z1880⟩,⟨(R (R Z2675 u120 120) u124 124),Z6940,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z333,Z3885,(R Z7847 u64 64),Z333⟩,⟨(R u87 Z1176 87),Z5010,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2051,(R Z5818 u112 112),Z2051,Z2051⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7136 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z484,(R Z4330 u96 96),Z484,Z484⟩,⟨(R Z1330 u30 30),(R Z5140 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2240 107),Z6434,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u94 Z3193 94),Z7418,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7592,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,(R Z5363 u96 96),Z1678,Z1678⟩,⟨(R u113 Z2516 113),Z6806,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z193,Z3719,(R Z7722 u64 64),Z193⟩,⟨Z1037,(R Z4896 u112 112),Z1037,Z1037⟩,⟨Z1939,(R (R Z5645 u90 90) u112 112),Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z6967,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,Z4062,Z363,Z363⟩,⟨(R u87 Z1192 87),(R Z5042 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2067,Z5990,Z2067,Z2067⟩,⟨(R u60 Z2958 60),Z7215,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4432 u90 90) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1418 27),(R Z5165 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2300 45),Z6514,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3244,Z7438,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R Z7629 u64 64),(R u65 Z64 65)⟩,⟨(R Z934 u90 90),Z4769,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1775,(R Z5437 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z6842,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3774,Z7755,Z256⟩,⟨(R u87 Z1083 87),Z4922,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1981,Z5732,Z1981,Z1981⟩,⟨Z2777,Z6995,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z388 80),(R Z4122 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u56 Z1219 56),(R Z5071 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6174,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),Z7244,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z602 80),Z4531,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),(R Z5209 u90 90),(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u109 Z2324 109),Z6638,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,Z7472,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,Z7660,(R u65 Z126 65)⟩,⟨Z998,(R Z4808 u112 112),Z998,Z998⟩,⟨Z1847,Z5482,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6883 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z3861,(R Z7822 u64 64),Z285⟩,⟨Z1128,Z4958,Z1128,Z1128⟩,⟨Z2017,(R Z5768 u96 96),Z2017,Z2017⟩,⟨Z2830,(R Z7033 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4172 u78 78) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5095 u78 78),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u43 Z2212 43),Z6310,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3134 109),Z7288,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4572 u96 96) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1501 94),Z5259,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 Z2361 109),Z6719,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3375,Z7497,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,Z7567,(R u1 Z12 1)⟩,⟨(R u80 Z808 80),(R Z4674 u112 112),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u87 Z1612 87),(R Z5293 u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2500 49),Z6782,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z179,Z3675,(R Z7686 u64 64),Z179⟩,⟨Z1025,Z4868,Z1025,Z1025⟩,⟨Z1886,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1886,Z1886⟩,⟨(R (R Z2679 u120 120) u124 124),Z6944,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z340 87),(R Z3980 u78 78),(R Z7851 u64 64),(R u87 Z340 87)⟩,⟨(R u87 Z1180 87),(R Z5014 u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2055 56),(R Z5830 u112 112),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u49 Z2902 49),(R Z7169 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4339,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u27 Z1365 27),(R (R Z5148 u78 78) u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2244 43),(R Z6448 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u94 Z3202 94),(R Z7422 u64 64),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R Z7596 u64 64),(R u1 Z36 1)⟩,⟨Z904,(R Z4751 u78 78),Z904,Z904⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5377 u96 96) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6817 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7728,(R u65 Z221 65)⟩,⟨Z1041,(R Z4905 u78 78),Z1041,Z1041⟩,⟨Z1959,(R Z5709 u96 96),Z1959,Z1959⟩,⟨Z2734,Z6971,Z2734,Z2734⟩⟩,⟨⟨Z372,Z4080,Z372,Z372⟩,⟨(R u87 Z1196 87),(R Z5050 u112 112),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2079,Z6042,Z2079,Z2079⟩,⟨(R u60 Z2962 60),Z7225,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4450 u90 90) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5172 u78 78),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 Z2309 45),Z6528,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3261,Z7442,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,Z7636,(R u65 Z68 65)⟩,⟨(R u87 Z968 87),Z4776,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1781,(R Z5454 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6857,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3817,Z7759,Z263⟩,⟨Z1098,Z4931,Z1098,Z1098⟩,⟨Z1985,Z5742,Z1985,Z1985⟩,⟨(R Z2781 u120 120),Z6999,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z392,(R (R Z4138 u78 78) u90 90),Z392,Z392⟩,⟨(R u87 Z1228 87),(R (R Z5078 u78 78) u96 96),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2176,Z6186,Z2176,Z2176⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),Z7251,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z606,Z4546,Z606,Z606⟩,⟨(R Z1487 u30 30),Z5216,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2328 109),(R Z6669 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z7477,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R Z7666 u64 64),Z141⟩,⟨Z1002,(R Z4832 u90 90),Z1002,Z1002⟩,⟨Z1856,Z5498,Z1856,Z1856⟩,⟨Z2626,Z6904,Z2626,Z2626⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z7832 u64 64),(R Z294 u78 78)⟩,⟨(R u94 Z1132 94),Z4964,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2022,(R Z5777 u96 96),Z2022,Z2022⟩,⟨(R Z2834 u120 120),Z7071,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z459,(R Z4188 u78 78),Z459,Z459⟩,⟨Z1309,(R Z5101 u78 78),Z1309,Z1309⟩,⟨(R (R u43 Z2225 43) u59 59),Z6342,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u109 Z3143 109),Z7399,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4588 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),Z5266,(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6730 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3385,Z7506,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7574,(R u65 Z20 65)⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),Z4689,(R (R (R u80 Z828 80) u96 96) u112 112),(R (R (R u80 Z828 80) u96 96) u112 112)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5305 u112 112),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u113 Z2508 113),Z6789,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3683,Z7691,Z185⟩,⟨Z1029,Z4882,Z1029,Z1029⟩,⟨Z1890,(R Z5626 u90 90),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6949,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4012 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1184 87),(R Z5020 u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u56 Z2059 56),Z5842,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2934 113),Z7191,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4364,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R (R Z5152 u78 78) u96 96) u112 112),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6466,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3211,Z7428,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z7618,(R u1 Z40 1)⟩,⟨Z908,(R Z4757 u78 78),Z908,Z908⟩,⟨Z1755,Z5391,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7732 u64 64),(R u65 Z232 65)⟩,⟨(R Z1064 u23 23),(R (R Z4911 u78 78) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1967,(R Z5715 u96 96),Z1967,Z1967⟩,⟨(R u56 Z2748 56),Z6978,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z380,(R Z4084 u96 96),Z380,Z380⟩,⟨(R u87 Z1200 87),(R (R Z5060 u78 78) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2097 u112 112),Z6062,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2989,Z7231,Z2989,Z2989⟩⟩,⟨⟨(R Z588 u16 16),(R Z4466 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1428 60),(R (R Z5178 u78 78) u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2313 109),Z6550,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7447,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3570,(R Z7642 u64 64),Z87⟩,⟨Z990,Z4784,Z990,Z990⟩,⟨(R u43 Z1801 43),(R Z5466 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,Z3830,Z7764,Z269⟩,⟨Z1105,Z4941,Z1105,Z1105⟩,⟨Z1990,(R Z5755 u96 96),Z1990,Z1990⟩,⟨Z2785,(R Z7021 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4150 u78 78) u96 96),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z5083 u78 78) u112 112),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2199,(R Z6230 u64 64),Z2199,Z2199⟩,⟨Z3105,(R Z7256 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z610 80),(R Z4560 u96 96),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R Z1491 u30 30),(R (R Z5237 u90 90) u96 96),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2332 45),Z6696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z7483,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z160,Z3618,Z7673,Z160⟩,⟨Z1006,(R Z4849 u96 96),Z1006,Z1006⟩,⟨Z1864,(R (R Z5598 u90 90) u96 96),Z1864,Z1864⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6913,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3876,Z7837,(R Z299 u78 78)⟩,⟨(R u94 Z1136 94),(R Z4985 u90 90),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2038,(R Z5788 u96 96),Z2038,Z2038⟩,⟨(R u56 Z2846 56),Z7097,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z469,(R Z4216 u96 96),Z469,Z469⟩,⟨Z1316,(R (R Z5119 u78 78) u90 90),Z1316,Z1316⟩,⟨(R u107 Z2229 107),Z6350,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),Z7406,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4604 u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1572,(R Z5270 u96 96),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6742,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3397,(R Z7511 u64 64),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7584,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4706 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5317 u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z6796,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z189,Z3710,(R Z7696 u64 64),Z189⟩,⟨Z1033,Z4888,Z1033,Z1033⟩,⟨(R u109 Z1924 109),(R (R Z5633 u90 90) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),Z6960,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z4044,Z356,Z356⟩,⟨(R u87 Z1188 87),(R Z5031 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2063 56),Z5862,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u60 Z2947 60),Z7200,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4428 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1414 27),(R Z5158 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2270 107),Z6493,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3237 u59 59),(R Z7433 u64 64),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z7625,(R u1 Z44 1)⟩,⟨(R Z930 u90 90),(R Z4761 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1770,(R Z5410 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6829,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3765,Z7750,Z244⟩,⟨(R u87 Z1070 87),(R Z4915 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1973,Z5724,Z1973,Z1973⟩,⟨Z2759,Z6988,Z2759,Z2759⟩⟩,⟨⟨(R u80 Z384 80),(R Z4104 u112 112),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1215,(R Z5065 u78 78),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6094,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7236,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z593,Z4520,Z593,Z593⟩,⟨(R u60 Z1433 60),(R Z5192 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2317 109),Z6564,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,Z7451,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,Z7647,(R u1 Z101 1)⟩,⟨Z994,(R Z4800 u90 90),Z994,Z994⟩,⟨(R u107 Z1819 107),(R Z5472 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z6873 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,Z3854,(R Z7807 u64 64),Z273⟩,⟨Z1114,(R Z4953 u90 90),Z1114,Z1114⟩,⟨Z1994,(R Z5762 u96 96),Z1994,Z1994⟩,⟨(R u56 Z2793 56),Z7027,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z402,(R Z4164 u78 78),Z402,Z402⟩,⟨(R u27 Z1267 27),(R Z5091 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2203,Z6302,Z2203,Z2203⟩,⟨(R u45 Z3115 45),Z7279,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4566 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 Z1497 94),(R (R Z5242 u90 90) u112 112),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2337 45),(R Z6710 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z7487 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z165,Z3633,(R Z7677 u64 64),Z165⟩,⟨Z1016,Z4857,Z1016,Z1016⟩,⟨Z1875,(R Z5602 u90 90),Z1875,Z1875⟩,⟨(R u56 Z2647 56),Z6933,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z321 u23 23),Z3881,(R Z7842 u64 64),(R Z321 u23 23)⟩,⟨Z1140,Z5003,Z1140,Z1140⟩,⟨Z2047,Z5796,Z2047,Z2047⟩,⟨(R u56 Z2853 56),Z7126,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z475,(R Z4234 u112 112),Z475,Z475⟩,⟨Z1323,(R (R Z5125 u78 78) u90 90),Z1323,Z1323⟩,⟨(R u107 Z2234 107),Z6418,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7412,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4626,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1578 27),(R Z5276 u96 96),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6753,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3417,Z7526,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z7560 u64 64),(R u1 Z4 1)⟩,⟨(R u80 Z755 80),(R Z4656 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1588,(R Z5287 u112 112),Z1588,Z1588⟩,⟨(R u49 Z2495 49),Z6779,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z175,Z3654,Z7682,Z175⟩,⟨Z1022,(R (R Z4863 u96 96) u112 112),Z1022,Z1022⟩,⟨Z1882,(R (R Z5609 u90 90) u96 96),Z1882,Z1882⟩,⟨(R (R Z2676 u120 120) u124 124),Z6941,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z334 87),Z3886,(R Z7848 u64 64),(R u87 Z334 87)⟩,⟨(R u87 Z1177 87),Z5011,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u56 Z2052 56),(R Z5823 u112 112),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7161,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z485,(R Z4332 u96 96),Z485,Z485⟩,⟨(R Z1333 u30 30),(R Z5142 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u94 Z3197 94),Z7419,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7593,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4740,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5368 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),Z6808,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,Z7723,(R u1 Z195 1)⟩,⟨Z1038,(R Z4897 u112 112),Z1038,Z1038⟩,⟨Z1943,(R (R Z5646 u90 90) u112 112),Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z6968,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z365,Z4063,Z365,Z365⟩,⟨(R u87 Z1193 87),Z5045,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2068 56),Z6006,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z2959 60),Z7216,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4436 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1419 27),(R Z5166 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2301 45),Z6518,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3246,Z7439,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7631 u64 64),(R u65 Z65 65)⟩,⟨Z936,Z4773,Z936,Z936⟩,⟨Z1778,(R (R Z5438 u90 90) u112 112),Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z6844,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z258,Z3810,Z7756,Z258⟩,⟨Z1093,Z4926,Z1093,Z1093⟩,⟨Z1982,Z5736,Z1982,Z1982⟩,⟨Z2778,Z6996,Z2778,Z2778⟩⟩,⟨⟨Z389,(R Z4123 u78 78),Z389,Z389⟩,⟨(R u56 Z1220 56),(R Z5072 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6176,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7246,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u80 Z603 80),Z4532,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R Z5212 u96 96),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u109 Z2325 109),Z6646,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3322,(R Z7473 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,Z7661,(R u65 Z128 65)⟩,⟨Z999,Z4811,Z999,Z999⟩,⟨Z1849,(R Z5483 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6891,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z3863,(R Z7826 u64 64),Z286⟩,⟨(R u94 Z1129 94),Z4959,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2018,(R (R Z5769 u96 96) u112 112),Z2018,Z2018⟩,⟨(R u87 Z2831 87),(R Z7035 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4182 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5096 u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2214 43),Z6312,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3137 109),(R Z7289 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4582 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,Z5261,Z1518,Z1518⟩,⟨(R u109 Z2363 109),Z6721,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3378,(R Z7500 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3454,Z7568,(R u1 Z14 1)⟩,⟨(R (R u80 (R Z825 u78 78) 80) u112 112),(R Z4675 u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112)⟩,⟨(R u87 Z1613 87),Z5296,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),Z6783,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3677,(R Z7687 u64 64),Z180⟩,⟨Z1026,(R Z4871 u112 112),Z1026,Z1026⟩,⟨Z1887,(R (R Z5615 u90 90) u96 96),Z1887,Z1887⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6945 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z341,Z3992,(R Z7852 u64 64),Z341⟩,⟨(R u87 Z1181 87),(R Z5015 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,(R Z5831 u112 112),Z2056,Z2056⟩,⟨(R u113 Z2921 113),(R Z7172 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4340,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1371 27),(R (R Z5149 u78 78) u96 96),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6450,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u94 Z3203 94),Z7423,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7612,(R u1 Z37 1)⟩,⟨Z905,(R Z4752 u78 78),Z905,Z905⟩,⟨Z1731,(R Z5381 u96 96),Z1731,Z1731⟩,⟨Z2522,Z6818,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z7729 u64 64),(R u65 Z225 65)⟩,⟨Z1042,(R Z4906 u78 78),Z1042,Z1042⟩,⟨Z1962,(R Z5710 u96 96),Z1962,Z1962⟩,⟨(R u56 Z2737 56),Z6972,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4081 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1197 87),Z5056,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2082,Z6044,Z2082,Z2082⟩,⟨Z2965,(R Z7226 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z565,(R (R Z4451 u90 90) u112 112),Z565,Z565⟩,⟨Z1424,(R (R Z5173 u78 78) u112 112),Z1424,Z1424⟩,⟨(R u45 Z2310 45),(R Z6530 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3262,(R Z7443 u64 64),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7638,(R u65 Z69 65)⟩,⟨(R u87 Z969 87),Z4777,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1782,Z5462,Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z6862 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z265,Z3823,Z7761,Z265⟩,⟨Z1099,(R Z4932 u112 112),Z1099,Z1099⟩,⟨Z1986,(R Z5745 u112 112),Z1986,Z1986⟩,⟨(R Z2782 u120 120),(R Z7000 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4140 u78 78) u90 90),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u87 Z1230 87),(R Z5080 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2177,Z6194,Z2177,Z2177⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),Z7252,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z607,Z4548,Z607,Z607⟩,⟨(R Z1488 u30 30),(R Z5217 u112 112),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2329,Z6678,Z2329,Z2329⟩,⟨Z3326,(R Z7478 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z150,Z3615,Z7669,Z150⟩,⟨Z1003,(R (R Z4833 u90 90) u112 112),Z1003,Z1003⟩,⟨Z1858,(R Z5501 u112 112),Z1858,Z1858⟩,⟨Z2628,Z6905,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u78 78),Z3873,Z7833,(R Z295 u78 78)⟩,⟨Z1133,Z4965,Z1133,Z1133⟩,⟨Z2023,(R Z5778 u96 96),Z2023,Z2023⟩,⟨(R u56 Z2841 56),Z7072,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z460,Z4192,Z460,Z460⟩,⟨Z1310,(R (R Z5116 u78 78) u90 90),Z1310,Z1310⟩,⟨(R u107 Z2226 107),Z6344,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),Z7400,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4592,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),Z5267,(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6731,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3388,Z7507,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7576,(R u65 Z21 65)⟩,⟨(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),Z4691,(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112)⟩,⟨Z1630,(R Z5306 u112 112),Z1630,Z1630⟩,⟨(R u113 Z2509 113),Z6791,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z186,Z3684,Z7692,Z186⟩,⟨Z1030,Z4883,Z1030,Z1030⟩,⟨(R u45 Z1892 45),(R (R Z5627 u90 90) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6955,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z348,Z4016,Z348,Z348⟩,⟨(R u87 Z1185 87),Z5021,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2060,(R Z5846 u112 112),Z2060,Z2060⟩,⟨(R u113 Z2937 113),Z7192,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4366,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z5155 u78 78) u96 96),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u43 Z2249 43),Z6486,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7429,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,Z7619,(R u1 Z41 1)⟩,⟨Z921,(R (R Z4758 u78 78) u96 96),Z921,Z921⟩,⟨Z1756,(R Z5392 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6825,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7742,(R u65 Z233 65)⟩,⟨(R Z1065 u23 23),(R Z4912 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1969,(R Z5716 u96 96),Z1969,Z1969⟩,⟨(R u56 Z2749 56),Z6980,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u80 Z381 80),Z4088,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1201,(R Z5062 u78 78),Z1201,Z1201⟩,⟨(R (R Z2099 u112 112) u120 120),Z6074,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R Z2993 u124 124),Z7232,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4467 u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),(R Z5181 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),Z6554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7448,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7644,(R u1 Z89 1)⟩,⟨Z991,(R Z4789 u96 96),Z991,Z991⟩,⟨(R u43 Z1802 43),(R Z5467 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),Z6870,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3831,(R Z7765 u64 64),Z270⟩,⟨Z1107,(R Z4942 u96 96),Z1107,Z1107⟩,⟨Z1991,(R (R Z5756 u96 96) u112 112),Z1991,Z1991⟩,⟨(R Z2786 u120 120),Z7022,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4152 u78 78) u96 96),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1254,(R Z5086 u78 78),Z1254,Z1254⟩,⟨Z2200,(R Z6232 u64 64),Z2200,Z2200⟩,⟨(R u45 Z3108 45),(R Z7271 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z615,(R Z4562 u96 96),Z615,Z615⟩,⟨(R u94 Z1493 94),(R Z5238 u90 90),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2333 45),(R Z6697 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,Z7484,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,Z3619,Z7674,Z162⟩,⟨Z1007,Z4850,Z1007,Z1007⟩,⟨Z1866,(R Z5599 u90 90),Z1866,Z1866⟩,⟨(R u60 Z2642 60),Z6915,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z300,Z3878,Z7838,Z300⟩,⟨Z1137,(R (R Z4986 u90 90) u112 112),Z1137,Z1137⟩,⟨Z2043,Z5789,Z2043,Z2043⟩,⟨(R u56 Z2847 56),Z7113,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z470,Z4220,Z470,Z470⟩,⟨Z1317,(R (R Z5120 u78 78) u90 90),Z1317,Z1317⟩,⟨(R u107 Z2230 107),Z6402,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3158,Z7407,Z3158,Z3158⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4616,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u27 Z1573 27),(R Z5271 u96 96),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6747 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3399,Z7512,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7586,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4708 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5322 u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z190,Z3713,(R Z7711 u64 64),Z190⟩,⟨Z1034,(R Z4889 u112 112),Z1034,Z1034⟩,⟨(R u109 Z1925 109),(R (R Z5638 u90 90) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),Z6961,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z4048,Z357,Z357⟩,⟨(R u87 Z1189 87),Z5034,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2064,(R Z5868 u112 112),Z2064,Z2064⟩,⟨(R u60 Z2949 60),(R Z7201 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4429 u90 90) u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1415 27),(R Z5159 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2272 107),Z6494,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3238,Z7434,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R Z7626 u64 64),(R u1 Z45 1)⟩,⟨(R Z931 u90 90),(R Z4762 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1771,(R Z5432 u90 90),Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6833,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3767,Z7752,Z247⟩,⟨(R u87 Z1072 87),(R (R Z4916 u78 78) u112 112),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1975,Z5726,Z1975,Z1975⟩,⟨Z2768,Z6990,Z2768,Z2768⟩⟩,⟨⟨Z385,Z4116,Z385,Z385⟩,⟨(R u56 Z1216 56),(R Z5066 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6098 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2997 u90 90),(R Z7237 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z594,Z4524,Z594,Z594⟩,⟨(R (R (R Z1460 u90 90) u91 91) u96 96),Z5193,(R (R (R Z1460 u90 90) u91 91) u96 96),(R (R (R Z1460 u90 90) u91 91) u96 96)⟩,⟨(R u109 Z2319 109),(R Z6566 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R Z7452 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,Z7648,(R u65 Z115 65)⟩,⟨Z995,(R Z4803 u96 96),Z995,Z995⟩,⟨(R u107 Z1828 107),Z5473,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z6877 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3858,(R Z7817 u64 64),Z276⟩,⟨(R u94 Z1123 94),Z4955,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1995,(R (R Z5763 u96 96) u112 112),Z1995,Z1995⟩,⟨(R u56 Z2795 56),(R Z7030 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z406,(R Z4166 u78 78),Z406,Z406⟩,⟨Z1279,(R (R Z5092 u78 78) u96 96),Z1279,Z1279⟩,⟨Z2204,Z6304,Z2204,Z2204⟩,⟨(R u45 Z3117 45),Z7281,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4567 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u94 Z1498 94),(R Z5245 u90 90),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2338 45),(R Z6712 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R Z7488 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z166,Z3635,Z7678,Z166⟩,⟨Z1017,(R Z4859 u96 96),Z1017,Z1017⟩,⟨Z1876,(R (R Z5603 u90 90) u112 112),Z1876,Z1876⟩,⟨(R u60 Z2648 60),Z6934,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z323 u23 23),Z3882,Z7843,(R Z323 u23 23)⟩,⟨(R u94 Z1141 94),Z5004,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2048,(R Z5797 u112 112),Z2048,Z2048⟩,⟨(R u56 Z2856 56),(R Z7127 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z477,(R Z4236 u112 112),Z477,Z477⟩,⟨Z1327,(R (R Z5126 u78 78) u90 90),Z1327,Z1327⟩,⟨(R u107 Z2237 107),Z6422,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7413,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4628,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 Z1579 27),Z5278,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6754,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3418,Z7527,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R Z7563 u64 64),(R u1 Z8 1)⟩,⟨(R u80 Z758 80),Z4668,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1591 27),Z5291,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2497 49),Z6780,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z176,Z3671,Z7683,Z176⟩,⟨Z1023,(R Z4866 u96 96),Z1023,Z1023⟩,⟨Z1884,(R (R Z5610 u90 90) u96 96),Z1884,Z1884⟩,⟨(R Z2677 u120 120),Z6942,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z335,Z3930,Z7849,Z335⟩,⟨(R u87 Z1178 87),(R Z5012 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2053,Z5826,Z2053,Z2053⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7162 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z489,Z4337,Z489,Z489⟩,⟨(R u27 Z1361 27),(R (R Z5143 u78 78) u112 112),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R u94 Z3199 94),Z7420,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7594,(R u65 Z34 65)⟩,⟨Z883,(R Z4741 u96 96),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5373 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R Z7726 u64 64),(R u1 Z200 1)⟩,⟨Z1039,Z4903,Z1039,Z1039⟩,⟨Z1955,(R Z5652 u90 90),Z1955,Z1955⟩,⟨(R u113 Z2726 113),Z6969,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z366,Z4064,Z366,Z366⟩,⟨(R u87 Z1194 87),Z5046,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2069 56),Z6008,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 Z2960 60),Z7217,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4444 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z5167 u78 78) u112 112),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2306 45),Z6520,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3258,Z7440,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R Z7632 u64 64),(R u65 Z66 65)⟩,⟨(R u27 Z956 27),(R Z4774 u96 96),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1779,(R Z5441 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6846,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z3813,Z7757,Z261⟩,⟨Z1095,(R Z4927 u96 96),Z1095,Z1095⟩,⟨Z1983,(R Z5738 u112 112),Z1983,Z1983⟩,⟨Z2779,Z6997,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z390 80),(R Z4124 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u56 Z1221 56),(R Z5073 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2155,Z6178,Z2155,Z2155⟩,⟨(R u60 Z3067 60),(R Z7247 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4534 u112 112),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1466,Z5213,Z1466,Z1466⟩,⟨(R u109 Z2326 109),(R Z6650 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,Z7474,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3608,Z7663,(R u65 Z130 65)⟩,⟨Z1000,(R Z4827 u90 90),Z1000,Z1000⟩,⟨Z1850,(R Z5489 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z6900 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z289,Z3864,Z7828,Z289⟩,⟨(R u94 Z1130 94),Z4960,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2020,(R Z5772 u96 96),Z2020,Z2020⟩,⟨(R u87 Z2832 87),(R Z7036 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4184 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1305 u90 90),(R (R Z5097 u78 78) u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2216 43),Z6334,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3139 109),(R Z7292 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4584 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1554 94),Z5262,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6725,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3380,Z7501,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z7571,(R u1 Z18 1)⟩,⟨(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R Z4676 u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112)⟩,⟨Z1614,(R Z5298 u112 112),Z1614,Z1614⟩,⟨(R u113 Z2506 113),Z6787,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3679,Z7689,Z181⟩,⟨Z1027,Z4876,Z1027,Z1027⟩,⟨Z1888,(R (R Z5616 u90 90) u96 96),Z1888,Z1888⟩,⟨Z2681,Z6946,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z343 87),Z4006,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1182 87),(R (R Z5016 u96 96) u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u56 Z2057 56),(R Z5838 u112 112),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2924 113),Z7189,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4348,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u27 Z1372 27),(R (R Z5150 u78 78) u96 96),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2246 43),Z6454,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u94 Z3204 94),Z7424,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7614,(R u1 Z38 1)⟩,⟨Z906,(R Z4753 u78 78),Z906,Z906⟩,⟨Z1742,Z5384,Z1742,Z1742⟩,⟨(R u49 Z2523 49),Z6819,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7730,(R u65 Z226 65)⟩,⟨Z1062,(R (R Z4908 u78 78) u90 90),Z1062,Z1062⟩,⟨Z1964,(R Z5711 u96 96),Z1964,Z1964⟩,⟨Z2742,Z6975,Z2742,Z2742⟩⟩,⟨⟨(R Z377 u16 16),(R Z4082 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1198 87),(R Z5057 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2088,Z6050,Z2088,Z2088⟩,⟨Z2971,Z7227,Z2971,Z2971⟩⟩,⟨⟨Z579,(R (R Z4452 u90 90) u112 112),Z579,Z579⟩,⟨Z1425,(R Z5176 u78 78),Z1425,Z1425⟩,⟨(R u45 Z2311 45),(R Z6532 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3263,Z7445,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7639,(R u65 Z70 65)⟩,⟨(R Z986 u91 91),Z4778,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1784,(R Z5464 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6863,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3828,(R Z7762 u64 64),Z267⟩,⟨Z1101,Z4937,Z1101,Z1101⟩,⟨Z1988,(R Z5746 u112 112),Z1988,Z1988⟩,⟨(R Z2783 u120 120),(R Z7015 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4146 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u87 Z1233 87),(R Z5081 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2178,Z6206,Z2178,Z2178⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7253,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u80 Z608 80),Z4550,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1489 u30 30),Z5220,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2330 45),(R Z6686 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z7479,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z156,Z3616,Z7671,Z156⟩,⟨Z1004,(R Z4836 u90 90),Z1004,Z1004⟩,⟨Z1859,(R Z5502 u112 112),Z1859,Z1859⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6906,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z297 u78 78),Z3874,Z7834,(R Z297 u78 78)⟩,⟨Z1134,(R (R Z4981 u90 90) u96 96),Z1134,Z1134⟩,⟨Z2025,(R (R Z5781 u96 96) u112 112),Z2025,Z2025⟩,⟨(R u56 Z2843 56),Z7080,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z465,Z4210,Z465,Z465⟩,⟨Z1311,(R (R (R Z5117 u78 78) u90 90) u96 96),Z1311,Z1311⟩,⟨(R u107 Z2227 107),(R Z6346 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),Z7401,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4596,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),(R Z5268 u96 96),(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6733,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3392,Z7508,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7577 u64 64),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5312,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2510 113),(R Z6792 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z187,Z3686,Z7693,Z187⟩,⟨Z1031,(R Z4884 u112 112),Z1031,Z1031⟩,⟨(R u45 Z1904 45),(R Z5631 u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),(R Z6958 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,⟨(R u87 Z1186 87),(R Z5024 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2061 56),(R Z5855 u112 112),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2942,Z7196,Z2942,Z2942⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z5156 u78 78) u96 96),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6490 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7430,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R Z7622 u64 64),(R u1 Z42 1)⟩,⟨Z922,(R Z4759 u78 78),Z922,Z922⟩,⟨Z1768,(R Z5398 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2527 49),Z6827,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z7746,(R u65 Z237 65)⟩,⟨Z1067,(R Z4913 u78 78),Z1067,Z1067⟩,⟨Z1970,Z5719,Z1970,Z1970⟩,⟨(R u56 Z2750 56),(R Z6981 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z382,Z4092,Z382,Z382⟩,⟨Z1212,(R (R Z5063 u78 78) u96 96),Z1212,Z1212⟩,⟨(R (R Z2100 u112 112) u120 120),Z6078,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R (R Z2994 u90 90) u124 124),Z7233,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4514 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z5185 u78 78) u112 112),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),Z6556,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7449,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,Z7645,(R u1 Z91 1)⟩,⟨Z992,Z4792,Z992,Z992⟩,⟨(R u43 Z1804 43),(R (R Z5468 u96 96) u112 112),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2574,Z6871,Z2574,Z2574⟩⟩,⟨⟨Z271,Z3842,(R Z7767 u64 64),Z271⟩,⟨Z1108,Z4944,Z1108,Z1108⟩,⟨Z1992,(R Z5759 u96 96),Z1992,Z1992⟩,⟨Z2787,Z7023,Z2787,Z2787⟩⟩,⟨⟨Z398,(R Z4156 u78 78),Z398,Z398⟩,⟨(R u27 Z1255 27),(R Z5087 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2201,Z6298,Z2201,Z2201⟩,⟨(R u45 Z3111 45),Z7276,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z618,(R Z4564 u96 96),Z618,Z618⟩,⟨(R u94 Z1494 94),(R Z5239 u90 90),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2335 45),(R Z6698 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,(R Z7485 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z163,Z3620,Z7675,Z163⟩,⟨Z1008,Z4853,Z1008,Z1008⟩,⟨Z1869,(R Z5600 u90 90),Z1869,Z1869⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6916 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z305,Z3879,(R Z7839 u64 64),Z305⟩,⟨(R u94 Z1138 94),(R Z4990 u90 90),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2044,Z5790,Z2044,Z2044⟩,⟨(R u56 Z2850 56),(R Z7117 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z471,Z4228,Z471,Z471⟩,⟨Z1321,(R (R Z5121 u78 78) u90 90),Z1321,Z1321⟩,⟨(R u107 Z2232 107),Z6406,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7410 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨Z1575,(R (R Z5272 u96 96) u112 112),Z1575,Z1575⟩,⟨(R Z2456 u64 64),Z6749,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3412,Z7520,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7587 u64 64),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4730,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5342 u90 90) u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z191,Z3715,Z7716,Z191⟩,⟨Z1035,Z4892,Z1035,Z1035⟩,⟨(R u109 Z1930 109),(R Z5641 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),Z6964,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,(R Z4052 u78 78),Z359,Z359⟩,⟨(R u87 Z1190 87),Z5035,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2065 56),Z5978,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u60 Z2950 60),Z7203,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4430 u90 90) u96 96),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1416 27),(R (R Z5160 u78 78) u112 112),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2277 107),Z6496,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3239,Z7436,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,Z7627,(R u65 Z62 65)⟩,⟨Z932,(R (R Z4763 u78 78) u112 112),Z932,Z932⟩,⟨Z1772,(R (R Z5433 u90 90) u96 96),Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z6837,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z249,Z3769,(R Z7753 u64 64),Z249⟩,⟨Z1078,(R Z4919 u78 78),Z1078,Z1078⟩,⟨Z1976,(R Z5727 u112 112),Z1976,Z1976⟩,⟨Z2769,(R Z6991 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,⟨(R u56 Z1217 56),(R Z5067 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6100 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2998 u90 90) u124 124),Z7238,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u80 Z596 80),Z4528,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124),(R Z5198 u96 96),(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6568 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z7467 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7650,(R u65 Z116 65)⟩,⟨Z996,Z4805,Z996,Z996⟩,⟨Z1837,Z5475,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6879,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z3859,Z7818,Z277⟩,⟨(R u94 Z1126 94),(R Z4956 u96 96),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1996,(R Z5766 u96 96),Z1996,Z1996⟩,⟨Z2827,Z7031,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),(R Z4168 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,(R Z5093 u78 78),Z1299,Z1299⟩,⟨Z2205,Z6306,Z2205,Z2205⟩,⟨(R u45 Z3121 45),(R Z7282 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4568 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1499 94),(R Z5246 u90 90),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2339 45),Z6716,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3372,Z7489,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z167,Z3639,Z7679,Z167⟩,⟨Z1018,(R Z4860 u96 96),Z1018,Z1018⟩,⟨Z1877,(R Z5606 u90 90),Z1877,Z1877⟩,⟨Z2664,Z6935,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z329 87),Z3883,Z7844,(R u87 Z329 87)⟩,⟨Z1144,Z5006,Z1144,Z1144⟩,⟨Z2049,(R Z5802 u112 112),Z2049,Z2049⟩,⟨(R u56 Z2859 56),Z7131,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z478,(R Z4276 u96 96),Z478,Z478⟩,⟨(R Z1328 u30 30),(R (R Z5138 u78 78) u96 96),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2238 107),Z6426,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u94 Z3188 94),Z7416,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4632 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,Z5279,Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),Z6758,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3432,Z7529,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3451,(R Z7566 u64 64),(R u1 Z11 1)⟩,⟨Z776,(R Z4673 u112 112),Z776,Z776⟩,⟨(R Z1596 u23 23),Z5292,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u49 Z2499 49),Z6781,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z177,Z3672,(R Z7684 u64 64),Z177⟩,⟨Z1024,(R Z4867 u96 96),Z1024,Z1024⟩,⟨Z1885,(R (R Z5611 u90 90) u96 96),Z1885,Z1885⟩,⟨(R Z2678 u124 124),Z6943,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3970,(R Z7850 u64 64),(R u87 Z336 87)⟩,⟨(R u87 Z1179 87),(R Z5013 u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2054,Z5827,Z2054,Z2054⟩,⟨Z2893,(R Z7166 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z500,Z4338,Z500,Z500⟩,⟨(R u27 Z1362 27),(R Z5147 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2243 43),(R Z6446 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u94 Z3200 94),Z7421,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7595,Z35⟩,⟨Z894,(R Z4746 u112 112),Z894,Z894⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5376 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),Z6814,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,Z7727,(R u1 Z206 1)⟩,⟨Z1040,(R Z4904 u78 78),Z1040,Z1040⟩,⟨Z1956,(R Z5708 u96 96),Z1956,Z1956⟩,⟨Z2731,(R Z6970 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z369,(R Z4072 u90 90),Z369,Z369⟩,⟨(R u87 Z1195 87),(R Z5049 u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2076,Z6034,Z2076,Z2076⟩,⟨(R u60 Z2961 60),Z7223,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4448 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5171 u78 78),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2307 45),Z6526,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3260,Z7441,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,Z7633,(R u65 Z67 65)⟩,⟨(R Z959 u23 23),Z4775,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1780,(R Z5442 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z6847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z3816,(R Z7758 u64 64),Z262⟩,⟨Z1096,Z4930,Z1096,Z1096⟩,⟨Z1984,Z5741,Z1984,Z1984⟩,⟨Z2780,Z6998,Z2780,Z2780⟩⟩,⟨⟨Z391,(R Z4132 u78 78),Z391,Z391⟩,⟨(R Z1222 u23 23),(R Z5077 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2175,Z6182,Z2175,Z2175⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z7250,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z605,(R Z4536 u112 112),Z605,Z605⟩,⟨Z1484,Z5214,Z1484,Z1484⟩,⟨(R u109 Z2327 109),Z6658,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3324,Z7475,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z7664,Z139⟩,⟨Z1001,(R (R Z4828 u90 90) u96 96),Z1001,Z1001⟩,⟨Z1853,(R Z5494 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6902,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z3866,(R Z7829 u64 64),Z292⟩,⟨Z1131,(R Z4961 u112 112),Z1131,Z1131⟩,⟨Z2021,(R (R Z5774 u96 96) u112 112),Z2021,Z2021⟩,⟨(R u87 Z2833 87),(R Z7052 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z455,(R Z4186 u78 78),Z455,Z455⟩,⟨(R Z1306 u91 91),(R Z5100 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2223 43),Z6336,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3141 109),Z7398,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4586 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),(R Z5263 u112 112),(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6727,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3384,Z7502,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7573,(R u65 Z19 65)⟩,⟨(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),Z4688,(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112)⟩,⟨(R u87 Z1618 87),Z5301,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z184,Z3680,Z7690,Z184⟩,⟨Z1028,(R Z4878 u112 112),Z1028,Z1028⟩,⟨Z1889,(R (R Z5620 u90 90) u112 112),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z6947,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,(R Z4010 u96 96),Z344,Z344⟩,⟨(R u87 Z1183 87),(R Z5019 u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2058,Z5841,Z2058,Z2058⟩,⟨(R u113 Z2928 113),Z7190,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4352 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R u27 Z1382 27) u59 59),(R (R Z5151 u78 78) u96 96),(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u43 Z2247 43),Z6462,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3205,Z7427,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7617 u64 64),(R u1 Z39 1)⟩,⟨Z907,(R (R Z4755 u78 78) u90 90),Z907,Z907⟩,⟨Z1754,(R Z5385 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7731 u64 64),(R u65 Z227 65)⟩,⟨(R Z1063 u23 23),(R Z4910 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1965,(R (R Z5712 u96 96) u112 112),Z1965,Z1965⟩,⟨(R u56 Z2746 56),Z6977,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4083 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1199 87),(R Z5058 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6058,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2978,Z7228,Z2978,Z2978⟩⟩,⟨⟨(R Z586 u16 16),(R Z4464 u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5177 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),Z6542,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7446,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7641,(R u65 Z71 65)⟩,⟨Z989,(R Z4779 u112 112),Z989,Z989⟩,⟨(R u43 Z1789 43),(R Z5465 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z6868 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z3829,Z7763,Z268⟩,⟨Z1102,(R Z4939 u90 90),Z1102,Z1102⟩,⟨Z1989,(R Z5754 u96 96),Z1989,Z1989⟩,⟨(R Z2784 u120 120),Z7018,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z395,(R Z4148 u78 78),Z395,Z395⟩,⟨Z1239,(R Z5082 u78 78),Z1239,Z1239⟩,⟨Z2197,Z6218,Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z7255,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4556 u96 96),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1490 u30 30),(R Z5236 u90 90),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2331 45),Z6694,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R Z7482 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z159,Z3617,(R Z7672 u64 64),Z159⟩,⟨Z1005,(R Z4837 u90 90),Z1005,Z1005⟩,⟨Z1862,Z5508,Z1862,Z1862⟩,⟨(R u60 Z2636 60),Z6907,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R Z7836 u64 64),(R Z298 u78 78)⟩,⟨(R u94 Z1135 94),(R Z4982 u90 90),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2032,(R (R Z5782 u96 96) u112 112),Z2032,Z2032⟩,⟨(R u56 Z2844 56),(R Z7081 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z466,(R Z4214 u96 96),Z466,Z466⟩,⟨Z1315,(R (R Z5118 u78 78) u90 90),Z1315,Z1315⟩,⟨(R u107 Z2228 107),(R Z6348 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),Z7405,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4600,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R Z5269 u96 96),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6737,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3395,Z7510,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7578,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4704 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5314 u90 90),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z6794,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z188,Z3708,Z7695,Z188⟩,⟨Z1032,Z4887,Z1032,Z1032⟩,⟨(R u109 Z1918 109),(R Z5632 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),Z6959,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z354,(R Z4032 u112 112),Z354,Z354⟩,⟨(R u87 Z1187 87),Z5029,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(R Z5856 u112 112),Z2062,Z2062⟩,⟨Z2946,Z7198,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z516 43),(R Z4426 u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1413,(R Z5157 u78 78),Z1413,Z1413⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6492 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z3236 u59 59) u64 64),Z7432,(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,Z7623,(R u1 Z43 1)⟩,⟨Z925,(R Z4760 u78 78),Z925,Z925⟩,⟨Z1769,(R Z5403 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2528 49),(R Z6828 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R Z7747 u64 64),(R u65 Z239 65)⟩,⟨(R Z1068 u23 23),(R Z4914 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1972,(R Z5720 u112 112),Z1972,Z1972⟩,⟨Z2754,Z6982,Z2754,Z2754⟩⟩,⟨⟨Z383,(R Z4102 u112 112),Z383,Z383⟩,⟨(R u56 Z1214 56),(R Z5064 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6086,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R (R Z2995 u90 90) u124 124),Z7234,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4516 u96 96),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u60 Z1432 60),(R (R Z5186 u78 78) u112 112),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),Z6562,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7450,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7646,(R u1 Z100 1)⟩,⟨Z993,(R Z4794 u112 112),Z993,Z993⟩,⟨(R u107 Z1815 107),(R Z5471 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z6872,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z272,Z3847,(R Z7768 u64 64),Z272⟩,⟨Z1111,Z4946,Z1111,Z1111⟩,⟨Z1993,(R Z5761 u96 96),Z1993,Z1993⟩,⟨(R u56 Z2790 56),(R Z7026 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u80 Z399 80),(R Z4160 u78 78),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u27 Z1258 27),(R (R Z5089 u78 78) u90 90),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2202,Z6300,Z2202,Z2202⟩,⟨(R u45 Z3113 45),(R Z7277 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4565 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1495 94),(R Z5241 u90 90),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u45 Z2336 45),(R Z6700 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,Z7486,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z164,Z3632,Z7676,Z164⟩,⟨Z1009,(R Z4854 u112 112),Z1009,Z1009⟩,⟨Z1873,(R Z5601 u90 90),Z1873,Z1873⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6932,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z309,Z3880,(R Z7841 u64 64),Z309⟩,⟨(R u94 Z1139 94),(R Z5002 u96 96),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2046,(R Z5791 u112 112),Z2046,Z2046⟩,⟨(R u56 Z2852 56),Z7118,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z472,Z4232,Z472,Z472⟩,⟨Z1322,(R (R (R Z5122 u78 78) u90 90) u112 112),Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z6410,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7411,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4624,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,(R Z5275 u96 96),Z1576,Z1576⟩,⟨(R Z2457 u16 16),Z6752,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3415,Z7525,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z7590,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5347 u90 90) u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6805 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z192,Z3716,Z7721,Z192⟩,⟨Z1036,Z4893,Z1036,Z1036⟩,⟨(R u109 Z1931 109),(R Z5642 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),Z6966,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z4061,Z360,Z360⟩,⟨(R u87 Z1191 87),Z5036,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2066 56),Z5986,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u60 Z2957 60),Z7205,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4431 u90 90) u96 96),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5164 u78 78),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2299 45),Z6506,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3242,Z7437,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,Z7628,(R u65 Z63 65)⟩,⟨(R Z933 u90 90),(R Z4767 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1774,(R Z5435 u90 90),Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R Z6838 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3773,Z7754,Z251⟩,⟨(R u87 Z1082 87),(R Z4920 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1979,Z5730,Z1979,Z1979⟩,⟨Z2770,Z6994,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z387 80),(R Z4121 u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1218,(R (R Z5068 u78 78) u112 112),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6118,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3037 107),Z7242,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 Z597 80),Z4529,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124),(R Z5203 u112 112),(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1462 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2323 109),Z6630,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7470,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R Z7651 u64 64),(R u65 Z117 65)⟩,⟨Z997,Z4807,Z997,Z997⟩,⟨Z1841,(R Z5476 u112 112),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z6880 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3860,Z7819,Z283⟩,⟨Z1127,Z4957,Z1127,Z1127⟩,⟨Z2012,(R Z5767 u96 96),Z2012,Z2012⟩,⟨(R u87 Z2828 87),Z7032,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4170 u78 78) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1301 u90 90) u91 91),(R Z5094 u78 78),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2206,Z6308,Z2206,Z2206⟩,⟨(R u45 Z3125 45),(R Z7286 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4570 u96 96) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1500 94),(R Z5258 u96 96),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2360 109),Z6718,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3373,Z7491,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z173,Z3641,Z7680,Z173⟩,⟨Z1019,(R Z4861 u96 96),Z1019,Z1019⟩,⟨Z1879,(R Z5607 u90 90),Z1879,Z1879⟩,⟨Z2670,Z6936,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z332 87),Z3884,(R Z7845 u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1175 87),(R Z5007 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2050,(R Z5810 u112 112),Z2050,Z2050⟩,⟨(R (R u56 Z2861 56) u64 64),Z7135,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z483,Z4284,Z483,Z483⟩,⟨(R Z1329 u30 30),(R Z5139 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2239 107),Z6430,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u94 Z3191 94),Z7417,(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩,⟨⟨(R u80 Z752 80),Z4648,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1584 27),(R Z5280 u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u49 Z2490 49),Z6762,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R Z7530 u64 64),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33295 ok33295)
