import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s30956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 128104984289447) (lf 9298239960631389061144) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472097415308) (lf 801728703729385480) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091627) (lf 12617859114) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 900827138058944536) (lf 13490004101) (lf 13490004101)) (node (lf 16174686377) (lf 1144027563506122780) (lf 16174686377) (lf 16174686377)) (node (lf 1728663) (lf 90169349013516) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 15972810832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074117) (lf 14228414548) (lf 46730922074117) (lf 46730922074117)) (node (lf 855787295240175770) (lf 9372026945722454507560) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980386013) (lf 127553281785876) (lf 16980386013) (lf 16980386013)) (lf 13946306041455445950570)) (node (node (lf 105014166282391) (lf 10200776728) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 9298113881832055013440) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 6789149506826970382372) (lf 16040927463) (lf 16040927463)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034107016) (lf 11274616860) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092016033906830) (lf 6494001586253917896712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 8781505959779352690736) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 107215269134364) (lf 13624270987) (lf 13624270987)) (node (lf 12013838485) (lf 7822176178857304195102) (lf 12013838485) (lf 12013838485)) (node (lf 5973286937) (lf 103363488907276) (lf 5973286937) (lf 5973286937)) (lf 16980549875)) (node (node (lf 2080563219) (lf 16912449603) (lf 2080563219) (lf 2080563219)) (node (lf 17114341567) (lf 116561923440716) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 1062940782262845478) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104664527069)) (node (node (lf 15101075617) (lf 9297870665461944008728) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 8707664933691781955620) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 4228259883) (lf 16643981340) (lf 4228259883) (lf 4228259883)) (node (lf 1990867) (lf 1071960074534895624) (lf 1990867) (lf 1990867)) (node (lf 1144046262788374734) (lf 882809993186279486) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10671480971) (lf 138551552344092) (lf 10671480971) (lf 10671480971)) (node (lf 1098979476094877844) (lf 9150449838557864919070) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1007699) (lf 828750301896310798) (lf 1007699) (lf 1007699)) (lf 8523800691)) (node (node (lf 10330573028832560971784) (lf 1080971125838446656) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115557105825) (lf 139652204838996) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925351) (lf 96767761317936) (lf 1925351) (lf 1925351)) (lf 1148555360443547838)) (node (node (lf 92370185240710) (lf 138548666662936) (lf 92370185240710) (lf 92370185240710)) (node (lf 1663051) (lf 9372063005305799114848) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 846770199574429734) (lf 136904835899561) (lf 136904835899561)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 7449403407) (lf 1080973869248479260) (lf 7449403407) (lf 7449403407)) (node (lf 729111) (lf 828750301762093068) (lf 729111) (lf 729111)) (node (lf 13577312605488510795824) (lf 1071986466303623276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 792721504878035080) (lf 1008895937332641822) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 16711622809) (lf 131952670539816) (lf 16711622809) (lf 16711622809)) (node (lf 1663131) (lf 747685509006147604) (lf 1663131) (lf 1663131)) (lf 13872496542763149099064)) (node (node (lf 1302683) (lf 1117004870861127756) (lf 1302683) (lf 1302683)) (node (lf 46734412128261) (lf 9150485886046581620800) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 129754989854828) (lf 7852564549) (lf 7852564549)) (lf 3293449)) (node (node (lf 31339370061861) (lf 9371846792941266337816) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344237589254090412032012) (lf 14161412144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1071947978161913894) (lf 16040960235) (lf 16040960235)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 9372080980121890029592) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197523471) (lf 87970057682952) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 846777896827027504) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13490266249) (lf 954870333587488792) (lf 13490266249) (lf 13490266249)) (node (lf 168232929878050) (lf 1144030862041055260) (lf 168232929878050) (lf 168232929878050)) (node (lf 1630359) (lf 6789167508031340363788) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 130857722298476) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268876947) (lf 15033720928) (lf 10268876947) (lf 10268876947)) (node (lf 1126003272882405530) (lf 116561118134336) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1135030266232471756) (lf 828752502127525924) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 2072827)) (node (node (lf 8191210140627843104910) (lf 927825091356753944) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893181639) (lf 9371954901322555981888) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047)) (lf 3473693))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 3288686629) (lf 927833887449874460) (lf 3288686629) (lf 3288686629)) (node (lf 53331750412361) (lf 846770197561163784) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 107763951239216) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 112161125400604) (lf 1155085) (lf 1155085)) (node (lf 12685090965) (lf 113260301500446) (lf 12685090965) (lf 12685090965)) (node (lf 16711885013) (lf 1098981672567603212) (lf 16711885013) (lf 16711885013)) (lf 136905641205973)) (node (node (lf 10268893319) (lf 17046683715) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 138552156323916) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 801734202898137130) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548160517701820)) (node (node (lf 352291) (lf 7379454317788934766616) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 8855365009061525962828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487591464) (lf 882808892064038948) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227955))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 3288653839) (lf 918839882200645660) (lf 3288653839) (lf 3288653839)) (node (lf 102762974726248130400632900) (lf 9127460872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 12752224318) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892837519) (lf 10603487262) (lf 13892837519) (lf 13892837519)) (node (lf 35737953443865) (lf 8855392005370522796062) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007643) (lf 1098966279539032078) (lf 1007643) (lf 1007643)) (lf 17114800375)) (node (node (lf 7969822190145161576596) (lf 1135014321366990912) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 869299194305118368) (lf 139653010145376) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990891) (lf 11812470832) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 126455045701766) (lf 7600923333064909127704) (lf 126455045701766) (lf 126455045701766)) (node (lf 13758980235) (lf 14966423564) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 792724799251415078) (lf 132506789159081) (lf 132506789159081)) (lf 3260741))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 401449) (lf 927853678659469340) (lf 401449) (lf 401449)) (node (lf 778263) (lf 1044923083876270092) (lf 778263) (lf 778263)) (node (lf 132507192107185) (lf 16376103028) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96767761825928) (lf 1144021518340046878) (lf 96767761825928) (lf 96767761825928)) (node (lf 1116998273120665752) (lf 7527136365566029725736) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 6510321749) (lf 828750302298963988) (lf 6510321749) (lf 6510321749)) (lf 136904835801273)) (node (node (lf 10478164980977407000588) (lf 1008922877850550356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747322053) (lf 8855355995265201438784) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 13154648132) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 57728185999397) (lf 9298077831044803428376) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 1827004) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 792726998274670634) (lf 16846282987) (lf 16846282987)) (lf 3293521)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 918821190502694940) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 10738532360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 882808892869345328) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1006739467) (lf 1135014318682636312) (lf 1006739467) (lf 1006739467)) (node (lf 1990835) (lf 1117024657037197340) (lf 1990835) (lf 1990835)) (node (lf 6510288981) (lf 6789194529629104635916) (lf 6510288981) (lf 6510288981)) (lf 13724936103172250681444)) (node (node (lf 117108257235077) (lf 16107462768) (lf 117108257235077) (lf 117108257235077)) (node (lf 2072765) (lf 138551351017536) (lf 2072765) (lf 2072765)) (node (lf 778271) (lf 11007164452) (lf 778271) (lf 778271)) (lf 2056435)) (node (node (lf 106113677910169) (lf 1143997876691763224) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893165191) (lf 9298276011418640646208) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 846770199440212004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3195253) (lf 2483200005) (lf 2483200005)) (node (lf 7315218469) (lf 1144006672784883740) (lf 7315218469) (lf 7315218469)) (node (lf 62127843418185) (lf 792708306576998408) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 11811815472) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797112474035109892) (lf 116561319460892) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16443187349) (lf 136350046027806) (lf 16443187349) (lf 16443187349)) (node (lf 15101272217) (lf 9395896332) (lf 15101272217) (lf 15101272217)) (lf 16980549861)) (node (node (lf 1253401) (lf 918839888039215168) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 131955220676686) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 93469226434602) (lf 843877) (lf 843877)) (lf 69827243729007)) (node (node (lf 1400995) (lf 105563317338136) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 8855392031758801862734) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 1071960076413943844) (lf 132506789404841) (lf 132506789404841)) (lf 3211577))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 7449485327) (lf 1080969471201902620) (lf 7449485327) (lf 7449485327)) (node (lf 134704470204565) (lf 846754804666581004) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 13154877508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879440525) (lf 864780749256523806) (lf 11879440525) (lf 11879440525)) (node (lf 1405158271937216536) (lf 9371954882630858309662) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 2056413) (lf 846773496498749454) (lf 2056413) (lf 2056413)) (lf 1144050661371822310)) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 138555109113976) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 11946688562) (lf 1990819) (lf 1990819)) (lf 3293443)) (node (node (lf 22542605918217) (lf 9150449835259330035736) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 1728672) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 8560118003799113007142) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424585))) (node (node (node (lf 9740205152083657170948) (lf 878288798956634136) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7583703081) (lf 1117004865827602460) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038938879508502) (lf 10738565132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 129755526299716) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (node (lf 16845889725) (lf 8855301938875533361192) (lf 16845889725) (lf 16845889725)) (node (lf 6241820749) (lf 1098966279941685268) (lf 6241820749) (lf 6241820749)) (lf 9187586568371679461560)) (node (node (lf 1279072873654419468) (lf 1117015865977405536) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125907571875973) (lf 7822347334334842257472) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 134151156957264) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 57727649128457) (lf 9371873814539030609944) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 846753704886501384) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 846777896424374314) (lf 15772246187) (lf 15772246187)) (lf 3424597)))) (node (node (node (node (lf 1335435) (lf 3260771) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 1080950779503951900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978770998051014) (lf 846766899026231304) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063399366860) (lf 1071960077219250224) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10403029131) (lf 286748) (lf 10403029131) (lf 10403029131)) (node (lf 16443187379) (lf 1144050653250650140) (lf 16443187379) (lf 16443187379)) (node (lf 6510288969) (lf 8707664920497642422284) (lf 6510288969) (lf 6510288969)) (lf 139104933028083)) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 131954818023496) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 828753601639153702) (lf 1826975) (lf 1826975)) (lf 1711436586065756268)) (node (node (lf 123708011454623) (lf 7526983234382605828120) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259987013) (lf 8265060189303468556360) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 846773497975144484) (lf 66528037642313) (lf 66528037642313)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3211639) (lf 10000343173) (lf 10000343173)) (node (lf 7315267597) (lf 13825064988) (lf 7315267597) (lf 7315267597)) (node (lf 696403) (lf 101164197019656) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 129754184122416) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1171471) (lf 131954482479132) (lf 1171471) (lf 1171471)) (node (lf 16443023509) (lf 7527136360068471586846) (lf 16443023509) (lf 16443023509)) (node (lf 9150593986187708924056) (lf 720657313769357326) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 2023543)) (node (node (lf 10330573011789929414664) (lf 954870336271843392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691389105) (lf 123159530176596) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 11409817642) (lf 1925349) (lf 1925349)) (lf 14093884494345342271550)) (node (node (lf 11342749829) (lf 116558433779736) (lf 11342749829) (lf 11342749829)) (node (lf 1044945627757707400) (lf 9150593983432754987092) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803301) (lf 11006509092) (lf 136905372803301) (lf 136905372803301)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 7449600043) (lf 918844280247222300) (lf 7449600043) (lf 7449600043)) (node (lf 9002984002601856041108) (lf 747685508469276684) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 1540176) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805682313) (lf 918823944785068062) (lf 10805682313) (lf 10805682313)) (node (lf 12953526425) (lf 109962437656616) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 1062952875682791438) (lf 1728715) (lf 1728715)) (lf 13872496543863466164312)) (node (node (lf 2080595987) (lf 927853686511222860) (lf 2080595987) (lf 2080595987)) (node (lf 1663171) (lf 7600959383852160712768) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 12349341752) (lf 7047258181) (lf 7047258181)) (lf 3514795)) (node (node (lf 57727649128487) (lf 7822320290746845429784) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 14966620196) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 12617826342) (lf 7449976939) (lf 7449976939)) (lf 3457357))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583834161) (lf 1008919572671741980) (lf 7583834161) (lf 7583834161)) (node (lf 2023641) (lf 6789140486433576091660) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 1071984262045827152) (lf 7852679219) (lf 7852679219))) (node (node (lf 46730922074131) (lf 13423370312) (lf 46730922074131) (lf 46730922074131)) (node (lf 16845889715) (lf 8855364989270316662824) (lf 16845889715) (lf 16845889715)) (node (lf 6241755165) (lf 855787293226024980) (lf 6241755165) (lf 6241755165)) (lf 8523849851)) (node (node (lf 10551960982613777399822) (lf 1135043458626453624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 9298086860234290741312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 15839002732) (lf 15369543845) (lf 15369543845)) (lf 3408153)) (node (node (lf 92919941079177) (lf 9371900836136794882072) (lf 92919941079177) (lf 92919941079177)) (node (lf 990904631520952460) (lf 738678308946083848) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930637) (lf 103365502173226) (lf 68727060930637) (lf 68727060930637)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 128105521160359) (lf 9372026936926361485336) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 828750301493657608) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 104465013653546) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 92919001325701) (lf 918823944382414872) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174817457) (lf 1080980466318344220) (lf 16174817457) (lf 16174817457)) (node (lf 1827015) (lf 846767998806310924) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 8781713156148537688168) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004373065187498) (lf 109964048269376) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14832804045) (lf 747687708834709540) (lf 14832804045) (lf 14832804045)) (lf 17114833147)) (node (node (lf 105014166282383) (lf 864774695634042904) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302198343) (lf 9371900858127027437632) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 846768000416923684) (lf 16577798375) (lf 16577798375)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 864783491727163420) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 6789149491433807593480) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 104465416306736) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11476885643) (lf 109955994902556) (lf 11476885643) (lf 11476885643)) (node (lf 16443138213) (lf 105563719991326) (lf 16443138213) (lf 16443138213)) (node (lf 8120901657) (lf 1044938477039058956) (lf 8120901657) (lf 8120901657)) (lf 16443662549)) (node (node (lf 2080563207) (lf 16913031292) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117023) (lf 123158993305676) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348688) (lf 1098969579281874982) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1139548161054703836)) (node (node (lf 1008911880453079192) (lf 9371657641756916432920) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 8855392028460266979400) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 8560118002699601379364) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 3288686607) (lf 16912449564) (lf 3288686607) (lf 3288686607)) (node (lf 1728659) (lf 12617580552) (lf 1728659) (lf 1728659)) (node (lf 1144046262788341966) (lf 104466221760574) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13892706443) (lf 139646432731164) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675118133396) (lf 9298023791147809767454) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 679963) (lf 87970460336142) (lf 679963) (lf 679963)) (lf 8523800679)) (node (node (lf 101715094446217) (lf 1116998271643877440) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288670369) (lf 131956428636256) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990887) (lf 1044931881311469616) (lf 1990887) (lf 1990887)) (lf 1148555359906676926)) (node (node (lf 126455112851618) (lf 139648178307096) (lf 126455112851618) (lf 126455112851618)) (node (lf 5302231115) (lf 9372081019704308629600) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 93469628776486) (lf 128108474212521) (lf 128108474212521)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600015) (lf 1117002666804314140) (lf 7449600015) (lf 7449600015)) (node (lf 680007) (lf 103364831576076) (lf 680007) (lf 680007)) (node (lf 13577312605488242360368) (lf 1099008064067895404) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 87970460827784) (lf 1008913529518686238) (lf 87970460827784) (lf 87970460827784)) (node (lf 106115288604825) (lf 136350717116456) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 765699907515662356) (lf 2056347) (lf 2056347)) (lf 136905775456441)) (node (node (lf 1269907) (lf 1135019269370642508) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 9298059838636526469184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 134153036365940) (lf 7852564517) (lf 7852564517)) (lf 3326217)) (node (node (lf 26940786647049) (lf 7822338305145354944536) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 14966718512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 11140726822) (lf 16846266603) (lf 16846266603)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 10603446300) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 1044923083607834632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 8560118009296671146032) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 110512261243017) (lf 1008895936929988632) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378164161560985618) (lf 1080987063388209180) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2023575) (lf 846770197829599244) (lf 2023575) (lf 2023575)) (node (lf 68727597867109) (lf 134156257230956) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372394033306) (lf 123158187999296) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 794719) (lf 103365100175396) (lf 794719) (lf 794719)) (lf 17114816755)) (node (node (lf 8191210140627843072142) (lf 954846689523630104) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503794375) (lf 9150666030031676768320) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 6494019616045590200356) (lf 16040911015) (lf 16040911015)) (lf 3490077))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 3288686605) (lf 954855485616750620) (lf 3288686605) (lf 3288686605)) (node (lf 62127843434569) (lf 6789194527430081380360) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 1044931877553176624) (lf 8523735119) (lf 8523735119))) (node (node (lf 1946263563) (lf 112163272884252) (lf 1946263563) (lf 1946263563)) (node (lf 16443220153) (lf 116558836432926) (lf 16443220153) (lf 16443220153)) (node (lf 14564368537) (lf 12617613324) (lf 14564368537) (lf 14564368537)) (lf 16712114405)) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 35738356228145) (lf 139651667968076) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714764448) (lf 828755800662409258) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 9335178535360133824700)) (node (node (lf 417827) (lf 7527028270378879615000) (lf 417827) (lf 417827)) (node (lf 99135754527523827993837576) (lf 8855446073854818779212) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205353373736) (lf 103365099520036) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309875))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485351) (lf 927847081589604380) (lf 7449485351) (lf 7449485351)) (node (lf 102762089264516544363790356) (lf 129751499767816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 107764756643908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927828394254614662) (lf 10940039198) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023593) (lf 9150539910550412492830) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608356753915930) (lf 10738581518) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16712130791)) (node (node (lf 7969822186296669536392) (lf 1144021520621748288) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 869299194305052832) (lf 136355548954736) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925315) (lf 828760198708920370) (lf 1925315) (lf 1925315)) (lf 3187075)) (node (node (lf 1384489) (lf 7822284261949826400280) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 14966439950) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 8560081975002093977638) (lf 136904835670185) (lf 136904835670185)) (lf 3293509))) (node (node (node (lf 9740205152082650513412) (lf 89620398440472) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 532529) (lf 954875276826345500) (lf 532529) (lf 532529)) (node (lf 974919) (lf 1062937482385784844) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 130854635290686) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 96767761809544) (lf 864783498371137576) (lf 96767761809544) (lf 96767761809544)) (node (lf 12819341491) (lf 7600923341861002149928) (lf 12819341491) (lf 12819341491)) (node (lf 6510321741) (lf 103364831641620) (lf 6510321741) (lf 6510321741)) (lf 1121531563521933528)) (node (node (lf 1279072873654468628) (lf 1135023667417153620) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 112713432342661) (lf 9150503900445091135552) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 127554087092304) (lf 15638241477) (lf 15638241477)) (lf 3391763)) (node (node (lf 57727112224777) (lf 9371864807339775852568) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 14966833214) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 8707655929791062081578) (lf 16040943819) (lf 16040943819)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 128105521225897) (lf 927828389891653660) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644899552838074382) (lf 6125057697579801018376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218402152652) (lf 103365904826416) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2885787659) (lf 1144021517937393688) (lf 2885787659) (lf 2885787659)) (node (lf 12685090995) (lf 1135039055815114780) (lf 12685090995) (lf 12685090995)) (node (lf 5973385289) (lf 846773496364531724) (lf 5973385289) (lf 5973385289)) (lf 13724918087124272316500)) (node (node (lf 14295441557) (lf 16107044931) (lf 14295441557) (lf 14295441557)) (node (lf 16980123837) (lf 139650862661696) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 765703206855852070) (lf 1843423) (lf 1843423)) (lf 2056427)) (node (node (lf 123705863954585) (lf 86871619387416) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777927) (lf 9372062987713613070400) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 8707628904894762926116) (lf 1908841) (lf 1908841)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 7315218445) (lf 12885426204) (lf 7315218445) (lf 7315218445)) (node (lf 62128917192781) (lf 8560081958509419560968) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 8707908134668730171440) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13758472331) (lf 123156241842204) (lf 13758472331) (lf 13758472331)) (node (lf 12684927125) (lf 138549069316126) (lf 12684927125) (lf 12684927125)) (node (lf 16711885001) (lf 127552744914956) (lf 16711885001) (lf 16711885001)) (lf 16980549845)) (node (node (lf 31337759301641) (lf 918841539252813888) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223028272) (lf 136353267253326) (lf 175926223028272) (lf 175926223028272)) (node (lf 942183) (lf 1044928582776586282) (lf 942183) (lf 942183)) (lf 14093884496544902529118)) (node (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 8855446074954330406990) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 12617809956) (lf 136904835915977) (lf 136904835915977)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 4228210727) (lf 1116998268757737500) (lf 4228210727) (lf 4228210727)) (node (lf 9003002018649834406084) (lf 720657313635139596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 127555966140496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805698697) (lf 878307491057238046) (lf 10805698697) (lf 10805698697)) (node (lf 1405189058732695576) (lf 9298275992726942973982) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1810587) (lf 792711605111881742) (lf 1810587) (lf 1810587)) (lf 2039929)) (node (node (lf 2080612379) (lf 1008916280780783688) (lf 2080612379) (lf 2080612379)) (node (lf 581699) (lf 139654620758136) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 103366442352696) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 57727112241189) (lf 9298023787849274884120) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1826976) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 101166210285606) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457353))) (node (node (node (lf 10268778631) (lf 10200834072) (lf 10268778631) (lf 10268778631)) (node (lf 7583834161) (lf 1135019264605519900) (lf 7583834161) (lf 7583834161)) (node (lf 1777875) (lf 6272631652368769122316) (lf 1777875) (lf 1777875)) (node (lf 132507124990128) (lf 130855037943876) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685041835) (lf 9371810772940340330536) (lf 12685041835) (lf 12685041835)) (node (lf 8389369941) (lf 10738630676) (lf 8389369941) (lf 8389369941)) (lf 1121531562716496056)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 8265069192104676802624) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1310800) (lf 15906676901) (lf 15906676901)) (lf 3293461)) (node (node (lf 57728185999369) (lf 8265096191712208519192) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 7231754255613330292744) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 8707691958588081111082) (lf 1941613) (lf 1941613)) (lf 3473749)))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 8560081976655523119240) (lf 1116979577059786780) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 999912930287337614) (lf 7231862342004387381256) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 1098981674983522352) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 1335324) (lf 11476770955) (lf 11476770955)) (node (lf 12685041829) (lf 1144052852273938460) (lf 12685041829) (lf 12685041829)) (node (lf 8120967257) (lf 846777894411108364) (lf 8120967257) (lf 8120967257)) (lf 136905641320661)) (node (node (lf 1677910035) (lf 16643981379) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956063) (lf 136352864600136) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 103365234393126) (lf 1843297) (lf 1843297)) (lf 1711436586065756252)) (node (node (lf 12953329817) (lf 8264852997332330070040) (lf 12953329817) (lf 12953329817)) (node (lf 40136939708425) (lf 8855355999663247949896) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 8560081973902582349860) (lf 66528037642281) (lf 66528037642281)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 7315169293) (lf 14227767324) (lf 7315169293) (lf 7315169293)) (node (lf 679955) (lf 882808890184990728) (lf 679955) (lf 679955)) (node (lf 9372026984762366017742) (lf 130853695766576) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080497675) (lf 136350381572124) (lf 2080497675) (lf 2080497675)) (node (lf 846777896962130068) (lf 7600923336363444011038) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 761931) (lf 747685508603494414) (lf 761931) (lf 761931)) (lf 8121147507)) (node (node (lf 10330573028832560988180) (lf 1008911880586788928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691389089) (lf 131955623329876) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990885) (lf 801737501433020464) (lf 1990885) (lf 1990885)) (lf 115457101795695841518534718)) (node (node (lf 1026913085091496068) (lf 123155503644696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262138234951729288) (lf 9371954912317672259668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 127554355527716) (lf 132506789388489) (lf 132506789388489)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 7449436175) (lf 927851479636181020) (lf 7449436175) (lf 7449436175)) (node (lf 9003002017000365523092) (lf 765699906978791436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 1062977068025610344) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879424137) (lf 918841536971112478) (lf 11879424137) (lf 11879424137)) (node (lf 16711688377) (lf 112161460944936) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 1098981672701820942) (lf 2056403) (lf 2056403)) (lf 13872496543863466164280)) (node (node (lf 2080595979) (lf 954875284275494988) (lf 2080595979) (lf 2080595979)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 107764757299268) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 31338833174537) (lf 8265042148516679974936) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 122608164356138) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 104464745218086) (lf 7315742795) (lf 7315742795)) (lf 3490125))) (node (node (node (lf 110511187370119) (lf 864780748853870616) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446953) (lf 1080977167783411740) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777815) (lf 846766899294666764) (lf 1777815) (lf 1777815)) (node (lf 16846348531) (lf 1071986461069115472) (lf 16846348531) (lf 16846348531))) (node (node (lf 46731190509587) (lf 13691805772) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819194011) (lf 8855446054063609479208) (lf 12819194011) (lf 12819194011)) (node (lf 8389369885) (lf 1062952876085444628) (lf 8389369885) (lf 8389369885)) (lf 8389615731)) (node (node (lf 10551960982613777367054) (lf 1144052856904466556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 9371873836529263165504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 15973220462) (lf 7449944167) (lf 7449944167)) (lf 3424537)) (node (node (lf 128104447402149) (lf 9150593950447406153752) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062962225558880396) (lf 747685508200841224) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389533805) (lf 1044938479052324906) (lf 8389533805) (lf 8389533805)) (lf 3424599))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 9298275989428408090648) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 103364831543304) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 127554758180906) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342651529) (lf 918841536568459288) (lf 11342651529) (lf 11342651529)) (node (lf 131954281685160) (lf 1117009263874179100) (lf 131954281685160) (lf 131954281685160)) (node (lf 2023647) (lf 6494019602851450667020) (lf 2023647) (lf 2023647)) (node (lf 68727597867123) (lf 129757942218856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981044251920580612) (lf 14228676692) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004373065187482) (lf 112163071557696) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 16980353237) (lf 765702107344224292) (lf 16980353237) (lf 16980353237)) (lf 16980599027)) (node (node (lf 8191075032088930599054) (lf 900803493189877784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6912860231) (lf 8855446067257749012544) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 747687703466000420) (lf 15638257831) (lf 15638257831)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 352267) (lf 900812289282998300) (lf 352267) (lf 352267)) (node (lf 53331750412365) (lf 8560036922513145774088) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735147) (lf 882802289357127728) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624500363) (lf 109962102112284) (lf 13624500363) (lf 13624500363)) (node (lf 16443138197) (lf 109961766567966) (lf 16443138197) (lf 16443138197)) (node (lf 15101272277) (lf 1062952875548573708) (lf 15101272277) (lf 15101272277)) (lf 139104933028053)) (node (node (lf 10268893331) (lf 17046683683) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 131955086458956) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 11141382182) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548161054703804)) (node (node (lf 303139) (lf 92369177608216) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 8855446071655795523656) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 8707691955289546227748) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457327))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 7449485355) (lf 17046683676) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 882780299124572168) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983758) (lf 1071961177536184382) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671480967) (lf 139651063988252) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675520786580) (lf 9371810767442782191646) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1007691) (lf 1044923084010487822) (lf 1007691) (lf 1007691)) (lf 13798732086666477846630)) (node (node (lf 6789122479188201341064) (lf 1116999922857476160) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7121298999747529801888) (lf 136354475212896) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892547) (lf 1062946279820984368) (lf 1892547) (lf 1892547)) (lf 1148553160883421374)) (node (node (lf 1035920284480454790) (lf 7379562404179991855128) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 116011094343692) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 6789194543922755797030) (lf 136905372803273) (lf 136905372803273)) (lf 3195205))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 11142328850567661961230) (lf 1135017065582231580) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 679959) (lf 882793497290637324) (lf 679959) (lf 679959)) (node (lf 13577312604388730732592) (lf 15839232108) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 96766553849992) (lf 1134996726899245086) (lf 96766553849992) (lf 96766553849992)) (node (lf 136902151184537) (lf 138549740404776) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956932425629850) (lf 792721505279934484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905641238745)) (node (node (lf 1269899) (lf 1144026468625399884) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 7600977398250670227520) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1540256) (lf 6778560549) (lf 6778560549)) (lf 3195149)) (node (node (lf 57727649128485) (lf 8265060162915189489688) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 14966816848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 6789194546121779052586) (lf 15906726091) (lf 15906726091)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 864777994168942620) (lf 101716168319113) (lf 101716168319113)) (node (lf 100948774286038799349235726) (lf 1062937482117349384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 101166881374256) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7379454317793297612932) (lf 1008913529116033048) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1378164161560985618) (lf 1135030259721961500) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9076798002143725928598) (lf 8707628891700623392780) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 134156391448686) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408787) (lf 15033983072) (lf 14295408787) (lf 14295408787)) (node (lf 1581245) (lf 131954281152576) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 90170691551268) (lf 778319) (lf 778319)) (lf 17114816747)) (node (node (lf 8191210140077751713934) (lf 1116976278524887064) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 9298239982621621616704) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 6567806592340562624548) (lf 16577781927) (lf 16577781927)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 7315267627) (lf 1080956277062172700) (lf 7315267627) (lf 7315267627)) (node (lf 62128917192783) (lf 846773496096096264) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 1062946276331094064) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1946263557) (lf 113260637044764) (lf 1946263557) (lf 1946263557)) (node (lf 12416491669) (lf 123155906297886) (lf 12416491669) (lf 12416491669)) (node (lf 15101272265) (lf 882782498147827724) (lf 15101272265) (lf 15101272265)) (lf 16712114389)) (node (node (lf 10671546503) (lf 900825489529700416) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047669808) (lf 116562057658446) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709958095008) (lf 103365502828586) (lf 123709958095008) (lf 123709958095008)) (lf 1139544861982818492)) (node (node (lf 1351843) (lf 7822176175558769311768) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 9150593979034708475980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 1044938478649671716) (lf 136905372803303) (lf 136905372803303)) (lf 3326259))) (node (node (node (lf 1105927) (lf 3195259) (lf 1105927) (lf 1105927)) (node (lf 4228259855) (lf 954868679756480540) (lf 4228259855) (lf 4228259855)) (node (lf 102762974726248130400632852) (lf 130851011411976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 1044942878306795588) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9597722761) (lf 10603749406) (lf 9597722761) (lf 9597722761)) (node (lf 66524816023577) (lf 9371900839435329765406) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810643) (lf 846766899428884494) (lf 1810643) (lf 1810643)) (lf 17114783987)) (node (node (lf 7969822190145161576584) (lf 918844288233209928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 869299194036617376) (lf 138554572243056) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925283) (lf 97867272945714) (lf 1925283) (lf 1925283)) (lf 3195139)) (node (node (lf 26940786663461) (lf 8265006119719660945432) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893197963) (lf 14161510560) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 8781442903887011250214) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 79791760605869319544422404) (lf 107212584484888) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 925745) (lf 1008918473160097820) (lf 925745) (lf 925745)) (node (lf 581655) (lf 1071944681640542220) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 1062957271447371844) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422724115) (lf 878307491728326696) (lf 3422724115) (lf 3422724115)) (node (lf 12819341483) (lf 7822284270745919422504) (lf 12819341483) (lf 12819341483)) (node (lf 8389402717) (lf 87970862989332) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933496)) (node (node (lf 1279072873654468620) (lf 1144030866671910996) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377215173) (lf 9298077853035035983936) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 129753110380624) (lf 15638241445) (lf 15638241445)) (lf 3424531)) (node (node (lf 31339370061833) (lf 8265069170114444247064) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871693) (lf 129756532932688) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 96768432144426) (lf 16040943787) (lf 16040943787)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 954849988058529820) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405532717199) (lf 6493992579054663139336) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416012) (lf 1044938479454978096) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1812062219) (lf 107212987154460) (lf 1812062219) (lf 1812062219)) (node (lf 12416606373) (lf 1144046255204073500) (lf 12416606373) (lf 12416606373)) (node (lf 8120901717) (lf 8707655913298387664908) (lf 8120901717) (lf 8120901717)) (lf 13724936101522781798484)) (node (node (lf 14295408773) (lf 16107724912) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 116561655005256) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 792724804620124198) (lf 1827023) (lf 1827023)) (lf 2072701)) (node (node (lf 12953329823) (lf 7084261376612771282968) (lf 12953329823) (lf 12953329823)) (node (lf 8486430125394151096454) (lf 9372081002112122585152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 93469494558756) (lf 66527500755017) (lf 66527500755017)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 3288637453) (lf 13422362652) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192777) (lf 96766150443016) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 8781695110963702595632) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13758472325) (lf 123158389325852) (lf 13758472325) (lf 13758472325)) (node (lf 16443220133) (lf 139648580960286) (lf 16443220133) (lf 16443220133)) (node (lf 14564270233) (lf 129751768203276) (lf 14564270233) (lf 14564270233)) (lf 16443547861)) (node (node (lf 31337759285257) (lf 927847087293972544) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047669808) (lf 138552290541646) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 1062942981286101034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902398014)) (node (node (lf 1351717) (lf 112160387203096) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258756) (lf 9371954909019137376334) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915945) (lf 1044925280483409956) (lf 136904835915945) (lf 136904835915945)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 2886000655) (lf 1135012667535654940) (lf 2886000655) (lf 2886000655)) (node (lf 8117540287063797563540) (lf 846758103201513484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 129754989428816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879440521) (lf 900809546275553310) (lf 11879440521) (lf 11879440521)) (node (lf 1405189058262794264) (lf 9372062969021915398174) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2056415) (lf 846777894545326094) (lf 2056415) (lf 2056415)) (lf 66528440393785)) (node (node (lf 1946378259) (lf 1135017070347386952) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 139654889193596) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 101165807829048) (lf 7315726437) (lf 7315726437)) (lf 3326211)) (node (node (lf 31339370061863) (lf 9371810764144247308312) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710733) (lf 116011094540324) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579047833768) (lf 1044938478783889446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375437))) (node (node (node (lf 11342520455) (lf 10939990040) (lf 11342520455) (lf 11342520455)) (node (lf 4362477609) (lf 1144026463994478620) (lf 4362477609) (lf 4362477609)) (node (lf 1827033) (lf 6493992581253686394892) (lf 1827033) (lf 1827033)) (node (lf 132507124957360) (lf 134153572876356) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 7527172394363048755240) (lf 12819259563) (lf 12819259563)) (node (lf 6241820701) (lf 846770198366470164) (lf 6241820701) (lf 6241820701)) (lf 1121530463204868280)) (node (node (lf 10551960965571011592206) (lf 1144037463741677664) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 8855365002464456196160) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1099005863165591656) (lf 16443547845) (lf 16443547845)) (lf 3326229)) (node (node (lf 97318121824421) (lf 9150539907251877609496) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306960629901) (lf 720654014831771656) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930667) (lf 101166478721066) (lf 68727060930667) (lf 68727060930667)) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 1134993975837704220) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1071978770998050958) (lf 8560027915313891016712) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826572574799) (lf 12617908272) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624254603) (lf 1597468) (lf 13624254603) (lf 13624254603)) (node (lf 12685041813) (lf 92369580261406) (lf 12685041813) (lf 12685041813)) (node (lf 6510288921) (lf 8707691942095406694412) (lf 6510288921) (lf 6510288921)) (lf 16712114419)) (node (node (lf 2080579607) (lf 16644595832) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 138551887888456) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 91270203179046) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065690716)) (node (node (lf 15100813465) (lf 8855148807692109463576) (lf 15100813465) (lf 15100813465)) (node (lf 57729259986953) (lf 8265069196502723313736) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 8707655926492527198244) (lf 62129453998121) (lf 62129453998121)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265060618252) (lf 15033171996) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1745107) (lf 103363220471816) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374758) (lf 12617924658) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080497671) (lf 136352529055772) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675520901284) (lf 7822284265248361283614) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1007709) (lf 765699907113009166) (lf 1007709) (lf 1007709)) (lf 8523817079)) (node (node (lf 84628054252196339615170568) (lf 1008913531800387648) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115691323553) (lf 136353669906516) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876163) (lf 828759099197292592) (lf 1876163) (lf 1876163)) (lf 140204310388927)) (node (node (lf 6912548903) (lf 131951596797976) (lf 6912548903) (lf 6912548903)) (node (lf 1044953874296258696) (lf 9372026976508780085344) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388457) (lf 129753378816036) (lf 132506789388457) (lf 132506789388457)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 4228177935) (lf 954873077803057180) (lf 4228177935) (lf 4228177935)) (node (lf 729159) (lf 792721504743063564) (lf 729159) (lf 729159)) (node (lf 13577312605488510992464) (lf 1071984267280367720) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879587981) (lf 927831144039825438) (lf 11879587981) (lf 11879587981)) (node (lf 12416524441) (lf 116559507521576) (lf 12416524441) (lf 12416524441)) (node (lf 1728667) (lf 12617629710) (lf 1728667) (lf 1728667)) (lf 13872496543863466033208)) (node (node (lf 10671579283) (lf 1008918479804039244) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 12617777232) (lf 7852630117) (lf 7852630117)) (lf 3178761)) (node (node (lf 57728185999399) (lf 9150485864056349065240) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 14161362986) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 1044926379995037734) (lf 7315742763) (lf 7315742763)) (lf 3359055))) (node (node (node (lf 10268778629) (lf 878307490654584856) (lf 10268778629) (lf 10268778629)) (node (lf 12953460905) (lf 1117005965339246620) (lf 12953460905) (lf 12953460905)) (node (lf 1728711) (lf 7231862344203410636812) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 1099008059235991632) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 13826023502) (lf 15944596496389) (lf 15944596496389)) (node (lf 16845889707) (lf 9150593959243499175976) (lf 16845889707) (lf 16845889707)) (node (lf 15101305045) (lf 12617678868) (lf 15101305045) (lf 15101305045)) (lf 8389615723)) (node (node (lf 86441664369572064459407374) (lf 711652306021744664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 8855392024062220468288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 16375873652) (lf 7047274535) (lf 7047274535)) (lf 3473689)) (node (node (lf 101716705222823) (lf 9371954879332323426328) (lf 101716705222823) (lf 101716705222823)) (node (lf 1062970472097464460) (lf 765699906710355976) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194637) (lf 1062952877561839658) (lf 7584194637) (lf 7584194637)) (lf 3490135))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 101716705222821) (lf 9372062965723380514840) (lf 101716705222821) (lf 101716705222821)) (node (lf 61028197556295) (lf 882793497022201864) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 130853293113386) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490135177) (lf 927831143637172248) (lf 13490135177) (lf 13490135177)) (node (lf 168228701880338) (lf 1135023662652096540) (lf 168228701880338) (lf 168228701880338)) (node (lf 2023623) (lf 6567806579146423091212) (lf 2023623) (lf 2023623)) (node (lf 66528306159701) (lf 130857453863016) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182981046450943836164) (lf 15033172003) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004373065121946) (lf 113262583201856) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 16980353229) (lf 792723705108496420) (lf 16980353229) (lf 16980353229)) (lf 16980599019)) (node (node (lf 8191210140627843104918) (lf 918817891967795224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302181895) (lf 9298167925027583557696) (lf 5302181895) (lf 5302181895)) (node (lf 16577847527) (lf 8560036937906308562980) (lf 16577847527) (lf 16577847527)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 128654337392778) (lf 918826688060915740) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843434573) (lf 91268592222216) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960527) (lf 8560172052492199690288) (lf 7449960527) (lf 7449960527))) (node (node (lf 7453250302387237781643) (lf 109964249595932) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090981) (lf 112160789856286) (lf 12685090981) (lf 12685090981)) (node (lf 14564368585) (lf 1071960074803331084) (lf 14564368585) (lf 14564368585)) (lf 16980582645)) (node (node (lf 10671562903) (lf 17046986878) (lf 10671562903) (lf 10671562903)) (node (lf 139650863194270) (lf 136353133035596) (lf 139650863194270) (lf 139650863194270)) (node (lf 123709958095064) (lf 792727003643379754) (lf 123709958095064) (lf 123709958095064)) (lf 1139548161054572732)) (node (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 8265069198701746569292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 101166076067876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 4228259879) (lf 900825483422728220) (lf 4228259879) (lf 4228259879)) (node (lf 64327135043605) (lf 1044909887320621064) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1098982775300456510) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 756694358199435294) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 9371846796239801221150) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 1062937482520002574) (lf 614427) (lf 614427)) (lf 16712130803)) (node (node (lf 7969714099905612644488) (lf 1135012670153392192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 869299194305118384) (lf 138553498501216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1098975076840013872) (lf 1892515) (lf 1892515)) (lf 9408965512754617893054)) (node (node (lf 1035920284480454790) (lf 7527136356769936703512) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 122608164110348) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 7010555472807673069606) (lf 136905372803241) (lf 136905372803241)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 1144024264971190300) (lf 1450033) (lf 1450033)) (node (lf 778311) (lf 87970326118412) (lf 778311) (lf 778311)) (node (lf 132507192107241) (lf 15973449838) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96767761825932) (lf 1135014319085289502) (lf 96767761825932) (lf 96767761825932)) (node (lf 136901614182553) (lf 139649252048936) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810525) (lf 801728704534691860) (lf 1810525) (lf 1810525)) (lf 136905641238713)) (node (node (lf 1279038238836817932) (lf 954876381639639118) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115943859833552900) (lf 8265060184905422045248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 12751994942) (lf 15906709733) (lf 15906709733)) (lf 3244301)) (node (node (lf 31338833158153) (lf 8855355973274968883224) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114897932) (lf 1728700) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 846773498377797674) (lf 15906726059) (lf 15906726059)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 900806791724777500) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929465358) (lf 1098966279136378888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 855787295105073200) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1138699) (lf 1080971123154092056) (lf 1138699) (lf 1138699)) (node (lf 1466515) (lf 1144037459110920220) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 93467883945996) (lf 1777753) (lf 1777753)) (lf 68727329300565)) (node (node (lf 10268876933) (lf 16107044899) (lf 10268876933) (lf 10268876933)) (node (lf 16980123837) (lf 136352327729216) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 1098968479770247204) (lf 1040479) (lf 1040479)) (lf 2089211)) (node (node (lf 10805829785) (lf 1134990677302804504) (lf 10805829785) (lf 10805829785)) (node (lf 15503843527) (lf 9372026958916594040896) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 6789167521225479897124) (lf 15503777959) (lf 15503777959)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3178869) (lf 4630618117) (lf 4630618117)) (node (lf 2885984269) (lf 1116985074618007580) (lf 2885984269) (lf 2885984269)) (node (lf 53331750395977) (lf 7231916385199915925512) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 1071953475720052784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5167620109) (lf 116559171977244) (lf 5167620109) (lf 5167620109)) (node (lf 16443187365) (lf 131951999451166) (lf 16443187365) (lf 16443187365)) (node (lf 16711950553) (lf 107761535320076) (lf 16711950553) (lf 16711950553)) (lf 139104664461525)) (node (node (lf 711652314142883974) (lf 900827140743299136) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1441187619047669808) (lf 123159127523406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709958062240) (lf 882798996190953514) (lf 123709958062240) (lf 123709958062240)) (lf 2089087)) (node (node (lf 1368227) (lf 8264898033328603856920) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 9298167931624653324364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 1062952877159186468) (lf 132506789404873) (lf 132506789404873)) (lf 3178809))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 7449600049) (lf 1008911876090232860) (lf 7449600049) (lf 7449600049)) (node (lf 119311307415701) (lf 720654015100207116) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 1062957276816310340) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805698701) (lf 13087522846) (lf 10805698701) (lf 10805698701)) (node (lf 66524279021593) (lf 9150593953745941037086) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810635) (lf 846770197963816974) (lf 1810635) (lf 1810635)) (lf 17114783975)) (node (node (lf 7969822190145161560200) (lf 927851487487967304) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 869298094524989600) (lf 139654083887216) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1990851) (lf 1044932980823097394) (lf 1990851) (lf 1990851)) (lf 3260675)) (node (node (lf 31338833174565) (lf 8855301930079440338968) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 1310803) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 96768163708966) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408201))) (node (node (node (lf 9740205152083657170950) (lf 734173610880778264) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4362477609) (lf 1080976068271767580) (lf 4362477609) (lf 4362477609)) (node (lf 974871) (lf 1098966279404814348) (lf 974871) (lf 974871)) (node (lf 132507124990184) (lf 13153992772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 82814444134824463330082835) (lf 954855490918711336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819341467) (lf 8265006128515753967656) (lf 12819341467) (lf 12819341467)) (node (lf 6510321693) (lf 1044923084413141012) (lf 6510321693) (lf 6510321693)) (lf 1121531563521802424)) (node (node (lf 10478164980977407000588) (lf 1080987068958376032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111478853765) (lf 9371864829330008408128) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 130852622024784) (lf 16443613413) (lf 16443613413)) (lf 3178773)) (node (node (lf 57728186064937) (lf 8855364980474223640600) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306960629957) (lf 720652915320127496) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 8707664936990316838954) (lf 16846250155) (lf 16846250155)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 1008893184392282140) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131405532684431) (lf 6789140484234552836104) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598604) (lf 1062952877964492848) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9597722763) (lf 92369915805724) (lf 9597722763) (lf 9597722763)) (node (lf 12416606357) (lf 1135043453861691420) (lf 12416606357) (lf 12416606357)) (node (lf 5973385241) (lf 96766418878476) (lf 5973385241) (lf 5973385241)) (lf 13724936103172250566740)) (node (node (lf 954846693886673028) (lf 16643981347) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592287) (lf 123158724870216) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 801732003874881574) (lf 2089183) (lf 2089183)) (lf 14020088513050675347548)) (node (node (lf 15100813471) (lf 7379409281792660979736) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 7600977402648716738632) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 6789194542823244169252) (lf 66528037642341) (lf 66528037642341)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3342709) (lf 9463472261) (lf 9463472261)) (node (lf 7315267621) (lf 13690830876) (lf 7315267621) (lf 7315267621)) (node (lf 12396716465226540220488) (lf 8560117987306438590472) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203773485263) (lf 8781713125362212110384) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112159649513604) (lf 131952334995484) (lf 112159649513604) (lf 112159649513604)) (node (lf 16443220117) (lf 7379562407478526738462) (lf 16443220117) (lf 16443220117)) (node (lf 16711884953) (lf 130851279847436) (lf 16711884953) (lf 16711884953)) (lf 9298276040563618513108)) (node (node (lf 10330428896601853558792) (lf 954868685058244672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926222979120) (lf 139651802185806) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892581) (lf 1098971778305130538) (lf 1892581) (lf 1892581)) (lf 14093884496544365527102)) (node (node (lf 10773348921001831055364) (lf 113259898847256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 972888033719779464) (lf 8855446078252865290324) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108608430249) (lf 1062939679261327396) (lf 128108608430249) (lf 128108608430249)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 7449436199) (lf 1144019866924613660) (lf 7449436199) (lf 7449436199)) (node (lf 9003002018649834406036) (lf 738678309214519308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 130854501072976) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11879587983) (lf 900827138461597726) (lf 11879587983) (lf 11879587983)) (node (lf 12953526441) (lf 105564391079976) (lf 12953526441) (lf 12953526441)) (node (lf 1826971) (lf 1044938477173276686) (lf 1826971) (lf 1826971)) (lf 66528306077753)) (node (node (lf 1946378251) (lf 1144024269602144328) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 7527172407557188288576) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1044936279357980728) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 26940786663433) (lf 7527172385566955733016) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 122608164306980) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 1071960076548161574) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391821))) (node (node (node (lf 13490004103) (lf 10201096216) (lf 13490004103) (lf 13490004103)) (node (lf 7583703081) (lf 954876376337989660) (lf 7583703081) (lf 7583703081)) (node (lf 1777863) (lf 6567779557548658819084) (lf 1777863) (lf 1777863)) (node (lf 132506990739632) (lf 1062977062656868432) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 15944596496403) (lf 13087801408) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819259547) (lf 7822320299542938452008) (lf 12819259547) (lf 12819259547)) (node (lf 8389369933) (lf 846773496901402644) (lf 8389369933) (lf 8389369933)) (lf 2056315)) (node (node (lf 10551960982613777399830) (lf 1135039060579942512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 9150512907644345892928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 15570567272) (lf 16443547813) (lf 16443547813)) (lf 3375385)) (node (node (lf 101716168335525) (lf 9298113859841822457880) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472097464516) (lf 720657313366704136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930661) (lf 882808892466692138) (lf 68727060930661) (lf 68727060930661)) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 1144001175226662940) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1071978770998018190) (lf 90169080578056) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8523751535) (lf 855780691592855600) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 105564055535644) (lf 11476787339) (lf 11476787339)) (node (lf 16443220147) (lf 7084306415907579953182) (lf 16443220147) (lf 16443220147)) (node (lf 8120901705) (lf 882808890453426188) (lf 8120901705) (lf 8120901705)) (lf 139104664576213)) (node (node (lf 1677910023) (lf 16912449571) (lf 1677910023) (lf 1677910023)) (node (lf 12953575583) (lf 139651399532616) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 1044926383753330726) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436585663037532)) (node (node (lf 123708011454617) (lf 9150296712871999160344) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874309) (lf 8855365006862502707272) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 96768029491236) (lf 66527500509225) (lf 66527500509225)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 3288686631) (lf 16107044892) (lf 3288686631) (lf 3288686631)) (node (lf 1728707) (lf 1044938476770623496) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 12617973816) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5301854223) (lf 138549404860444) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675520901268) (lf 8855301933377975222302) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 761883) (lf 792721504877281294) (lf 761883) (lf 761883)) (lf 8121147495)) (node (node (lf 10330573028832560988168) (lf 1080969474624847936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557171361) (lf 138552693194836) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876131) (lf 103365905481776) (lf 1876131) (lf 1876131)) (lf 1148555360443678942)) (node (node (lf 10847144904496058220550) (lf 136349643374616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044953874296242312) (lf 9298276029010826690656) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835899593) (lf 130852890460196) (lf 136904835899593) (lf 136904835899593)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 7449600039) (lf 1008916274136809500) (lf 7449600039) (lf 7449600039)) (node (lf 974937) (lf 801728703997820940) (lf 974937) (lf 974937)) (node (lf 13577312605488510992432) (lf 15570796648) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587977) (lf 954852741804097566) (lf 11879587977) (lf 11879587977)) (node (lf 16711622825) (lf 123156577386536) (lf 16711622825) (lf 16711622825)) (node (lf 2056395) (lf 738678309751390228) (lf 2056395) (lf 2056395)) (lf 13872496543862660726840)) (node (node (lf 10671579275) (lf 1080976073842098252) (lf 10671579275) (lf 10671579275)) (node (lf 46734143692805) (lf 8855337980866691924032) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 127555966599272) (lf 7315693637) (lf 7315693637)) (lf 3211529)) (node (node (lf 57727112241161) (lf 9298059816646293913624) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 116011094638640) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255299691) (lf 1062940778772955174) (lf 8255299691) (lf 8255299691)) (lf 3408207))) (node (node (node (lf 11342520453) (lf 900809545872900120) (lf 11342520453) (lf 11342520453)) (node (lf 132504104607913) (lf 1135020364117164060) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023635) (lf 8707601870102859120652) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 15838576720) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 14227767331) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845791403) (lf 9150666016837537234984) (lf 16845791403) (lf 16845791403)) (node (lf 15101305037) (lf 1062930883168305172) (lf 15101305037) (lf 15101305037)) (lf 8523833451)) (node (node (lf 88521357615255) (lf 756688302966538264) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670172895966150788) (lf 9150539929242110165056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 6494001601647080685604) (lf 7986864231) (lf 7986864231)) (lf 3490073)) (node (node (lf 97318121824393) (lf 9150666008041444212760) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854107422429315212) (lf 792721504474628104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 1098981674580869162) (lf 8389501005) (lf 8389501005)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p30956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc09d500186260b641a74fff893613bc2904ffd8bf216647424ffb8e6a3e342904ff98a320c9474844578226115a7fbc49f0b321b7a7fac50f063a3df228ec499086a14727f9c0c91d513fc622084e49fdf16142e84fd1861e3f427f6c46d02713fa628c8fe89fd705740104485890a122c7f4c31f1d213f9e28284569fcb13bc7c04fa58f6a1ef442f88130f1e20447d281769e3310f478c4fe39f02047440a81770f331f043cc4fe189fe14a27efc4ef093a3e0409d8fdd901a3f6e422877a9d1717e47454fd98d961b1c2a94f419e8205da7ebc85510a61c727eac3110e4d3f4e2808fd18e121c9a7e7c7b50f7a217c409878f102205dc25f85209e7b3cf442e4fcd8c6a10627e5c5170646061c27187409f333e643c74fc98e1a1c2c2a94fc7802e02da7c7c4410e161a023cbc7971f1e0cca7e2c5170e1e0c943a34fc38192106a7e0c43d0a06115a7dfc43d08ad114e1b484529f7b0f141fc4fbb89da142c3da880910a20ccc29186590e393ee62b386109f6f09cc19b4fb5887a114a7d9c8131021378e1c184990852143427685211bc638c4404824910be1f742084fb18bc2199c7904faf82d63eb63c287789f57054c08e8f3702ed3a5e74b813a9f5304b41c6848c9f4f14043934f4d8b723d3275fc5810ace3afa7d2c4610a413e8e34e86ab0aa53e8613983349f3f03fc7aac4391ea93e7631686310aa53e6e25b81489ebb143c7ae4f9990be20227aec5211012217c3c7885d1eb93dee2878f7a9ebf13ec7af4f9782be03040c24f63892e10e47b14f9598fa3e4e1988f9190223e3e40987bc9ecb12cc2e286f28fdf3d943f74f8d90123e2e42f885c9f131c247c3c5070c161ca27c2c80918f93d7e18d8f5e9f0712fc38d4f81893a14827bfc73510ba217c3da83309efb187c39b4f7b89da3ce47b3885308be215440585209ef309cc1994f7787120ef27bac7e30e353dce42a88529ee3202c63e4f6f875e1f3e3f788550f9d3db63f18c7c8fe321143f84f6b89ea3da621c8491089a3adc63e4f678a1e1be479c873510a63d9642a88609ec7113409d8f618fde21543bc4f5f8a1e1be479c885310aa1e444308f5d82ee11bc39a4f5b8e1e1b247acc51706421d027abc7ef10aa1e427aac44d1ea71fc4422878702d53d462c0873e9e9f1c6c29087e38fc6214a7a6c6c90a2e16b42a9870d0c5a1cfa7a5c6830e353d2640987968f0b21543c24f478a0214aa7a2c48b0ddd3d0e4088813108d3d061988f3f8f1e3cf642f87b49e77145c36487409e731be438d4f3782d63cd63c7885f0f053cce0938e908c33144c30c4f318d923cbe35684a90ddd3cb6281836908a93cae16684a3027d3ca604d8ed69e4f163c2c6848c9e4b17b431e41c7835e163c0e3477f908e204c3bf479b8f4e1e6a791c5670b9d3c862b386129e03161478044018b1617b420081c89e3f19b42b385850402173a78ec58504023bb2766c47708f23b3278dc5810c793c6627e84569e2f12cc2e586f09e2b027c1134f1386a20f741b34f1189ca306c1f580b68f97201c3e54f0f87da0fd42724f0d87160ef2785c38d00413c261a8844706c93c1e2b485d09d7f199c2e841c780c2071a41bc0471d7d1d5e34886f58eae20da376c6ed08f21bd2782c5e10c213c0e0b2816300413c0602d81c88ecb213c3b247498e92001277fc05b044e15040e44efd82c60c123a6c74d00093bee2b98610906320c4427881e86ff0d541f9837e9df30d442b0844706cd3bde1f783e909c93bd63b787a790961e9a3c0c13f0eb71d6c3c0483589be0ff23a9c75310691c9639284d10e593bce1aa837e9de316042e84eef8b02173a419c7c90e97208c419428b81da19e40d587c30e961e9c1454eed80b607123d0c84b0f4101761ab805d082e16241ca4eeb8bc617942724edf83ea06b477581bb0a6e14e476f4eeb800e00240e28541044d3ba62f382269dcf03b41434ee58f4e212c3d74ee386aa01242bc837a9dc30d54024857906f91dce08287538ea61dca1dfc5e70c25000e0d581dd077e000c1454edf838a1006008822687f7100426783fa9dbb0f241fe4edb8ece1f1e41d87c69db306b4024857903753b5e2f682268c3313f425285288c2b185429c86189dab217c3c74ed38ad61732768c2cb059a2692767c0a509c93b36289873f09be10623e9c82b0fa5175e28984ad0a5117562eb85370ba93b2e0ec81cd18393b2628984af0a553a9e2898ea69d4b14547524ec78bda18fa2f7c5ef044d3b161848ec38e261c442a94ec182be00821dfc57d037d0ee61df847707713afe1aa84510aea0dfa75ec5eb0bd2139275dc4b502953ae625a814c9d6f202c2d5c8550fdd16a62d585310b513ad627a844b02d23ace3f888450f0d3ac63c287e390aa202a1f0c3c307c11d663ac87e29d5f12b42898ea3099e149a756c2dd1d57044c0a5446988de11a439a4ea98a2a0e24753c3c508353a961c4841e9d470e24289841a9d431c3c3a14e9f8a2613fc2934e9d878a0fda321cc211856077461946418c8615043204e9b8a22128c08e82cd02f63a6609f8e978f1e217c3bb43038e6a053e3cb881310cd05160a7847b02890c0618184e306013a562b485cc9d27181430685529d2305840c34e8f8c9e192c72d4c7d8a16124427485209837026404e84e497e7306c016802717e5306e63e80231835) (ReplayFast.packedGroup 6 0x14647d4480783623bfa402c55f1e2510060d884009007075c76541ab83563b9a39dc4ab1d5905e628881788a4b142c292428983560a22146c1ab05190a1e0d5828686c70d441b1436586a20d921b3c35106cd1036286840c889b10e4226444988721122291c50b0a451cd6287873482fb14440be41758a2205d20bdc51102f51cde28787368e67143c39944138a1e1cea208c50d0825103e28684108817143420541b78a1a103a0d2c1a5036d1fee40987fa8eab204c3aa478b90261e2a380c84f0e011d36427874c8f8b213c3e2479d909e1e723ecc82b0fb111c6422847081df211407747eb908a210a3b5c8550ed51d3e42a874e8faf21543eb47a390aa1e8a3b6c85f0ed91ece3d987ea8f9b1ecc3e647e9900e1fa23b0c8070ec1200641188008ee3208c3b847ff90961ffa3a4c84b0e911c0642687008d8b20e43624801907a1b1229ac8190a691ffe40b85348ffb206c29a44cb9006132a3fdc80509951db63ff84ca8ed7200426544718ff611c23aac7fd08e103be3b680ee8e9f1dac07740058eaa00120dfc74f0009069e0d381be8a3b142c28e41778a2205da862c49d0a3f142c28f4453894e140c22947398a1e1ce27a8c5171ea1421e25a9086a187068480e4f338a323cca7a3c5171e8d3be60198ef89e0306bc7804f1583623c52776c1af1dd93ca60d88f288bdf06c42f74ea18a2e3a821bbc35506ed0df61aa837c8d03110434040f3888603ca0ddc1ad037507260d781c88a53144c29441c5835e07120e1c1af038507060d781c088b710f422d4455887a115222cc43d08b10f3e1ac83ce86f30d541bc437b86aa0dea20dc515083514be289852e872b0d5c1ca42278362089a20ec5150839106628a8418883f145420f44218a2a10823a3c5170e8d1cfe28b873e8e87145c3a1418b8a32062a0c2c51903093a4628c8e90830f14640c341898a3206223a0c5170e811d1628b8744a18312b441350bf8e063cea7c7c6cd1f1d3c760d78f1ca17b12b474f50bb89661714378418d8a32063285cc38b091942de21985f91cfd42d60ba84c7081942ce1e283fc8f031e0440a50b1896642be2e286eaa15b404436e4f518d9e3d42855c601201d1cb630386b10e5942a628a838909193e5e28c8f96a14f0d6c7f0c5f307f5209e2898fe08fa3198c41387d08fb7216440987daa14b1fd442c50a38d920b847c0c6ef0de61a747a648118f9e0e9a3bdc50b1f0220444068813108a211c3bd908a9fcb142c7f250a1818203140105029894613ec814508b89460b3c033859f2115427e0938ff88a43142c290485390a61c6a84ec31d06051dfe25182cf00ce167c09f877f0dbd426e0c98148a13313fc1fb50978a2204740bb50958c36424e21a86628f1f166c3c750918b3e1b7a847c7b506651c1e38387050aa5422642287d0a0df41bc37647c18c0e42223c6c7c10f194236280852ca11741f409f50898c02154a843c127031e021c0a350858a02403242ec6df107e20ee42f850f10ba1cd23d4c83b0f513d0e7a186de9efb143c7be4f5d9eba118422f8302a1071a9c17086ec8a5b144c0cb852c9f8714641c48fc288af12ac22b5081816a0082225c439089541fe82f83368a4f144c29350258a2240923c7c511066a1ed43dc885f108a1e3c421817720fb11bc36f507b8f0a1eda83cc3830759209e42288269fcf12a47f34f5589ea3d5283bc6a70ddd41d60d682bca0d31b24377504b857a41a415f503786361af41658511023a128c82590368ea300144038750a0e713bc0a98fe38a223f8a22bc6b308ad3b5e0d88ed6a0e3047409d506f8cce1c92836c0f502d541ae21c80f5089941a602281ba9f9b0e247e65067896a021c07580e9012e02dc021803f076e12240a3477d8fa61df23fac8130fe91f7642f87dc904b143c35e88249dd306c477450658a02050638486a71fa904de0a08461026d209630f86630e723e2c41250638dd63e3c7a65061899212f40b5505f827641767ed87b89fcf10f47f34453887a114a796c43d1e59416e40a90598f7e0cda414c82b10513d1623d8f44a0af141c3058722a0ab1b2c2d686eaa0a7123437585c5072941462838722a093142c8244fe78d4a3f9a801c4972005115e21e850508ad413e0938519031e06140a681490182413a321cdcb03e6190a827c10900e5411e1659046a09b01941de504b90be1ed441f8777066a1b7c0f8813ea0933e447ff504784de0cd23d2c82b0f49411607f816aa0870474820c3171e8314447a0503f887a115a81ac6dd10a740d4429503d9ee61eda181c50f0605406e80d86dc9eff143c7bf5029887203fc814503b822a0434010472b8a0a1caa81cc3c509c93fee28584ed0df23fea81bc78f10ba05dc2648734a06b215442050338f16204c42c503189ea03fc08e8f6286070c0c0bb502f89560522803c517200d40b626884d3060940ae21c90298d1a1132813c4fb09461a347cf502582ee3cfc19a452b8a2612c429550239e7a0cca810c3170661407e0438eb8a03b144c296501b8b562102039c07d00e6008280cc283069d405e35e8f669e9f142c24d84ed1e9d405621c835d0891404e42086dca0233e2c41f47f990be1fe4238500f8d9a1b3c2a94f919f220cd2806c513095a149a3dfc7c10f7d402e43287e190561f82804c60b07f9401e3818740a00b1acc2828726a007)) (q (ReplayFast.packedGroup 6 0x1ce287dc12d21f53b9e21883c307063b9a86ac4310786435488049d9892a127c4ec515d823a282a7e5d15d0a5211e423d8fcaa2bb134c268832322ba0c8c3a052318c361cfa917c4ff203948b6044922b895a0ef2914c153212d476e05f91db02f90f9e278835d07cd489e2ff871ca44b17241dc521fa43e489c9128de6a44f08a411a8c8aa44b08bc649521f9b32487c6c85223845208dc6fe52218462385a90fc22b18f527ce24d89f29d2f047474b9096a43b011c779521b897a148290cc739242f3e3428f49f3892a128c4f94bb989d211324fac9f5093a2ee287fc4f107c643fc22651e78ad2479a8ffd1ff0a3d48561ae844aa427429479c50ad8df242b439a52118d7a2d02907c6bd1691483618285ef0601482e0048226a41313bc40b8eb122ed481e37684870d560ef48e9d1d3076948163a087430d9a42ac7ce92038d621c9289ed0850a02182c89e8f86a4030c4c39251ff907620228fec5ad0dd947ee1e180bf229547e6283860b07ed47de07f8844a3eb45c420751f38d1a1b728f8c4b30b8a0ed28f7cf4d0dd947b62c281c8a19b04740a990cca1b70c7486d51eb86c600163e68004900f027c40351e98d4e1bb28f3c5670e4917d62fa8750a3cb1ffc3e151e384fa0d1a77dc5e71df5478637c91df863a3d728eeceb11fc9476e8a4840ea3b3133c29351d7a15619ca8ead1b50831474e01e8ef2a3a30d6427251cf861a0d1a8e6c2d7043d472e05f8174a3930c541a351c79f6631f28e2c35b07f1470e274851ea38318d420c4e4b86ba392a8dfc5811f9146f62f880a5044d170e2db85c30aa546ee2b785e10aa51ff63fe87cb06c53e9637c8fa4a37306ec00381c4a36f078c70651b58c7218dc2a951b38ae20dea3f2c73f0e82186c18a87e5081d46c60a9817687cf112487f83e68fcb1f943cc8178a2db45b40ba51af9daa05e28d6c11308a946ae2ba8376a3530c5474851a79d6214828d2cfb30a41468e24383bca3430e2420c4fcf8f0a3dcc7e7519f898a0f8a8adc5f922b60f7a8bbc15302d501e603c812922ed42ae30390aaa33b182c33b519b80860de28ccc48b0291465e27083fca32b15d41be519387063ffa173c4b70b8e0b9c37950fd89d21244217835d21f946460638020a207440c226518f86fa15c41fe518d80b607228c5c60b0a0e454a2edc5db0ed9462636486f28b4720742d14f818d923e028c3c0cf083546167cc851ea30702140a251818e0645fe364873ea2fb11dc244814aa2f717042a95179823205d28bbc4b705ce052a874c38321d145d62bc8ef2a2e7122c0a651718fc2203a8b7c127029945b6236840ca2d710947ff51698bc2184a8b3c4ad0a5d45963c28168a2c73f747ef51618b8e1bb27b7c35d09e23dbc225501ba03611328afc04306f5457624581869fdb171c16f86ec875342241d443af875e0eb42238feca2b7131438b515987c6455e3ec8788a2ab172c2e0837aa2a71c24391513f8d7a44fa8a8c3252299453e35682df0ddd45363878740a2971d0439f83150c3605ec0db91498fc21e528a3c70709c9451638484e4a0d71a0c83551438df21cca8a0c46f0db944fe30e8732a27b137c1fe83f700860df289dc5010a4d44e67b08136a26f1314399511989921cd2423c3cb0c5e10623aac6bd0df211c43aa886310ae211c88c51358df244ce35e8732a263150c35b47cf8f9e1122897c09f1dad44b6807873ea257111c36c51298d7a1cd2893c62b0e71105675e8415079d44961c4841aa2470f241fc51218d7a3fea88fc3830819447601e8378a2370f1c2724097812e02da88cc7330db21c5c30d85930be619c288bcf4902f544562578526a2270c748395111823a054c0ba510f9daa2024290510d82c20632885c4e90d1a31f475bceb708914426277852102a6441e4048ed502e9441604484b30b963dda789c5031e25440e2d5880b0a4144061ae844b07be43fe3ec87f2a1fb112c2d5882d9016147a408c4f106ba204422547598eb220b287dc12b004143e635e90f78df21cd287ac16103093f3e830871a877712cc2e58fcf077543ce42b871aa1e31acc22d50ef8172038a876c3c5083143ae280901ca1d318842075013892e1a34279844d1ec616ac2379012a1cf12bc29750e587861032871c12b01e543862c581c8a1bf1acc7da50dd8e061d0a77fc4f901fe400c1ae8efe8ea31d443fe50dba12e43667a4886721af187c39c50d58c92102a83ecfdb0fd6128c83e9002a1a7128c07f90291ec204e2868c09b016d432686486d8a19f13f42528526a19b1af437c909ca18f17e432e50c58fd64314863835b0d06116a865c7490edd432623583a6a18f166437050c5a1121fac2cc83a708d61b7a85ac63521471c0c39f4fff8786102a7efc4ef21893f3e24386f09f573ed47df811506f53ea6378835b0b260e9a7d2c61f0e653e7e1e2841a9ed317cc1fe4f13895203d43568fbe9dff3d842254ee78c3a102a400c6f91fe91d362b583768a6b200429a40f9804a03e4035874d0ebd3b2e7ee8fe490bf140c254885e9d6b1ab422c4ead807200f422a485f8d5a3ed242ac3731f69213e07a84588fab109c2fc83df08161f743ea484d8a1a42d2425c4b7214521162858fde9087142c7e7483d8a223eaa41cc4f51f3d20ae2858fa4904710e475a481b89d23da240cc4fb1e71205e2858ffe9027) (ReplayFast.packedGroup 6 0xd641ab91c0a66f30546198d9b03a2372a8f8c35506ae47c26c6c4e91b1a470a99ac20b17d54cce08b82bea6631a9c25b82e120d14cbe499835d12714cb6166925e879b030c1e6841aa6574afc30785e30e7d43561c184f909420d7407f844b10221fb43ee90d4a2f713f422a445188a20df241cc5b522f51c7e24b88388e331c6425e871ea65317ec33052e982a64ba27ccc5231f3205e2893c79910d2449a993c4bd09923f8a992c79910d21cda991c37d07ed0dfe021857106fd4c860038009019546e62c281f50ada46e298fcb930c562dda98ec1b303620c2298dc09b1dd14c56340855297972f2c98a53198a82089a98bc3351e7a1ce298ac26b17c54c4e00680b6a6230104940530f8a7206ea5f5c56d17b301040dd4bd380b2038a5e5cbd317d6035c5e54bc997b22f2411a8be2a5ff0a9c97f52f78cf20a3296dc011044d2fae19492db17d51e6e3cd81a497d72fac19492f687c3127c1f0530d8ada0844985c03b0375081610292f0a61302140d1479f8f3e1d8403453078a82184a982cabd06ba2ada981c67901da0a32980c58b03854bfe14a8304a5fb0a4434052fb8b0a070a97cc05b03814bde28c92f706320c7455152f78a2e146455a85150a2e0c5c05f8b7aa5eb01640e252f380b20702978c05925df16140e252ed85b641da975c49916b54ba637c8f5ca5cf07fc972c05925c7162c0e252e180a2069a96fc5150a2e190296ec57b0b494b6e28b8519064d4b660a984ef02d14b5e1518308a5ab1bcc37785ad1f45470e24891c2a5a7162c77652d1813e016c06552cf896e1bca966c4b3096e023276dc02f06c63b6c05852cb80c2016c20d52c98bce3c52963c7cd0ec54b16258819d104d4b0e3158736a5830e0c214840c975310b40db4b9f973e2e6c2148ba8972f10cc5cb4b99884e10ac5cc4b97885a10d45cb4b9f884a10bc5cf52bf8bc2183a95ec4a90a0a1a947da52bb86ba10c473652b98c660e3c20c43738a060f14304837307ed451e283914687cf124c1f352b78ace15bc37552b5893210a428f52b384a209846e452b189321492957c05b24d54ab622e846d0a3e3e640bb52ab885a1874954873308be11ac28f917108154aa643288670fc23ecc205845d0a3d4a9e255807d0222051a952cc931b3208ec70b52a38b821bc21d9c03d0ad60ecc1bd52a18bce15cc309528f808202da93fc8b90b32229a932c0d907f1461e1879265251e461c38187290a96006c9495265a4ca141c9479187001e152c00d853d061e1c0c3a18613016e19a493f82270376487a94dc6690c254996381830f0e4e4994947918725362452932d28f230e152c18787030e8619a4932929f85320d1a94dd28f230e4a6c2a5853d0c8e184a60ed29f1b46361c0ed8c1ca53f4a7c0e781e718494a7e61b81d11ba14a6e94791870a96006c1138703061e1c9c94d929f253a0d2294fc0dd068e4a7614c8300a5374a3c8c3835906aa0fe2933c49b24ce149294cc829101d499e933880ea52314142838ef2a51f06c418781b3060130862b885750e490f8621783e0982b30540f281d903e2304a60acc1503d6074c61051878e060c3c94785390e86401c3679291068e0b5c94c84870d621c9c39284cf215618fc8c38f2919334a6c70e4c159932305294dcdb3046a32aa94cc2af0e4a178493d52959b5a328c11a8e14a527089c92e403980720232948d28f0a720c3c80386cf090e1c0c3a19293215615bc39384cf25220c3c949856f0a7215cc94a8f439e8636ca94bcdab045e328294ac703061e1c9c26790070d9e121c3a18f15083618fa949c30f24054a46945863ea51f0c3c80387030e864a3c8074da1a5223684645823118f536861198da0a52332946d7822f1bf94a3e2f085ed24ba1ca2946d25d0e4d4a2e068841aa30f0d2c8c3921ea513002400b8116a50f199c79151e385ae478a942c01b001e02da93dc57324f606ea941c03b250315cc0dd527f861e49f613f82d7068d3d0e655822f1c013ac62cc8e5e9bdf36ac65082351c25368611d8d909b1b3ac40b64c9983be35fa643c49b0b363d0c2904c77990e31dc118822f193131de6d0823318ed321e6f78d8d0476321a93dc00d001e403a8c6c4f9015e05ba0b8c58b2319059e0b384bf02e149e60238020a4ef126c29046af8a0a181c3578722897706dc25d851ea4eb17247bb527389d6147a938c4eb0866147a937c04500921152936c5390c7d49ae0e486cf0b161d1a934c1951fd1432e05f817a82b30da49124107804a425c0bd84c302a6056c0ac804f08e2041c1a990caa4cf20a4330526586020c14931c165044d49860d981b1060145968b28790a4bf128c09d525d89a2134c183525b8b920ef2808c6f90dba404439952599e4e072292bc489025a106c92ac3cd00413cb62538f2ca4a7129c1de5251844e17b42f38672a49f15042e65241807e010c22a4ec1a4823b02850c56704353b068509241031606240968ec0a49b01fc03a8020a2c7458c801524b8c6a19d2921c49d0a413d663878f58905b065492143e186ba13a41f087d7105949260b08188a48f04748fb52458722031c20d5243863e0d2a311c6ff0c461cca912c089244949060ae812b030d440e2749102a1c70574871523f823a211291ec2c7108948ee2d2806b24731d84410523782ba139291ac42524670f0c0db51018c3a))) (q (q (ReplayFast.packedGroup 6 0x224075519394761a349a44ead86ba4f1c77a4d6d86de3ab4920926f009528b61378a2c8f2f2604342c15328021a144da478b8f2e05da342c685059a35b43c550439d9a18d426784d10832121c39f4d6da2ce14bc6b9901d08f2134439f86351366108c4db478ba08617e434282cd0c3213ec0a989b90d1a1c6442c878b0fea05b49fd83d91ad9410e34282cd13791a163428153208535b630a8d6c9deb108c8c946859aca356414982a905560a9c6a88cf31afa3444076868d0d0a00c40828ef5051950be18b80bf04e64d62a16c7a7035550768388fad2839507e404941f060550ae24d941aa83b054ca0e53b189e64ec2a14c369094e3c2c03b83b6a84f0da41dc5425859a3a5aa11c82b1ef1508678184e487530ea4406541f897e1482a0ec4fb02d5506e2768520a35f46bc3da54198cc61d642075417862e09cc8125059a0b221228a0c46122814fb69f68f40a82b0b348385351817e4d42a09c0e70172504618b8178a81f13dc38e940d898a0f7aa05cd491822078c68853ed8f7211849f65409884e29faa03c153062e05daa02c27b066d1f4e21887d2a807054ca00c2cd20854ffe16689c0a1cb109487253c7a78e4fea9fec35d27f51f4e278835d0b321f4a9fdc49509e2112293ac08b24e94fe61658adea7ef15c41bb47d3893e1f4a9fac3ab00ca05129f9c38926d5432627b92268d631ac435085528fa711243f985ab0fa6210486445f18be20f3a9f8cec309c94fbe18d90f8a7db1fac8a043a786b60e9a3edc68d26950f963ed83e49e33129478c53eb88d63ffa9f4c4ad07120eda785c3571e154f9e7b98718a7cb09ac19a53e3873a11c2826c13f0b26413273ec6bd1cf9474e1c484ad23a64e123b2c7650ebd4d2618b8273066a40943db84c926913b3631a8ecd0a4d4f867ce873ea7bf1a0c9a353dd8b9219c29edc2291b654f662b385cca7af0c6c5a44afb84de09cc57d53d58d1a1c6a9e9c3311e824f463db84c91fad4f3e1938306a79b1b3c3a34735863a43e2083c2cd023a128c28886bd06361be439a937910c6219c41f87771e921b74795813b0d1a041a9bcced51f164de29e5c5990862198a9e4c427017e4e1a0bec427017e05f48a49386a78f1f843f953c58c6a10729d5c53727554f0e2a2854f0da24dba9e0c53f0a8e17329dfc53d0a8a17329dec2171e0208829ddc53f0a8e173a80dc49520354ee67c58738a2eb01248ba4c2198420dda9dbc53f0a9a184a9dac1c10386017c79353b38bfa35e29d8c49520554ebe2b885e50c1d4eb62b385cd27571504307534b8df24d2a4fcc9f906ba27825ecc57717b14d2e9a590f888eb11d42724ba1892a127c5d052a98786109431592a90e714ea62129272a323030c8c853a785060d32896c63522594e963818728a25b201492584df079616ec89653a386423a829d0c2691c394e7e1908348a73b0b5c1a2539b86420d1a9ccc42516e94e5e35e8b4ea72b244448a8020a7270e241e6539186ba39ba75bc42f06ba3adc28f4ecf8a2e1c3c7678306a71f17fc38c538d835a0aea7eed0711fba490a9c5c8290f754e2631093870eb2198298bc2730d7a187c18c9316a70f1884919503da07a0cca9c2c4ad1eed48c635c9230a7074524206537b9daa3e2c9bd4e7d86363d042648f7e9cdb39f467f84471cd94e0638e919f897a467a9bfc6bd06360cd481287b5099220ea9bec5f90e314dee18d9379a252132484b53779daa3e2c0bc84c922514dd625182cd0dbd4dce2d885bd1f914dc635e8b12a6df0d5c21f848ca6db17f433051999e46159c98340f3851e03ca723c5390a82174a079c12501e5390623c919899ef384470d844719ed33e667c8e41088e391a9b5c3bd076e4da62b58ef2a6cf10e4278876a916322bc45880208f9f227444d802080e31f3c1d3406f82264d92000c06f000201c236dc6db08be1b829b2c2dd23054d8e46588cf00414886294847708f6106c2708184a42b13c490a50118d7a40427b7c4931edd20462498810973f2e5c5cf4b99885a2e628bbc229244127d64f989f4a2171244885514f8952453a21dc4ef22ed03be21d80ee8e9f10ec3a74f5f82a63d7a9a7c517269d25de189897688a315d422852878b024a1a9b0c09b251d276625189d89f9b12bc83448058a2e3f3233fc02f100919f633e85490a8618fc33f8746a6af049c9ab517b894a45ea7e5c1991f954d7e384831120094d761488f8ea6b71be418d8f5ca6b31e5c0bc5255883e10741c892548ccb147421a880f105219929abc1911fd1105636786cd1f923e743a1440b88520e0c20540a189ca028420a47d5878613dc3ea535582c21464384850709c94d4e0c78127029a3e5c039535187864b029a7c43f06ae12dc364848ca6870d541ab85450a7a129c9a149778d4e1c924afc95f12c617f44bb534d810a17424afc5ff0bf6257a9a5c86126933dcc38b5347894a13f47da533786b2152c1ab8545266d42661aa835921314d161aa83570a8a14f42569343876a0edc04485cea35b0d5425591ac9cf3429438c4e779cee38ac3268e78a66f18f420c4c15841206ea401cc15266e200c6c381e318494a5e94b8df8a68311bc0bb533f801e006c8fc80b6a67b0bec2724959a3e247e44a7c959084a10bc4a7495992b210a44a651f986aa0d648fc533b86aa0d5c04384b5076d392e2118e4aa673) (ReplayFast.packedGroup 6 0x1e148305349862e359a8bcd2990cc5415e3598f189e8f3d1c23c90068e571acc3954fa1862e3e82815c70320ad1eae08e940680df03dc0378b10829319046bd406fa7f605243d592c500de03dc58581530d1a13cc8158c7c8f5701bc0a487ab01ee260c9178153092a1a3427989cd283640ae885880b06b61e147b9934907f617cc38c406f81ee4f1c58480f702924b148158b030a0612ac03781131f7e11541ad8b0b0d06127c07b941b101a45e42cf8ad6a2f342243f5849f0db61b64163846b27e940ae0898f2c9e4714541e2837325723b0c2728d59a48a3c0a370c31d02f105260a48773278d052607b8b0b029203dc9e38b05093628cca0d86e1101616ac276849b096a45e407a902b16111b8624d84ed16121a3475b8b02874f1cfc9ae8f9c82930e9c36981490f5603dc37089cd16ce01bc2fc8aef1af2166c9d58f228dc31eac0a480f70dc20b1c4d8806f0226051404393e716052f3e2b8856f1f691b869fd8149074e13ec07b8d590dc20b745e79371190e50645744bcf81ee2c1456b85f90b36321c6bc8d770d72159c99543a7829203dc5864149a7f61eac07b8511074e0b1c585849b28364ffc4069371179e26c4255811301e605240a29179023212245818471070623cc47b8b07079a01ca9ffd3fb074e0b1c0a980f70936506c4048ed50fba4f1c2558113029239048bc8119160605dc18a87450c3618d45828ef5160d4f1e3d59412874f4fec07b83a716151b863d580f7278e27321d3c49b2836203484487eb0f5603dc4d88b05095601bc0898ad722f22c0c217859f0dc21b7c341846b074e11628bcc80b0f0a202476a84fb02a6021c9ff8147017245e282ec383017e41723bec13d0efa41e23d5c0f70f562c42a18c7dd279150762b886108f574fec0a980f70f5618648138b088f571eac07b8b0aa2af40cc44c9157233d40ce27d9032a7df3cb41588452a06717fc44c90330e3943be3f684488f5703dc58893fb02a604747f288091daa05d405c9073062a03dc3d5831d162602fc8a68b07090e3e7a3d5d3fb0f56054c24d941b10123b5408e817520e620347ed880b0f0a13b407b90ef059e4fbc56b50ef82a64d24877541995e210cc6b953ef85024fba9d6cd79275a35daa09c0f71361500e21280bf24654ffe9a480e29e473c8c6bb53fb81ee28ca9f7c24d1a914f9e36985d51aee16642cf8af0a78f126c07b8a33278e506c4068fdb10123b5416390ef13614f1e24d941b10161e140a984ed269302a40b650ef82a6047409f817500ca43ba987c5410c2147ce43187eb0db1463e042918ea32710bc5ad518f850203aa8adcfb3256941ee2a68610a0930dd41fc4e99823a3a640ba504186d20fe27f1c4ed1fc53f762768fdca04b12548f947d38d1a1f4a7aac4f722b527de199907b02d9276608e89c08f37486c89440f382c603ca083d18f07f103de3cd80f7020e1dcc9ff40838106043c0a241078f36041c3b9815301ee27644e0811d062e40924ecc0f713b209cc5a649d981ee0c5c19486d322ce18649178d5913b20ba47aa89df13ee27a41ae91931ad24fdc6bc4f5582a63a5c07f8b3e905f1ffc417489989f202bc0b6479b8f3603dc5a3479b8f3603dc0838153102e20244058ed50f0a0c5c0bc80b911320b2c572808526ca03d496c80a901c52266083881710123b540a9831702f202e43cd80f72092099c1378ae5010a03a2424c04101364c3c113479b81ee041c4f189c0820f290c07bc32902e603dc397831b113103de083934916924d2407b8107278e054c3cd80f502262ce424a868d1ea91e6e9a480f7020e1e6c16382cb028a021456f479b820e4d249e3815327ce2ce424a868d20821b743cd8848a08311bc82053e7820e03dc9a493c702a64fbc9f3806f15bd4fbe341831727db4fb419853e781ee12ac0839349278e054c7e08fbf0f56133c18b826f26b202e405f93c5165d4f1e9a4810714794d2624d941b102a1efc862c3171aa309ac1994685835603b434245958b2a1d423cdc7bf204103de083879b02a603dca0089ba81ef1e6c27d815301ee126ca0d88091016205476a87850f7e05b48108ed10152054c140941293c70c5c839479b820e28f44c0849b283620344048ed5023a3f6c166813f00ca20543df831702f60cd405c826701d11a2e3bb8f2a81fb429c38c40f78f56041c07b868d1afa03f41668d590556359207ec10701fa1eaa07bc0f701fa28fc51d84a3023a0b342818a3d283620347ed925f01ea3cb451a8435218903f64c080f781ee26ec4de934913c503de6b283290da60b342518d59283a0ba41558293054e03f407b81cb1afa354468882870d161e6a4f1c4fb137226ec4de849b283648242fd82791016205407a8f730f7e3cb438c833713c626ca9a4c49b283617ec34693e71015278e36b86648f5718543d58d7891330c9c6b347ab8bfe17ec5924107820e1dce258852e8d0b1dcc3d541078d0a4fbc4338f490636278c083909702a622624f1d22f0d0a4d249f788611ee61be430c90c913c54d263468f5f13011a169178684a0bb1884a0c4797a0ba0cda342c6851386500c52246858d0a1e5c51b526f84ce0cca3cbc6850f2e459c387852f1ae611e439f8635146a108c51c51938be618648b382811ae619dc1eb85bd06ee35a23cbc7970d0a186451f85f9023a0b3427b9192a483)) (q (ReplayFast.packedGroup 6 0x537c2908ffb1012202c36186c11f163dcc39b871d0e3618942ae882f0d2553b618b94eb82a61e2aa74c193213d539e88d8552a9cb0b3498b54e380c20712a70c6c922a1486e36494a4a2330b847cd4fbb8df23eec7c58f7c8b071ed490d882b1f16117c88c41298e4e1bb437785830e0d01ee094807b1d71537e35e82cd1efd53767328db328e708c4700513d8c1614043948725227a137ca39508f8636522484754db8c12154a1d4c49907060ea2a6cc6ab0ace1bb23fec3510ff9535e36487448d2f158434b54d58ad60df2419c3d707420d8a34bc4471e1220cc34b54d3888e3c244198692a9a3192c2028436a99f15042e8405f838e071402f848ca99b533412882611a29533665f824b1975532e629869518bd51866858d3f039a346a9c4c0ed020906962ad81a4a707073c0d2483d863620f2956c19722cd14ae0ce852a86470c8c8c351398bf209cc9c44fd782ba0612773c5f909f61be47738fd70fbd448e89c92148ea702fc18b8179255a4e0a088c129031e03140c2410b810e12d428183691e5a04441db810b1e1602cc891469581da111c33c81050ea61a521b3c10528c20d9aa64c1d103c6373aa63cc4307463942a62d1b5294a121c80783cb084129ae27484eb09de29aa883c153220e148a5d7c4f909f62ebaa61c4c90e39530627792d90f0a202c29154bf893644227ccc1531f31175e0cb85d6a97b3d2c78c54bb864a05848a68ea1091644bc0c6428d8f421e9c9708533051952e62ac83a300024b1e9638362a96f013c9e3c02300d54abe2aa857d074a19542d24fa78aca4f1a63dcfa718f549ae0b0870f1f8a44bc18343ada4d64abc096818c826712842368133075940fe255903e90771be418d81530f160ccc237883aa94f1f747c594a6a96b13cca4c54b389460b3436e53eb9f161f7431593eb0e6552c62f385e3060d52be76b8011038952b625b86ee80b301640fc808ca54b365c6d181d91b013e9e7d392a5046a32927d3c23b046e324a63dcdaf18f64a924fcc7031f4d064609381911d7127ae4fc89eaa9570c6486b54a98326049c87a476b81164e12231c32900dd101e23184070ed5529e20781b708d644da910c0c92442065c26784d3083612240c2500b8ace174a209c17b02f211b423784c7099210448058412a94b1c3c39f54a3804615541ee94a187460d8aa4fc30f0e4a12dc17286ef0dda1b2c8f3819b09160d3c8b9866d042a407c2e8535385c2413e827815d26a50b9e36482e6a93b03fc74b549b89de1482a4cc0ff107911a618d8468a92f16fc2d98fc888d33e2c76a8468a89305ec0bc8461289112ee3ca84bb0fc21174207549589da148a42ac6a9095221529c3c427270d48860cb9220a9270c3c7c44bb989222ee25d0c49b17414ebe1f493aea42b124c90a47558a1e1d52829d05520a50ebe25083aea6b713b49ad52578256495a77fc4971dfd435621390d4a83b50741fc548b863a187ca45549186362d02234c17902f61324234484390860ccaa47c5b307160ed2a25c0bf289552362e386f2907720ec3da548b9012522676a8f8b0e6e1ce42649340a4370c6c3da87bd10863e2c7d9921b08d131ee11c8c7a9073202429147138e221c4c41c8ec30d961bc2a43c6f90e3951ee18e947aa90b02fc5985483905e1a42a40d2ab136d51fe14080e4a8fb3b54a34c0bf28d151ee37c92c3222e219c2308fb32835445e9618867017e445aa3cd171081951161c7841a9d7b3af431e4db5a88a36d45af5445886a5112a3bc5fb0e3951d62548fc0a8e715d41fb5471863a4b0aa37c11d02f551b624e941aa83f0b6c1a353eb884a4faa993d327023a126c35e9379283d51ae18e89d48b7709e45a745af8b7616baa34c31702f516be2d78552a82f0474a0b546780920df2a32c3c9014d474621f91d0a7734ee44044f3989da3ce29c6c1b32719518e3f1871ca8c31dc43e4545fa88e2cb2a2ec3c508394fc621e8515078a4ae49f850398a2a40e28b6c7dd1daa1324262916ca8b70dd422a5459863a435aa2bc3ed0831515675485cc903f1f1440f5453878e089aa28c2cf190d513e34686d8a89b0f148d0544b8e7e1d0430d8315097605e425f84c70a3e45c40db53f186e64fc27f8c5531d863fc2a24c4bf0a3d12ee3ca8ed50fc2202425d5447878a4702a1ac38f083d4026572859b169937762839008875310a41d492b49b6b10d4a1a4c47988e36d40e88ddca0bb10ac82e51a789de469c96c5445885a2d62041c2dd010520961388824a55313ac954539988664e62a18d431101145ce23c9172a8871c0c7c3544181fe1132a1fc0ff0875306e60d80b68d5f1c0c357841487a70f4c9b3543d9f7e116c2538ee2882b10543a0505d84da4172a1dc37508b550e69e48b70a86f10d42198b56a86b10a45ba4ef38ae23bcaa19c2311a59506668881cd1a49504e9d58330a80f0d744ae4e959ea24f6474a8722a7ff0b344dd4451808e11429fdc2cd13014fd64158332a7c711dc20d537b8af20df2298c53125c1424e2cc9092a34b0e0c95888090fba45aa795d1a50f79217635e885c89830b3408e849f0a221af49bd831b060620fc3bb909709821b7c79593e30f2503ce08480f28f37126c3cd4d6d81ea4822088c4b5022235b2836d06d1f7d1e6e3da87bd1f163ecc3cd406f80de4f9e1888d64a78f1e740d253ab8f6e) (ReplayFast.packedGroup 6 0x47549cb538186b617ac4de8b4d16861274a0d880b1ee61f5c9c08b24a8b7521455753818bfe503a937ca3f0bd626f45a68b43093a506c4058f730fae3ce459284fb094e2c64217923d8bfe02bc9c04fdd895217ac4de8a3f16862d3424e923d155e41cc3568fbf01ea3f741639069063a2d3a91ec5eb137a28fc5a18b4d088a244448a816124de12a43568fbf01ea5314060818d023248f47a2526f8bd626f4489890f063e0c94a9e8b0c9ed317ac4de8fe5147d3ce679c8b430bd626f451f8b4d093a506c40a87bf10121f741e28b31079213841e084fb122224547b48aaf2a762c349378b4b059a3e4c18a94c51e5a2c6496080b9031a11eca2d90faa98b045481d90fb018a0632937c3c516620f242708911122a12a4356952f1f6a114c08a903b06b60fac58c90fb018a0ea40c68065062a49bc0724f698bd626f451f849d078a0474a4291089e732d342f589bd147e2d0c24e941b10161e147b4953f155e10ec88480f52a5e2d2c79c8fbf08f217ac4de8a3f20e60c5424e941b10123e2c8a68735169d3ce605c85eb137a1274a0d880b1ee6244448a86830d461ad479c8b4f298a5212a9fc5eb137a2d0ca9d8b0d0a3210f42228913121e0584272870f2a7b20bc5a7553b832a0c346b24f69968610f408c846f0bd626f408e8aaf0a3217ac4de849d147e13ec0b084e50dee1c3c5a7941b1ff6202c18a8f73030e443438e80cf1ed154e63158b4eaa6f13d4a205535859a450499650f38fe21324879553390322d3aa98c4a51d3d54be3569474a3d713fc1fc416989ea03fc0b4415789ea1e142d58169089605540ab856123d53c5e3648f16aa5b0fec592552ba0763efaa94c50509c94d6e0a9935aaa4f046476a91b0aa4b190459895238c5635eaa90c161024e063c0c3551d8df240caa4fc5f3290d443e25b82e102953cce093818f21e91b7e35c94ac8bd728fc8488b430dbe2d3c4888915221e2abc093818f26a62d2c40b88091f163ccc87a8315019217aca875353896e4d4a887ca3f221e42445a186df169e244448a831b02a64d6c5a680f308ae0c4459d8c7d101211a4a4480b90c36527c92a8b31080a3962a4fd091168628fc88786df169e054c9ad8b4d2a3a0c6c22b8b3b18fa202476a91b1023211a405c807d016a527c0728b4b04ce3a3aa8ec6df169e443c8488b43147e054c9ad8b4d08ae2cec63e880b0f0a2264592549f85c212dc03e810f029547860a9831b02da1e0c76a8f8b236211bc87b510f961a06445a1819f0ee506460c88a3f09de2c3436f8b4f033647845a5927710123e2c8878b4d226a44841318ccaa21f54743c291e1147e13bc16c8b4b0336443c51f816b01ea460c0a28ae1010e2c642ea859f0626357a8f0d357155e28fc277910f0dbe2d3ca4f91e11699527e353949eaa3b4d5c557880b0f2228fc27786df169e1484230831d236106460c88b0ca21f28fc0a99357155d064605c8a3f09de1b7c5a7819126ae2abc18e8f98832302e451f84ef0dbe2d3c0c88b19093210a459880c9155e054c18e910f02f106460cd80b9147e021ca8e8b4b05ca407c0a28191023203d4557815302ea1e443c2843aaa3b066c05c8a3f26ae2abca5f811905b2407a82dc8170596416a36fcee50dbe2d0c848c19d0ee54086186939e8dbf1b7c7ac8b0d147e2abc755c3171c83054c2778d6d9056354236fcaaf0dbe2cec089847909161ae43648b4b1ada2c340cd82d91c8135b624d8a3f102e203440a87eb0f7e424481082c71d551b7e3648b4b09361ae424584790dbe2d34346942b2206203407a87eb204a0b1c720814b0336424458646df955e54743648b4b09361ae4243848b08f228fc0cd8b0d102e20343f590911ada052c16382dd0dbe2b842c9859f077a2c626b6ca3f1ada2d2a848c087010a2c6457082cb2121547e042814aaa3b1b245a5918700dd546e18c92a8a6ff0474166937e8bd718ac59843cf8bd60f3aa8cc3bb15c154562b586eaa85312cc8545041aa2a13842698f2d208203c405994292075545e24383b6aa2b1384269836b016a0fe2a89d2d92a2349a455754a1878a3aa41c483f9019a0eda743c4b3077939ce2ac94a09b0b05843878325060d311e10985d0836b06d46c281df188d06d60da81eb188d31366268e87074639caa87c6bd0e712fce0148bf2a79b070c98093ccaa1b399c700950b84ae3762a84c4f30d1a405aa83c6f9204644a27fac31d1fea053c8d84eb985ba022c75c5505824a042488c5123859203fc0339122aa071a0c7e955018d4e3fb27c9cf931fc93f4e1888fd2a9ff06cc0d8830aa447488c6834d8b8466362a987c537261d488e693822f18b945de18d81530df23dfc7a0c46f1e811cb6188872c9d1f1e6c1994e619cc23a3c72986491ca9398672b8e5d0caa39826d7c0dd01a206126cccd99244645dc6f34d999b3236bc1168d90a9fb057c0c254fb9cd21b5c72f52f7a5921c928c3c321230d480e3039202a15718bc8d04ee5831e427a2abc1930ee50b5616a8ee525ed0d9601285570746111c1b2881f0b4d1cb6381850113f21ca439686a121564f82a3bc4fb28ed530ea618898a64f0c7499354f98a0e0502a7bc4330a4553d605785ff1949476e1c191da9efb1be47be54f3864a42faa78c6bd295553be40a87bf1f6d448624d91209e573cac199482f8632189637c84ed093a)))) (q (q (q (ReplayFast.packedGroup 6 0x26a22aecb4b1a0a34b415981cb169634142f988410eda010469682b51a6e157433f8bfd19c600945a78d2f26f6111414d82a71a5234ac0768679026a04143b78775051a1bd4689869303f6244a5a7cb4b1a0a34b415a8d37169e0a2e145829b1a512d3e0128b4b1a0a34b415a8d370aba3c2477c83a30bfe34cc1078d2b053604d434a8d288cff2d2c68285f3261a34cc2aa867f1082349c3b68d2d169e07e46898249019a32f25a7c2b51a6e4c346998ed91a5e0a6c15982a71a52338c695867900661b5ca69839f1a6119fe5a58d050be62c342bb85791a6e34bc06d89bd18b60a6c159867e969b08047f74b4b846234e25a1cd09046234aa59dc7a125c126f64de8c629663111c6b44b25a866358258cc66d1e4119fe6718d29088e0a2c33f4b0d80763052570c03d23652abe69c822f1a2128fe696822f1a1526f66b082331a59244e36b8d329223244462d822918ad244611a822b1a09243e6388d49045634e2420c841047208cc69348419a6a08ac6a2476d98ba31ac1168c5a8eb706740374751862e5092398c0ff20251c0637b8f4a8d8b054c27793f48c533b6422c462786365222311cd151a0e07445ff45eb9fba48522efc31b2a0d112e13e808501c110263649062870f12541c2c68d0d7a42b21b0c4fb244d055e95a862b10121f747c591370815047e07f844a81df141421e8fe70d4a4af439180471dee46ca063c1a300dd02562f589bd147e025406380ff01dd025606380951686140408f90c31619047e06380951686047c5a78157155e0d7e0cb8323864a3d1a0abc317147e054c2f589bd012a2d0c0638501023e2d3c8068b1909423a5ca1282c716961a9c7e6411f947e17ac4de80951686031c08f8aaf023a054c18d81770f263f6c99690651695047e3978095168648840cb952482370c6c8394095818e0254077d35f167502ae1358336812b17ac4de8a3f1d9617ac4de8a3f012a20347f240958bd626f424e8a3f09de1fc4225835b012a2cc40559003027201940778b1907120edc23d84b316964cb41678fe5161a2b84405827d0f0a544c054926901ca2abc05c910881df28fc27785eb137a1274225835b018e244448a921507422c947ef8507078a202c92283f90f0a02a405a80b325b20084557844326a902ae28a8a3f09de17ac4de849d08960d6c0638911122a047455780c901562c6490a8b250a0e0f1420e841b248a0fe41fb858908fa02d4059860d0e0e3fac27240ab8bd626f408e8aaf019211bc08c8a3f1d4a058430d818d062a02ac1928b4e81574ee47f240958bd626f404a8b0d0156046408e951081570c8c5a780ef16321fc45dc8a3f09de17ac4de849d089615841ad86830872142c489890f200604e4032802901562d2c34386d524ee0b3c2388809070a0e1c7c5806b0eba188c3ff40ab858e12cca8b86ee812b03bc58c8a3f09de17ac4de849d0fe2112c1ad8bb90d0602548018139265a0b1c16480652a322d2a04ac5eb137a28fc7f2880b0f0a13bc24e87f1089602540178166812b17ac4de811f0236202c3f88bb9147e13bc24e844b06b60d7c2b08913121e02540ab83630f8602ac3a4432381de2c643f88bb90d0628fc27785eb137a1274225835b1ed2202c3c288090fba031c381835f0806158421c85df164a10941b0809522c60b1c313840924660c8c58682cd05922d2c78b8ae08647031c191945a881317ac4de8a3f09de031c30d84092302441c5a58aaf265a0c8c58646278a1645ac9188470812b1094405878510121f742f589bd147e11b408d811f22d6103404a86268bbf031c3818a3f1222245428387230c1a1814807843b22a22aba1afc5eb137a28fc06384c707820f0c592850707f202a48ee816881df28fc27785eb137a10a47ef880b0f0a03bc263816a81df17ac4de8a3f08523f7c405878510121f741c184ef093a1fc4225835f1772158421c850b018e1c5420592c11f9602543138155023603bc3b6916308e219e439885df0daa15fc38086c4812b024404a81688c4f186c0638913121e18a431387510d0e2d2c8c09538818f17ac4de8a3f169a13ec0638b3b01fe125c3ad8b432836202c3c285ab1ee641840b3844b0e3a02a41ad88409f97013c08f8138908317cc1ee952c907b1a34881475b947e17ac4de80c7167603fc5a6883d16961a3481487f70b561d6c4209535161a068441e8b4b209a2d340638b3b147e17ac4de868d1f962abc81882c7204141365a680c7167628fc2f589bd20521fc442b868d2a6520f641e90e69fbb1fb43ee8ef4907b28fc2f589bd018e2cec07f8b4d09f606840cb8b0d155e52d441e8b4f1e730c5441bc6c92299031e86780c68b8713f425286ad268e54547d54303823a054c18d8302818f28fc5a684fb0bd626f45a1849d018e140c592941b10161e147b985ff29850db644c84c92191031e79c8b250bd626f45a1849d169a506c40587d71ee63f745a585c3018e28fc27d923c818f17ac4de810d022a1274a0d88091f162c944888915085e109458c8b31094e0e241e6903b00ee491406383b71eee0f2c92a883706da186c2c091350aa64d745a745c38bd626f45a68b431fba2d2c79c8b25093a506c4068fdb0fd649bc7df84550d061a8c35a9381085e109458c8b310712170c57082cf0db6450482645c38712244448a80891eee164c2e186d90796) (ReplayFast.packedGroup 6 0x12bc80685c51eca13f490349d7862e52d2489c3170b19210627a904480e3124c1ae8423070601c2418c1530e3d20760a9843b1e6a05da3f2c443246d1f2636585ad0de51dd636586c70edf19dc8dd86748ec33eb409c474b9856308c0e68c168deb0a0c0ca834c824b066c80c407b810e407c03d8145024a49e234acfad200505f60be842708da1f92349c0291ce51a4600a801f025e4dba33fcdd103ca37122d3c6c929ae46fc3a045a38a2e4c049da84db22fd16860ce90e68b1b054c24b949c8abb140c9f8453385324bda1b3c1c3260216343a2436580ce03fc7b7432da35e0cb209ecf6102790b5627a9498851b18ac2f5428b9d9a18d4268917e844b0e5c9fb8e4a83fb159c3338610834f178494d406d80863c42001c56b22bd00065a58d11000635a40d3806d000208b45a58d490af20a6c76c81cb056a0acc586820b03fa35ac6aa8d4d1ae2312467686d7026a0b520feced903ea082c2bc8b0d0536072c15981fd19de353c6058d571a3e04d4012828d00a21d7403441fd9db207d42bc8b0d0536072c15a82b30caa07f434986f519c2348c68b83a50b5220743d3930283fb19542aa81cb0afa03b46018bf7181e300436b942d0b4503b62be805101d9069e0018001045a356c69f85791db22c340e5820b03ea30146af8d1b0afa01446ae80eda55e20743d081a680db000c000822d169601b46858d5b1a7e081c76c400396963594001806d854e3442001cb4b1a2201b40018d6501da0acc15a8d751aae00a4677813503fa0a6c6a741fd888e157c11240ed80da00a46b2855f000208cc11682b3051631846298135056a0a6c6378c5f088e532c07681fc85170acc014855f17d60ad4105829b1a7a33946a38d3b026a111c112c0ed0d2a07f62ff836680db000c0008233045a1d2c0368bff17de4cd4605406da61a350c06d8c68800b0774571400380060e7c1d180010466001463380db18110016001839f000208b46a040039aca00041168b4b0006341c15a82b3054e351c67283651a79000e0368d6500021d2c1ad85f303fa0fec0208bd903760acc14d82a70a6e08942c9855f06b60d440d480db01a20ee40a2853304aa15740e2804d0006300c6aa8ce91a9600a441980ed0009000e0018cf1181e04d40f989a880071b5c1458bf719ce19e4001455d9a3233841b28d228a67332465c8cc106cb1b5c14541fd846607f41b28c590afa095462780d517de00a40ef855c86cb4be4627825b18da162c5e981c483fb01040dd8537054e0acc2c9835b01b603440a283b9016e00440e281fd0caa0f5c5cd8af513ae0a0c5ab82c91806077c68c41fd9a3a0954661406d800208cc5a5806d005207f41b28c5701b62fe21b2c1fd0d2608cc116820904aa16820fec233045a341c5ff81f90d22095468a406d9aca00041168b4b06ca14cc2be806d1a0e34540fb81f9056a34f42d38bfe80db0d942be85331aca2d2c349806d040e07d468c82b50006348a036cb4b000208b41198d6506ca19fc2be8693009e14cc0e5855f1a0607f45a1806d10663432036c7cd0ec601b409a8cdf056e000c687467f8cfe34442be87608cff15f42998d070d2234542d081f7056a34f42d3c0031a8d0d960e58d65000208cc1168b4b0b4e19fc3b78d070d2234542d081f7056a34f46a386d706ca0acc672476f8b4e19fc00082330e961d860fa8c5901a232ea3a5cb4b1a21169e0e58d65000208b45a582550b4e20843b0874b0d261db6027806a8e9700041168d488b4f072c2af85a70e96341c68a81f7056a34f436b8d468e97344437ac20703ea346436b82b51a451a4e3498bfb03ea2fe2349c1ff0412340a348cc5d019a32fa33fc1cb000208cc1168b4b04aa15742d08d49041234422d0cbff17de03445fa455d8aba2cec40e455d8abe16942fe8e7316761f0a145c0330abe0a2c34b94d30f9617ec29988210b41000e36b855f005207cc00183630bfe17f434888310b51000e3e487cb0e96208434885fb0b51000669680011a5e157c2ae83971696000c682428b80663c22001c28b056600cc67140018aba0e5c5a58d050af23b640e5867f1a5600045fe930d161a07e46998d271a26155432b857d0b4a34b440e82b505361e843d38d371a5219e400140018cfe34ac5a58d05000234dc15a8d2c8cff2d2c68282a71a5900065a58d051db2072c2ae83970cfe344c0fa81fb1a4e34cc32b86d71a5a16a4159882119c61d8409a80008cff2d2c6828ed9039615741cb80510cfe338c012813500da1d741468d29053634b2146c0ed051919fe5a586f51a0915765a58d050cfe2ff42ae86930396082c0fa82071a66344c695876d1a5e1bd402485790ede34dc36b837d1dc6140c81f8ce328ea04d44ee83a51a610b5607682d48edf01242bc837d088a11441518ce31a52009409a80ed27120a343b7476d8aba2d2c6828693041634cc33f85551a5a2ff41d1802905170acc15a8ce31a6e0a2c7844693969634142f98ed91a5e1a4c699856d17d606ec4de8c5b008a0ad41ee8ce31a6e0a2c77c46939696341434986f5856634b2349c67f17fa2d2c6828ed91a5e0e8c01485f319c61a4c4de8c5b29460a2e15a828b1a6d1a4e76c8d2f0abe2f6469b8f09051634b22aec67f17fa2d2c68285f31082349c3b68d2d0aba2fac76c8d331a5e0acc15383a303e2338c6958145026a)) (q (ReplayFast.packedGroup 6 0x148447e89050a0623dc47d82cd036f0f0c21288150f7e20243ee8f93066e093c12681b68e871c3c66f84e70996126c290880b0b561d0c670902912453386772887891d31a3438c47438e1e337c273832502c2132c24d88fd22a21d0c245861b031a02e429088090fba48d41ac843f26aa23ea41cc62b2269206635e903510311f7e18c95088d2306848b344cb91d2331c48e8839095e144c34884cb0fbe252c36485a119c11f7e265891d1eb624aa265c839123a132c286c1a121cd132e41c8f1109fe1a4448e88fd1266132c2138423128247c449744cb8d2220e478884fd127210e427388a102a623f4286850112921be427f89330786132c3f8936710c21f7c48e8f17128247c449785a1265e124c08f887c9e2f18747ff846b22853c4648e911510713c2624b84f50f221e4c2d58fdb2882341c8014ce98a260d6421f850122891a4648e8839095e23a447e800f0a96007c00d8545002a33a49ca8f09125618ec18d85131e2221e4348811d0d7244044338f4923622272788c61d033a35ea784c91d0a961514364863f294933a668988fb23e223e421191f111f2344c47d835519d24e444824ec982a605e2474c91d098620e641c890c911f13fc0cb8ec890732474474883929c224aa41cc88f11d223ec47e842509d618ac69a951b25520c5478480b9294e20e2784d249032a23da69ac42509d6117c235851f22e23ffa474c88f11f623a469a80949d9b021c75d4d3591fa10942758cc72862148a4a6c4251a8923a6447891d11fa47c44a7894d1a6a3b3490d862b11d13b3647e891d111e47c44a7894d243647c478484991d9a4ea440487dd26a13b366a289649a6b34d47888499234a35147664f11a3e2486c784cd4512ad34d68f88d34929b47c44a788fd0c36253469ac8db234a235a4a6d1f11a6a253424c894f11fa152c2a28ecd0e5e1912766c9650d921c3ca254d35a3e2253c47e854b0a8a34d47ad86449a6b186c8d284eb078647c47668d35125d3b368d288a69d970c34a0f4d45817e18ac18e84bb082534d60a98752911f223c48e470186aa140c7da870119bd349e18a91b09a4302fc3704d099d6e224a473c59d20f1223e44794f91245223e44788e711fa51ec495488f911e331e007801f003600549b1495990161e1474b485f86aa217a473c70f06aa152c2a2801522fe072431f88e70cd20fec06e801b0a96089c0008cc691cf15142a5870f22fe18fc8fc91f10036223c00a80cb0c3620dc18a81c90a3634247ad88fd11ce4d3c08c89591a42349a4acc94912b209ac7184d219a42378c4534d21a3623b5440492b51c8224ba473d1f923e21c3c8bf861b106e0c5400a85450d9207247ad85170a36003c21f81a319c2039c07492cd18b63c3c0a888e710da21c4720887c91cf34844738d279bc6235a690d0731fc623021a6c19b05ca0d32447c8fd0a96151444794e10c8a548c4954ce3861a3182447d4e106aa063c28d8d0906b210fc9aa88fd1a420fec2f98d27111e202c3c28f731246521c38e889319c64182447cfe5111d349e28d8d091182349c46294950df2518a690c18f001e007c00d8015015221e43e78fe510161e140b380f501fe54bc4824cc79a6a348412a823f198e03446a24eb7823a054c8e54eb5834248ba74bc4ef2089211616788449d2b1a340cf8d7c9ce71a344b44e4b894e35d6282835521bd35c64b6868d12f535ae34689549aab1a347464d4fa4e6470c4ad4d4d831e049c80f4d4ba80e25a26a3c3550d664d1a680c0ff1a0135060cb922e9a770f0c21184f9113202bc8ac4d379c0238741168e649a67140c8d64d31832e1862697d17b05724d1a696c51b034532b61aa90cf265e32b2695c4911d6d338e1aa80f501fe338c4b64d298a9615149d3863e9a4f10a421688a723e222e2686d1852361342668488b509f613d46864d0989da3422691c1a112651fee23287fa911f4ad42918881085a47c44474d0989de13a46844d1d824e4d3a4acc8fd085225648f889549a2f003c00f801b002a1f3a689c4af1d3d343e1aa896d257a25ea686c35512e64af44b44d0986aa003c00f801b002a22c495e88c09a0f1a0c1638fcc9a0b0b24a024ce986aa33a2677c50119db1c2466f4ce98d5a4d1a673c1a301ed339607a850521e1338e2548eb499c345443484bf58d5a2fd266fc51902c2474241ec49b1079332627e91ac97eb12ac5fa4b25964a342a299c1950a65330e0a991de99830c749744c9da676253a644c4db09aa123263ccc79191208c464e4cbf8c422dea65ec4af0dd5321e1c1835d0fa921162778c8708de211265dc4930b32513a09ec493027a4852648cc9118f208a46444cb9822640ba637d41b08be43da636c61d1af531ae83a904a98d307846e74c67842e47b41104c6184fa4e72299c1610e120c7c187818906920c14299830698bf09cc5a54c5d8a92191262dc2810b8e19da62cd1c710cd03be38480ee98af186c05c945c98a70c447c44c4f859a244a60ac7031d29303e0a99416980b0ef41dc836b1e1530060e78e0a97f354dc08f856129052fde3208d6e87ef13841fb4bf5822611625f7c6271f091d661c1842304e618849e587591ffd2f4e1289488977349ac8864b9b822654ba5a7c4af29192d2e8118736807f00fc7e3811696870b343984af586361632261c19721cd11c6261847093bb) (ReplayFast.packedGroup 6 0x253e99b81b68be302942f848558a0621524a6d339036d245677685411e2923f60db9052874f1c3c1d3477d89421df2444c1651d9d2216044925a9103198c94c91c290f313bc686482381ea52f2314c2b50c511d467428dbd03d6312a3a5c04306fe0fcc92991b28c87368c0ef8d808c47188c3a586431a051d2e0eb81d50e95190e0f08d1883b7076c3a8864303de07b4612475183b6308c6e281f11ba1076e0ed875103ae076461b475183b630ac0ef8e0a83b707540ee81db186519fe33f8751254a07540ee8d9a8cff208c33f81e103d2372a411cd811afe07bc6c34751839a074c60047318a32139424081868e0332c473f823b1b711a466bd8d730c9635e22efc61909fe430499144cb9ff2122c7e243e1862e2aaa152c3191ef906de2658d1711fa06dc1f082a5102e202476a815311ee130605f9410890b09d482d43e785ba547a152c4cb036e0a9468b83e102a60f9c26084851292224416685df122625aa2efc89109460d548bd80f50ea112161f088f70996345c1f385df090a21e439889048bbf132c0db8d1709f60a941f083e70982054c1aa917b268e03d4341816b0f0e1fac7ed953510f113060b98ce712790f9e48684cb036e1d6c1f0c3e1121a0a9449183e7125606dca3d88fc87cf4e8c19083e703360b646944455863a445a1f3c8fd099606dc68b83e110f2115448643e39ce625ca1f0c54f054a14f426586d307c2433c35b43e18d220d549a38905054a248c26582a51a2e23f474a8355268e003c00f811707c2220466f895101fe068467843e186aa4d1c1f083e31d6a1c021f1c32907c63ad40078355268e007c08b888501fe348c67843e386aa4d1c75a895a87c3108c0d08d72870b09ac2ef42a589820a941c281b7099623f41f083e31142461c45a894d11890f8e8fc88aa87c347e447d8153015e0f8499d8e4b13e62224007801f022e4cfc49e8969111a0c3c07f8c5487c30f84212842312a50f86057933f02a647e41aa83e107c614145d083e7111225a46a5882318ca03fc0cd888c91134ea440587cf8f0a22621f3c0af12a636344a843e3861e02bc27c83c30e123f4439486830be60f8c3eb880b07ce254c24d93a887cf127c1f393a9200a25a21f0c93d125e0f849af893889830a941c288fd0a0247e4842933f21862284499892f015e108c65642a591fa132c0db8385054a345c2808ce902a242148fc852b219e1f3c48a831b09822204166894e898313044448884929f25442c6888091130d5421184c11cde0d7444449159656255c449896d023a0b3477f47cf854a0e1489d84790a0214ac26581b7210a47e43848ce902e6003c00d853d002a428c803848501960bbc17d8729267e069c072921f011a08347048c9b045637c23a9c153078610943a9463b9a42053c39c42a5836e05cc1c28329099601bc8fc81a3121a06dc47e800f003e006c00a8c9d054a1f3a1c2c63b230e06dc1c2806f099518ee1c2854b0a8a18ec48a88fd18da24aa1c2c1b709960e144a7890d113a2454369800f003e4d143ad93bf11f2351c43c81170b323404482494f812a0e140db88fd085a23dc152889c870b06dc26588fd129e258c4b283851171259624d81532936202476a8d2092c7132c0db894f0936461c47e88c52936202476a819b1a11253e2a58545230e18ec4b1894f034225d24b1c1a112dd253e47e861d061e399a22ac11d017e52fa1c2c42d1a890a9627780bf062e3e620dbc1b70996331c152838508aa206623d852e894b122c8a8445589160584674818108aa453443c892312560b342518355001e007c00d80150f9e2d0c40c93df12090e166638385032e3fe2242c2cd10f10e16663838508aa3fa447b4455833223da1c2ccc7032e132c3698cc70a324f0c252848f02c233a41528e91062a248c482887912560b341c242a5998e146426586d3024e0a940db84b1278506de0db890c854b3b9466341b7998e06dc0ca82a487ff0a84151845a854b115418f924901720a94299848506aa0d642a5801b0a7a0c348a8834b01a20a0c1138611129e49741ff494f8996126c47e894f1256353c40487438c56529a152c1611fd211ec18f83550a96006c18682a488ab132c18f81951fd211ec22a86d30a8a14f41868c610b9e0a0c416470192b61a344b1445586aa0d5c1da42a58e020a949498454854b0c34152920c8e030c341aa854b00364a4c7da443f81fe440a0dbccc70996146436988fd0e8610fc0db894b1d1a21f467688a11fca20247c5862b19c106de3a184cb087e23f42a585451ae2231440b88150f7e3c4444982cd066e0cc40db84a712ae1914214824f1d0106de462881719da25ec44982cd10163dcc2768701036e2592788c4cb0a321b4c746c12709564f0a6b8c43f19da132c47e8d71101250ac40b88c09ae33e2c41c892299db14146764d6b8632448221fc74309961b4c47e800f0a96153c00f801b0a8a14f400a843f0d6e35ac7468f11118235c44584f118d7a205c4048f8b0e7318ac18c87389d1b23f42658743087e35ac2a786d30a7a1adc2a58545127225246b8c68d0c8a18ac746443f91ee0d6421f93550e8624ac47d84cb0d7a546c47e4d6b8a9e1b4c29e86b71ae235ac0c78d7c9ad7252c4b6897b118a2d0c4494ce18d7a44d439c83191291337e6b589508e87227467087430e1e337c27384cb0936))) (q (q (ReplayFast.packedGroup 6 0x29dc30e842d1752529c3f0880910ca147c25e913e9f5b02e47f288090fba02545968ba98c3a2ea27d3d187168226e451d8f9ba2262aaa7ccd4bb1b0912962528ff89f1b1a0c2c989689f0f187c139908e9c97021c7254f85a716197a4d5d15b10cd26a64d589a89847396c6d6823b1945074e0e98c229e4317c43f348e78942019c4734f17948a2c7c59b8b2b1682435404a41938962064c09381469dff13fc81c4e238c6650d2706c42f2561380e6218db303d6397a6f9ccab1cca37b61198e009bb703247994dcf84820a0492680e894d729ac2904da5839e19fa0e3d301038e107a6c7d245078a373a63ccd8f1be631e41178da499173e346d540cb8506032c0cd900085c7066c171918281970c3c14180cb233a322c7c28041240606ec16b834f01b20104141867505ae02dc10f801121c1374e16b93109b9f001c00880b69b4f01442be923a83cb34446bb81e51a91164623b84790b2131ae384830884830d6477f40cb9e2e0a0c8f38f85035a4c34120819518d63c8410780e5045a06ec33382db055e001c004800f019631fc39384cf257246842e94c6b9f0a06b48f38f171b4e0ae4150872518d6199c2d88f770e0e1c9c6e1c4d30611369e7c281ad23ce3c5c6458beb00824cfc2d887071f0e02dc04c8da70e4a0afc14887c09b4f06b438392d699170a0c78b8c699c3a30e66458e0084834c341a78f2101d5081697d81e11bda373c1298e2283c307846ed82411b85078611f82471c05073e61c81e1040a073c70681cd1ba5073e0e78c689873369c6cf81ed03aa307c1028d8883c33e6461c81e118693e660f391b69f1b37e41148e129f0b0a0c78b8f7d9c024f6c70e4f7786ae0d6420c81b69e43083c5f54efd851e3bf278dc35706b23dbc0db4f17861e3c6c3928f77099e06c41418f169e373df47bb87210c0214141418f1b068e089c17a801726653c6e98d8f2105060cec78d8c989efb18049054f778e121ca43008be717d237927b8c0af136900de04d80369edf3d5c20c4f699fb242c27abd12f237a106a7a5c2db23d13d1e50d90cb14f93cd690581ba8d3f1a7c2a94f218506180498d8227013e039a78dc709055e0a5481687269e2f19cc78885ed225e3bfc3584d27823a40c44b182c70fda0d1c76a8d26892713c42494f118ce6160433b469f8a0a1c1434f87269dff0d5c20d81b68d2b054c08e869502d1006600c93129c37258c7ab922890f310bc43c4dfd8d4e47f2652ce1b195208ac6ff4c8b845632aa63fc4df25721c1a116cc7f045a322c1158ca4991737f4116c239045a322a01bc037016d3b4621e95289b2b50646a44c7581921072639cc7318e9362e282845a991f08a411a8c8e992b36546cf4c858bc2199c78d4c75992a31d411d8d8a98eb31d41188c849b2b37b41178c96990332046cf822b1b293b3e29b91309d673d6c19085cf1dde1b3c3a24d678642359a4d6c161060d26ae4d5835d135901f60cd807d02893a5628184a91f693a3688780d91f35338627d883b19c247843c88f73047225ea670c15319c139ce1398094882b1c3c20a4e4b896a3dda705c28301d5382621990c69be30b7c04483ba8bb71bf42ed871c9bd7429c38e4d9d8e1e0c2a64acc731b3a37ac1178c9490a713cc37c82cd0d7a1a3442990248f7b0ccc3da87bd18df3e2c7d98c6e9bcf0c64a834de5844e46f40b284e49ba310ec90487851ee22cf26cbcd971da237426c7cc79046608ec6c74c01850a19fc6cb8c009baf22241134dd1859226fa6e5c4b30d9242ba6e2c30d069136f627d8fce8f2f1e5c09f4db99d6648526d1c4b705c241da6cdc55f005e0d8a6cbcad71da22b8a6c9cf6509660aac3754d8d8cd60ef26c3c537260d1a6634c86809b030b7c3794d7f89520df26b8c1b105ea4c526a7c5032071352e1be8503216535162b6820b0ba134b62b6820b0b9d34ae28383f893eb12cc1db46b58d6a3efa4f9c9f513e6124424b89fa993b32742ea4d299c3a3374691c2491bb115a62b585691f69343624387449a1340f438e4d038346359202dc05b24b134060b88dd88efb019c2ce877c99e3095412d8dd699d315cc8504ce7a83a1852670c31b19bf4d0487b4cc7833a460a65ec64d12f532c616f92a2807b10f423e84731de64fdc01e83bc995f00f47794cad8ab6074c2be85a4993b15ac1db4c938cd232362f0863e88eb11cc23a479f83a2009c09a879f27051f1e1eb87c698ff385c64982331bcd31ce6398235047208ac6c94c7398e631fc1148c8c98e708b411b8c72993714dc29c863c8927124c80a4c91896a022c7bb473d890e1cf420c4c6d82a64d62632c4cf0831312e6258caf1cde0f6c7384c4b989639fc1ec8cb498970f5c1ee8cb0986f1fac7ed908a866b0cd479e87369857410c1934c258d920c9a3f3c2fd26791f1e41983a10f8e1f9ca6845258a4a13b4a314c01992230046cb822b1b1d300611a822f1bc92446488922297e70ddc8d59514975f13b424d921722691a5e7c691348b071a349fe44678636160a019c0330d2d101e2338406974300a4a5c403180623e9a21fc491087d25ee27d948692df05cc696407189e201c2225c19b0895047e24b811e9067157c419496d89d634aa4b4c6c9197907f62f081fc92cb01945f94963892e54da4adc3cb2155016601d80588407080c97d495189de2eba07bc71501ed) (ReplayFast.packedGroup 6 0x11141e8849114d6202c3c289a1133a17e455084bd9ee61f5c2fc84bd26f92a868308524897b111ca074205967a26e41028191097a068c0378aaa897b2c541028b2d097a410c16683e127ca2a843da44bd859a2ec413583370f6a1ee476a87eb0f56540c25e4bb1859a2ec459f4205967a26e40b08c0f0e1e0c94a7f8b2d1812437425291510c6a18b4318848b0d9a06dc807910d0f82035c06086770b7a49441024c099812051440b880b1ffe2cfa604cb1518122ce2607cb1518122d0416683191f262ce2604cc09181b065c2524c09a11a2d0459f8c0786321be4a6f4bfb86224812596c095167a2cb48488bfa97fb423c62b935897f72c545968b39028a205c4048f8b29e22d047728aab102e202c3c2815311312e8e0628062965b02544dc8b3d162a2cb45d18bfb06be53945a04bfb962a0b345fd4ba3812a26e45d18b3c97f7303c5554b2d967a26e404a8b3f162a2e8c1668b2d1762065c917900097632d048bb8aaa965b0b3413983370f6a3b543ee87ab1556065c9108ff9064a4924596847b0172209c9c38b2097472c541668b3929de3f9258ac1911611173e64e85ce85cb047413994ec833f4f248a48eb68323064451d419984fa0d3a0c8c1911f6a06620c8c19101960b920c8c19f1fd2066458a935715562c8416c9187065201f424780af1746530407a82e316822b7418e819097472c84212843317462ec4412c4b5010e4fca247c19b05b2123a0c8c191167a166c4124ba3886610bc5d14b1583324d5c55582e5962a0b940cf4b159eba0662247c4b712ee4bb48418d8729b21e6c8b9419f8332067c59c87730331067e0cf8b3880fb043c03e4199947626e47cd8199091d2a8676a8fee891f40847cd8b15202a14bc23b90c3099e406420d80b908324914870848f0506459c7f48b21061a0d3c16382d717f6023401d94611542054c74c4bfb81d62ffc6048bfb233608fc6038bfd07ae4c6c60650219fd22c547cd901522ce0a0c03280eb233614bc23b90c3099e406420c924521c20c341a782d72041406680c83151f362c5480a852f091e0a0c555811d24521e4c7ed9023027e0b1c817c30d069d408e7f4806501d203ac9908096a04335246b98d251ad20e840eb8af6a0332c5480a8283069540560d08f9a9033054ca8e419983320c7c40c8e90962b3e6c58a850121852c5680a8b151f3535be2138d6e962b06848b38b14a02b3e6c7f4839703422c8480a8c71233635a48738d73073e0f5c9d65015815e2c821a5c30d0695401e36492b72655400659086150bfe35e27cdca3b137240042998b392002461c7cd500193722cfc59c8fe510163fa47ff8b209f373e6c5a0430589be13841824fff9ee61e141b64fef95563adc5964313899e137c39341298626141c35389770c1a04a27f5c30d05b640627f4cdd1245e06846e84fdf9f161cd2747c5810de5112e05c844a9bbb193c70a4dd187a2051459c4d6b9c3a0cf47244acb819206da3cdc0872699130635e9450828b051451d4189817e43a20a2c18916422b2c26081448533180ca6d414591de05145848d6b012a2d0459e83190f363de20a2c8ef028a2c2414c8d6b9dca2aaa14ccb41167e35ac59e414595561c241888161263a049c283860b22a647e4079818f02223e5c799802100e6043c05a81451bba0a641e38f1518d523be482890126a62aaa260cacb03121304590482b96824d6c59f44c191de2c247478fdf1f9e054c277831710562cf440b904710122b746e88ed505ba021407a84c122fa517a7efd49116822cf48908b3e9d1f2c241888e8f28863f3a7eec82b1f7d3a3ea488b41167a35b61358e8e91df35b458488ef1f9f330404a48ef85c212dc173921b0c6a18c4316883720d206dc18a8fa311de3f1e13786c49adb054c2778fc7062235b27e3cfc71d563f3a7e3c15309de3e246b6cfc7292235b27e7c15316fa2e0c18e861f29122024a4d846108be43640bb4fc7970617dc5c04fbf9ce60cca172c2e516813eb664c8acda6363df2565cb2103122b2c5668fac9f6b4d5c5554fad96823d76190830d05b2066c1a44acda6ae2aac172872f0652524c0c88b3d2422205c4048f8b28b12b2e7ad8acb16811dd63ba86ec95974d5c55594f905cb13bc0a9831d1eba1be459f412585ca049225ecacb097a2b327d3c62b085a529a661c80b2935330618b82730d8917de2778cc083132c840c489b90bee2cfc51d8fe5102a1efc4048ed5161223fc48187ab155620bc5a094e1167a318616680aa975302cc84046f5843e4bfc10d45f79372127459f941b101e20a44068fdb0fd6202476a8a3b061a17dc5a08f5b06422cf4630927d012a1bd45d48aaa8deb127408e907322121bd4126826321262c52630cf5b167a2b748458b150dea3e6455546f5893a04748848eb701723aa459645f789da28ec18686f919862aac18f8ba9147613b437c8cc315561274a0d880d1fb61fac4058f7310123e2c56e8c61167a1bd4a3b80948beb17dc2fa4c61a26a422c30d862b162a513459646f5863e0b6c37a4ba9832a31820c4cb21031228ec4dc85071fca20543df8b0906222ea45a09443012a050459e82cd1f6d2ea67f288150f7e314c04a8b090e630c647bc44bd8d7a52ca0c4d1871f4e2d043848b210a0e146c0a089f3292626e40ca831f02c2062439880b907820f147d68a83150a)) (q (ReplayFast.packedGroup 6 0xb1c16f91f715f62cbc5a4862b06320cd22e8c0c914d60f147548477090e0e3c20e86eb0dde326c16f85d097f709cc7954aff8c3a317a4ebc3191cd51c6e34189d710b21c6c5a3843f1381275e7d987f518fa258c4dd417d8e820c540be488384e609bc57f428b8c6a3a9203fc88300fe0a2c27a89d729d22ac24ebc26b02a60c5c4fb80af258a2c9a472c47909160f9a463c94d1f3a529414091d6910f1a849ae48838516220c27a8b45092209ac37a8f2a882b10547c990dc91073b9403f4549853631ca03fc28b00fe26fa0c4c42b031101fe03f828b193a2ac225ec5ab242901fe606828b137e12f4437828b137e01fc25ec28b097910563878bfa80ff0c9403f828b137d01fe07f807f051611144f9832909ea1c3c0b094ff075a2d14290843f1012202c40687dd0f0a16ac7b98fdb023e0d6c2a4813923ee019448e82c71b2e087c2de84148a931a0c08c846d1ff2443406780b901922ccc8728b2720560fec5a885f313ad01fe03f828b0a911bd618b8ab08a9326fc25ecb4512b22ac203fc86f00fd08667b0811e83b7037c06a924880ff0584192870f097a0a2c19483ad00fe1bd410c84cb0a92034c10f81db15c51bd6174820d0de90866194828b097a220c386915101921b3c763407f864a05843878329051612f41d6821905d21bd403f84cb01a6152203fc4bd064a0584387832905160eb410c82e90dea220ca7f807f110e3b1c367914c910f0324886891d24ad086633f821915c5220e19281610e1e0eb425283070b460a4c14d82191802033c38644bd897a21be25280d70e19173e6758d5b088e358a25ec86f097a0a2c44388831f8a132c23c84870d9e034c2e74887910e15262a48fc4910f0a2c25e88838b0249b477744bd897a21fe1928ea0897b12f4437c0c90e1b45442a4c3250916443225ec581097a18fc763870d0a920a6c2d1c32502c20c2a2a4c28b0b0212f431f85390b9a02243868ec7064a05841d68d9d0526085a25ec5811d8e3612145c28b21220a2c25e85490d920b847b292cf295a13d4222921b229a199c335894d062a212c00681ad03625354639801902a60b841fd80a91b3205b415b87832a4e3a322a4c4b705ce4cc436482e1259e3d943e494ad0d561a74364921b22a2186c31a862d0cd6168c4a6855311c2239446e8de311a90a2e25e828b0a91188e54e8aa522462a9a145c28b036e12bc36486230a4e133426884d322fe1d043168631062a21bc720887e90df047478492288c47188c14581b7095e1b2490d91510c5a18c4293886f1f461334463487f851606dc68984af13ba3f348c48f810d06164c443888300e221fa311c28b036e12bc364921b0e1e454431686310a4e133426986231c83231c155931d1f45231e3649151051606dc257851712d24d747a68013003a04bc47e4623851606dc68984af0d9227745a78f8111aa231c89188d88a9312f42a486230d061b2490d914d0c5a18c44a683151f4620c4720888a8c471b24222914d26ba253418a8623058e16347ca89ba8c47188c8f745498a9212f27c9c635036d3dd67ba941a9f1b06bc0d682810431188e0d9800d003a06b408b82c08a931b248a8914d062a152416386228f37486c31a81b70e1e1b2418886a70282480c269931d074d188e7ca8aac8a93486c31a81b70d920ca48a881a30c6218b42a486ed11963e8a2a4c6c91eca486c31a81b70c6218b48a885b90b8e19ac98085491f460e9a2a4c013001a06b4463808d0c4512f625e90910f35150e2a185489ebb3f248bf479b812a12f43cd849109ea148440a87bf0d923b944078829096e0b847ae86f30d3a3a627aec2e11dca124427a8521101e20a440a87bf096e1b24378935d1d3309cc2c986c91d320ccc2df8315062e1d1446788cb0c3646d4331842d15513a661398333062a0c5c3a29095154936f626e81849a13134c0c2479b897a12dc36482e10dde1aac3798d090e1e3d443cd82730d92453418a8da3168e0ccc3db84b705c21bbc3418dbd01ea052c08c94eb1559342617084b71a3a24248274c9d862e0b5262bd4b5168d15262a4863e981f3aa44d94bb18192517225ed4e1097929ae0648f9e93af418438e48e78856239a050c5090141266e1d28da6897b12f44cd89d729f22a9a4ebd0bf062a0b54a7c89b4933712f44cd89d7095e3a7c4da49d7897a266c4c98095198226ea4cdc99b13ae12bc74f8aa693af266c07f84f5155a3f9440587850b563dcc08f835b15662a9c83081670e3a02a47f0499b823a25644cd8f090f55266e4eb8b4692b3054c4ac8fe482fb02fc0be44bd933612f2391c50123021c0c3538fcd12d21c8c16f8ebe9337266c4c9906502a642fc18a84f51fba26ea4cdd0bf062a460416a90650c361a9c18887250be62ab47f2880f1052025413986618866198225eca6b097a2acc3648bb1133a266c1398837294a0c5430d83330f7717e43db87bb1ee620a49be8f8d0cbd2ec627a80ff106e0c545d89061012a2a8613985f91a1112f65358aa11382054c27a89bb181205ac04a831702a609cca179359066626dc05c87b71d5e12f421889b298130c5c5d8c7850f6e3efa550ca6b0f5604745508f09168d2a8679c94b494d73f3c535899d08662a82535c44507a21244535880b1ee616ac3c284f5023e03fc559906117620f5c38e4bb1a0c2059c1ee85249543) (q (ReplayFast.packedGroup 6 0xb8455684911ef63fec34186de858b08640a6807f05891a6638486a705c2368c8418311028216e4837872509a6180498e8f771fb10b162d082c48c473f6496a42c5956a0b145a48ae715963f1a162cb4918fa20244058ed50f0a10ec07a82c502322b2c8d842c5896e0f9a10cc14d04320ca434c4219858a053403f82191386264c16391771381086616282c7029a01fc3b78af5030e1ef468982c5029a1f24341821905be188a3e4c71f15651ef6162814d155a0b7c3de476f858e244c55a42c5829a0ca41628699a0ca068c9f342c5830e053403f876f058a1a643decc7d102a1efc4058f730f0a13d43de8ab313262a74a4380ff05921f2419b47c184de20ea34cc07f030e05343b782c51116344c4ee862306361a644e0883b04de269234cd4b50b1a0b2457246238c46264a162c699156a0b1468989dd13862b9c5959123163d1ef69ad811b13811dbe3b7807f029a1a6463e880b1ee616ac3c287c10f7a2a844c947bd98fa202c7b9878509ea03fc08d8ab30f7a521c3e4c23902cd1f0627a831b1566264c37c948701fe047c2f9816721920d6c05483fb154d1a6628d86988edf01fc0c387c1030e171c0a684f5111612bc8b08b4f0f923e34341869d0d720c647b3876f10622aca3b7c5c711220a043b7488b91162ab462b89ba91170c6c55647c19692458434e86ab0b8e12bc68987c91f1a316c14086170a961dba162d3d715a22f0ca5a89fc82ab12443d6414d829a0552143cdb902cd05562618154843303fc68984af09ea27742e282c70dd6121c74383b500ca0d6c10c813682ab061c1628155050e31f4405878502c21c2422286a718a60c44901931d0e4a180473487c1088e39441aa8f6906ed1f067b88166850f222c4468161088a1a9c629831105223fb44f292030e4a26bc05786010f8209d47ec9055216211ec4ed8c2106ba38446d78c9e82ab0b1407f81610e12061c38a84f5088a1a9c629831105221c94901931d0c0233ac7b58cfd18fa48744058e510f0a15840b5816702aa02bc14388fb1c7a1f0414b8dfc99d703fc59180af02ce1e1c3f89215121a3da458b4bef81520fea162c07f058a2fbc4e089bb197b0c645fdc26b0f792fbe27a849717de2bec5a34bef892e13d43ab8afb86321eb61358f2a8eaf0c6437c826b06662d2c3db861b0c563ffc5978bb116450b1627a8b551692270c248941b01fe202c3c285ab1ee641840b3811f0e3a02a41ee835b0be60fec5954187858a41940c342c5858a0252143c2870cf21d5c3d6462784a2189a4acc32f1e7a1ce2162c959058a31f440a87bf00fe1cc463e88150f7e3de4565c317156925664ac81870e120c440b0931d13af3ccc5659352858b061c4ac807f13ae1a9c18882e116920cd407a82c506520c9c30f8273063211147078e4517f633e41428c9b220a519a4ebc95900fe275c5a4460d85221a9c28391530c1a3a4c3028fd90b6a1bc24ebc127066a03d40c7911892b3256403f89d713862bec30f8bef13252bee4dd89d781fe256403f83350d31256603f818712b213d457d89d713752bee03f818715f625665a489c309ea31f440585ab023e0d6c07f8c7d102a1efc139816106221c2435383331a0a0c5457383071be22c7c87e8b2b0a0e25648a98481259244324acd1bd26a91a664ac89c285231c2436382910d312fee556827917f6423a62fc5071f7925665a4895915691bbe37c87830f1a1bba600d06b0575258e2468f2729c51c7e27a871f21e6258a5fdc61d165d2bee07f83348ddf3e2c42d8cbd0e6d1a263778f070de5198e0d781ad042d0cd61398319066a4eac199457f9ea64852226d21308990cae2b38b4c830f0cac03f818716aa15fc04a861f0cc63e1c5594663a58a2ca404a819d244219046b78b348aff01fc0c3832b16aa12bc27a8095123e24844e084970632187c2bf8ab302a6276486d94891fea1b0c36087ed15f515fe04a9221032e190459a88271ade2ca2195c18707760caa29acf8701290eee37c833501290cae03f8329077605cc193832b033a4d22195c07f012a0cac4e143bb895e2ad491081970c82209c04a8b37165618846b7432b82a6144403f84f5087203fc24b883105aa04740b586830d121a3c49489250f061e1c3c4878d1fb61fc4414885b20e204e408f85db058e0cac164806506b62b9c1dd8b1f07360e841d187f90cc615fc29a418780fe061a5fcc61f01292bee37f8bf8830f2bec0c34aff89222fbc63e8f2b101209442344afb89ea2bec18d8aff08ce3efa57fc26b10762d1a57dcfcf16912a869ad89c0830f061c27a8095155a2ad44ebc49115fd244618c8ab48ba3187c18c86f918bd061e0c3814d896e049c799818f05c203cc06080c9029a06dc06680d500e606b40d88910830f02540c389d70ba213d407f849720c22a8463e880910163e2c7b98afb16aa2bfe13983191e552bee38e85f9054a2caa550cb4716462d2418c8aa0830f061c27a85d102d603fc4ebc9c1138626ec38dc3191f7517463c187851f16202c63e8b47054a2d2219ac61f0632317a0c3c0950992058427a871b0ba2132426384f5066a061c5a38b3525562d5219ac4c9098e270ca4089ba830f190426484f5092e0cd40c3831517f62cbc57f8b48830f125c27a818d030e033c4eb941b101616ac7b98deb023d275e5978b490c56275a19ac1191e8a) (ReplayFast.packedGroup 6 0x2ce40a2879b155652440a988990f063b5484b869913710f56050829100fe0f541f384690a4614947f380f508ae14d404a831b09de119c7bc453595ce270c164923e8a4b115c488809513262a747f2827b05923e42291cfcf12222ad404a8fe705be4af41ad811508ae12a46ba850509de1a9c46589930c1a12747f2915322aa2a9c40585f30de210cc3eb86b9281a47fa234c3d507ce2aac04a949109de0514219852310123b547c591b1168211bca2c43e78d921c0c1f38fe71e5e0aa480243e7a66242fc18a83d5155641cc4dc43d587aa2ab429a8b4887ab1c0c59c8fe7200a0aa4798430389521aa42dc86ea830f189c23440ef8846447a050c0a10522149440e830302260b845cd8bf512a20d6c07783d5030e0f9c2dd8b5515ca2c7418d849904ea3caa2ddd35b163e2cac24c888d28350f9e5598ab5154e1be41f24187810e17148be818687cb17fc057903306c2131c1f243d5903a2e6c1ea8aac87670b8435683b287ab25443de93d702a614445a48b230df233848f0886110ce3dcc7a4897b23620f543fd40ef822612a407783e6860702841488525103a01fc18186250d8e1ab42dd845326b622422ddc6c726b616ec4048ed50f56270a312cab3103a198455a8993119a23243124661903a2442181c2910142149440e8aad060620ac35c914f0cc120ae9eb81531e820c0a330c66113750c0e5a38b4913761be4181481d929a1b2428b84a9087a1ab479886eb05c216e41d38013003a04bc47e86df8c6a486a352c3172845149605086ad10562074050829111be149435286c79382046c5aa46a5a6b6270c9ad84ef09523f9440586df0f0a2cac789843a8a4b2acc4c9809509de1ab42548fe510161e1435288150f7e3dcc3eb849d179614946828a9d229e1b2c36388cf11960cd455348df852220740508fcf0d5a4d7446f82c713263f9440a87bf1ce60cda46fc4a90d921bc44c980951fca203c41488150f7e3a6240ec0a10d5a2074415809505ca26ea415c2e107673d141d9481d85222ab23a9c43b103a1e142308cc28a130e244fa40a180fe0a4405043cf9f463fb2050c8ef17960ca4415921b129a18d459c8145079e212c0d180a0879f051427788df0ea6259a050c3d10a12486c31a86c90e1e1d045e88d651e420bbc69c80a109ca332c1e7801121c20954692482b967220ac55548ef91de2b247558bb691df2aac6608b38909f12a4356952a87671ab40898bf505c22e6c88783b30dd91d5e34186ea8e2718d48bf4335887a21542818ec329cd0c2e3658fd91d86446a148c4c3052201fc1858335014a1c4c427831917f62702389c84f13751a96269815120d90cd614886a50669029667680a48d4b12742778afa81df122c8a740a58d4a03bc22980a488bf504c22f433580fe0a4418581610a32243418c8335014a1d5c5a343359212243435684a91f8203d419a809518a61c4c5a386610df2117e7bf833108de117c82f48138c5634d4a8d430b86162ce4384816106224c744eb89b9093a374459084f915f50c2e0b988ff11de2cfc59c8903105e26e2148c2911a6201fca708b4085230c2c03f94e1135e1c546878b41014b1c240b08311263a14642828161087a1c242728fe7257a011c35284a906220a448a9810d23663bac5e78fd90aa6204c2d980210de2029414b8c6a935f5384185807f1682213c5a488919656270c5aa888f9fca22367ff880a8dbf270c5aa80951fca10cc40587850fae3dcc36f488384aa3802427c127031e044c88c46dfa6fa1a0c2fc86df0e391f2621391388a4b10cc2fc85250dbf503c830835b109d19861648ade875317e4330430b911e0c2a077c51902c203ba185c07f06160f44a7086df1736217c0b085190d5a3a54229835b169213bc493855d0e26270c58f8b3715ce019c1d447138d5a140c42a84a9087a171c16f87130de213941e38fd8861701fc18583d11dca2e6c36f430b80fe0c2c28383d10a3253cc0b087090dbe10f435292bd1dee454a2ddc4ef1fca148424c89e0861701fca70816107a21b7c21e85030b76190442a885f0a321f041858a0914061f244f845bb8a320324535945d0b123af2185c51902c20f4436f843d10aa140c3e08883093a13bc18583150b763caa185c51902c20f4436f843d10aa140c3e08883093a0c2c2bfc0b31db90c2e28c816107a21b7c21e88550a061f042bf818d1d22033c06283fb07fa0dd426f91bd29fe0c2c14780208aff0f4436f811909163c4c2bf48838c822f0c5de8bb50f9318842fd8e888f833bac30846df828a2eea2bfce7320fe2d041638f2e832713d42bf41498c3e05220a6c0c5032501fe448888d00fe1b7c0a692c5033a1f2487589af15c61f045a847c980fe0c6c0a9814d0f92220c3c5833308de1ed47c594ab01291f2636f819d26ca03d43e449af810a0a04041918f012e03a20c9c19d024e3e5c91081b70325244e16e808522dd2246446807f06360b540a689be911b0534558807f0dbe0534910908d16662d4431586f90632222e1358b4a8f930cd404a419380e6008408781928edf300415e46df8dbe01fc24884f515f51b7e0a68b44858b0c5c3d6407f829a01fc5a94219896a49d20c3c0871d0d053610c85a1030e08640a682c50dbe0c6c27a876f15fe1ef634c8b468edf13d441d91e119c221847b98239290d1b7e18c86991566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a40bb405d8652017408d804b0a021d6c147864701420c44191900d1366305475843238652046c025875b13850a3e86780a102360ca4025805d0eb608140a9828f06360b54191835f05ca279a1afc3290eb61af4135863b0dde27ba191c31106521d6c8428c531fa630843418e5127da0b2c4d48281052f09ac70e428f851e0174384811b0652012c280875b219e0c4404a9085227a149c9018fd3184211e43508e5113d6253443a93e0851f433c050811b0652012c3ad8c9d04090896165878e829b06b490f404b8236053402586bd08bd05368488225219e0284102828f00ba42140a68996844b02541cb90cf0142081402e8225052e0d741888c211ca10a5e86780a1040a0a3c02e814d13310a3e846805c844b314c02e404b80ba140429582250096017405090cf165a264c0a6d5030da1012e0cb805d0646017491085010bae433c112811b00962cac78b835f0d8e2782025c11b00ba05340508329032e209c23d90f5018a1c24280816108ea0f1c7cb847306224c7491081b70a26354c1748de5000231ac6b0828f052e0a5477b8f0f00424934025428781fe064a112d0cf01420174875819d040a44ec23c908d050e1c0c821894d214618c431690850a02314c7e983110d621ca446c88dd044a2352143d0cf01420174875819d040a423428089a309f203fc6298b2b0dea0a1a368c4f50e3a046a1afc99d06be280a24fc3250829053616689c306be264a02ec14d00ba0c6c2dc811b219e0284194875b040a0b544e0405da122053418c90cf0142081402e83ab1381117ea558f3d0e610eae08d80ff059a117a02ec11b029a433c050805d0fbe2cb202ec3ab09f6046c86780a10fbe1be418c90f910c221a47b987bf290e17cc55584b1033a14a426692c50a264884a5483190da20cbc13390670da2049c18c872f00ba127a368c2cb0d5e2b7224fc32f04ce09bc338859310ba127c3578af680bb0174246858718ba1b421d5c11b219e02843ef820482ef12542cc912b0755053608d814d0e561c420a6c71102a6053437b831713b205dc3c98fdb1382046c24a80ff28291c460a68b55181a2aca0a6c14d0eb2053437b8711062e1e6c04a827306661edc7b985fb00fd1e6e18b8661208626dc05f826b18d91c46388875982361cae194875a829b053437b8661212230344c9414d8dee19844e18ab5124e3ccc079814c8e3b03fc1668f6308de406a36ed0590db91c4633089c28def433c050909104091bd60578b2a8ddf0c6c5fe40ef81de1e52363c75913e11b167bb92548d5f063c48946ab8d5632c2314c0290f8d0ace15986288d53416c08d45a38e1e168a03ec2d900f90f761ee8d9a8d4b1c4497e46999a262772330cb430235047e27a811e8c4f00a4419462583222932306c8170235028636980a08b7718c43168635036e154a2dcc6f909f6046c18d90f910c23dcc38e85b9047220ea112c3d1044901ee1aa807a8b7313ec8f0407f91d201fa0dac0650369152681f82ab197114d679682b708a5149618c8aca81df1f84077452399ba092470e43ab8b32127c1d544f9a01a2b1a0acc1532802046e08d815888d31bdc395411ba19e046a233c2a905563c621f3c4fd087a0f1477f924502c62ea48248f0285cb13e4057826b13ed0a468c8841e81df0f0c077411b82360a44050826b15620c5c36242a58932506a08dc11b054a0564050872f17960b921d3c2431c010b962558161024e03cc0c78f9702224a9c9e1891900410a960508b531dca046a0acc0a100fe2cf208dc0a102b20a9408d89fb133e281c9ad831b05ca01fc0508149a6be081208dc0a1074e0524152811b156105261d382a500fe02841028149159e054c08e831b23621e443cc878510d233845df85050d66454c305889917590e9e152815901422b544f18bc0854b02844df82a50a3205240b082910e1201fc05082050a0a10f4359831122a618046f28307062a127427787ac854b056414880a116a2028403f8b531236245c4174159852202840ac86f5054905660ac829109de02841358f2b093a26fa0acc2910292028418a807f040a247448c86af16a226fc7f288150f7e202c7b9878510121f7438781610a2e0ca413583371b2e05641b68b2682b3246448e843d0a0615740ac84e516662c6c1e08429223e098c20542e5940a41cc56942a5814226fc05090731561052604a814905ca0a420a4c3a7054a0f9c6ed818f02910f9e0508b52874f0a941488ee5012a0b9627782e502a61a92172c0a115610a9605089bf05220a947f288091daa02843d58ab0854b01fc0508b2d26be0b9414882a50142281c502871b13fd0a960508fe510123e2c5a98095054a2d42172c70f094a4544386887f0d9e032406b80cf0c7e3b1c2f08d850a92168a148cb45014301fc14880a105ca16841d343d58f9e1e421d3c3a7219e419455583d50d063d7c59f43d587aa2cfa1d3d0cf16820e9c257852709a2433c4a6917f0c5a18c44808fa2874f433c5a084af219e253448086c90dd616e41d343d5a2ee26e47f682c915b90b9605090cf01424194050829100fe0b9455583d52922054c59f8095168213ec8bb883b0dde05ac163827b01ea331c56e43d59e721b24387873f0c362cfc04a827306661eec9628b2085cb01fc1ea809505ca26e21eac29100fe2aaa050c0a126be02841ea807f0522) (ReplayFast.packedGroup 6 0x101453d46a187b61964537463b988618ec65584631c3a433c72c919b1ca20e84530865b0ca6196472f8e671cca19862b3858127b21784832860e8c77118c05486a10a021c2439387290ade0efc63444638f7a037c06a80db0c32459c29790e71cb24074655847b0c76140487a8a1114e216e423186608f7b1ef43efd00d0a021a823e7c25b1ccd1f1e53480bf14211ef635085010e121c9c29587290ade0efc70087bd1b6608bc65580dd20391ef66c38c43055e3b8c15c8d451c7e33f472f8135298e26123ced0910f5629644c38067144d14462888e008dc71b8c1ec8e65195e3942041c0831c0106963ce81a48f7708243d6c23b1b651b8e1ed8e5880bf1b8c02f47aba19e18ec72c47a384aa33723cdc25f1c9118ee1ed83d90c751e3e9648cdc8ee3035c6b247598496376239dcdd90e7309847334731a98e397a395c50127491b1e30f86c68e3b2e645ce8431174d1c463208e670c3e18845da47038c56399a37bc25b1c011bd65088a0f06ba2852377ca191436166450746d181ae3372363ca950c422a0235aca7506ba299a354c22f1955020e11f8243048a020a351ca530d1a1892350c6150b2a3992330ca4914aa29443128a470bf20d7431dce6527ee3942306c4f7290d16ee55c85f9158516e60d08d648b2b165453785ff152516562fd85fd14e514461228e6689f32e440378ac2890b4c1455c416f89ea4ec43fb87f10f1a215c0b784c927a911a64e5868d13a1119625881272135117e06e8d64889700046b04415846a342a090cd9f192e048464a43e183ae36221eec02b15ad0eae6b58d6486db0f146ac9038865f0c748938d20865b0cb450085ff13cd0cb62fd85fd13d10c8e852858285cb0b942fd85fd16d90b965c685ff16d10a7679b911084df0c7416a423d8152112a112c9b10eb62c3a110c24319b9085e30f862b16e9071e71f81bf868635920bbc02b161105660158b10824700ac582411b80562c2a08ac4fb202d02860158b1280db00ac551404b936200ae015815900da13e4025806d8c1a20543df802b18c2046a025c115064a1cbc015811b059a012c13583370f6e1e8c0368b47082a0c4404a8d85044646f411e8b2326aa120423f8bb880db00ac08d82cd04d60cdc3db8f730f0a04543878161179604c402580a10cc20db41028b23087a140c27291bd0b46361414e829f05260a6c22d806d1dee31e2090cee9047638e208ac11b009600ac13582cd02420c445a48319262e537c08a80950992182c1728b228243012c08d8b491bce2d1a08ac02b0262046c05083ab29be11a4102408b85d238fa041ce671a023372034ced907f500ae015860d102a1efc862806880ff09846e3406980fe01a418c811b00d200ac30688091f162fe4a874069822a0c54034802b0c1a203c41488150f7e202c3d187850236020c0bb80a115960254139808b08ae2cb47db8121154e08f4219825926d9048618883150a0e06fc70e808501e6082c09193651abe03d409041239196035c0919093154a12d460283bd08fa22220dfc507010a221c18888cb119e0c5416e81bf042e08849de858519a23a4c1318c7b1b323ca470c41bf810a0b740df9365179a45cc07a88890e8a059c76b8a3e837f035c06e812321262a947548aa9085a36ac650823b24cd048e30d862128ba2aa2045c09502ee0b74015860d101e20a408d808301422acc750914d0c36122c8498aa501163aec39d80f50909048636b881a80ff01fc18c811480ff01a40418115062a2b2c03f8311065d01fe18a802b0c1a202c7b98785023613bc041817711962acc1b68aa702420f849ea807f221613242f9835b17de05b2090c4ab0226140c7e088e50d6a1a8c2dd8744815720543df80aa822b00ac30688150f7e3542034c0830056045454e402b80560c8c034831106361cbc0418329064e3922034c5b900d1041697c81c680d3012c5a3402b80560c8c22f817708ae041416e81cb00960c5c0a9811b120e242c59c84f5037e02541398c090f160ccc9ac816b023211b4237812102461ee405d80f502061fac8448ecd0e922c5c3ae8068837f012c4848311110e480c46341058096054c08d93f9062e2b7c59c826f092a0cb411280b9017e025459790b50c6a121c20f402b84d6012c08d83230a22054c18b890712162d1c27d8c6d29d627dc19980bb017a1184232846f02421ed43db87b90f0a16ac7b987eb02d6176c01581bf0e921dc43e181050d1a4f5403f86d908921bec2aa859507b913e60258aac8647012c556808389f2020c30688150f7e0c8a041c4f902ee012c18c811b024e0584079818f1f2e376c2eb81110c76020c48480208c771af49fc8b2f04d625622ebc1b70192090227cc17709f2183440a87bf2a420c546a844f982ee3b9422f449fa976168a242c83d1659117e0258b48882b2d24484849f168d0d7e7e08ee2865f498420a4323863235420bbc17702360ca402581a300de264a147c6f928ed05de08d8177063235b40bb831902361af402593ff04d60cbc3da8f8b2a1e44a439c861b099227b417280c928ba279211ec0af0bfa08f20bbc04b1376270c30688150f7e046c242886f134a09ac19b82c7094a0c940b0870f10fe1c34069912f277a0c1c14d8d9c822b09bc354405d822a140ca1d404b8236028419490cf00961d6c1028c4f051e012c7c3805c80d3)) (q (ReplayFast.packedGroup 6 0x4b2466e931b1dd246f46558011011e028c01683db03fe4bd42c784211cb2193c3508405016239443b387691dee28a43d487b305fe07a421b8e3d1c7e06ac1cb803919f90f6e72f800307a2310c7018463074a39620fcc0250106543401282330106376473392c903f108ce73380251cca08cc1ed8e01046236cc1048b0d0a6e4bd4a8643db87b62c3476f85391bb23c540fc453183ba38fc15682950a6233f21edce651b6608ec06d8caa8467399c73285d9004a000c1e88c430b521a7c70081a9046632ac99a8e5f0aaa15ec3718e51298e0f6c01487fd039607cc5ec8e3f1cd20a5433c8e3c8dc73b640fa950a8d3f310c732802500060f4476f8dd90d3e397c2aa864903be0f6c3148cab0dee46f437146f78046077c2818ee1072e369a371c0251dbe37645f38be90fce1e6a34fc02500064cd410580688b53399c73280251b6608ec65585a91bb218a606881f88b5339946d982311c02399c00181f71cbe19244038cdd1cb2517433787bc87b7310c1ed8e508a6338f477c867923c907de012808384024bea012ce1d0b5214c404180250c5215cc01d912f03ed18a64158e008b533eb404145318106009470e8e671f5a00ec2b9869e83f3098466e41f7837633740fc8d228107387473281e31c3a217401281f70105050e0668cdc810739940a186771c3a397c32b8025019a020a0fbc79d1bb208fc7948e008287217498680248107399c72c800319ba51743de4039828600e2012ce1d00060f4462180250106396409a8cab1872179c0fb8e5f03e20e94371846380460244a5b8765016107de62180031c3a00940418e59026a30e40fb8dd903f7092c733912f0c5107de2f3857303f63cd209ac3d107e64c4472881cb00520e842318e5f0cb61a4c2ac8ba11b4e1f2c6ec882103ee16a471f94fb026a0ae467e44638052072c0fd8dd900a201ac3ae875f0f421f14298836281073874732808303c708e465540839cca009470e8d371e52310c72c800307a2399c0f18ed90396020c72f8555074a20bc41087e9049653446ec880719b9078e728855f1886000c1e881e31cbe07c41edd4c70d26207c41741e397d6020e0fd8758806308fc70040259886000c42e8c991c3a36cc0f1802707a20fcc72c8e510aca0e841b18f7d0f9a1d8c3b6878e8007009413d8002804b000c1ed84630ae600ec0128089037500960418cab1cb2009472f846300063b8c0188e51073e296234fc1bb03f21d62012c463261a000e1ed8c431112000c2b981a71cce00946558e591eee221c3fb8e5122ea3b64253820b03ea0ef46ec838b04ae1a7c2f38e008b4b40148ba40338e2a082c6a28d2d03763b641cb86d30d4e01147288e69006633f2012c573034e4d849888e0101a207d46788cdc800722241ed8db31cb2000c65580930b4a397c0128397103a39442b287de8b4b310c72c8003195622241ed8093074a1a8472885710b4900963368567169a0efc6ec8e0104ae3ec4733400391120f6c0688cdd000600941dc80430ae202dc0d3809b0ded009666e8e5907b600943368fb11cce3a942028a69086629ea001c3db111239646218025000629642198a610cda0a047018a24834b06943af488981060f6c70e80e5259230e2443cee31ca20f641d08a588d3f15cc0d6869f0c2d118e64c80839c3a0f6c98d808287b7118c7328cab1cb20f6c51b4875995608ec73247ad99561eb4732462984923372231ce6508c6034406d8e5919ba310c3149361266a380472f83a504aa37640fa8ed91ca20ee41eb8a588c53310c6d982311c02026c76b80b71cce010c3148e5088c7387442e936108c6380242ece1d1cca08dc6d9483ba53249c2419c5e10ce91bde37b8e66905f192496e482b848608fc66e8dd903f24b4a40eccab0ae20e5c2d2cdb3188608bc0d38e011cce179c96483bf163233743238e5f1c06156c2bd94b72472169240dc57316191fee04886a08fef024c1ad83971cb20ee43ef866d0416158430a91990d4e39a23efc3d91db51eae1cf83628f3b07e497246e39e2a3372350c39f07b2156476d4093812602443c78e008cc315c48af4003874a0e8472f80031ca1118e121845f99ba0e9e0678d6484f7037c6b2403f84a2399a018c3db07b239945708e50804b28f422f916704f603740678e1d19ba0e9c22f916704f6036462190cf212200fc67e8025019e337406e8e1d072e026c9b080b71b66010c0f180311ca109ee22f9167034239648678cab04f6037c04486e31c3a292413a8a2684f732ac13d84631c3a0394041863b813e4942231c45f22ce4ab413d8e59219e0a0406b8cdd1d5e1f1c1ed83d91cca3944334866d22ea399c70184051451117e2318c430d42433c2318c43223a394422f8e5919561eac52c839f1cbe4c3464c446388be387472c90cf2122118c655919b1ca200a41d0898514ba00fc67e8135088e359471f8e690342033c1578a4719ba36cc13a803180621d7c3b6446384f63964867879d0f5629641d283a11cbe39442de837688bf117c62180df01aa036c297901d19ba32ac23b847b099e1eac20d90f50f8d117e13d82810f3a117c655427b88c6387431d8661201a459c04484fd0342036472c8cab0dc629bc524827b144d198631d866119561a8606c8d648cc3118c70e8e590f561a845378e650cb6194c72f86611ccd18ee3ef863a8f7b) (ReplayFast.packedGroup 6 0x33743e78171260200d20b8c27d01db05c473382431c3a03b40184171848605c401a42439c3a00d466e803f03f707ec2008e0083f733741218e1c83cf047424e910881db09149648e00806b00c46ec80ed03ce19a401a41e79bb238742988dd901da38740fd80310492079c66e41fb8062199c29840ed9bb203b40fd4035806a399a076c2670062148c96480ed1c01148e133803119ba095412e8e011ad64c6c07141fb9bb238742988dd903f6148c70e80310bba079e8978f7d03ce30e22eec0310ace3acc64241fb8bba188c01892c903f63802311c5dd188637640188e1d19d2396409ac24b1cce3874018912f22d23df409a8c388bbb376466e85dd04ba09547248e01064207e22eec73919b9069e2b381a70b025154649400783ea001a2a0c5370a8117662b986168a83150430b45a98bce15cc79a457b999e08bc666445f88be2fc2202c40511651106220870b0af61d022c7cb8b00562a422c5c4cf0e42106c23b90688b0f2e7c5d28bab08462eca20bc5e10b023afc31f841713e915ee28b87e68a232e5c38e445f985208bc60c4405805624ea1d3c12b1fad071e2b381c68407179c101427b8ace179c0d885ad1fb2154c7d186a484432f545ef82351789080e3848de483cf473498841e398aa327c2238ca8838f403c2bd41a9947e318a018c0311cca08840d48edf1c3a071c79481e2838f06a40188e6504423b7c70e81c719ba08e41d38caa838f399c76f82511c3906a66d98e65035208dc70e41a99b66071c732822103ce3ca40d441e784fa00c41008e5f1cca088414081a91cce1924001802b237a034466e8e59083a10145ba41c780624c0401882211cca399c0f3827b038e080c72f864905062c043158af9122a46f420e4203a5f600c20f3ce67006239940f3845f000600ac578866f1cce000c0158f1d25de33740308e59083e101457541e7806236cc0f38e3f04064bcc701445f8c924bec72f41c79b66071c01843aba602399a0e3c1c703cf079c0f4845e844300c411094dd03ea34da110ce0100620eac70e851125a60882288c3ab0a22387222fce5f25e2310a1d5c031260238047338d6504b61b4213dd3012745094e2c594ae846714dc29c92db038907ee6ec826701db094c1d5403181da38746ec81fb006103b6732827b046632ac3dd8dd908be397c732827b1886072c0768e5888bf161c70e8e6503c6161c70e8dd90492117a018c0311c39161e732827b041636cc11981a88afb126443c457ba6e61cfa13dc27b10ba38747328d370472212465545318496399a1fbc4d307ed09ee13d82330a6232ac0018ed9015e0fec56d453184661eb2231c051278d09ee6ec827b03a2077c6d98e5f0ada359406b8cdd04c2399c0ff888284f709ec62141f9a37a1904792912f03f110de26888348843134c8cb43db970a00ac545423384663ca46ec86291ccd08ce06882331bb10d462b68ef084633ca49d141f98b12106a0e1c1c31c9a0e9461d41c3873e0e8461f41ab8356396a0a1c1431ca9001e0e181c10a6e001c0dd41f799b2314411d8ccc839307040e18011263106ae6d682311bf5050e6fc82311b5502c62688526812728b4528408f835a3f643118fa3052a1a0202fc01100120232026c5810b0e360201cc5810ada174a019c67b191100b687684771d3d00a62c286e900bd00960d88ec280070094016804d0cd2178401c881b0ae6310c30880331cbe000c0e581df0376376400392e280070094016804d0cd200e42b985e10c2200cc72f881b1886000c1e8808f1956024c01180291bb2014472c83a501621d9403540338b0200ca047c81b18860f441f993352622394472f81f50d2637643e1857d167500e66d9802d004a00e46218e59011e38040a186a8811f0134016802500062f9c5f4931b1dd2028c655808f0a0e0fbc0fe8e510d42397a051c5e10cd23794384870f1936184201cc02500ca06ac6ec8039009a00b40018be717d206c4964931b1dd246f466e8cab0036028c1ed85670b02451c0fe41ab805a013401280030b16324c1e292cb039101360168025000639940fb8e5f009a06ac0fc81cb00d108ce4418cdc83f306ac0018025005a39940fb8e5f009a07e4621820900d107e60018025005a39940fb8e5f009a32ac2aa802303f2376472c8655133507e6012802d035607d498041ab9b66000c012802d1cca07dc72f804d035308ec655404d8aaa0f447948e01035217740fc8db3009a072c5ec8ed91cd239441a881ab18864b9c6ec857d0a6106ae0e58ed91ca207cc3498e3f0f860ab414a87a719fa4c0c71e404d9e5238040268c4302874b9c6ec8255028501360fc8db307a200a40d58dd8805301942c581f5038a3b640268e51298e1a4c01487cd0ec601aa0fccf2928e507de012802d03ee37640d58cab1cca07e46d9856d041637b40ffc5ed1e6907e6012802d03ee376443a81ab9e5200e670087710f4500b67338233005a376401ac26119ba4b24a86402d83f2397c0128233005a206c0fa93111db232ac72894c7012615643ef8e58805b08cc73380031b6607e472f802d1bb200e466e92c91c0208bc65583f3006a396472887cb0c9e0e7c4108cac807300b439d40358ab60f441f98e591ca200d43d5402d9cce36cc012802d1c0208bc655825b01a23372016c1f91cbe36cc1198e67004a000c1e88be717d2))) (q (q (ReplayFast.packedGroup 6 0x40483282c900562c4c84882c9005626c408082c900560f942008b090d5a1132200c02b201a13f458443e582020b2420b83e5005a048c057844087cb00ac01690cf080226c40158b0901fe048c0158aa307ca2c0a226c4af005a13f42338fab0ad21bb2220c0ff0056059c3c6885b1622113404a42c98202419452282c91465100625790cf21ce00b42e28d93090e0ed49158caf01be19da164d0910802260408084af082e149c27390cf063200b451b915d148617fc3498a0b27a6214416382c91f16288487b86b9169d105e261810088031d7c04a4245805a28da080c30d048a0404015802d082e1404220802b201a2d8429589d108022daa20bc245020200ac20b8441a19e2dfa20bc101005609145c89091082e2742200c0ff00561104910840116ed11060c981531581105e080824500562e4c0168b6b01fe11045609221255a2ddc5b08401a63e17aa1f2c15303250a362ff8d3a848b0c441868245020200ac0168b2b172a433c5c1828d21222752146c5ff0c1909161868101005a09141469091219e0812146c6f90056111412580ff00960674232916708010916080802b048a433c5c04245820200b40158b6d005642444e980ff082e4884956878b051a2d8a080c30d02022a641228a1b062200b45388a5306361da437c83e4848b04040168a71255a065c9108a6314fa108c6b94101861a433c84886f70e2a155c080898314ae105c31241018e2a040412246f78aae1bdc188875b0ed91bde2ab83110dee29522abd0cf061a155c3c78a4514661bf41c2478f8622290a385ccf3166235f211fc59920b900b627f852b005a48bc0d0804b130100b61888e9f095e433c11f870b005a1d9e1028a84805b3a7c2578479245e065c0d0802d229a0c5439d8a5305aa2b02016ce9f095e48bc0cb81a1005a294c5c9826f158100b674f84af245e065c0158a1b1532047437c831b04d611545a58a7d0c3600b2385ce9f08ee48bc27f870b0ece1c2c11f8e9f095e11e491781970342433c8a683150f1e081451d478f806a28cc8ae82cd06621ed476a8a3928d2282a385c23f1d3e12bc9178197034204068678101034a08143858a8882031a343c788310202105c52b41018e1604023c7c035141a1c2c50f423f9d3e12bc91781a1047e1da654b802b17211d9e01683c5208618dc75380cf19ce42ca11fd22f0342065c74f84af219e1d9c11f876d08f21da23c5ca7f00562de23b8cb8d00562a4a3b6cac3005628723b4d14d062a0b545214767840a2a1a11fc23f082e2e523b2c6c9095e25a415586f28ec3119c798475f8ba2290a36ec153023a1b723acd0cf03491cee0158a408e7343e4587433789e60cda38ec2b5261a1bc2385c6f900561c2c603897c8e170c6ca6f82448dfb00ac4298a3a8def08fc4c746e990722722232c17110b2215c3fa87eb276203d423282c726e24092371c02b14851836346860c8dbb125c42080ff0ec11a4e37c90c90d251b46498802b11511a8655e802b14291a7e55b802b141d1a4ea4384f316411a0622a8a4a8cf72ea41fd4679a38a047a314c59d0fa2239a291cb7f16c22ddc2918b6a8c4714e49274217842e32fa09ec0670279183673c90288bbb04740a984f501fe3ebc801458b8056282a2acc02b146914c67d08f3f28d112fe2fd82791ef21e2c25f93d08a47188464344f7817e1f22226c5f90c19110640c8b6a82d7208c0b54417882e1be4125817101fe21447ef8a0c882f29541378ac2880301bc27c8ab7157a2ae4191c6f906450f9686483ab84d640f21c2c02b13010c8e1918170866f13dc590424b892a1a34279844c820300ac461826b059a404c08084f30d1a128c19b80a30dba1edc3dc86bf0d7616ac7b987eb089205c49c786db0ab20e8c37e87fc847f0b340158a9b047e2872122c02b131e2644121c38512f908fe08e8e7c82df03fc0b7420194662c1427d83e483f73ffc58241a5840a18920b8c4f327a904d61978b7881db2644a84898a8147128c166811d0f2d00fe18b8e9a806b1a3438f403194c6019c4c64003800600d400382848007000c3b88034800700d40018dd90402397c0fa8db31886009c66e804f039639641d281a500d5000e66e81cb007e397c39c8cdd006a001c621800317d22f9c01882551c023ca405181f91956038c057870d034604c45d08e510ae20fbc1df403f99ba1ce466e803504262fa45f380310bc2160412a8e01014607f40d38c850b1618fa01ac0351c3a001c6218003005603b409a8dd925a6399c01f8e5f03e219445784135806a38740038c43000600ac0eb8af1026a397c32d8e58826b001c001802b006a310c70e81d711d62bbc57888ed01da00c42b38e59049610cc2168e6715d22bac2f08581250e0f142a984171fb208fc64283ef08823802076c0351c3a001c6218003005634a40768e5f03e22bc432883aa81db00d497d8d28806b00d401892c9007e396470e8e5f0cb6001c001802b18860e945af83b9170a00d401880ed16ea10945b483f3187103b672c8e1d1cbe196c001802b074a2d7c0648c91157e25bc6b2403f806a3c0401885671cb200d470e8c43026a376201ace1d19ba00fc0fd8d28800f03b414180ed006a2fa45f3803102e209147008243000e36cc06886a8848700c45f38be9006a05c412282431c0109162f38233077e184428382028487) (ReplayFast.packedGroup 6 0x9cc7958461097d04861d5806d00f200ac0a5883705260c54521802b09da04840aa898a824313b40158120829701e4194802b0756052c50e898f0ee2047424e8279062e210a0a5c079075613b40158385024312740904079861a01e4153806d129a23cc425407980262c2c588806d0d920a9c03c8517050a052c56b84b705c21bc415a83df056e19fa0b6c5fb05aa1c647b6814482970a9c1f2807900da1b24551828505c2164c97d814b0d5a0ad46d294a51446186c0d7414b80f2164c15383e500da1b24551814b0e8a186c0fe816d146606be0a980950bf60b540a28c7d101e20a414f416d850a12dc5cd82b305ba0bcc63980a9146613b40a9816d0f1220a404a8e091609052e18a82eb05ba28cc17084b7035e0b0438e814b023246c43c88ed51ffe202463e814485bb0b8425b811305660b0215bc4812769087624892ea835f03d41fe407980262c2c15382dd00da01e40d781ad128e24fc27685fb010a198c10e82670b26172c332892c80f323dc153806d0d920b7496782a700da1b2416e8079056a52b203cc06d0b960a9c04286c9096e1aac16e921b03fa52b434e82b7236a01e46da8c6726ca037438043fd95461d4c51943e5854e01b468e9353036606c42d143df85c212dc37882b7056a443c979867e854f0c3415343d589d217eca318c7c875f13b47ba4303a3260512162c067086a16741d742a7858a0a9a056c3c501590b1616289b085ab17ec057843322ad0b161d5806d05aa29543b68fe510161e1416242d5875601b4519849d2836202476a8837062a48a455142938d921ab425483031e62372c154829305a90f0694c9328875b10d421689c51fe627221d5d4e100d90d86216862111010b56a97845906aa0dec006840885932e047ff8144858b054c21d8e97113203d45c0952f16d90aae2fd829f84da197a14dc4a91f523a520f0d08705523532080cb8700562a32036c10100da1b8a080c06d01570c34588406d815601b452040ab8156078484f810083c302ac0c781018202126c276806d061a28cc090c2c51415040603680f7802628f2055c0ab02c21c3c192812081570c34080806d0026068c07b8a1712fa50ac16680aa82430eb44378120820301b41868a3280db00ac186806d161d02b631a81010e7a5292036c06d1dca0c3401580ad154503f62ff80af09f6147c40587d71ee6467c1b040ad8556126c186806d026213ec01581532936202c3c285ab1ee63ffc21d816d01ea02a40568b0501fa05142558fc10a061a0c14f82b50e3217cc1fe91bd0d0a31da07ec4950d1a03f4224411b861a046a090c121094901b6186802b161e0c34155829b00da0c943878161075a53fc437894d0a2e205c4058fff05910486192870d2976078406780c10242168a164c81710121f740158b05136200d40d2843d0a0614d42ae84e516062c1c1e0842908164acc960429b861a01b443784a522a21c3443f94bb0d9e033c06485a30c7e0a6c2f08c7280db004c063806c85570c3401582a780262c2a090c29b0241031e0b980c6850f07bc0ea8d1e80bb1a0c346805d0321062e0648a6b0912062a0e8c5fb02df518ca15413f800235e2080c6351a1a511a038c59d00e1004e1868012805b00ac4ca8abf0d422aec86a869e8053054c0be4013862242440168013055600ac0808513059205bc1ef8287095e1b243b28761200e2df44e58939126e2c842fc811d05aa2d6c21884a1033e2dc42938bed09a245fc3a08f510c6e0c547d192291f9a1e4c16382df054e00a47ed813f15da36dc0e88dde85ab004c01681010ec22c84015893712721d940a985bf0b4e0c541ea9228850f004c15583aa82df004c164802d02de00ac0808287136217746838830850f054c0158b6b13a20b5414386dd10820c545b080650f0e12b480687f109a2047c3a0835b2a2d0b260b782ab002604041f284010ec20b24350440180562b046988b2c87cb05bc155801300560404016844507ca12bc364900708022fcc1648abf090a16ec7384401a55a01b400943e597162b043b492ad2442148a1efc16f002600ac08087690ec22e021d5d0cf16590b26606810085570c340b782c92122004c015887b05562742164c16f002600ac09890cf05921d9c49b82aa859304040b782c92086004c01580ff181a0eac0a988310bba463434182c70f063f3476a8eb716ed0eae009802b11a20aac560416f82de004c848804a82df04c436982c9002600ac18890cf034a02bc0b7815885930c34009802b005a2c12155c101208606dc25782ab0ec90916534818914b1004e188830d0026439c1d54013862204041228765005a004c36481a1106e52942ca83150c3628cc2c9809504e63e141994245a19e06841644013848a04040169043036e06840ce90cf07be0eac25786c90eca0aac5f985c70026003445288af115a225c435808d06ba108c0338c4487bf04041f283aba19e0b26164824514860eac39d8a52875728cc18b83ab07bd0f962e2876487bf4e3c3468a3a85930c4416490e707be0b2430c824507ca285450e8a1b14321f4c8b38a0e87bf0b2430c8245020200b4821916707ca285450e8a1b1426283c37a84f10d1a0f0c211858300e23ab43f985930c361f641ef85f30cdd0f9625281008593065c50542ab9f023d3415582931f1d0a1e0a98286853b054c14e4101861a)) (q (ReplayFast.packedGroup 6 0x28603c8ee5009501e603c80a10222044c0b0872f0096049c03c802b021e06cc2a381b10a9a24dc0c78ddb210e407c49a8645056218ac03682e118d6250c6aa89468223052403c802b0e5e23cc08841138096376c089414988ae012a089c04b00f213bc015810f126a24b421492b51e66202405c8742821f012c6ed804b022606dc087802b09de01e458786bd1606055c58341118bae012c0a48161024e063c7cb92a7022203cc010414980f2044c0158b1300f200ac0bb8b1100f2012c0158c59029105de03c81768293548418a87388227275c025410f810e421c25a8127031e3e5c75c810f0212044c0a44167836606b415b414980423c2c5d141378a3a10d42ce91788247192471741138a324be46de93b4814b1b2c85c4079a6ae012a039c43d1a9d012e179807302c201e40d7804b014a05243848fe510161e14404802b00da10fc07f86832316048c05790fd02d213245898f8b27d62c3c5818b070d7a44a439983150c360c1c8de91a0814b3f9440585ab005602941028b131fca202c089802b03f62c42089cfe510123e2c01583d111ee2c3c1008b10814b00ac5879029162101ce0b08079035e01b401580730d4e1c240528f8905821c9498e8601136200ac47b8b09160a3f6407f90b121fa2c0a039c079035e012c039802b16223f944068fdb101600ac7ff86ad11ee23cc58281132a5e114c16382df01ea2c0c09b806715ad01ce0258fe5101600ac0d782c9005606bc0258b1301fe00ac0d78fe510161e140b380af160a3f9440587851ee616ac277802b00e62c4203cc06d1f3202540d7807900da00ac28d80031aca034c04480df01b239646348db5286e07e4a2e4079873606bc02581c10e120584036851900f236148de8ed1165a03fc04a802b15ae2114587407989de00ac03c8094838302540d7802b15ae00ac0d7827700963f944068fdb2112202c2d588091f160e6ca7980a50da61c2438a806d11e223d45898b090c3e10fc08f82c50ac22c0c0e0831521ae1cdc36086c30dfe520a0e0c28502c20704183825d237a3f0a12ecb130c3e19045838e211b9a09747d3404b835e012a1cdc02b035e2c440d78285073612741d6802b00da506c4058f7307560c941d743ad835e0a141d643af971e2bcc13b8e1c875b146c0368e49000638746b280d3049a33721d5c02b051e4e84578439b805606bc03689d3139e269c2fd82771c2e18541d68e1286230d0c64c430d80123ba2167c2cf15c90786a7d8e3e835f06bc14181e082e33dcc0b84247800e4bcc6ec8e49048e0c0a185c1d11fd90c0e0df8e1c85e701b47cc41af8a3606ba0b7c4ed02dd085e323821685db0f24a2942eb8a22161a16ec4b3291d0b5603691e28587064435042c180da480a15fc01322790af603682c2857701b415f42b780da0af215ac06d05750ace1f986608553004c4fc42a780da4e3214fc06d17d10a6e2f68d70852701b49e7427980da1dba0efc1df1b4d092e065848e826701443cf40ab9fca20347ed90890fd6202c2d58809093a142c21a85991fee04cc055421d81fe211457341e180da20b20e0d2f9038204b488641d18d061ab421f8190835f01b418f882d03b6000a036c31100d902ae21c80ff023e1fe41cd813880db02ac015806d148502ae03680aa82b303fc125406d802601b4186811a828f22d4015893c82372c2c0158a3c822712a421e81610a32140c42a830b0d4a1bc42d6833480e7527c0ac406d80da044c0398120822701b4039830d162503de50f802b158901ce65e8073061a17dc5194073997a01cc1868aa280e701cc0368121061a01cc0368b1280e732f403980f7022612ac09386af031e54847998f9705661524953814705da140c05b80d5023503de0d7830d0df213b407b8a53285605bc40485ff03c103de0d7830d02c201cc07b81d11fca20244058fff03c33e2c186816100e603dc2eb81e1040323cc58288390aba2c1a0fec0d70ce5078618681af161d074637c84ed13a221ec43e942b02de20242ff8f8b138e157437441af80e61be418681af17362fd41ad8200835f0c3451981af093a3f94405880d1ffe42240b080730a3203dc2eb830d0d5a10f44798b050a6a54bc42a85030aba2c0c154830b160e10a41c1829a835f0c344d8407380e61be4276830d035e0784a908ddb043a0c5439c886110ce3dcc7d9851f060605c45b0842916ed06be37c84ed002606944f98c7d075e202c23486a30d1a1e142d58f731ffe521c5b585f302b101ce0d7812705c212dc0c7916f2a0a0c344798072835f0c34519830d035e272c4478144835f31f44058fff160a13b463e880b1ee6521c2f985ab0f0a26c40acc0ff023e059c1ad8bee823732546478c8082032144637885881ef004c07b811b061a040208dc0f700da004c08d830d171200ac547411b861a03dc08d8013149e17441ed411b802603dc08d4155a91631f20a5cb9500562a6a07bc30d01ee056418680f70dc62952039cf970bae01ca07bc0f702961c6c04a414b80da03dc090c02b148903de1868095146601b407b8b130df204841d983d5161104860368b13136204847f240f7861a03da090c7e3051d03de276806d012a2c4c58786f903a101e656b8b1309822c3a036c06d00f200ac07b406d80da01e401581210296253444d884a82970eac03c802b1486162c18b809509da) (q (ReplayFast.packedGroup 6 0x25342eb91f1125e254c46b8957019625542fb88a6861700ac68b430390fa00ac43642e380da08b216ecd1705b300ac47b42d38a96006c1138da085a30d541ac91ea859f028468b42c9a64a51ba162c11d0a61053ea38814f0825098e133826304ed0afe66a8cd70dae336a148cb67005629b2144c02b14d109e649f802b116d048e0918e2b1c66192c71a4123824619543278e368247048c71642779cee194c32c8e8284c7194432d8e7a836b06d4624425d94ae0c7450641f19a7a07c4601409f813e46f42f784e4849710f428180b5284103ce15180f2824f26844ec8126820313b437c81010e2d05a625e8790823f16ac3c2816907a6047a123c15322ca48a211ec4310b3a0d9210ec0bb132508065aa9113156507ee1b482dc839b1be45fc873681f7047407d41c18d963a3a0ded0cf057d06be462802f12e9066e1eb934a8333195470a40a5896602920bbced5063a2f4c370416d83ba34520aac6bd0d1a47cc87c414981fe04f209cc41b083a0e3c7924137a5e6502a089c137022653241f041378226307c0e68c26822730d4a648d9e82231a5c40b40fb82a61be45a2920f213902f657e802f145d02ee09480ab80da02f405d82d701560c8412340bb817a02ec03680ab05064e6a05ec06d09de03ec16380bd00ca001a07dc0bb0506054c03691c91fc502ee05d82db05ae0b1c036802f09de040c03280bd060604449f7826901f5044630a832d1cc9040e0368006817b127408e8781248502ee0a980bd062a0c8405d40bd80da02f207dc15309de269424e811d1fc6490c884880f10520934131809515c6424c56c40f385420d7c22c40bd86920d1c06f800681773f8c055c5f7138502462198e092532525203ed1790a4100be01780ab01960a0c036819100fa31f440687eb01224e6c7ac82c705b21ae492389bf204a2702048c19100fa31f440687eb10123b540a980cb050601b424880bb017a0b640cd8091068a0c548d8811908de407c0798ae716aa2c7c346859f0db103ce76a817901723e2c66f94890c5653340828b34817b02ec03e80cb032231f440585ab017a270c8148b54817b31f44048f8b0e6a444c4e040bb832201f463e88091f163b540a980cb050601b405d82d903360d1418a80bd19be2d4205dc07d16a6444c4df407d850601b40c8807d0e5e4e6c16c817680fb032c141806d014201f405d82d903360d1418a8ab50142448455940bb80fa064405081550d1a10fc4c9407d81422ac2017c13901560644248819918fa202476a802f012201f404a40918336054c0fd407d82620b64036819b017613bc0c88491033231f440585ab029203cc03e880f105203ec19091871ace0d14133809115ca248c0888361166a46440d78b1d0baa04dc1318cc481230644346809081f72b9c2cd827106c22cdc07d861b1936424c7778e4b163d03ee49591910d8902ee0cc806d017a338c05d8094817b0c845a940bb832231f44058f731012054c21c84ef0a1600ac5a9891b122e2b8c190870f230e4f345a88d5328ee02441698d1b0bb61bec34787af037a1ffa017c095015604e405d8199005e02f2048c15302d900be0c88c7d101616ac40680fb230e040c8148091123e24840174103a30e27040c8883d0206442c34681cb18fa203c414880d0fd6202476a880b092200ac089846f228232ec36c82d10b2e1ec43e28fff06c5044e88491b10172093405f82630752424c4db8c0f136903ee63e880d138624944948112817b02ac09c81c0817702540e08191033208048c3819118fa202c2d580bb023a40a416791f681770c840c88c7d101e20a440687eb092221cc43b89a51382166c346883d0db2040c07d86b908de1afc35d87452212186c13880bd017617d432f4201843a270a0e0c199032231f44058785287e26fa0ccc0950402066c16c806d03320804079807d05b201b40c880a109de08f455a88cb119e2a740e083210c3618843a28aa9090e0a4211ec19b01424e7c56a4201832205de0508ab51562264c8c380ff107a2aca09cc13902ed07ee1718ce301ea0c548d3823d02f104e609c819083a301b477e41778156064405084ef02ee03cc0cd807d092202544658ab1119e1af430f81c1153a021413e8ce3062a486421680e923222aa20e0c8cf1196166c1388361026e2aa45529191035f3aa4412417781560644050849109de14844048f8b1326202c07f8785012a2ac430f9061226505560508ab28273055404a40ab815601b47ad81910506032c0928ecb062a04e20a0cf650b8a1dd209cc49109de14844048ed51f1604e40a990731386337c4e0413981422ad40508ab3092213bc290880d1fb60b6c05089931ff603fc18581d10d7211bc09c8a9d2176019c55240ab815604a60cd810e815702ac04a81911eb6055463e880b0f0a50fc4e140ab832202840a08129096e0b6c55988cb119e02aa0a4c1b3035a09e20a0c1490142264c7f2880f10523d6c04a8ab3156a3d2c4bb81410c3e164c2f985070cba10cc5534149832204a624884ef0a42202c0508f5b1ee602541478ab4824f277c2be89e8822702440174111a0122d42055c129049500be63e880d1fb6202c2d5878510123b540a9849101fe10fc08e911102d2047c422802e8123166421f80ab0daa41f2017c68702723f2c04894b7005e1d743d3874905121d3a087c06d1ac9) (ReplayFast.packedGroup 6 0xb4c09480fb13750f5e1698a3c84970b4c5a3400f801e092a0a0c00f028109ee007827a838f003c0e3408f801e023a012c00f00490db6007836c87ab003c7ae43cf801e0f3a1e9c00f07cd0f26007884e866b003c19a43b3801e2ea21d7c00f18fd0a660078298875b003c7ec429b801e0a6a1d5c00f0b4d0e6e007919086cb003c8204363801e1ac21b0c00f21f50d7e007872c86b3003c2d74357801e525a1aac00f1fe10d36007912c8693003c7814347801e3b021a2c00f10950cb600787068617003c7d14303801e40ea178c00f1e9908760078fc88403003c7614157801e3b12088c00f0aa50086007802080bb003c08880a1032a126c05582ef00da0c7c0c58349058e290c44d8a391d8218ac02e9010822304a40888157043a27020b7c00f0a0610f4791415782522604088c0ab05de0804178800f09da1be435e8a0b119600bc21e8503022205bc7a7861b0be617ec341805d012a114c1418aa50ce21dec54e85b10b7a3b0c1b6815715510bc699382ee8403080452142ef96aa0bbc1698b4885df0bbc52280a115690bbe05d8a4481572ca405582d3164502ae09480ab05e20bbc50842f1825202ac0508aa6815702ac51b42ef814228da0e1c1c318790b7661e864f187d0b66a048a7285a706840098d6485a313cc3ed42cf8bf24aea137c53f20f50906007867a836f150480541af891211ec1db419b9dae36820b4cab9005628420a6cdb516ba2dcc2158b84828f1c2c0c84145996636ec1178e04824f0e942aa81de824b1aa46d9411f812a17f42fd8b28815f00ac45d407382c231aa00fc02b1135006e0d8814c802b14dc936400f913a007c007835519ca006c00a80a1119d006e00a801b0936007c0db8355234e02a40578c5f11f5005600f80151219007e00f811f0056230200fc11f005601cc12080b91eee186c1ab81b706b247042eb801f0036003c4628895226a0c6c4338f49224251bc0a38cc90605047e039824101723ddc30d8357036e0d648e085d7003e006c4a4894b11a644d418e88671e923b244504073823e007c00d80730a96151429e860f024e1734092892f129224cc7fe8940824b00ac29e8127023e152c30788b9118222ac2fc8124824f003c0399342824b006c03985450a7a173493f8e84823f003ca98811f024a007c0a3801b001e34cc18184a3036e152c1ab853d28ae090430d80b9024e2304a0d88091f1644d446294470c21049e01580a103ce234a092c00f0a0606dc1aa8e9c803f049400f854b0a7a185c942812712e622d44ae85ff015e32d2093c00f06aa004c69782d2824b047c092810e803f248c00f889c823f003c1aa8359023d007e00f8241019a040a00fc00f06aa0d6400f811f8a060fe200fc0a10a9614f430b806d017653d446d401b80e6247200acd47001f0b3c093802b023e06bc4558145036e047c7bb861b035e410c0b48127005601cc007801f0036005445e88a7115623140cd88b082d309bc093c12702d2252408f8013001e152c29e90c3034209047bb84ff012e44bc30b89bc859f049c08f854b0a7a184484c895f059105a608f8169002601cc84881a50d1a16e44a241af85a204949174169823e004c2a780730a7a049c0b4419ba26a1fbc2c14145836e047c7bb824107a20d5429e93e923a603343338c4a823f049c03981b706b206bc1678145033625244a2893912661a344b6892f05b2201408f42d9824e06bc0cd894900e6251449c868d028a24cc2a7853d0d6e152c3078e8b1281066e01581271182051447d802b036e0d640cd91a105b20b3c47c896d1209066e17881b70c6a049c039861b05de00ac16782dd0a9e14f435b835505b2231473a8baf0632066a178c2cf05de126c01581451eee186c13788ab117209cc41d83a884df00ac13742ef828a01cc4b0812712f2152c29e86170bfe0b220a2c3d100e6049c0d7854f0a7a1adc18588a1028a01b473442dd824e13a4276896a828b0b3c0d7812700e600ac0a289490d1a251216cc12700e6003c00f801b002a230445e868d11610b3e0d78146859301b473241af835e2272137c127118106be0368127005e01cc4b883e30a9e14f40b4c6b71cd1049e0398127113a00ac0b48971005e25120b4c89d0056049c0b481af04de051c469894b102e054c4048ed50dc202e4120426f835e032c4a74127835e253c2808169035e01cc8fc9085227612c4093832900560c0c46288bd112a09ac9bf416984de006c2a5830f0e1205a2137c2cf19de051a0d7c89d230e0b620b4c227063e26b2093c2410172430c18188a1126624e449788d3222203fc0b44125819e0902039c2dd00e6152c2a28f771eb618f208fc94b1142252405085f711a501ce4a68f770482175c30d80b900e61684689850d20ca433c08f802b10da225446288c106361be4164411f926621f44a588d31142252449c850f02a6444437c811f0f2101ce2eb830b065a01cc09281270506032c78d834710be06440d788e304de22d20d7c02f1139049e49e88d311420c7408e85f706890496185894d12960a0c0658f1b035e217c1a34073861606dc4a681271126252c14180cb024a3c6c1a681af05e20bbc0398346824f243418585d723e20d7c438886d10fa0c7401785f70196217c093435f861623dc0368124868f152c29e92850c2e0b8a1a2c9490afa47e4499432d8616))))) (q (q (q (ReplayFast.packedGroup 6 0x410c0de876914a62ddc4e88ac109f603fc05f829c806300c41408013052d00c674f84b1245e13fc806802b1a26004c0458a2f006209d462180df1c39022e015821f12fe0b2c045421f859a022e1948d130026022a0fdc4cf27c5078e23b852e83870c2c35240a3814646f47b784770386035c29741c38c76028e8de841d1dae0024794841b08ee3a8c0e1802b03c6028c33490cf1d3e0de46258a728147070c0f1826b237a3a8c91083290eda107420d8477090e3ca40518ed70bda4ae40d8802b0652039c072819d00be263c9bf83cf0ed1078e91081c3237a1074751841b08ee121c79480a32086149430d86f91115028e821852500560ca400980f71536299c13580a31532344c8678a7517e62a242ff86b51c2219a472740a380560ca482183330f721d6c4c880a3186e0194a3f8a30838f04742518471212d070e89d818d08ee3d5a0dcc02b27f5065669f841518c5063620f841d08ee47620c2cc711af208e46a441418b020502084c1fb02120d9419a4181884639ba0bfcb0b014228ca0afd2c901c9057676a88090f2a1f849d4845d21c904b609686530cb23a22096ce7f02571934740406180c24962091c667038d03ee3238433085a0a2407d4057829a00ac02b41098d36114a07dd399085a2d92075c7b50f6e3b547c58f731f06337a064c02b1321029e40284df0e2501e6525827314f5012e0018b0d1c390086005806d0042012c06483c514d649147e18489071e04e431e80eb0bc217a405384d30a06061477083fb01ba34da025c02100161902010c04b1a82002c04a8021005601e45c480fb020f01b473340fb8c3618745d88b728043002c04a80210c362ec436340738ae63c12010c021001602546a08073151e03ec064945d078a29ac7e1858914ce18f421a85e10bf639fa07dc0950c822a042168e8080e7012c519802100160eea010cd41009601cc0108a42818b09cc714407380da031428387090e4e0a8c03940c5a37a4d5402cc06d17cd012e2998059001605cc0608129009619040ca80950d8e35ea02cc195001603241e28a6b248a04e41d380eb00b2122468440c187a2017407d405780ae29e42158a5e80af10d42168a5a8067048c131865704ed002e01982811db2015c0058daf26220fda005c0330506002c03682811db20fec40d866d01c60ee40cb818f018200ac0508aef139a2d7403381c2818301b466e8e591cbe39443fd8caa80af00cc1408ed9001606b4096812b04820ecc94085a91036087c071806d02fe06041834033801606b40608195074e039c0748057006503066a080c50142046a019c00b018206b401981851db24a041fb40eb8166057ca32405780ae0eca062c06d052e28ca019c0e7016600ca060c04100760392019c3a71b9d002e06080331dd2002c062806d01ae0fd463440c5818200cc774800b07ea0a64005803307de0fd4301857309fe1344064930b00da03ac705866d0cd20572019c00b0a0601b401980cf01ae0fec1168ed91dc244bc9ee40338016140c01983f11db23b841409240806701b41fd80d10ce644bc2254021805602845c3400b8066008400592811db206ec1fd856d01a219da010c0330192030406281ad00420ecc02c80490076087c1e383fb1dd201b40848107050619b406b852d02bb057493d873e82bb0ee40ae802b0e62296c3818a6682bb0ee40ae8a4b148e295c3158c4c82bb02847288d5f16ba0e7c72c4107835a03141d980c10042012408383fa821319a4634410780da03040f14033818a030401981b9035a00840ae85190886027c140806d045a033c2254033818203140d680330b8e06e416f8021020e1bb2019c0c1018a06b40dc8021020e00cc0c683f3019e4894084830308b648bc25c4303821a0c0a084c10926c90636060806d1dd20632181c52d09710a66036818d850231a2083c2b90546438a019c0c50066030430182270502041c05383ed01e5041e0608603044e0a041fa80f380da31a2053c5190fca01660d680210766041a019c2810c0615cc0d684df00663f0c2e488850716087432286748067087c26f8281035a0164333930d0b6231d40198361016603040724059843e1abc0368281035a029c1b080b30182039402c8d28814f15cc27184df09a2180c0d6851906aa087c27184df09b6134414085191e4e03cc05980c1014e1f9c0c6421f89be1344020810780920fe2079c4e309be13440d680210532087c0798ee1020e4994066818481e706b418180f321c50a66156829521c500ce14c839500650dce5e7861682df039c98480e4801f140c1b983c5248a4ae428a820102de003c82443db950600ac5be43d78b5619e2177c06d253e3f42147d4fd0041092e1d686f084572f745ef822917a9011618780450aee4c2c00341e39dd231a2022c22b1db248042b981bb008a362c0049311061e064477481e284573b649008573037601146c5830f0e12064411585cf067a4a32115c5a92401078e6528cf703c608ac67a84471bed073667b81e3047233ec72784471cc5062e6b08d0b046e34fa0a0c5ed022103ee1eb82d3169201b416980fb028206541698feb168905061418129159e238416d81411fd6387400380d901a6326466e80591a4503ee1698b4700da0b4c5568095032a0a3c4288f8b039a0c540c5871080bb0174169953b155a092c1eb82ef0da6) (ReplayFast.packedGroup 6 0xa5404540b192d21604009801f1f9a12bc0b082a91d3e401c10786c901620d442b6835705360eaa058c4af01ea02c479d40f592d2007c00984af02c20aa474f900718f608742df80a905a617b47e6820f2602160486782c70b260c5417a863f064a42448738527057a033c06c84cf09ce03d420d8381027a00ac04a811304c6457409d826484c702f41318984822700ac0898a2684cb29740de8a2a827700ac24b813b0ef216ac90a8a34827b025409e81690d3e0b0c4ca8a9f047a283209ec13d1642271c34a8a48827b099408e8247148e189409e8a2284cb02f44e282638862204210ec5810d920eac10e829a841f1b2410782130b6a170438788371b320a6c1ea401f82c212bc00981ad0362007c85e825d200e36846cc80dd22cd097635382a8803f06c40d68161095e004c391801f1b323a7c803401f895e0584391825d003e24b41318279001a14fc3648e9f200e0dec2e186d1059e24da131c8bf0056251a12ec5470d920b6c13e8688836700ac3e386f5017e014a0b0c4af002605840d981b10116149a0b0c6c9243618c4316830b02c20bc44b4409f94962924312809f148d071e1058284836b48b40d14195805629ca065c06d0611024e1388092817b06444e5802b1315001e0ca80cb068202f412e800710363d0a065c25d01e602f605e81a1032902f62f3819504ba032c2b985670ade06d405e81c7061e32641a181e0838f179c13180ca836b179c0658573032a09740da8615050609cca6c41b58ae60c3c18894d88197099430940bd84c6032c8c38195061e15c42b785670ae609740e38c99259209f406f8233077204e47e882eb0a0a06d405e426384ba098c30a4273867e3262131c2830ae606a60368c98832b01b40d485e704c6185c2b9825d032a098c141861484c704a4065806d0352179c30985710ade3ba49af8009002e064408b85ce835301b412e81a904ba01b41398263050640ba139c29506020ce4634426b85ae06ea132c0cb0c2d098e036825d18d201b430a825d1e86011613e804484bb040c06c803701b601b41a78dd31ef9055e151815684970bdc78740f1888603c477b424388ee11ec03142238af63142092c1251be9071e30a85e5062615bc30941c3a37a1f9a0dec0671885069e2f385d8834b159c33a41818a0211d489d415d8786109418b80bf02ba05eca24846d28f105ae27594f680a700ac194805304c505862a881c282b7059c12541598a4a097205dc715017505060d8814082ab13f4161408f8a76023a0a8c42b0c51053e33481a6822b1b1c04a40eb805628e204fc35d030100c60188329095e130c293809f01461cbc26984d10525027e39784c30a4a41948488001013e03ac07686f9005628e407cc0bf0c56053a076c02b065229cc4c78a7f048202fc07740eb813e1cbc2618525065212bc29384d309a2419401580130b8a1a6416380eb14fe02fc315841304d61e543d2826504460a4a075c3290df239241988c250eae03aa04fc4c30b1500c600980310b16065c6b2405386ba29da018c09f00a60c6c0b9802b219e42444c5886b0002261c3978329002600c4280908522760b04610898508ee0d7473784231312028c1d788470e4e0d8c14984e1257100c6015898b0062263a029c6bd06364de441f93750b260b3408e877724be03b4032937f04ce433c81b850f005619d430d950f10c6219c7a481c728de425c1c0835300a60e740ad922b114603e452e409f82e61cbc01583292122263408e809f14c64214806876909a2134c37c829308aa028c53e409f805642448678767000229c418d81150f221e642d5886909261a0c1948fd3013e1da208ac02b2122263408e831b02e61cbc194946f212e02e40a8811514fa028c14984d10297137c09ad3e30a4d045601584031e8d03be077946e81db047418d93790d15027e01590f91481022e2688dc2806306e41c3400f805628da000c115006203b409884ff1a2606f4861814b0002022c52a800f034a03fc27a831d048e02a40a986bd065e4de45bc87ed078a19e2007c4ff218606f4018808b022a052c0008a5502a6251c35e800f0269022e0a58115006203b40988d13013e06940ac814b022a03b400084ff2186344c0988031013e06940458155217a291a0aac11d0d7a1a34279843902e6128c3bf8a23050209743aa815526f20e64877409f822a0004076811d09fe430c37c8031013e227c0078680813f04540a58001219a03b2000c4ff218600c407681311a2600040d28d311545000627f90c3006206f4588814b09fe430c08a803101da144c0b5819702c2209c239847b1d2243d418a809f00020b420b5c1591419052e27f90c30062344c58741158062022c27f8d13029604548618b928297022c27f81bd2186052a08ac0ed006204c404584ff1a26430c52b8d4101ee054c813875881db4b1475a81150056022c68981bd131e05ac0cb8d31104e03b423d91a882d700ac4c789910486263208ac4ff0a5a022c68981bd258a26544ea89d313a21be44c1815309f609cc87c811510c21a343c28f7302d60692139d2c5132a022ca3540ed805603b44c6426396b200ac52d424194ca00ac5b1421fa2921042045c4ff218600c4519808b219e344c74f84b10062069427f852d218606f458889b10d1a20c4551408ba19e344c74f84b10062069427f852d2186)) (q (ReplayFast.packedGroup 6 0x346a12ec06d1a7d092e0368c2c848701b466b423780da3332115c06d18a108560368df8842701b46e041af80da37fa0b3c06d185105360368e5e822f01b471f40af80da337200ec237059100360368d6500da3d0c036800d0a0e3f4400e833b25390076036800d0a0e083c7e88709053e007406e822b04960bba00ec06d056a0c0419e825c801b53e40368f7d041e0a740a68279015e00340368f4307e6036c06e83b9245e1014120806f086a235405088a4801b01b40a6829d003a003410793bb2782084c10a8167054e1acc08b8f4307e603740d7901e829b01b41078605053a0a7c28387090e4e0d8c7a1805907da0fcc14b80b501b60374787824126aa48bc1a48393029a3c7c1218095076e015a0a6c06d0482397c1dc814d00ae00ac2c7806f0ddd0a76036860b29b90a6e1e29444853301b46ae4297816a4a2c23e836c800701b4001428980da3d0a13bc06d1b0902be057894284eb01b47d640ed80da03b47948d3684e701b470e427180da3762135c06d1b65099e1d083d9258e52da0d2c615034a185a132c06d187108b60368c7b045a19cc33b912f261a03920d3c1a700023bea131c06d1bdd05be897816e84bb01b415c8c9900da0ae45664245853e3b42121c0d101b6090a120c06d1cb108f60368d5e847301b469b421f80da1c920dfc06d037d08767948670841f01b4a6e418b80da062a0f5c06d164907a60368c4283bb01b43d641d380da37ca0e0c06d01d900b60168c1d0382074c60b41c183d6190a0d9cd391a2208a46a440218042068a0d0ce131bba38620ccc479234505f600b91bd0bde058c27241618bce18420abc6a5022103b60768e1c82a350a426c912482930834985413d827a19640cc413d9ca6195c709413ba2ea430477040bb933e26344fd80bb140904b628183fe805b30740f4802c822719c404a40f98c16001a07ac0dd027d0186030848c81db02f4062c239059102f60368caa816304b471c8e3b0c9638c204fc1ad0362366203cc78b08560902038c6151ca9019e18e80f8807319dc01c867280a71bcc15886ea809b36fc703822f196d00b60ee81f3182500a6020826a8027004c395401f80520b4c00f40298d5a00a200fd4e1003e00b4257852709a245fc31c80290c6e0c2a016c4af02c23a7c12e9007005a00a400f86c90026013429584d3294a150c00a82e10de607040a081571b310136387804d005612bc0b08e9f04ba401c01680290d06004c0298169132a2afc55d82c30b760f0c21380ff092e43fc67f80a9057231ea029c02b106e0c542578e9f00521a0c03380531642386c4e3406782c20252029c153005620dc18a86c900a648a408e87951e121f84a1c405382fa2722026c837062a09742578e9f02c2013404a8983130e25f44c784f71311013625781611d3e0974803802d00521a0c364801321ce149c26884e722fe08f430d804d00a605a450c80671439014e00a85430c36401c364811d00a601c41ed8a7b043a125ca3483810f2216ac224835b13ea0ed406c8141045901c6033878b05b247ea033c5f91c7239fc213807880a7047453784bf14e501365f9804d01da014c0388067018a29ba038c0791c51019e03383830faa0872033c4f714c1014e0d9946f0f2a1f84033805301de4e1c5304067848a29ba026ca1302d2283c50c8a1d190e0b0a016c4af1d3e05840169065200d00b6009872b0052058436484af0026439c29381a101ae037426784d109a645fc01691250a86005402686f302824b5c6d0404d85be0a12016c4af0a4e13448bf90e701ba037c1338029003e01c401682af00cd00b616386c9219e12bc74f8bf30a4e13448bf861b1e760c5426690e7032e068484881610a2e01342c48639091a0464016809f0162025204fc09f0276044c10f8383027a29ea033c01321ce037403340b1805602c407a89c708622712058cb2108622d6a038c6c9095e149c268917f21ce0374014801f02c2004c37981c11a8a019e6d085ed061500b60148161055e0b8437382c70c360c542578e9f0d0600b404a802b00ce261c5138a5902a229a2033c02b00e2019c4c58a7702a228aa038c02b048228942fc875080cf0d7424987ed0fe61fc43ee87d910ae3bd47aa878a805b12bc74f8161005a291c5248a5514a218946438a4a805b05840148683095e3a7c033802d16d20f6c578814916bd00b60b080290d0612bc74f8067005a2c845748b5716ca03fc3be402d82c2098ca70802c80cf025405e89a7138e271403889c8805312bc297911509a245fc30d8fcd01623cec19c831512d23d4427e84cf0026007c257816105523a7c803820f058e1b2406f819d01ae03740cb80670b7e0a6c8928da122ea0ab44fa8381043e08f404a8265138e265401489c884cb0994590858d02d1099613182c3157616ec2138e6c84c716340cf8b70847b28345248a511306292c08e83c3017e109c8a5421f822604f410ec02b143229bc53d811d28d202fc1e1821e837b1f84208413d8056312c50882c514d1044e015813c80cf1d34089802b0276019c09ecc4b130d04ee0158c4b14b1019e0158c4300ce312c51341138226291c4c181bd1445044e04a8113017a271c4e982cf1389044e07a8aed037a2d6a07ac58d02d21a7c11e8a9e81631b24a528013003e25a47e684af02c20aa474f9007041e02c46cc8351201a) (ReplayFast.packedGroup 6 0x1c1428083631fa903b600080bd8c2e029628985010405014e06680d90a5e07ec80e4023a1220a0402f8ed68017014c30183f3004a008c0054053804a03b43394025805e0094210800a804b002c1f98603004a0a0476c402589ae137427184d31bca0a22011d26301e5004604f83f30035002e011800b00b20a7c77b400b8046002c13a82810021002e0118571002204b400082810016014c33a85b1004a03ca029c005050205bc0794023825a014c2bc80110c8e07040fa820b161a02f413881e9029a0b241208023024d014e09681dc8023004476c812d053e077402c8ef680233b640968289025a10dc0c986690cda15c426d84d509a23bac0d88ee9038605f4008800904020bfc02980a503921642052c005086e15c4100866d0c163b64052837d1d9e3c3404382e9056d02961b480ab008a03d42cf814c80a70eb40d080532a5e068482a91951e1a029404381db025d06862598d7e83273b6400e412d87e20fcc096857f03263b640d080dd0bde07aa0dec48912c5064e1f98281032615e42b5821d058906862f782c483270fcc09682810cee16c40128238825b01641f583f1025906464d592c282ff001452b80a1171105d604380aa82c710d40554147870e04a61dc80aa823703cc0e08efb0351044e6bb8d73073e35a2080c1011d5d019e03384c9022503d639d80f4822f054c27784bb02ea118423691f50a3d044e05f80671a420cbc262879508d606f2081c70f07a5040608080d327e50406256838901020edc024804306d60dc49c984cf0a02468495f819a81eb001458740d18e120c0a05dd0cf000a030400f82f3015642441028aa3000a00040a980bb160a0014848819301fe21ec146835f13a502ee00280ba80df001403740cb800a05fa060c005146502ee8218b06812700140498044815715640028b02813749141a4408b854e092c1d0830680d30c440f483a10481018e002839280bb00145854057800a2c42025c0050509011600283dd144100be06e810e805b001402b80948053001408d400785c24b3a002c02d005201140318005000e0704141833d012a4ecc0554005805a00a4002802f09be138417680ca805f0b4c0168029008a01a42b9802f1df60994025402f80d217cc031832105a600b40148045000a06b409482830c06022c16b80f305f60bf477492c90342064494482bb0d0601741e7829b005e030404d836d1375026e5468a8f14f21be4033402f80c60c8418a802d0052011401780d114850176031832105a600b4014804507a2017418f8315025202ec5a8871f013603460808a44811701a40168029000a3b642d4808b07f101a601481c1005a00a413e806880c7018c0168029000a0c1419f82a107f1026e1e882d3005a00a4022805d1689018e01682d51db200a4002833f00c6371415682af287a051a031c11705aa001c0168029000a0d2c8e782af039900ce0198112805300b4031809b044e14e4424802904fa40bc06c810280c7018c07a823900c700b400393111ba60fd41f683f304fa40bc9328102805b0b4c00e827d050600b4190870f230e4534750836706a211e424584870d9e06fc11880db01a20ad403184e102c60d2494583b3008632341db82eb028506fe14181bf05960ad41a085e109c2339a0dfc2831dae0f34763402d805a06fc1398006837f0074141809503ba03740f58f290d2100b600e828304fa06fc08780dd01be077400383d100ba0a242f38161052a3ee4119802d15c506fe0df801d84ea0072139c50704e50a8e29c94ce84e7003414f805904050076139801d04d50a56a6c8610839b3b6419d82ad067e073422d819084ff4c4409f41a181e646f421e8503025b0a7c27240f98bf60b22022c0450e1204b400380f90c0a141c04a80f304da2f845f18de4825b01140e04005854600149008fd10a0e001a08bc0df020500160968295034200141048102800b0a5415181a11dbe0e54081930d022e07840a6800504e104b614a812d03420a7c1a081d304fe138415083f9000d0a8616a8ed884ff15cc003834100b20ad43e084df04fe3b641fc412d852a0a8c0d08059053e0a8419e82f505ee0be40e980071dee04b40a3439585460a54376930d020506868e782f501e501b603681a0827b01b409e439380da340a111c06d044501c60368070813f01b404f422180da0882092c06d024907de03681f6871f01b422f41ab80da06aa0a1c06d0285022e036808a809701b4025438780da1cc20e6c06d0399066e036819a85bb01b416e401b80da006a15fc06d057d078603681e0870301b42d2430580da0c121bdc06d18450db60368d2686cb01b46eb436180da322a1aec06d1cc10d5e03694b086ab01b463d435380da510a1a8c06d24c10d3e0369294868701b494b434180da497219fc06d20590ce60368c82866b01b46c1433380da2f5a198c06d178d0ca60368ca2863701b46ea431380da327a188c06d1ca10c3e0368c3a861301b46fb430780da3842181c06d0e510c060368e5685e301b470c42ef80da310216fc06d1cb90b6e0368ca685b301b45ea42d180da36c2167c06d1b210b360368da8859701b46d042c780da3062162c06d1b310b0e0368cf4858301b45ed42bd80da2f9215cc06d1c850ad60368306856301b472942a980da3852153c06d1c250a760368ca0852f01b4631427980da))) (q (q (ReplayFast.packedGroup 6 0xf4013861506ea15c4782808b00720064026809f871e0bbc0dd820b05ba0252026c03d004e18541b480ab07de15c43088f05275e4c3c04580390032027404f8d450099027e00c809903ea54bc0018619012a03d406b859905be0c6c1308242813b02ac76c82a301330d0c1d28144811700f42b88027077e0da41f4816102ca4b2421e82030a26145c1018139005a0af201ec027007215c401e8ee106fa0ddc004804707de0fa4774804d815600641a1800d071e0e949878ce71e0a05146238623009a0cac092808b0132084c11783388133095c16181330ac606bc3728e9f0005022e1678257066901e619882c1045e0cca01ec027007a0fbc095406984c20c6a01ec069004f00e400c80250cda00f4013811122ea0a22013c66d004e053414f824103d20e940558199094e0a040de83bc807300641f982b3007201a4336874a80d318540b2812a80730dfc21e82b307e6010c2b8801909060e341c583b1007218549db8165065a306a01cc0270502071200cc19300d200e402183f3056615c41bf84a7003202dc04c809d011601e4241838b076204ec7688154811718546c3832d048901e60c9806900720acc1bf84a7110a1d2c5f58274807301e401c800280a703ec10d8427030600ac53c403980f201a40c9808b028e159c04f861502c20fd40298038813f022c03c80690326027c6c3931b0019027e832806900f205940a3900d27b1022e0c98069262201e404a8147013e16dc2c080ab024e022a04fc14700f201a404f84ad095e4f6204fc06900f23a7c89d861480a7022c0298361032a0e8411482cc80f3069c0c940698592064c0d9811f012a036c09e8581034a02d405980690ad653541f88ed3059204f406d85810bf6027c1e486ad1b1e077c03c826d054d01a608f80690155047e0d9811f0591077e1969050823f000c85e84ad2276047a0d9c193034a002c0d3c069003a02ac0a3922517d506960c9801d26c208e20cac309074208520c9c12d038106060ca81fa82e3001417981a282cb140400141559066185a09dc4d10bc60cb41b9412d82be03ca095d00d0005049e1208653020d009e01380ab029a07a41d28240804f0e5c0a3864705023b640a6826b03d2009c1384111861a3bca013c55b004e077a080c0d7021d03b613f81b281b7036c32c864b05e1036e09582a681ab0a9c154839f060d029680690bd095a005c08040a3874e0a3a04dc6190275023e0798bc90442080a046c3890155015625680aa8073403405540378fba109405f940321ca45b42034023804600dc98d80db0ce500de0118037007100ee540802b032500e687391670ee600e4339866f0502017c723822680731dcc8b390eb0002179c77481a50502017a01bc02301be19d498686730bce00040d282210149008e00b80010be23ca401180df006e08b477481650e1e06040d381a8806f005c2f686450046037c00085f11e22089c0b285410e120602011cf2922ce008c89780e6804305c44304017802e008401c803b000200dc8de83551ede037c0f1403b858a036c165403980aa00ec86780390042005c000808d1e5219ac055819b06f61c0400483a5073e0de4187408d807200ec00b80211e520d5202ac03b219e008400b8001071212b49f4936b1b1a010c1aa403b802e00ec267841d03fa00ec26791a10156140491080390146410c00090e701ea01bc100816901ee0c8c0aa403b802e00e401091bd0832107423b852901ae033c1aa40398042005c10740218076026c00b802105020b8c31d80e48043008426780d501364ae4268801700aa0b8c33b8673007215b40a0862f095e023a02ac021099e00ec06a80ab000213f48ba808d01ae015420e408d807603540558001004213f48ba812700ab19ac1c3403b8042133c02a841b072200ea02ac055007700ec06a801701da424404640ed8422082433b40d58002008427e9175099e12b489293e901a614ba04dc00126c2008491084d309a2410c088402181360004061928f013603b400b80210502035476c9385070e02aa010c12d0ce100160028020838f00140e34079800a01e20dac005036905a6002816881f7001407d421b800a0a420acc00502b103de00280f6818f00140634217800a085a100c00509f107ee00282e483d7001411241a3800a068a0edc0051625073600288f2837f00145b741b1800a2c120d0c0051495064e0028b7a831b00145834183800a2dca0bec005136105be00289d482cf0014524414b800a295a09ac005154504be0028326813703b400b86772086052c000900d1dc602ac02c80ed0a264884140809b00760e1a04dc005035a06ec29c8de50526138404d40ed81da04d427084df000240342b691152086488471185d3050208440729361022103b600b80ed0cd64074067812da25e0b8a076c0170ce6035c80e405384960b1c1148166802f001400b80530cce049c0c681831855005e07683510682014c333801681db014c333852708ee106427084df056a014c2b3852708e611dc42380ec824f14bc80e847718c9014e0008053270a433c9fb81468223001414940bd9006086c022405380a600040938111024e000409686690bc203cc11080bc824f15cc093812d831a4b2414441278ae6049a00bc5e7044e4b2400480170d89049e3348274822306b440d86750bc218cc0888617035a) (ReplayFast.packedGroup 6 0xf427f805d031a188475b879510520aaa02ecea929420dac1cd403d80560094016805b0362067c01e818c80b700b40158025063a076c00f81ea80a700940158053026207aa029c02b0b2603d42cc80ab0b360114029818d004a05f40cf8eb703621e442d590290112509c102405381ea0094015876b270a0e240be8065036a04748698619040900b60158025063a076c18a80390c8e00a4750804f0c36063402d859300a605f47f281e7101e02e41268829075206c4754802d0155014e015804f031a00e472580ab093210d402c824d00a5016e32392df0c3600e401581cd005202440d8805b0936126424880f50156042458a405b805600a401c8091036213ec02c80b9049a3aa40b1807c80b313bc290880f1052202476a802b007217dc0ed804f031a079c764817d062a3a8430d8059086a02ac72585930555016630d805784da014e27783c10a41013e2168621017e045a020d3e70082013606c8002801b0ee4055804d009e0034618404f873e0e94617404d8772015c055404986260b3411a8306808300640268041011e0122026c04d0a26012400c80410a4e11cc027404d809a01249f381a30a32014a026c0490ae6013400140579c5630cc1d08e2680a700640208059009f080c079404d810a4c2a024c0d10083006402085050a0e01248ba8241009a013c02980ab00ae0e7c18980c5060d015e15480c50651014e28382410082013400184cf0a02013c0c280d3224a014c028c6770129013e02085070092000c9b080d9027d0136024930d0005010602487210a0e010400c80f32542009c07a804d009e0064096404d8092010400c85a901e5010602485730e42141c1208501099e01049888097009a009c07a8003009f4c3410681e0809b02548b4841d00a5012600c801c805b025421a851b02e604c40d182988037011c0b980ab0072006415288091daa1f7400d802d0076052c05f84290706103c764824f04b2097c6698de925a23722016c18d0852145c00c80bf0706103c426840d0c3604642638179062a093c12f874508f211fc669805b1b91001e364834505ce001c17081ad039e011200dc047003603d436f81da8037011c0ed806f0da6006402493c5019e006c0164049818200e405582a510123b5426784d909be13841e5804901723b2418a8365056901261e284df09b218d4060803901560a944048ed50a2a006420f84770912121c3a383151d9201840d8842f256638bc1248de0808f02ac01c85f709da1be418e81910342145424c8ffb0a4211bc4048ed5291205ec30d80b904b6094400c841f28ba107423e8167099e10bc70f81c31bd1010e07f84f52452091c3c880a907ad00f686780a522cd00e6521802b00ad009e353821f0032007401c80f3043e180430381ad075a09ec37584b72162009a01cd5012621009ea8086070c023cd4774802700be072405e402d803218d4925834d015a529433981b7090e211c09140278ace16b418583ad02ad0096505802b0269006600180df021d004e01580a100b9003671283a31c55002696480f28007000c01780188007003401c8013046e0024167800304aa0cd2001c003028e020c00c4009804e179c006801305b20ccc0018025028e00247dc40138006051c0098027003246f42f3802500063ee46958b188027009400c8013005a07a401c800d044608bc00183090aca259413383428073009c00c92c9005a003406b8aae805b0064016822b01ae0a5a016c1e900060c4c01380250032051c14e83a1015602e402580830b960ce40a7826105b5009e01281e9000600344b280190592009c0a387010c4e0e843e68763005a00e40fb804f002601aa01ccf1d00960ce40e5805100d500b616486270f9a1d8c1d0823b005a07dc78e804b066a072c231402d8abe004c1334027862608ec1664025801a07740018027003100360018019001a0094013c66d028d00960018147038e0062009c1cb00950036001814703a6003400c856d041607fc138810704c20404057400d8032000c8dc8146801305941014003801a0064001802505023b64004804321a2083a004c01900060a0476c800d03b9000e0068019012a002402180dd0006186404d80130ad64da41f585de80270b241ae8f29028619540d54009801a004c10f800d059202542fe85fb030200b416582c90e021954325837b004e15ac2c0819b1d8e00249c98d4a802700340ee800d059202542fd85fd00260604016c003217a54c477040138aea004c02486b3252204ac8ca4013801a00b40098002805b0034165809503f20b24380864b004f0b6c11d82d0801b00b42b88027001a184c026808b007a00e404a8069008e0dbc7f380ab0c4603d42cc814480d3009c006804d02ca04ac8d9402d809a15c4013800d276e361c1968380801b009c026808b007a00e42b8801906d20dd40068605015606ec22b820704161acc04a8069089e04340ad80f50b320ac4016913b02e100b60d680e301360e6c016406981563f9c82b80f502e2166411e404d811600f401380390ae2006430a930f275e09bc782861106d20dd42f180ab009a114404f809d00d2351403c834301e20264867802c81330e6c20e40698032027c04c81f5040e000c0348301074a0b7a034c0950c32035ca2e806901ea007c08a802b042d01a62cc8069057d027e04f8018809b)) (q (ReplayFast.packedGroup 6 0xa40208039033a065c0128077219e00ac000800f00020cdc044811d002e00342c187ed28fa009a006c68d0946047400b8027017e51a401f87910f2601942d587eb08921b6c1ad85930251002e0008035008632bc01b4009809e0252003c00701290016018809480030064002800d0002025400480b1011a015a004c001001a01a2002c00d07f60074000c013001a0044000800b07f600bc001804925060214002800901cd00be006800b07f609d4079930d02bd004e1798012803b03cc00e80108027004c0068070803b179c043806700c20122009c00d0002018c00e80f30382057c042930d0125004600c800d0022002c1fd82750022003400583fb0c06182407992c9011e3cd2008c00d012a0044036800d0022004c02d8c8d0bc201cc07980c3044d004e00683fb06aa0b8c0198ed9225e023a008c095008200e42fd82c90ace015a006c04d005e003400880e9261a01ea008c0cd00050036017800d012a09b402080390bf6004c05980b5007a011c1f8801107e602047198ed90af2166402c80f5000601d41e44047801a025413680d5002500f698d8ed700650036005800301b2025c00c8045007a09a4006403d803201fa009c0130032002c09480d900d5004e00980470005004e05a804b0026011404c805d07ea0fcc006805301b2033401e8175014601540374099809602cc0198ed70471025e0898046812719dc941801c80ff036403f4069838201a40d4404984c601241cf834e808700d402140918cea0252047c04701c902362b8856b0065022e18b802480ef06e4041406d80ee01b432d865305bd01be0d1806e8027004c0494089802628ea030c57100c101de03682b10ca20c02027c04f00ed005e00b809480d7011c03f405780d603ca01bc03700ad021e2b9806a80a711ec24480528107004c060405f8c8e017a040c2c507e603ca03fc04500df01bc608807f1a4a075c6a4406f80de01fc6ca406fa61a01ba03fc06f010201bc2c281cb1dda01bc070807f03962faa040c58503964bd203fc1cb026d01ee13a818a80df079403d81cb00fe0204988857300de24540a480e0810301fc0e5806f04a600ca03fc25d04f2076411e407d8026056203dc1cb00fa01ec6a18d3d03e64bcc5ff407d80fa0a1c6ab81d91a3101f66a1816d1a7901ee0e5807b03de07c40ec92f31a3101ee6ab81ed03aa302c9798d1e80f3013c04a4043808601e202ac0550a5101ce1e2807280f300dc0294077806a023402b4073811a106a038c041023501be076890e80d701040b04069808201ca033c0411f710186020861080bf010430a405d808209ba02dc041261d01661cb837c80af0ef40554053876a02aa027c5c50155011e04480aa808716cc055403d80ee02aa01bc38b015500d625980aa801f003c0d8402b870a05f2013c0eb031900860df802b14e9006e064816e802b04840ed40138042424402380150032054c0098021005600a4277803503b6001c07a88171012202c01b81b106a6006c0438002802b005404a4013802a025400980ab005600f4021818d004200ac10c804702e6054c097802903b613bc2fb831d0072009c07a927710120064082937702ee01fca444043807a004c05580530086011e01580cb0049010e010880509b20a2c05c80a701ea256c25a802b039a00a4a5f811921521b341ac8e4a807b00ac01e4013802a004c0218047012a005c01d404780860e5c00a802b01760252021c02900260e5c0278015012a009401580410035004e0218013004a00a41cb802b0082011a029c02b0319010e01580428047010401c402180460bcc010802b03b5013e01582f302fd0086011802b019600ac0108043802a025401ec0170319008601180a10052010401c86f9098634c407a8205004220e2011c0150046018c00f8095002e009401581db031a00d63158066805b009c04a402381ea008c06380248047009407a806f002a0254001801901b2008c0794015808200ac01c802d0196065c910818d002a00d491781b0802b00ac01680cb244206343108197039a191c86081b1084e2fdc9108197064a127c13b8ff909960d1c33e8489002a0504040922a806b00ac05582f31dce076a016c03d006a00b401280390056014c0be8043033a00a402785f7031a076c364805710123b5476491b1017204640a84057839a31f40b58b15021606c2029c1530056425c3cc88691002076c00f90730051010e01e8035004a00ac0e68087212200a4027818d27261424170807a807b00e407a8035005a00940a9802b007a05f4839909700521e442d59029162a13f4806403d804a00ac098803d03d600a201ec035096a03d401280390c8e00ac027849b031a01641c4808701720edc20d8ea9275e42dc0d84035804a00d401480ab0932016405c802b009e063401e861b28ba02ac21a8499007200ac07e81b0807b00e401a8029015610d424c8056806b02ac016802502a600e40158035031a18840c4842b23b608fc3f0846f01ea21947d2801f03b500d6029802d004a054c01c802b039a13fc96283c502fa010c84b8b150f3221a4400810303b500b6012802b063a076c016803d015600e400f80f50e1e00ac0e681eb047e063402983d3006a2c52029c02b0156191c0d881fb086201c201ec039005a00ac012831d03b6007c029870f062a0734256805b03a2) (q (ReplayFast.packedGroup 3 0x383440a87bf000e03d40c7808b208e011404280028013001428d800903460bcc00a4009800e03d418c80052242008a003c00b00560004002802d007200640c7800700fa04bc0068011004200ec004842f057100460c78025000a0064003818f00fa00b401c800d001e04bc01380091c1a10bc40481871c3d003e000800e801b0004006881328f605a2006c00101ee0574010400982ea0022005c001001e001428d813103465384016803928da202c7b980150df24322002c001010600a40ce8197000a009400b800d003e00ec05f911509a6433c00d802100320c5c09780ef00f20144048800b06ae1912006c0f50106) (ReplayFast.packedGroup 1 0x8200e4000800300be03e2001c10f010600240028175000500160048005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30956 : (runProg 6 (evenMask 217) (s30956,get4 s30956 0) p30956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h72 h78 h87 h90 h91 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1022,Z5052,Z1022,Z1022⟩,⟨(R Z1995 u104 104),(R Z6768 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2762,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z180 72),Z4088,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u72 Z1246 72),(R Z5177 u78 78),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2234 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R (R (R Z7841 u64 64) u104 104) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z474,(R (R Z4490 u27 27) u91 91),Z474,Z474⟩,⟨(R u93 Z1513 93),Z5414,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2358 109),(R (R Z7286 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3127 u29 29)⟩,⟨⟨Z756,(R (R (R Z4909 u27 27) u78 78) u91 91),Z756,Z756⟩,⟨Z1784,Z5777,Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z7401,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1041,Z1041⟩,⟨Z2048,Z6794,Z2048,Z2048⟩,⟨(R u23 Z2797 23),Z7664,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4152 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1341 90),Z5202,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2251 43),(R (R Z7003 u30 30) u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u43 Z525 43),(R (R Z4507 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1602 93),(R (R Z5681 u27 27) u91 91),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7316 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3201⟩,⟨⟨(R u72 Z823 72),Z4935,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1850,Z5802,Z1850,Z1850⟩,⟨Z2649,Z7440,Z2649,Z2649⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1150 23),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6853 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2837 u87 87),(R Z7769 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4184 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u90 Z1357 90),Z5274,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2307 45),(R Z7058 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z591 u16 16),Z4576,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1665,(R (R Z5697 u27 27) u91 91),Z1665,Z1665⟩,⟨(R u113 Z2511 113),(R (R Z7337 u16 16) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z5000 u27 27) u91 91),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1890,Z5867,Z1890,Z1890⟩,⟨Z2669,(R Z7492 u30 30),Z2669,Z2669⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1167 23),(R Z5161 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2214 43),(R Z6922 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2864 u64 64),(R Z7791 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z400 72),Z4234,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u90 Z1455 90),(R (R Z5359 u27 27) u91 91),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2326 109),(R Z7174 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4640,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1749,Z5758,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩,⟨⟨Z1000,Z5028,Z1000,Z1000⟩,⟨Z1965,(R (R Z6490 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z7554 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,Z5056,Z1027,Z1027⟩,⟨Z2015,(R (R Z6773 u16 16) u104 104),Z2015,Z2015⟩,⟨Z2772,(R Z7643 u30 30),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z186 72),Z4100,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5182 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2239 107),Z6961,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,(R (R Z7850 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4494 u27 27) u91 91),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1517 93),(R (R Z5666 u27 27) u91 91),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2381 u78 78),(R Z7297 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z774,(R Z4914 u78 78),Z774,Z774⟩,⟨(R u107 Z1815 107),Z5782,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1096 22),(R Z5081 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2054,(R Z6809 u30 30),Z2054,Z2054⟩,⟨(R u23 Z2806 23),(R (R Z7672 u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z247,(R Z4158 u78 78),Z247,Z247⟩,⟨(R u90 Z1345 90),(R (R Z5251 u27 27) u91 91),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2271 107),(R Z7007 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2986⟩,⟨⟨(R u107 Z547 107),(R (R Z4511 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,(R (R Z5685 u27 27) u91 91),Z1625,Z1625⟩,⟨(R Z2483 u104 104),(R Z7321 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4943,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,Z5819,Z1859,Z1859⟩,⟨Z2653,(R Z7454 u30 30),Z2653,Z2653⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1154 23),(R Z5149 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2176,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2176,Z2176⟩,⟨Z2841,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4205 u27 27) u91 91),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1430,Z5299,Z1430,Z1430⟩,⟨(R u45 Z2311 45),(R Z7066 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z614,Z4584,Z614,Z614⟩,⟨(R Z1674 u128 128),(R (R Z5701 u27 27) u91 91),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2515 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5014,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 Z1925 109),(R (R Z6100 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,(R Z7506 u104 104),Z2673,Z2673⟩,Z3637⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3886,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u23 (R u22 Z1202 22) 23),(R Z5165 u78 78),(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨(R u43 Z2221 43),(R Z6927 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2870,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z4252,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R Z1464 u91 91),Z5374,(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u45 Z2330 45),(R Z7178 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3098⟩,⟨⟨(R Z693 u16 16),Z4676,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1768,Z5764,Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3380⟩,⟨⟨Z1004,Z5034,Z1004,Z1004⟩,⟨Z1975,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z7572 u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R Z5065 u78 78),Z1031,Z1031⟩,⟨Z2021,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2021,Z2021⟩,⟨(R Z2782 u86 86),(R Z7653 u30 30),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u1 Z195 1),Z4116,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5187 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2243 43),Z6972,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2968 u26 26)⟩,⟨⟨Z500,(R (R Z4498 u27 27) u91 91),Z500,Z500⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R Z5670 u27 27) u91 91),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z809,(R Z4920 u78 78),Z809,Z809⟩,⟨(R u107 Z1828 107),Z5786,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7414 u30 30),Z2626,Z2626⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1102 22),(R Z5087 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2061,(R Z6823 u104 104),Z2061,Z2061⟩,⟨Z2818,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z269 u8 8),(R Z4168 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u90 Z1349 90),(R (R Z5255 u27 27) u91 91),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2275 107),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z565,Z4558,Z565,Z565⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5689 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7326 u16 16) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3222⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4992 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,Z5839,Z1866,Z1866⟩,⟨Z2661,(R Z7458 u30 30),Z2661,Z2661⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1158 23),(R Z5153 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2201,(R Z6892 u30 30),Z2201,Z2201⟩,⟨Z2847,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z382 72),Z4214,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1434 u26 26) u27 27),Z5306,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u109 Z2316 109),(R Z7109 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3047 u91 91)⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5705 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3325⟩,⟨⟨Z992,Z5018,Z992,Z992⟩,⟨Z1943,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1943,Z1943⟩,⟨Z2677,Z7526,Z2677,Z2677⟩,Z3654⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4056,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u23 Z1208 23),(R Z5169 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2225 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2889 u104 104),(R (R Z7829 u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4473 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1496 93),Z5378,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z7186 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3102⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4700,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1773,Z5768,Z1773,Z1773⟩,⟨(R u113 Z2554 113),(R (R Z7386 u16 16) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩,⟨⟨Z1008,Z5041,Z1008,Z1008⟩,⟨Z1987,(R Z6722 u30 30),Z1987,Z1987⟩,⟨(R u113 Z2726 113),(R Z7588 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3771,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,(R Z5069 u78 78),Z1037,Z1037⟩,⟨(R Z2043 u104 104),(R Z6784 u30 30),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2786 u86 86),(R Z7657 u30 30),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1337 90),(R Z5191 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2247 43),Z6988,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2973⟩,⟨⟨Z512,(R (R Z4502 u27 27) u91 91),Z512,Z512⟩,⟨(R u23 Z1581 23),(R (R Z5676 u27 27) u91 91),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z813,Z4929,Z813,Z813⟩,⟨Z1840,Z5791,Z1840,Z1840⟩,⟨Z2645,(R Z7425 u30 30),Z2645,Z2645⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3852,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1111 22),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6847 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,(R (R Z7684 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z300,(R Z4176 u78 78),Z300,Z300⟩,⟨(R u90 Z1353 90),Z5269,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2294,(R Z7037 u16 16),Z2294,Z2294⟩,Z2999⟩,⟨⟨(R Z587 u16 16),Z4568,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1656,(R (R Z5693 u27 27) u91 91),Z1656,Z1656⟩,⟨(R u113 Z2507 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u90 Z923 90),(R (R Z4996 u27 27) u91 91),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1886 u104 104),Z5854,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2665,(R (R (R Z7478 u64 64) u104 104) u128 128),Z2665,Z2665⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1163 23),(R Z5157 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2205,(R Z6918 u16 16),Z2205,Z2205⟩,⟨Z2856,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z390 72),Z4222,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u90 Z1451 90),(R (R Z5354 u27 27) u91 91),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2322 109),(R Z7141 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u45 Z631 45),Z4624,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5754,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩,⟨⟨Z996,Z5023,Z996,Z996⟩,⟨Z1956,(R (R Z6348 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩,⟨⟨⟨Z175,(R (R Z4076 u27 27) u91 91),Z175,Z175⟩,⟨(R u22 Z1216 22),(R Z5173 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2229 107),Z6936,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R Z7834 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z463,(R (R Z4480 u27 27) u91 91),Z463,Z463⟩,⟨(R u93 Z1505 93),Z5399,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2338 45),(R Z7257 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z748 u16 16),Z4724,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,Z5772,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3433⟩,⟨⟨Z1018,Z5046,Z1018,Z1018⟩,⟨(R Z1991 u104 104),(R Z6764 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2748,(R (R Z7599 u30 30) u104 104),Z2748,Z2748⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1024,Z5053,Z1024,Z1024⟩,⟨Z1996,(R Z6769 u16 16),Z1996,Z1996⟩,⟨Z2763,(R (R Z7611 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z181,Z4090,Z181,Z181⟩,⟨(R u72 Z1247 72),(R Z5179 u78 78),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2235 107),(R Z6950 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,Z7843,Z2946,Z2946⟩⟩,⟨⟨Z477,(R (R Z4491 u27 27) u91 91),Z477,Z477⟩,⟨(R u93 Z1514 93),(R (R Z5663 u27 27) u91 91),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2360 109),(R Z7293 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z758,(R Z4911 u78 78),Z758,Z758⟩,⟨(R u43 Z1789 43),Z5778,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7402 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R Z5078 u78 78),Z1042,Z1042⟩,⟨Z2050,Z6796,Z2050,Z2050⟩,⟨Z2801,(R (R Z7666 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z237 65),(R Z4153 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1342 90),(R (R Z5248 u27 27) u91 91),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2252 43),(R Z7004 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u43 Z530 43),(R (R Z4508 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1608,(R (R Z5682 u27 27) u91 91),Z1608,Z1608⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7318 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z826 u78 78),Z4936,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1853,Z5803,Z1853,Z1853⟩,⟨Z2650,Z7448,Z2650,Z2650⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1151 23),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2838 u87 87),(R (R Z7770 u30 30) u104 104),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z330 72),(R Z4185 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u90 Z1358 90),Z5275,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2308 45),(R (R Z7062 u16 16) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u43 Z3016 43)⟩,⟨⟨Z605,Z4578,Z605,Z605⟩,⟨Z1668,(R (R Z5698 u27 27) u91 91),Z1668,Z1668⟩,⟨(R u113 Z2512 113),(R Z7338 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z5001 u27 27) u91 91),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u45 Z1892 45),Z5868,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,(R (R Z7500 u64 64) u128 128),Z2670,Z2670⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨(R u23 Z1168 23),(R Z5162 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2216 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2865 u64 64),(R Z7792 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4236,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1456,(R (R Z5360 u27 27) u91 91),Z1456,Z1456⟩,⟨(R u109 Z2327 109),(R Z7175 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3087⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4644,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,Z5759,Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3359⟩,⟨⟨Z1001,Z5030,Z1001,Z1001⟩,⟨Z1967,(R (R Z6492 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1028,Z1028⟩,⟨Z2017,(R Z6774 u16 16),Z2017,Z2017⟩,⟨Z2774,Z7647,Z2774,Z2774⟩⟩,⟨⟨Z187,Z4102,Z187,Z187⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5183 u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2240 107),(R Z6962 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2957,(R (R Z7851 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨Z489,(R (R Z4495 u27 27) u91 91),Z489,Z489⟩,⟨(R u93 Z1518 93),(R (R Z5667 u27 27) u91 91),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7298 u16 16) u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z775,(R Z4915 u78 78),Z775,Z775⟩,⟨(R u107 Z1818 107),Z5783,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z7411,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1098 22),(R Z5082 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2055,Z6819,Z2055,Z2055⟩,⟨(R u23 Z2807 23),(R Z7673 u104 104),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4160 u78 78),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u90 Z1346 90),(R (R Z5252 u27 27) u91 91),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2272 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z551 107),(R (R Z4512 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1630,(R (R Z5686 u27 27) u91 91),Z1630,Z1630⟩,⟨(R Z2484 u128 128),(R Z7322 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3209⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4944,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1861,Z5828,Z1861,Z1861⟩,⟨Z2654,(R (R Z7455 u30 30) u104 104),Z2654,Z2654⟩,Z3560⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨(R u23 Z1155 23),(R Z5150 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2177,(R (R Z6880 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2843,(R (R Z7776 u30 30) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4206 u27 27) u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1431,Z5300,Z1431,Z1431⟩,⟨(R u45 Z2312 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z615,Z4588,Z615,Z615⟩,⟨(R Z1675 u128 128),(R (R Z5702 u27 27) u91 91),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2516 113),(R Z7343 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3318⟩,⟨⟨Z989,Z5015,Z989,Z989⟩,⟨(R u109 Z1930 109),(R (R Z6168 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,Z7507,Z2674,Z2674⟩,Z3639⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4050 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 (R u22 Z1203 22) 23),(R Z5166 u78 78),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u43 Z2222 43),(R Z6928 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,(R (R Z7816 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z4274,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R u93 Z1493 93),Z5375,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4688,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1770,Z5765,Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R (R Z7383 u16 16) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3403⟩,⟨⟨Z1005,Z5035,Z1005,Z1005⟩,⟨Z1976,(R (R Z6628 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z7574,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1033,(R Z5066 u78 78),Z1033,Z1033⟩,⟨Z2022,Z6779,Z2022,Z2022⟩,⟨(R Z2783 u86 86),(R (R Z7654 u30 30) u104 104),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z4120,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1334 90),(R Z5188 u78 78),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2244 43),(R Z6973 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u90 Z501 90),(R (R Z4499 u27 27) u91 91),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1558 90),(R (R Z5671 u27 27) u91 91),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z810,(R (R Z4925 u27 27) u91 91),Z810,Z810⟩,⟨(R u107 Z1830 107),Z5787,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,Z7419,Z2628,Z2628⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1105 22),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2063,Z6824,Z2063,Z2063⟩,⟨Z2819,Z7678,Z2819,Z2819⟩⟩,⟨⟨(R u72 Z277 72),(R Z4170 u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u90 Z1350 90),(R (R Z5256 u27 27) u91 91),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2276 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z573,Z4560,Z573,Z573⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5690 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),(R Z7327 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4993 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,Z5843,Z1879,Z1879⟩,⟨Z2662,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2662,Z2662⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1159 23),(R Z5154 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2202,(R Z6901 u16 16),Z2202,Z2202⟩,⟨Z2850,(R (R Z7782 u30 30) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z384 72),Z4216,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R Z1436 u26 26) u27 27),Z5310,(R (R Z1436 u26 26) u27 27),(R (R Z1436 u26 26) u27 27)⟩,⟨(R u109 Z2317 109),(R Z7112 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3052⟩,⟨⟨(R u45 Z622 45),Z4604,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5706 u27 27) u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3326⟩,⟨⟨Z993,Z5019,Z993,Z993⟩,⟨Z1950,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1950,Z1950⟩,⟨Z2678,(R (R Z7530 u64 64) u128 128),Z2678,Z2678⟩,Z3656⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4073 u27 27) u91 91),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u23 Z1210 23),(R Z5170 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2226 107),Z6933,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7831 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z455,(R (R Z4474 u27 27) u91 91),Z455,Z455⟩,⟨(R u93 Z1497 93),Z5381,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨Z1774,Z5769,Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3418⟩,⟨⟨Z1009,Z5042,Z1009,Z1009⟩,⟨Z1988,Z6724,Z1988,Z1988⟩,⟨Z2734,Z7593,Z2734,Z2734⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z5070 u78 78),Z1038,Z1038⟩,⟨(R Z2044 u104 104),Z6786,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2787,(R Z7658 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1338 90),(R Z5192 u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2248 43),(R Z6992 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2975⟩,⟨⟨(R u43 Z516 43),(R (R Z4503 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1582,(R (R Z5677 u27 27) u91 91),Z1582,Z1582⟩,⟨Z2435,(R (R Z7311 u16 16) u30 30),Z2435,Z2435⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u72 Z820 72),Z4932,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1841,Z5792,Z1841,Z1841⟩,⟨Z2646,Z7429,Z2646,Z2646⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6849 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2834,(R (R Z7686 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u23 Z314 23),(R Z4178 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u90 Z1354 90),Z5270,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u45 Z2299 45),(R Z7054 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z588 u16 16),Z4570,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1657,(R (R Z5694 u27 27) u91 91),Z1657,Z1657⟩,⟨(R u113 Z2508 113),(R Z7332 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3237⟩,⟨⟨(R Z932 u86 86),(R (R Z4997 u27 27) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1887,Z5856,Z1887,Z1887⟩,⟨Z2666,(R (R Z7482 u64 64) u128 128),Z2666,Z2666⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1164 23),(R Z5158 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2206,(R Z6919 u16 16),Z2206,Z2206⟩,⟨Z2859,(R Z7787 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z391 72),Z4224,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u90 Z1452 90),(R (R Z5355 u27 27) u91 91),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2323 109),(R Z7143 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u45 Z633 45),Z4628,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1731,Z5755,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩,⟨⟨Z997,Z5024,Z997,Z997⟩,⟨Z1959,(R Z6416 u30 30),Z1959,Z1959⟩,⟨(R u49 Z2687 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3677⟩⟩,⟨⟨⟨Z176,Z4082,Z176,Z176⟩,⟨Z1219,(R Z5174 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2230 107),(R Z6937 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2930 113),(R Z7837 u104 104),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z466,(R (R Z4484 u27 27) u91 91),Z466,Z466⟩,⟨(R u93 Z1506 93),Z5408,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2339 45),(R Z7261 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z749 u16 16),Z4732,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,Z5773,Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3434⟩,⟨⟨Z1019,Z5048,Z1019,Z1019⟩,⟨(R Z1992 u104 104),(R Z6765 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u22 Z2749 22),(R Z7600 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z5054,Z1025,Z1025⟩,⟨Z2006,(R (R Z6770 u16 16) u30 30),Z2006,Z2006⟩,⟨Z2768,(R (R Z7626 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z184 72),Z4092,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5180 u78 78),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u107 Z2236 107),Z6959,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2947,(R (R Z7845 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4492 u27 27) u91 91),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1515 93),(R (R Z5664 u27 27) u91 91),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2361 109),(R Z7294 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z772,(R Z4912 u78 78),Z772,Z772⟩,⟨(R u43 Z1801 43),Z5779,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),(R Z7405 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u22 Z1045 22) 23),(R Z5079 u78 78),(R u23 (R u22 Z1045 22) 23),(R u23 (R u22 Z1045 22) 23)⟩,⟨Z2051,Z6801,Z2051,Z2051⟩,⟨(R u23 Z2802 23),(R Z7667 u104 104),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4154 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1343 90),(R (R Z5249 u27 27) u91 91),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2269 107),(R Z7005 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2984⟩,⟨⟨(R u107 Z542 107),(R (R Z4509 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1614 93),(R (R Z5683 u27 27) u91 91),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4940 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,Z5807,Z1856,Z1856⟩,⟨Z2651,Z7449,Z2651,Z2651⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1152 23),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,(R Z6863 u104 104),Z2155,Z2155⟩,⟨(R Z2839 u87 87),(R Z7773 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4188 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u90 Z1359 90),Z5276,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2309 45),(R Z7063 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3021 u27 27)⟩,⟨⟨Z612,Z4580,Z612,Z612⟩,⟨Z1672,(R (R Z5699 u27 27) u91 91),Z1672,Z1672⟩,⟨(R u113 Z2513 113),(R Z7339 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z985 u87 87),Z5012,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1918 109),(R Z6066 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,Z7502,Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨(R u23 Z1172 23),(R Z5163 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2218 43),(R Z6925 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2866 u64 64),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4246,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1458,(R (R Z5361 u27 27) u91 91),Z1458,Z1458⟩,⟨(R u109 Z2328 109),(R Z7176 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3092⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4648,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,Z5761,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3373⟩,⟨⟨Z1002,Z5031,Z1002,Z1002⟩,⟨Z1968,(R (R Z6580 u30 30) u104 104),Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z7568,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,(R Z5063 u78 78),Z1029,Z1029⟩,⟨Z2018,(R Z6775 u16 16),Z2018,Z2018⟩,⟨Z2777,(R (R Z7651 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z191,Z4104,Z191,Z191⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5185 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2241 107),Z6967,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,(R (R Z7852 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4496 u27 27) u91 91),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R (R Z5668 u27 27) u91 91),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7301 u16 16) u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z776,(R Z4918 u78 78),Z776,Z776⟩,⟨(R u107 Z1819 107),Z5784,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z7412,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1099 22),(R Z5084 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2057,(R Z6820 u30 30),Z2057,Z2057⟩,⟨Z2815,(R Z7674 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u22 Z264 22),(R Z4162 u78 78),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u90 Z1347 90),(R (R Z5253 u27 27) u91 91),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2273 107),(R Z7016 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 Z556 107),Z4554,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5687 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7323 u16 16) u30 30),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4946,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,Z5829,Z1862,Z1862⟩,⟨Z2659,(R Z7456 u30 30),Z2659,Z2659⟩,Z3561⟩⟩,⟨⟨⟨Z88,Z3867,Z88,Z88⟩,⟨(R u23 Z1156 23),(R Z5151 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2178,(R (R Z6882 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2844,(R Z7777 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4207 u27 27) u91 91),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1432,Z5302,Z1432,Z1432⟩,⟨(R u109 Z2314 109),(R Z7073 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z616,Z4592,Z616,Z616⟩,⟨(R Z1676 u128 128),(R (R Z5703 u27 27) u91 91),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z7347 u16 16) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3319⟩,⟨⟨Z990,Z5016,Z990,Z990⟩,⟨(R u109 Z1931 109),(R (R Z6258 u16 16) u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,Z7509,Z2675,Z2675⟩,Z3641⟩⟩,⟨⟨⟨Z165,(R Z4052 u78 78),Z165,Z165⟩,⟨(R u23 (R u22 Z1205 22) 23),(R Z5167 u78 78),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨(R u43 Z2223 43),(R Z6929 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,(R Z7819 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z414 1),Z4276,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1494 93),Z5376,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R (R Z7182 u16 16) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4692,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1771,Z5766,Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R (R Z7384 u16 16) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3405⟩,⟨⟨Z1006,Z5037,Z1006,Z1006⟩,⟨Z1979,(R Z6658 u104 104),Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,(R Z5067 u78 78),Z1034,Z1034⟩,⟨Z2038,Z6781,Z2038,Z2038⟩,⟨(R Z2784 u86 86),(R Z7655 u30 30),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u1 Z205 1),(R Z4124 u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u90 Z1335 90),(R Z5189 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2245 43),Z6978,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u90 Z505 90),(R (R Z4500 u27 27) u91 91),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1572,(R (R Z5674 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7308 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3158⟩,⟨⟨(R u72 Z811 72),Z4927,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1833,Z5788,Z1833,Z1833⟩,⟨Z2636,(R (R Z7422 u64 64) u128 128),Z2636,Z2636⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1107 22),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2066,(R (R Z6828 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2821,Z7679,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z286 72),(R Z4172 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u90 Z1351 90),(R (R Z5257 u27 27) u91 91),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2277 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z579,Z4562,Z579,Z579⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5691 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7328 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z883,(R (R Z4994 u27 27) u91 91),Z883,Z883⟩,⟨(R Z1884 u104 104),Z5846,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2663,(R Z7474 u104 104),Z2663,Z2663⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1160 23),(R Z5155 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2203,(R Z6908 u30 30),Z2203,Z2203⟩,⟨Z2852,(R (R Z7783 u30 30) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z385 72),Z4218,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1437 u26 26) u27 27),Z5311,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2320 109),(R Z7128 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3056⟩,⟨⟨(R u45 Z625 45),Z4616,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5707 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7356 u16 16) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3327⟩,⟨⟨Z994,Z5020,Z994,Z994⟩,⟨Z1953,(R Z6314 u30 30),Z1953,Z1953⟩,⟨Z2679,(R Z7534 u30 30),Z2679,Z2679⟩,Z3671⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4074 u27 27) u91 91),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u22 Z1212 22),(R Z5171 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2227 107),Z6934,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7832 u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4475 u27 27) u91 91),Z459,Z459⟩,⟨(R u93 Z1503 93),Z5382,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2336 45),(R Z7218 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z746 u16 16),Z4708,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,Z5770,Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R Z7390 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3420⟩,⟨⟨Z1016,Z5044,Z1016,Z1016⟩,⟨Z1989,(R Z6732 u16 16),Z1989,Z1989⟩,⟨Z2736,(R (R Z7596 u64 64) u128 128),Z2736,Z2736⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1039,(R Z5071 u78 78),Z1039,Z1039⟩,⟨(R Z2046 u104 104),Z6788,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2795,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1339 90),(R (R Z5196 u27 27) u91 91),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2249 43),Z6997,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u43 Z519 43),(R (R Z4504 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1592 23),(R (R Z5678 u27 27) u91 91),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2456 u64 64),(R (R Z7314 u16 16) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u72 Z821 72),Z4933,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1847,Z5797,Z1847,Z1847⟩,⟨Z2647,Z7430,Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R (R Z5133 u27 27) u78 78) u91 91),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6850 u30 30) u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2835 u87 87),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4180 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u90 Z1355 90),Z5271,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u45 Z2300 45),(R Z7055 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z589,Z4572,Z589,Z589⟩,⟨Z1659,(R (R Z5695 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u113 Z2509 113),(R Z7333 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3255⟩,⟨⟨(R u23 Z943 23),(R (R Z4998 u27 27) u91 91),(R u23 Z943 23),(R u23 Z943 23)⟩,⟨(R Z1888 u104 104),Z5865,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2667,(R (R Z7485 u64 64) u128 128),Z2667,Z2667⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1165 23),(R Z5159 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2212 43),(R Z6920 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2861 u64 64),(R Z7788 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z393 72),Z4226,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u90 Z1453 90),(R (R Z5357 u27 27) u91 91),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2324 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u109 Z657 109),Z4632,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,Z5756,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3351⟩,⟨⟨Z998,Z5026,Z998,Z998⟩,⟨Z1962,(R (R Z6446 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R Z7552 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4084,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u72 Z1244 72),(R Z5175 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2232 107),Z6939,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R Z7838 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z470,(R (R Z4488 u27 27) u91 91),Z470,Z470⟩,⟨(R u93 Z1507 93),Z5409,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z750,(R Z4904 u78 78),Z750,Z750⟩,⟨Z1781,Z5775,Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3436⟩,⟨⟨Z1020,Z5050,Z1020,Z1020⟩,⟨(R Z1993 u104 104),(R Z6766 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u22 Z2750 22),(R Z7601 u30 30),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1026,Z5055,Z1026,Z1026⟩,⟨Z2008,(R Z6772 u16 16),Z2008,Z2008⟩,⟨Z2771,(R (R Z7631 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z185 72),Z4094,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5181 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2238 107),Z6960,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2949,(R (R Z7847 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4493 u27 27) u91 91),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 Z1516 93),(R (R Z5665 u27 27) u91 91),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2363 109),(R Z7295 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z773,(R Z4913 u78 78),Z773,Z773⟩,⟨(R u43 Z1802 43),Z5781,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2612 113),Z7406,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5080 u78 78),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2052,(R (R Z6805 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u23 Z2803 23),Z7668,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨Z244,(R Z4156 u78 78),Z244,Z244⟩,⟨(R u90 Z1344 90),(R (R Z5250 u27 27) u91 91),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2270 107),(R Z7006 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u107 Z545 107),(R (R Z4510 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z5684 u27 27) u91 91),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7320 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4942,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,Z5818,Z1858,Z1858⟩,⟨Z2652,(R (R Z7452 u64 64) u128 128),Z2652,Z2652⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1153 23),(R Z5148 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2175,(R Z6869 u104 104),Z2175,Z2175⟩,⟨Z2840,(R Z7774 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z333 72),Z4190,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1413,Z5284,Z1413,Z1413⟩,⟨(R u45 Z2310 45),(R Z7064 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z613,Z4582,Z613,Z613⟩,⟨(R Z1673 u128 128),(R (R Z5700 u27 27) u91 91),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2514 113),(R Z7341 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3263⟩,⟨⟨(R Z986 u91 91),Z5013,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1924 109),(R Z6068 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,Z7504,Z2672,Z2672⟩,Z3635⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨Z1201,(R Z5164 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2219 43),(R (R Z6926 u16 16) u104 104),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2867,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z4248,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z1459,(R (R Z5362 u27 27) u91 91),Z1459,Z1459⟩,⟨Z2329,(R Z7177 u16 16),Z2329,Z2329⟩,Z3093⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4650,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1756,Z5763,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3375⟩,⟨⟨Z1003,Z5032,Z1003,Z1003⟩,⟨Z1969,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z7569 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,(R Z5064 u78 78),Z1030,Z1030⟩,⟨Z2020,(R Z6777 u16 16),Z2020,Z2020⟩,⟨Z2781,(R Z7652 u30 30),Z2781,Z2781⟩⟩,⟨⟨Z194,Z4108,Z194,Z194⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5186 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2242,(R (R Z6970 u64 64) u128 128),Z2242,Z2242⟩,Z2963⟩,⟨⟨(R u90 Z499 90),(R (R Z4497 u27 27) u91 91),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 Z1549 93),(R (R Z5669 u27 27) u91 91),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u72 Z808 72),(R Z4919 u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z1827 107),Z5785,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7413,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1101 22),(R Z5085 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2060,Z6822,Z2060,Z2060⟩,⟨Z2816,(R Z7675 u104 104),Z2816,Z2816⟩⟩,⟨⟨(R u22 Z267 22),(R Z4166 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u90 Z1348 90),(R (R Z5254 u27 27) u91 91),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2274 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2989⟩,⟨⟨(R Z559 u91 91),Z4556,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5688 u27 27) u91 91),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7325 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4947,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,Z5830,Z1863,Z1863⟩,⟨Z2660,(R Z7457 u30 30),Z2660,Z2660⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1157 23),(R Z5152 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2196,(R Z6885 u16 16),Z2196,Z2196⟩,⟨Z2846,(R Z7778 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z4208 u27 27) u91 91),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1433,Z5304,Z1433,Z1433⟩,⟨(R u109 Z2315 109),(R Z7098 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z617,Z4596,Z617,Z617⟩,⟨(R Z1677 u128 128),(R (R Z5704 u27 27) u91 91),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2518 113),(R Z7348 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3323⟩,⟨⟨Z991,Z5017,Z991,Z991⟩,⟨Z1939,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1939,Z1939⟩,⟨Z2676,(R (R Z7511 u64 64) u128 128),Z2676,Z2676⟩,Z3653⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4054,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u23 Z1206 23),(R Z5168 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2224 43),(R Z6930 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R (R Z7822 u64 64) u104 104) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z429,Z4290,Z429,Z429⟩,⟨(R u93 Z1495 93),Z5377,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z7183 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z696 u30 30),Z4696,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1772,Z5767,Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R (R Z7385 u16 16) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3412⟩,⟨⟨Z1007,Z5038,Z1007,Z1007⟩,⟨Z1986,(R Z6715 u16 16),Z1986,Z1986⟩,⟨(R u113 Z2725 113),Z7584,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,(R Z5068 u78 78),Z1036,Z1036⟩,⟨Z2041,Z6783,Z2041,Z2041⟩,⟨(R Z2785 u86 86),(R Z7656 u30 30),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4126 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1336 90),(R Z5190 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2246 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R Z507 u78 78),(R (R Z4501 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u23 Z1580 23),(R (R Z5675 u27 27) u91 91),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7309 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u72 Z812 72),Z4928,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1837,Z5789,Z1837,Z1837⟩,⟨Z2639,Z7424,Z2639,Z2639⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1108 22),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z2072 u8 8),Z6843,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2827,Z7682,Z2827,Z2827⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4174 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u90 Z1352 90),Z5268,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2278 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z2993⟩,⟨⟨(R Z586 u16 16),Z4566,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5692 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7330 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z907 u26 26),(R (R Z4995 u27 27) u91 91),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1885 u104 104),Z5853,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2664,(R Z7475 u104 104),Z2664,Z2664⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1161 23),(R Z5156 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2204,(R Z6917 u16 16),Z2204,Z2204⟩,⟨Z2853,(R (R Z7784 u30 30) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z387 72),Z4220,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u90 Z1450 90),(R (R Z5353 u27 27) u91 91),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2321 109),(R Z7140 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3067⟩,⟨⟨(R u45 Z627 45),Z4620,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5753,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7357 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨Z995,Z5021,Z995,Z995⟩,⟨Z1955,(R Z6316 u30 30),Z1955,Z1955⟩,⟨Z2680,(R Z7536 u30 30),Z2680,Z2680⟩,Z3672⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4075 u27 27) u91 91),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u22 Z1214 22),(R Z5172 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2228 107),Z6935,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7833 u104 104),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z460,(R (R Z4476 u27 27) u91 91),Z460,Z460⟩,⟨(R u93 Z1504 93),Z5384,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2337 45),(R Z7229 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3105⟩,⟨⟨(R Z747 u16 16),Z4716,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,Z5771,Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3432⟩,⟨⟨Z1017,Z5045,Z1017,Z1017⟩,⟨(R Z1990 u104 104),(R Z6748 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2745,(R Z7598 u30 30),Z2745,Z2745⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1040,(R Z5072 u78 78),Z1040,Z1040⟩,⟨(R Z2047 u104 104),(R (R Z6792 u64 64) u128 128),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u23 Z2796 23),(R Z7661 u104 104),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4150 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1340 90),Z5198,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2250 43),(R Z7002 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2978⟩,⟨⟨(R u43 Z521 43),(R (R Z4505 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1601 93),(R (R Z5679 u27 27) u91 91),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2457 u16 16),(R Z7315 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z822,Z4934,Z822,Z822⟩,⟨Z1849,Z5798,Z1849,Z1849⟩,⟨Z2648,(R (R Z7433 u64 64) u128 128),Z2648,Z2648⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1149 23),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6851 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2836 u87 87),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4182 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1356 90),Z5273,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u45 Z2301 45),(R Z7056 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z590 u16 16),Z4574,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1663,(R (R Z5696 u27 27) u91 91),Z1663,Z1663⟩,⟨(R u113 Z2510 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z960 u27 27),(R (R Z4999 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1889 u104 104),Z5866,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2668,(R (R Z7487 u64 64) u128 128),Z2668,Z2668⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1166 23),(R Z5160 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2213 43),(R Z6921 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2862 u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u72 Z396 72),Z4230,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u90 Z1454 90),(R (R Z5358 u27 27) u91 91),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2325 109),(R Z7173 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 Z659 109),Z4636,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1746,Z5757,Z1746,Z1746⟩,⟨(R u49 Z2528 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3352⟩,⟨⟨Z999,Z5027,Z999,Z999⟩,⟨Z1964,(R Z6458 u30 30),Z1964,Z1964⟩,⟨(R u49 Z2692 49),(R Z7553 u104 104),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4086,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1245,(R Z5176 u78 78),Z1245,Z1245⟩,⟨(R u107 Z2233 107),Z6942,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z472,(R (R Z4489 u27 27) u91 91),Z472,Z472⟩,⟨(R u93 Z1510 93),Z5412,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2357 109),(R Z7279 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z751,(R Z4905 u78 78),Z751,Z751⟩,⟨Z1782,Z5776,Z1782,Z1782⟩,⟨(R u49 Z2586 49),Z7399,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3437⟩,⟨⟨Z1021,Z5051,Z1021,Z1021⟩,⟨Z1994,(R Z6767 u16 16),Z1994,Z1994⟩,⟨(R u22 Z2754 22),(R Z7603 u30 30),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30956 ok30956)
