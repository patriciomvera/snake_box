import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s29614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 129754184122416) (lf 57349)) (node (lf 1008894837821472912) (lf 100065758904344) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15638012101) (lf 9150503889449974857772) (lf 15638012101) (lf 15638012101)) (node (lf 8255299691) (lf 1044957720908464176) (lf 8255299691) (lf 8255299691))) (node (node (lf 79791760605864921497911300) (lf 878307490654584856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 9150539907251877609496) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174915729) (lf 900819993112412212) (lf 16174915729) (lf 16174915729)) (node (lf 8255348851) (lf 78074720927756) (lf 8255348851) (lf 8255348851))) (node (node (lf 927828394321764486) (lf 1008900885470511148) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16308953267) (lf 1117024657037197340) (lf 16308953267) (lf 16308953267)) (node (lf 14564368585) (lf 8855365006862502707272) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 1071944682177413140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 1116991671687872552) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 1044957718626762766) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 12751994942) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 954846689523728408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634004080183119200394) (lf 116560312827956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 134154579509304) (lf 15906726093) (lf 15906726093))) (node (node (lf 1006739467) (lf 107215269134364) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 139646432772124) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728659) (lf 7822320306140008218676) (lf 1728659) (lf 1728659)) (node (lf 16712114389) (lf 6272631652368769122316) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805715087) (lf 13087801408) (lf 10805715087) (lf 10805715087)) (node (lf 134702322573477) (lf 9150359766565317345310) (lf 134702322573477) (lf 134702322573477)) (node (lf 614427) (lf 950336496316022792) (lf 614427) (lf 614427)) (node (lf 3326211) (lf 1098959680723943444) (lf 3326211) (lf 3326211))) (node (node (lf 88520954929301) (lf 1116971880478375952) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624206496) (lf 918844280247222312) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693605) (lf 122606687879206) (lf 7315693605) (lf 7315693605)) (node (lf 3326269) (lf 6494019616045590200356) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 113259898847256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629957) (lf 113262583201856) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291535) (lf 720654014831771656) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217707533) (lf 918841536971112478) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605713) (lf 900818886352863260) (lf 35737416605713) (lf 35737416605713)) (node (lf 778263) (lf 1144019870683217984) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 8707655913298387664908) (lf 17114783987) (lf 17114783987))) (node (node (lf 10403094675) (lf 100067638272052) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 8264952079822667284510) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 1044957718224109576) (lf 6510321693) (lf 6510321693)) (node (lf 3391763) (lf 91270202982438) (lf 3391763) (lf 3391763))) (node (node (lf 10671579275) (lf 7527046280379342618640) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 109962706092076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 950356289404665892) (lf 16040927463) (lf 16040927463)) (node (lf 3539273) (lf 127554355527716) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355786375) (lf 900827137522073616) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 954863186761908248) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 116562057658446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 6494001586253917896712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 17043571204107) (lf 112155286634531) (lf 17043571204107) (lf 17043571204107)) (node (lf 131954281685164) (lf 1008911876090232860) (lf 131954281685164) (lf 131954281685164)) (node (lf 2023623) (lf 7822338327135587500096) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933528) (lf 87970460139534) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117108257235077) (lf 900827140743299136) (lf 117108257235077) (lf 117108257235077)) (node (lf 12013887643) (lf 12885426216) (lf 12013887643) (lf 12013887643)) (node (lf 2089183) (lf 1044957718492545036) (lf 2089183) (lf 2089183)) (node (lf 3473695) (lf 1062946279820984368) (lf 3473695) (lf 3473695))) (node (node (lf 8191075032088930599054) (lf 7084360451406527102992) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 9371756731943835041836) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 1004407181648838694) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 96768432144426) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3195245) (lf 134152364916786) (lf 155659)) (node (lf 303139) (lf 954846689523630104) (lf 303139) (lf 303139)) (node (lf 14564270217) (lf 9150539918246993887276) (lf 14564270217) (lf 14564270217)) (node (lf 15906726059) (lf 14161412144) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122371432583) (lf 1008913529116033048) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964941) (lf 100066161573916) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079569) (lf 1008906384169500724) (lf 16175079569) (lf 16175079569)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 1144021519279570988) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557187621) (lf 100066161655838) (lf 3557187621) (lf 3557187621)) (node (lf 16711950553) (lf 9150593976835685220424) (lf 16711950553) (lf 16711950553)) (node (lf 115457101795695841518534718) (lf 738671706507608084) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546503) (lf 1080987068958376032) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 116560447045672) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 116009215361044) (lf 1892547) (lf 1892547)) (node (lf 3260721) (lf 1071984265401319528) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682631049378) (lf 819749700382326808) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12249124504285601153092) (lf 139650057355316) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177901) (lf 14966833214) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 116561319460892) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 1490972) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762089264516544363790356) (lf 8855392017465150701620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547861) (lf 8707601870102859120652) (lf 16443547861) (lf 16443547861))) (node (node (lf 97317584773261) (lf 14228676692) (lf 97317584773261) (lf 97317584773261)) (node (lf 134152566751396) (lf 105563719991326) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810643) (lf 116009215262728) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))) (node (node (lf 720660063086346376) (lf 9371657637358869921808) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115624206496) (lf 1080973869248479272) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443580645) (lf 14966587448) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 93469494558756) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 136349643374616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 136352327729216) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 747685508200841224) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000834017453136398098436) (lf 327715) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62126769446953) (lf 1116991671687872540) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038938879508502) (lf 1144026467752984652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 97865930522636) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 954870335466537012) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 1116992773750194206) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305045) (lf 14161084424) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 801734202898137130) (lf 3408153) (lf 3408153))) (node (node (lf 1946329101) (lf 9150359758868735950864) (lf 1946329101) (lf 1946329101)) (node (lf 117111478853765) (lf 123156845821996) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 1004407181514620964) (lf 16577847527) (lf 16577847527)) (node (lf 3359055) (lf 792724797640802342) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 1116999919636250640) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 7527136356769936703512) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893214353) (lf 139651802185806) (lf 13893214353) (lf 13893214353)) (node (lf 1657386792662138928) (lf 91268592222216) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 43432789794823) (lf 116553870237736) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080969475564863632) (lf 1080973869248479260) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1777753) (lf 7822347334334842257472) (lf 1777753) (lf 1777753)) (node (lf 136905708339416) (lf 90169483231246) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 954846693886673028) (lf 1008911880586788928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11946770586) (lf 14227767336) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457348696) (lf 14161117196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195173) (lf 97867272749106) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140077751713934) (lf 7822320286348798918672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503777927) (lf 954863188104085548) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915977) (lf 14161330214) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 107763548586026) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 129755123646526) (lf 1204357)) (node (lf 1351843) (lf 819742003800817688) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 9150666019036560490540) (lf 5302231115) (lf 5302231115)) (node (lf 1071986469458493610) (lf 14161428530) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 110511187435657) (lf 13086556188) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315267629) (lf 327708) (lf 7315267629) (lf 7315267629)) (node (lf 1080987069697327248) (lf 7379562419573154644020) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 13724918087124272316468) (lf 765699906978791436) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1225005488064806920) (lf 13087703092) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 3825639445) (lf 6641602572536254922782) (lf 3825639445) (lf 3825639445)) (node (lf 16711884953) (lf 9150666037728258162766) (lf 16711884953) (lf 16711884953)) (node (lf 1148553160883421374) (lf 91269397528596) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1253401) (lf 83572547584016) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 139650191573032) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 950356288330924052) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 15839002732) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 1324080283297005574) (lf 8264916047727113371672) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12249124504285601103884) (lf 13825917006) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906480301) (lf 15571083368) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 136352529055772) (lf 13624270987) (lf 13624270987)) (node (lf 792728653582860428) (lf 13825064988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 9150666023434607001652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150688575524852891828) (lf 91268860657676) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10805715081) (lf 16107724912) (lf 10805715081) (lf 10805715081)) (node (lf 134152566636692) (lf 116558836432926) (lf 134152566636692) (lf 134152566636692)) (node (lf 1826971) (lf 1004393985495842824) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 792723705108496420) (lf 3244301) (lf 3244301))) (node (node (lf 972865490711134344) (lf 927820693310341136) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1614019) (lf 1080977167783411752) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 129756533358700) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 96768029491236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7231862348606289805445) (lf 107212047712272) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 7379508360984463310872) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322848423038629232654) (lf 131954818023496) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080995317913796814) (lf 1044923083607834632) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 112711552835717) (lf 98959536488483) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914660876304) (lf 116560447045660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2023641) (lf 1144030865799495764) (lf 2023641) (lf 2023641)) (node (lf 66528440295481) (lf 107761535320076) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46732801155093) (lf 107215270101056) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953443865) (lf 9371810767442782191646) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810645) (lf 116009215295500) (lf 1810645) (lf 1810645)) (node (lf 3522841) (lf 1062942981286101034) (lf 3522841) (lf 3522841))) (node (node (lf 10551960965571011592206) (lf 109960827043856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 819754099771080748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1062965521542905892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490127) (lf 1044926379994841126) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40134925950983) (lf 107212584583192) (lf 40134925950983) (lf 40134925950983)) (node (lf 11611234443) (lf 9150449835259330035736) (lf 11611234443) (lf 11611234443)) (node (lf 16175079631) (lf 139652204838996) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 96766150443016) (lf 16175194345) (lf 16175194345))) (node (node (lf 87420906365063) (lf 131948912074792) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920812058490978322) (lf 1117004865827602460) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5973385241) (lf 8265096213702441074752) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936633921642) (lf 130851414065166) (lf 1702429936633921642) (lf 1702429936633921642))) (node (node (lf 1237015) (lf 954873085252239432) (lf 1237015) (lf 1237015)) (node (lf 4362444829) (lf 17046683688) (lf 4362444829) (lf 4362444829)) (node (lf 15101304993) (lf 950349690858405902) (lf 15101304993) (lf 15101304993)) (node (lf 3326245) (lf 104464342564920) (lf 3326245) (lf 3326245))) (node (node (lf 106113677910161) (lf 9150503874056812068880) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259970569) (lf 1144014372453990444) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 1071979318270083114) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473761) (lf 134151828045866) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 130857453863016) (lf 1204359)) (node (lf 1351717) (lf 10200875032) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 105565196386356) (lf 15772262603) (lf 15772262603)) (node (lf 13429734148749317144620) (lf 127558314950712) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 900803497552822404) (lf 1597468) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 109955994943516) (lf 59926403915789) (lf 59926403915789)) (node (lf 679955) (lf 8265006135112823734324) (lf 679955) (lf 679955)) (node (lf 16443662549) (lf 1044923083876270092) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520417992841) (lf 1597622) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852171301) (lf 7600833264370896437278) (lf 7852171301) (lf 7852171301)) (node (lf 680011) (lf 9372026969911710318676) (lf 680011) (lf 680011)) (node (lf 3227907) (lf 97866467393556) (lf 3227907) (lf 3227907))) (node (node (lf 10330573011789929414664) (lf 79167521783824) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592305) (lf 954868679756480552) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 1098994317488193556) (lf 7047258181) (lf 7047258181)) (node (lf 3195197) (lf 747687701855387684) (lf 3195197) (lf 3195197)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298439) (lf 12215058456) (lf 127005875298439) (lf 127005875298439)) (node (lf 14832738501) (lf 16644489336) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574823) (lf 6051162634893771505672) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 10940039198) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 16643981340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002017000365523092) (lf 954868686333313088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130803) (lf 8707628891700623392780) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 139648580960286) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920077649821850) (lf 116007603994632) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3375377) (lf 1062939682751217700) (lf 3375377) (lf 3375377))) (node (node (lf 1946378259) (lf 94567664025616) (lf 1946378259) (lf 1946378259)) (node (lf 46734412161093) (lf 1144046255204073512) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1826976) (lf 15369543845) (lf 15369543845)) (node (lf 3375433) (lf 1062939679261130788) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617368583) (lf 878300893047848976) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 9371756720948718764056) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893197967) (lf 123158993305676) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 738665109437841416) (lf 1974385) (lf 1974385))) (node (node (lf 918828891648401546) (lf 13087719464) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132504104607917) (lf 139650191573020) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728663) (lf 8265042170506912530496) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466033208) (lf 134149814779916) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99516071190675) (lf 123158390030432) (lf 99516071190675) (lf 99516071190675)) (node (lf 11511056563710483300376) (lf 11543085096) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1040479) (lf 1004399483322499084) (lf 1040479) (lf 1040479)) (node (lf 3522845) (lf 96767761121328) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572064459407374) (lf 131951059927056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302198343) (lf 7822230229749414133804) (lf 5302198343) (lf 5302198343)) (node (lf 66527500738633) (lf 14966620196) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 8781695105466144456742) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131685) (lf 9371846792941266337816) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915785) (lf 136355548954736) (lf 16174915785) (lf 16174915785)) (node (lf 16175177905) (lf 8781695088973470040072) (lf 16175177905) (lf 16175177905))) (node (node (lf 711647915559436422) (lf 100067102187564) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133602945179827) (lf 1080980466318344220) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120901705) (lf 8855446067257749012544) (lf 8120901705) (lf 8120901705)) (node (lf 1999068) (lf 801728704534691860) (lf 1999068) (lf 1999068))) (node (node (lf 2080563219) (lf 954875284275494988) (lf 2080563219) (lf 2080563219)) (node (lf 173726327210012) (lf 918833285130780712) (lf 173726327210012) (lf 173726327210012)) (node (lf 106994141370981130044981282) (lf 1004396184921784334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 130852622024760) (lf 3309863) (lf 3309863))) (node (node (lf 123705863905425) (lf 9372026932528314974224) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527523827993837576) (lf 8855337969871575646252) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1117024664621465800) (lf 1004400585250062384) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162467) (lf 11811618864) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 130853695766576) (lf 90117)) (node (lf 1008911880453079192) (lf 864774695634042904) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490495625) (lf 9150512896649229615148) (lf 13490495625) (lf 13490495625)) (node (lf 7449960491) (lf 1062965522348212272) (lf 7449960491) (lf 7449960491))) (node (node (lf 79791760605869319544422404) (lf 900827138058944536) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 9371900836136794882072) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079625) (lf 918834391621926964) (lf 16175079625) (lf 16175079625)) (node (lf 7852679219) (lf 720657313635139596) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 1008913530458210348) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 1144046255204073500) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711885013) (lf 8265096218100487585864) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902398014) (lf 1098966279941685268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12282175639) (lf 1080980471888609364) (lf 12282175639) (lf 12282175639)) (node (lf 17114341567) (lf 1144013269854748712) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1071979316391034894) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 1044942876427747396) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 1008889885857480728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 123157382692916) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 1728568) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885787659) (lf 109964249595932) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 11543085084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 8855337974269622157364) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 6493992581253686394892) (lf 16712114357) (lf 16712114357))) (node (node (lf 11879456911) (lf 13423370312) (lf 11879456911) (lf 11879456911)) (node (lf 134702322573461) (lf 9371720695450234617886) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007643) (lf 1004379691844468744) (lf 1007643) (lf 1007643)) (node (lf 3350935) (lf 9932570644) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929289) (lf 6346391609265000529936) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953567408) (lf 927851479636181032) (lf 12953567408) (lf 12953567408)) (node (lf 7852564549) (lf 116010289201200) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 6567806592340562624548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 116561118134336) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 8781289765007005958152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217805837) (lf 954870333990141982) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 918833285130780700) (lf 62126769446957) (lf 62126769446957)) (node (lf 974919) (lf 1080973873946427464) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 8781442889593360089100) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 107214598996020) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 9371756724247253647390) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 1062965519663857672) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 1044926383753330726) (lf 3178773) (lf 3178773))) (node (node (lf 1302683) (lf 7822194185559232315408) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 112161729380396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1004399484933111844) (lf 16577798375) (lf 16577798375)) (node (lf 3375437) (lf 129753378816036) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 918841536031588368) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 1116992773347541016) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214409) (lf 123159127523406) (lf 13893214409) (lf 13893214409)) (node (lf 1657386792662171752) (lf 747672308692598792) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 17043571204103) (lf 112155286855720) (lf 17043571204103) (lf 17043571204103)) (node (lf 131953275011216) (lf 918844280247222300) (lf 131953275011216) (lf 131953275011216)) (node (lf 1630359) (lf 8265060184905422045248) (lf 1630359) (lf 1630359)) (node (lf 136905708437736) (lf 1044923084010487822) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117110136316053) (lf 918841539252813888) (lf 117110136316053) (lf 117110136316053)) (node (lf 12752142506) (lf 13422362664) (lf 12752142506) (lf 12752142506)) (node (lf 1826975) (lf 1062965519932293132) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 1071953479075741744) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843104918) (lf 864791193677463568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512007) (lf 900819992575541292) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 1044951123167608870) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3539287) (lf 97867943788586) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 1062953972912341048) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1143997876691763224) (lf 319523) (lf 319523)) (node (lf 15638012041) (lf 9371900847131911159852) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 14966718512) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187370119) (lf 1080971123154092056) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703013) (lf 927828389891653660) (lf 3288703013) (lf 3288703013)) (node (lf 1080987069697327304) (lf 1080963978207559732) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 66528306159701) (lf 8559955859918876213260) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 26939175837705) (lf 12080021539) (lf 26939175837705) (lf 26939175837705)) (node (lf 3557187605) (lf 954849988058611742) (lf 3557187605) (lf 3557187605)) (node (lf 15101272217) (lf 9150539935839179931724) (lf 15101272217) (lf 15101272217)) (node (lf 140204243271902) (lf 9002749779680795328532) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12282224791) (lf 1144037463741677664) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 123157516910632) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 122606285127700) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 1099005863165591656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 7379472332187444281368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249052438445024641036) (lf 12886392896) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057627309) (lf 14966882372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624254603) (lf 123158389325852) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 12885426204) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 9150539922645040398388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 90169349013516) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (node (lf 134152566751380) (lf 109961766567966) (lf 134152566751380) (lf 134152566751380)) (node (lf 1810635) (lf 950349690455752712) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 130851816718356) (lf 3211529) (lf 3211529))) (node (node (lf 7969714099905612644488) (lf 9664004112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953452704) (lf 1144024264971190312) (lf 12953452704) (lf 12953452704)) (node (lf 15638241477) (lf 116011631378500) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 792723698129174564) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 13086556195) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 139648178307096) (lf 31339370061863) (lf 31339370061863)) (node (lf 61028197556239) (lf 139650862661696) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452495) (lf 765699906710355976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95117487743115) (lf 1335336) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695639569) (lf 1144013269854748700) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777875) (lf 1144027567264612430) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968363702) (lf 1062926485121597452) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46731190509587) (lf 1008913530995081268) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638497305) (lf 1144014371514466334) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305037) (lf 14966390792) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 93469226237994) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 98965710602256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 131952938975276) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 950367284521107492) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 8560081975002093977638) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 1144021517400522768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 7600923333064909127704) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 123159530176596) (lf 15101190345) (lf 15101190345)) (node (lf 1657386792527921200) (lf 93467615510536) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9961593089371192508422) (lf 116561319460904) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1117002666804314140) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 8265069192104676802624) (lf 6510288981) (lf 6510288981)) (node (lf 136905574121688) (lf 96766553096206) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 954862087250813074) (lf 1008913531800387648) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 104465551409306) (lf 15033172008) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457348696) (lf 14966423564) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 1044932980823097394) (lf 3227941) (lf 3227941))) (node (node (lf 88521357598865) (lf 8855337954478412857360) (lf 88521357598865) (lf 88521357598865)) (node (lf 1646665) (lf 1008906383632629804) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 14966636582) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375457) (lf 127554758180906) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 127556503011396) (lf 1335429)) (node (lf 1368227) (lf 7600770210677578252312) (lf 1368227) (lf 1368227)) (node (lf 7181279307) (lf 9372026947921477763116) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 122608297689144) (lf 1941613) (lf 1941613))) (node (node (lf 684626317392527492) (lf 107213926793244) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416781) (lf 98959536488476) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080987069697294480) (lf 7527136372163099492404) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724918087123332661300) (lf 792721504743063564) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1225005488064790536) (lf 1490979) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 7852204085) (lf 819749700784979998) (lf 7852204085) (lf 7852204085)) (node (lf 761931) (lf 9372026966613175435342) (lf 761931) (lf 761931)) (node (lf 1148553160883421374) (lf 93468420816916) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 31337759301641) (lf 7526956208386795044880) (lf 31337759301641) (lf 31337759301641)) (node (lf 1144019871287656606) (lf 900825483422728232) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8929278100447367282850) (lf 116008409301012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 15973220462) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368224616482) (lf 9150359763266782461976) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13758980293) (lf 14228570196) (lf 13758980293) (lf 13758980293)) (node (lf 8855504637150434525356) (lf 1071986468652433516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476885643) (lf 139651063988252) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907620) (lf 14227767324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117540287063797563540) (lf 900825490804768832) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 6494019602851450667020) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 16643981347) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 123155906297886) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728715) (lf 950356287525617672) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 801730904363253796) (lf 3293453) (lf 3293453))) (node (node (lf 972865490711117960) (lf 954842291477217296) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1630403) (lf 1080980466318344232) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 134154579869812) (lf 15906676901) (lf 15906676901)) (node (lf 3260741) (lf 9002812838871671652388) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 878296495001272336) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 7527082313574408159256) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 136352864600136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1144046262788374734) (lf 10738532360) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 774698310208405636) (lf 98966985670696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124835161333661712) (lf 123157516910620) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777815) (lf 1144037462869262432) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 127552744914956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46731190509573) (lf 109964250497096) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023593) (lf 8855392005370522796062) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810637) (lf 122606285062156) (lf 1810637) (lf 1810637)) (node (lf 3375389) (lf 1098971778305130538) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613777399830) (lf 112159850332176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 7379508371979579588652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1062972118612672548) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 11140530214) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271621) (lf 774708756306296856) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772000427) (lf 9371810764144247308312) (lf 15772000427) (lf 15772000427)) (node (lf 15101190289) (lf 131956428636256) (lf 15101190289) (lf 15101190289)) (node (lf 16175194289) (lf 1044909887320424456) (lf 16175194289) (lf 16175194289))) (node (node (lf 113810124972175) (lf 139651063988264) (lf 113810124972175) (lf 113810124972175)) (node (lf 1378164161560985618) (lf 1144026463994478620) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288969) (lf 8855392024062220468288) (lf 6510288969) (lf 6510288969)) (node (lf 16443613405) (lf 738678309751390228) (lf 16443613405) (lf 16443613405))) (node (node (lf 1677910035) (lf 1008916280780783688) (lf 1677910035) (lf 1677910035)) (node (lf 3557138461) (lf 100067638149160) (lf 3557138461) (lf 3557138461)) (node (lf 1013431976714764448) (lf 1004392886386851854) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162407) (lf 107762877497400) (lf 3162407) (lf 3162407))) (node (node (lf 123705863954577) (lf 9150512881256066826256) (lf 123705863954577) (lf 123705863954577)) (node (lf 12101532535098123534404) (lf 7527172396562072010796) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1117024664621465828) (lf 14161362986) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490145) (lf 97868346441776) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 810731499300388888) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 109963242962996) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 129756532932664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 900803498022609030) (lf 107214463729692) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7315234829) (lf 112155286634524) (lf 7315234829) (lf 7315234829)) (node (lf 1745107) (lf 8855301945472603127860) (lf 1745107) (lf 1745107)) (node (lf 16443662517) (lf 1098966279404814348) (lf 16443662517) (lf 16443662517))) (node (node (lf 97316511015049) (lf 12885426211) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852171285) (lf 7822194193255813709854) (lf 7852171285) (lf 7852171285)) (node (lf 1007699) (lf 9372062998708729348180) (lf 1007699) (lf 1007699)) (node (lf 3252619) (lf 882786895388934164) (lf 3252619) (lf 3252619))) (node (node (lf 10330573028832560988180) (lf 9663905808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543153) (lf 1008911876090232872) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 14161182740) (lf 7047258149) (lf 7047258149)) (node (lf 3244349) (lf 8560036937906308562980) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630814725) (lf 3244411) (lf 4630814725) (lf 4630814725)) (node (lf 100066766635142) (lf 105563317338136) (lf 100066766635142) (lf 100066766635142)) (node (lf 15906480325) (lf 17047142526) (lf 15906480325) (lf 15906480325)) (node (lf 62129856897103) (lf 6272523563778688778248) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 15944059559941) (lf 13087522846) (lf 15944059559941) (lf 15944059559941)) (node (lf 1450033) (lf 17046683676) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 1008911881861857344) (lf 729159) (lf 729159)) (node (lf 17114800375) (lf 93467883945996) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422724115) (lf 17046986878) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 819754098831556638) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 122604673761288) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 1098968479770247204) (lf 3440913) (lf 3440913))) (node (node (lf 1946378251) (lf 6641602564839673528336) (lf 1946378251) (lf 1946378251)) (node (lf 55530505183301) (lf 98967589650476) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 950350791846445092) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 1098968476816965668) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9597689991) (lf 107214598701072) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 864791194214334488) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714383) (lf 131955086458956) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 8560027915313891016712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891447050372) (lf 105564055535656) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833297) (lf 900825483422728220) (lf 132503030833297) (lf 132503030833297)) (node (lf 1827015) (lf 8855337980866691924032) (lf 1827015) (lf 1827015)) (node (lf 113643491687329514818043960) (lf 8781316789903305113614) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 117108257235091) (lf 131954483052656) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819259563) (lf 1116987273641295912) (lf 12819259563) (lf 12819259563)) (node (lf 778271) (lf 116007872430092) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 855780696961564720) (lf 3359007) (lf 3359007))) (node (node (lf 88521357615247) (lf 136349106503696) (lf 88521357615247) (lf 88521357615247)) (node (lf 6912811079) (lf 8264952087519248678956) (lf 6912811079) (lf 6912811079)) (node (lf 66528037642313) (lf 1004399485067329574) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473749) (lf 127554489745446) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 100066498117656) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703019) (lf 7600977376260437671960) (lf 3288703019) (lf 3288703019)) (node (lf 13758963857) (lf 139654083887216) (lf 13758963857) (lf 13758963857)) (node (lf 16175145137) (lf 127552476479496) (lf 16175145137) (lf 16175145137))) (node (node (lf 7600770206283894702214) (lf 107214598930476) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 1117009263874179100) (lf 12148170899) (lf 12148170899)) (node (lf 5973286937) (lf 9371954901322555981888) (lf 5973286937) (lf 5973286937)) (node (lf 1933532) (lf 87970862792724) (lf 1933532) (lf 1933532))) (node (node (lf 2080563207) (lf 1008918479804039244) (lf 2080563207) (lf 2080563207)) (node (lf 1564735) (lf 954862082686615592) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1004399483456716814) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 134151156957240) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454617) (lf 9372062961325334003728) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101532535098123534344) (lf 9150485875051465343020) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117024664621449416) (lf 116010288349232) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195235) (lf 8560172052492199690288) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 134152230699056) (lf 155653)) (node (lf 1008911880453079184) (lf 918817891967795224) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 9371873825534146887724) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1062972119417978928) (lf 16040960235) (lf 16040960235))) (node (node (lf 79791760605869320014209030) (lf 918841536568459288) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3020251149) (lf 9150593950447406153752) (lf 3020251149) (lf 3020251149)) (node (lf 15101141137) (lf 927841590876684340) (lf 15101141137) (lf 15101141137)) (node (lf 16443662515) (lf 6051198665889813790732) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 1080971124496269356) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 10603528222) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 8855392028460266979400) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544365527102) (lf 10738630676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671546515) (lf 1117009268907638868) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 105565330604072) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 14161133582) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 13154648132) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3342709) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 94568200896536) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 131953475846196) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 1826872) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885804043) (lf 112163272884252) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 918828887084204060) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 9150485879449511854132) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 6567779557548658819084) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 97316510998665) (lf 13691805772) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 98966650126366) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1004380791356112904) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 104463537258516) (lf 3514795) (lf 3514795))) (node (node (lf 88520954912905) (lf 86871082516496) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953567392) (lf 954873077803057192) (lf 12953567392) (lf 12953567392)) (node (lf 6778560549) (lf 122607358967856) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 765702100364902436) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 123155503644696) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629901) (lf 123158187999296) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735783) (lf 720657313366704136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 80999653353768227677749252) (lf 1080971123556745246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 927840484519739420) (lf 62125695672337) (lf 62125695672337)) (node (lf 581655) (lf 1144024268729729096) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 96766418878476) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 864790088998453300) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 864791194616987678) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820701) (lf 1062972116733624328) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 11141382182) (lf 3277077) (lf 3277077))) (node (node (lf 1269907) (lf 8264916043329066860560) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 113261241024556) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 116009483042852) (lf 15638257863) (lf 15638257863)) (node (lf 3391821) (lf 130852890460196) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 1008913528579162128) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 1144014371111813144) (lf 57728186064937) (lf 57728186064937)) (node (lf 15101190349) (lf 131955220676686) (lf 15101190349) (lf 15101190349)) (node (lf 13577312605488510992432) (lf 8560036922513145774088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43432789811215) (lf 112163272884264) (lf 43432789811215) (lf 43432789811215)) (node (lf 1080969475564863632) (lf 927851479636181020) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023575) (lf 8855355995265201438784) (lf 2023575) (lf 2023575)) (node (lf 136905708437720) (lf 1071944681774759950) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136283269) (lf 954868685058244672) (lf 117110136283269) (lf 117110136283269)) (node (lf 12752142490) (lf 13690830888) (lf 12752142490) (lf 12752142490)) (node (lf 1843297) (lf 1062972117002059788) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 1098975076840013872) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627843104910) (lf 7527136352371890192400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503843527) (lf 918834391085056044) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 1062965521677123622) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359067) (lf 1062942977796014122) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 15570108472) (lf 1106053)) (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 9150593961442522431532) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 116010422566962) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122371432581) (lf 1144021517937393688) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 954849988058529820) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008919579920498832) (lf 1116992775226589236) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 66528306045013) (lf 81373255860236) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1224988445433233416) (lf 12080930868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7852171315) (lf 1144001175226744862) (lf 7852171315) (lf 7852171315)) (node (lf 16711885001) (lf 9150593979034708475980) (lf 16711885001) (lf 16711885001)) (node (lf 140204243140798) (lf 90169885884436) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12282159239) (lf 1144046259834699888) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 131953610063912) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 950349691261059092) (lf 1990891) (lf 1990891)) (node (lf 3227955) (lf 15570567272) (lf 3227955) (lf 3227955)))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 7527046284777389129752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124496039062568972) (lf 13423263816) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 1062977070374420584) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 131954482479132) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 13422362652) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 9371900851529957670964) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 6494001588452941152268) (lf 16443416757) (lf 16443416757))) (node (node (lf 11879456909) (lf 16107044899) (lf 11879456909) (lf 11879456909)) (node (lf 1098977826827436180) (lf 112160789856286) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 1004392885984198664) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 747687708834709540) (lf 3293449) (lf 3293449))) (node (node (lf 972865490711134356) (lf 810727101253877776) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 1080976068271767592) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 127557510103144) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 8560081973902582349860) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 878285499884830736) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 819754098428903448) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197523471) (lf 116561655005256) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762366017742) (lf 792721504474628104) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112711552835723) (lf 548904) (lf 112711552835723) (lf 112711552835723)) (node (lf 62126769446929) (lf 105565330604060) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827033) (lf 1008922876978135124) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 9395699724) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1116999922052169780) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119913) (lf 7600923336363444011038) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843421) (lf 1004380791624548364) (lf 1843421) (lf 1843421)) (node (lf 3473689) (lf 882798996190953514) (lf 3473689) (lf 3473689))) (node (node (lf 1302559) (lf 12214992912) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 136350985551916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 1044951123033391140) (lf 16577781927) (lf 16577781927)) (node (lf 3440975) (lf 96768163708966) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122313) (lf 89620398440472) (lf 1122313) (lf 1122313)) (node (lf 10994736873683535806474) (lf 7822284261949826400280) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16174932169) (lf 131955623329876) (lf 16174932169) (lf 16174932169)) (node (lf 132507192107241) (lf 792708304966385672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593097067773902854) (lf 123158389325864) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1378130076700524562) (lf 1144024264971190300) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 5973385289) (lf 8855365002464456196160) (lf 5973385289) (lf 5973385289)) (node (lf 8523833459) (lf 107761669537806) (lf 8523833459) (lf 8523833459))) (node (node (lf 954862087049461892) (lf 1080971125838446656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362510381) (lf 16107044904) (lf 4362510381) (lf 4362510381)) (node (lf 193520556818524) (lf 950340894765252622) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260709) (lf 1098976176351641650) (lf 3260709) (lf 3260709))) (node (node (lf 106113677910169) (lf 9150485859658302554128) (lf 106113677910169) (lf 106113677910169)) (node (lf 40136939708425) (lf 1080963977670688812) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 1004399485335765034) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408225) (lf 129753781469226) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 130855037943876) (lf 1597573)) (node (lf 1400995) (lf 7822131139562495524888) (lf 1400995) (lf 1400995)) (node (lf 5167996939) (lf 9372062976718496792620) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 116011630624824) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7379382255801213173892) (lf 1335324) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020201997) (lf 12214140956) (lf 3020201997) (lf 3020201997)) (node (lf 1080987069563076752) (lf 7600923348458071916596) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16712114419) (lf 87970325921804) (lf 16712114419) (lf 16712114419))) (node (node (lf 79724190736521) (lf 1491107) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 7379472335485979164702) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 9150593983432754987092) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 96766955749396) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 7822104113566684741648) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 918839882200645672) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1044951121959649300) (lf 1876069) (lf 1876069)) (node (lf 3227961) (lf 16375873652) (lf 3227961) (lf 3227961)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 9371720692151699734552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871749) (lf 15033876576) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 15973736558) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 107212987236382) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907596) (lf 15033171996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406036) (lf 918839889314283584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 6567806579146423091212) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 16644333688) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 131951999451166) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728667) (lf 1004399483054063624) (lf 1728667) (lf 1728667)) (node (lf 3211535) (lf 90170691354660) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1080943082922639376) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1144030862041055272) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1310803) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 97867541135396) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 7822230218754297856024) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 113263388508236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1144046262788341966) (lf 6125057697579801018376) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 918813498284261508) (lf 98960543219752) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494649641645356941328) (lf 131953610063900) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728711) (lf 7527172407557188288576) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466164312) (lf 129751768203276) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801187861) (lf 112163273752652) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 9150539910550412492830) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 1004392886252634124) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 11409817642) (lf 3391773) (lf 3391773))) (node (node (lf 10551960982613777399822) (lf 116557896908816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 1071979317867429924) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375445) (lf 8560172046994641551398) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852209157) (lf 10200834072) (lf 40133852209157) (lf 40133852209157)) (node (lf 1053936882281627786) (lf 7822320290746845429784) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16174932113) (lf 136354475212896) (lf 16174932113) (lf 16174932113)) (node (lf 16175177961) (lf 9127264264) (lf 16175177961) (lf 16175177961))) (node (node (lf 113810124955787) (lf 11544059948) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282405043) (lf 954876376337989660) (lf 12282405043) (lf 12282405043)) (node (lf 8120967257) (lf 9150539929242110165056) (lf 8120967257) (lf 8120967257)) (node (lf 16376496348) (lf 765699907515662356) (lf 16376496348) (lf 16376496348))) (node (node (lf 2080579607) (lf 1080973874818842696) (lf 2080579607) (lf 2080579607)) (node (lf 1423172670111186972) (lf 864790088797028392) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 942181) (lf 950350790370050062) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 127554087092280) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454623) (lf 9150539902853831098384) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101460469257547055112) (lf 7600959372857044434988) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080992019110461640) (lf 14966669354) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3514795) (lf 1044931877552980016) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 100065759002648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15772278987) (lf 112162266251316) (lf 15772278987) (lf 15772278987)) (node (lf 13429720636300764741676) (lf 129757338239032) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900803498022609028) (lf 12215148572) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390292645) (lf 123151745089564) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 9150449850652492824628) (lf 1728707) (lf 1728707)) (node (lf 134706483601589) (lf 10738565132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731956873) (lf 12886237248) (lf 9731956873) (lf 9731956873)) (node (lf 64324987297813) (lf 8264916051025648255006) (lf 64324987297813) (lf 64324987297813)) (node (lf 679963) (lf 9150666047623862812768) (lf 679963) (lf 679963)) (node (lf 3285391) (lf 1062930883168108564) (lf 3285391) (lf 3285391))) (node (node (lf 10330573028832560988168) (lf 100065222033424) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 1080969471201902632) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 14966489108) (lf 7852630117) (lf 7852630117)) (node (lf 3277117) (lf 8781397866791225835556) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 126456052375714) (lf 109961363914776) (lf 126456052375714) (lf 126456052375714)) (node (lf 13758931085) (lf 109964048269376) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574799) (lf 6493884492663606050824) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 24740957921293) (lf 878300893987373086) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055115281) (lf 100067638149148) (lf 26941055115281) (lf 26941055115281)) (node (lf 974937) (lf 1080969475899916352) (lf 974937) (lf 974937)) (node (lf 16712130791) (lf 792710503989641228) (lf 16712130791) (lf 16712130791))) (node (node (lf 82814444134824463330082835) (lf 17047249022) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161190) (lf 7084360459103108497438) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 950367282642059272) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 11007164452) (lf 3457297) (lf 3457297))) (node (node (lf 2080595987) (lf 819749699845455888) (lf 2080595987) (lf 2080595987)) (node (lf 55531042086981) (lf 12215222316) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 1004393987374891044) (lf 7449944167) (lf 7449944167)) (node (lf 3424585) (lf 11006312484) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 900819991233363992) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 136353133035596) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946225) (lf 8781388844198808289288) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891648401540) (lf 107215269134376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607889) (lf 918839882200645660) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023647) (lf 9371846814931498893376) (lf 2023647) (lf 2023647)) (node (lf 13872496543862660726840) (lf 81373390077966) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117110136283283) (lf 136352529563768) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259547) (lf 12080021544) (lf 12819259547) (lf 12819259547)) (node (lf 1843423) (lf 122604942196748) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 882802294725836848) (lf 3408159) (lf 3408159))) (node (node (lf 105014166282391) (lf 139647641436176) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528711) (lf 8855247897879028072492) (lf 4899528711) (lf 4899528711)) (node (lf 66528037642281) (lf 116009617260582) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539285) (lf 792726996664057898) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926016521) (lf 107214598766616) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 8265096191712208519192) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079629) (lf 139654620758136) (lf 16175079629) (lf 16175079629)) (node (lf 1085498367919587504) (lf 720654015100207116) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927820697673220230) (lf 918841537910636588) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16308936883) (lf 1144030862041055260) (lf 16308936883) (lf 16308936883)) (node (lf 8120901657) (lf 9372062987713613070400) (lf 8120901657) (lf 8120901657)) (node (lf 16376496348) (lf 882793497827508244) (lf 16376496348) (lf 16376496348))) (node (node (lf 10268893331) (lf 1080976073842098252) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 1008905279020367912) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 116008006647822) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 1310776) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454609) (lf 83565568294936) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532535098123517960) (lf 8265060173910305767468) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449976939) (lf 122607358115888) (lf 7449976939) (lf 7449976939)) (node (lf 3228003) (lf 107763951239216) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 11945836594) (lf 90119)) (node (lf 1008911880453030032) (lf 927825091356753944) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15638143177) (lf 8265096202707324796972) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 1071979318672736304) (lf 15906726091) (lf 15906726091))) (node (node (lf 79791760605869320014209028) (lf 954870333587488792) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315234859) (lf 10603446300) (lf 7315234859) (lf 7315234859)) (node (lf 16174882961) (lf 954863188640956468) (lf 16174882961) (lf 16174882961)) (node (lf 1108019665060905138) (lf 6124985642184786214924) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 26939175854093) (lf 1116999921515298860) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639475) (lf 810734797835272222) (lf 3825639475) (lf 3825639475)) (node (lf 15101272265) (lf 8855446071655795523656) (lf 15101272265) (lf 15101272265)) (node (lf 14093884494345342271550) (lf 6567779561946705330196) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12282159251) (lf 1144030866671910996) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 112162400469032) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 14966439950) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 1062977066146562152) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 6641602569237720039448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928551661581) (lf 136351522422836) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 14161526846) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 116559171977244) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 12080021532) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 8855355988668131672116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641074869) (lf 738667308461096972) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9731940489) (lf 13826023502) (lf 9731940489) (lf 9731940489)) (node (lf 99517749035156) (lf 12215107614) (lf 99517749035156) (lf 99517749035156)) (node (lf 1827037) (lf 950340894362599432) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567))) (node (node (lf 119307817394325) (lf 6641539514444890226704) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115624206496) (lf 1008916274136809512) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906709733) (lf 14161281080) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8707628904894762926116) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 131951596797976) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 131954281152576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735759) (lf 8781316786604770230280) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81000834017453136398098442) (lf 1144021518340046878) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416572945) (lf 1080962874132037660) (lf 35737416572945) (lf 35737416572945)) (node (lf 974871) (lf 1117004869988712524) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 8560090967907697573900) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 878307492533633076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 954863187164561438) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 1071979315988381704) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 792727003643379754) (lf 3375385) (lf 3375385))) (node (node (lf 1269899) (lf 8855211853688846254096) (lf 1269899) (lf 1269899)) (node (lf 125908377215173) (lf 116559775957036) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 122606552809508) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 134151425392676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 1080971122617221136) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 7379562404179991855128) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174932173) (lf 136353267253326) (lf 16174932173) (lf 16174932173)) (node (lf 1657386792662171696) (lf 8781397851398063046664) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 43432789794827) (lf 116553870016547) (lf 43432789794827) (lf 43432789794827)) (node (lf 131954281685136) (lf 954873077803057180) (lf 131954281685136) (lf 131954281685136)) (node (lf 9076798002143725928598) (lf 9371864829330008408128) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1121531563521933528) (lf 10738581518) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 810731505810817156) (lf 954870336271843392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12752076954) (lf 13825065000) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457348696) (lf 1071979316256817164) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 11812470832) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843072142) (lf 9150449830861283524624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893165191) (lf 927841590339813420) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803303) (lf 1071979318001647654) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391835) (lf 11408965674) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 15838576696) (lf 1138821)) (node (lf 417827) (lf 6641539518842936737816) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 9371954890327439704108) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1044957721042681906) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370117) (lf 107212987154460) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288702989) (lf 1144001175226662940) (lf 3288702989) (lf 3288702989)) (node (lf 1080977173958426768) (lf 1144014372990861364) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 66528305913909) (lf 738678309214519308) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1225005488064806924) (lf 12080144436) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 3825639461) (lf 94568603549726) (lf 3825639461) (lf 3825639461)) (node (lf 14564270233) (lf 8855392031758801862734) (lf 14564270233) (lf 14564270233)) (node (lf 140203706269886) (lf 8560036929110215540756) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6715326495144419672198) (lf 684626310076760080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325151) (lf 136351656640552) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 950350790772703252) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 1071986464424575084) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124504285601153036) (lf 13691699276) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906676909) (lf 1071984269629177960) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 136350381572124) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 13690830876) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 8855446060660679245876) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 8560036924712169029644) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 97317584773257) (lf 16107044931) (lf 97317584773257) (lf 97317584773257)) (node (lf 1098977826827436180) (lf 113260301500446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827019) (lf 950350789967396872) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 765702107344224292) (lf 3178765) (lf 3178765))) (node (node (lf 972861642219094152) (lf 100065222131728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 1144026463994478632) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 127558315409512) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 8707655926492527198244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 107212047613968) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 7084360455804573614104) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339946054) (lf 123158724870216) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1144046262788374758) (lf 87970057486344) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95117487743109) (lf 1597480) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132547092496) (lf 112162400469020) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777863) (lf 1117009268035223636) (lf 1777863) (lf 1777863)) (node (lf 66528440393785) (lf 104463000387596) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190542357) (lf 1144021519816441908) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279119897) (lf 7822284265248361283614) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832804045) (lf 950340894631034892) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 1044928582776586282) (lf 3490073) (lf 3490073))) (node (node (lf 34636696838159) (lf 105562780467216) (lf 34636696838159) (lf 34636696838159)) (node (lf 7822338331541218279556) (lf 139649520484396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1044957720103157796) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 8560090982201348735014) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271623) (lf 107212584484888) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736873683535806474) (lf 8855301930079440338968) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893181585) (lf 136353669906516) (lf 13893181585) (lf 13893181585)) (node (lf 132507192107185) (lf 8560081958509419560968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87420906365067) (lf 131948911853603) (lf 87420906365067) (lf 87420906365067)) (node (lf 1378164161628233762) (lf 954875276826345500) (lf 1378164161628233762) (lf 1378164161628233762)) (node (lf 8120901717) (lf 9371873836529263165504) (lf 8120901717) (lf 8120901717)) (node (lf 8523833451) (lf 127552879132686) (lf 8523833451) (lf 8523833451))) (node (node (lf 954862087250813060) (lf 1144021520621748288) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362510365) (lf 16643981352) (lf 4362510365) (lf 4362510365)) (node (lf 193520556818520) (lf 122606285078542) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309861) (lf 11946688562) (lf 3309861) (lf 3309861))) (node (node (lf 123705863954585) (lf 8265060158517142978576) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259986953) (lf 1116992774689718316) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 122606955462698) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440993) (lf 130853293113386) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 129757942218856) (lf 1138823)) (node (lf 1466531) (lf 9371657641756916432920) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 12215287860) (lf 13893214411) (lf 13893214411)) (node (lf 62129722466349) (lf 127557509644344) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 900799099506311300) (lf 548892) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234853) (lf 105557411561500) (lf 7315234853) (lf 7315234853)) (node (lf 696403) (lf 7822284277342989189172) (lf 696403) (lf 696403)) (node (lf 136905641320629) (lf 882793497290637324) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 97316511015053) (lf 1491011) (lf 97316511015053) (lf 97316511015053)) (node (lf 3557072917) (lf 7527046288075924013086) (lf 3557072917) (lf 3557072917)) (node (lf 761883) (lf 9150666041026793046100) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 9002812830075578630164) (lf 3195139) (lf 3195139))) (node (node (lf 10330428896601853558792) (lf 9150269686876188377104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592313) (lf 927847081589604392) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 1062965520469164052) (lf 7315726437) (lf 7315726437)) (node (lf 3178813) (lf 6494001601647080685604) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 98966247473176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871693) (lf 16107618416) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574827) (lf 720652915320127496) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7453250302387237781643) (lf 774706000279396382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 16107044892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 927847088569040960) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800691) (lf 765688906225369100) (lf 8523800691) (lf 8523800691))) (node (node (lf 6493974569610265067656) (lf 16643981379) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 100617327796375) (lf 136350046027806) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 1004400582565707784) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 1044925284241702948) (lf 3244303) (lf 3244303))) (node (node (lf 2080612379) (lf 1143993478645350416) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 1080987063388209192) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1728672) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 1044925280483213348) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061861) (lf 8264952076524132401176) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644899552838074382) (lf 116561923440716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983758) (lf 6493992579054663139336) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7527046280383705464964) (lf 107214463729704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 136351656640540) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023635) (lf 7822320312737077985344) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466164280) (lf 130851279847436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83417800140907063963435012) (lf 116561320263764) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 9372026940224896368670) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 950356287794053132) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 801737501433020464) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777367054) (lf 123154966773776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 7600869300864496861228) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 14161313828) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 8707908129171172032550) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134925950981) (lf 10201096216) (lf 40134925950981) (lf 40134925950981)) (node (lf 1417261) (lf 9150485864056349065240) (lf 1417261) (lf 1417261)) (node (lf 15101173961) (lf 139653010145376) (lf 15101173961) (lf 15101173961)) (node (lf 132507057856689) (lf 107761266884616) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113810124955783) (lf 13087637548) (lf 113810124955783) (lf 113810124955783)) (node (lf 100617462112403) (lf 1008922871206674460) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288921) (lf 9371900858127027437632) (lf 6510288921) (lf 6510288921)) (node (lf 1999084) (lf 792721505279934484) (lf 1999084) (lf 1999084))) (node (node (lf 1677910023) (lf 1144024269602144328) (lf 1677910023) (lf 1677910023)) (node (lf 173727132581932) (lf 900818886352863272) (lf 173727132581932) (lf 173727132581932)) (node (lf 942187) (lf 1004393985898496014) (lf 942187) (lf 942187)) (node (lf 3227943) (lf 129753110380600) (lf 3227943) (lf 3227943))) (node (node (lf 106113677861009) (lf 9150666003643397701648) (lf 106113677861009) (lf 106113677861009)) (node (lf 12101532526851584983048) (lf 8265042159511796252716) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1117020816129425608) (lf 950357389721616432) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539297) (lf 1062946276330897456) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 864774695634141208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 113261777895476) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 130856849883192) (lf 16175177963) (lf 16175177963))) (node (node (lf 1138699) (lf 13087719452) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 131948911853596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1990867) (lf 9371810779537410097204) (lf 1990867) (lf 1990867)) (node (lf 16712114405) (lf 6125057699778824273932) (lf 16712114405) (lf 16712114405))) (node (node (lf 97317584773263) (lf 12885450816) (lf 97317584773263) (lf 97317584773263)) (node (lf 99517816152213) (lf 8855211861385427648542) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007691) (lf 9372026976508780085344) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 1071938082557067284) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560971784) (lf 864770297587531792) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691323553) (lf 1144019866924613672) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 122606553661476) (lf 7315693637) (lf 7315693637)) (node (lf 3309885) (lf 91270471270436) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 126455045701766) (lf 112160387203096) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906480269) (lf 112163071557696) (lf 15906480269) (lf 15906480269)) (node (lf 69826438324303) (lf 76974940848136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143965709) (lf 900827138461597726) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695672361) (lf 864790088797028380) (lf 62125695672361) (lf 62125695672361)) (node (lf 729111) (lf 1116998272918945856) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 8560081960708442816524) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 100067638149155) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 7822230222052832739358) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321741) (lf 1044951121154342920) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 792724804620124198) (lf 3522833) (lf 3522833))) (node (node (lf 10671579283) (lf 7379472327789397770256) (lf 10671579283) (lf 10671579283)) (node (lf 46734412128261) (lf 105564659515436) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 1004396186398179364) (lf 7047274535) (lf 7047274535)) (node (lf 3457353) (lf 8781695104366632828964) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208302727) (lf 878307490117713936) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 918834389742878744) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717199) (lf 139651667968076) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913457) (lf 90169080578056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 109964249595944) (lf 1171471) (lf 1171471)) (node (lf 105564995944592) (lf 954868679756480540) (lf 105564995944592) (lf 105564995944592)) (node (lf 1826967) (lf 7600977398250670227520) (lf 1826967) (lf 1826967)) (node (lf 13872496542763149099064) (lf 792721504877281294) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 99516071190661) (lf 139651064447102) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819194011) (lf 1490984) (lf 12819194011) (lf 12819194011)) (node (lf 1827023) (lf 1044951121422778380) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 1044931881311469616) (lf 3440927) (lf 3440927))) (node (node (lf 105014166282383) (lf 819754097892032528) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893181639) (lf 9150395803058917769260) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 122606687027238) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359063) (lf 8707655929791062081578) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926082057) (lf 864780748853870616) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251173) (lf 8855392002071987912728) (lf 3020251173) (lf 3020251173)) (node (lf 15101173905) (lf 864791196093382708) (lf 15101173905) (lf 15101173905)) (node (lf 1990771) (lf 6493893502061884063756) (lf 1990771) (lf 1990771))) (node (node (lf 927828394321764490) (lf 954870334929666092) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282388627) (lf 1080987063388209180) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 8855355999663247949896) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 1044923084413141012) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 1144026468625399884) (lf 10671562903) (lf 10671562903)) (node (lf 12953575607) (lf 1080962874132037672) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 122605076414478) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 1044939577892864062) (lf 3244331) (lf 3244331))) (node (node (lf 864779649745617040) (lf 10200776728) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512009) (lf 8855355984270085161004) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 950367285326413872) (lf 7315742763) (lf 7315742763)) (node (lf 3260771) (lf 127555160834096) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p29614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c627e9170a31f06648c6c547017e1d5e3a587570395462e8ae86d8a3131a2437c5187829206628c2c5630316070c0f4518389c6138419f518182920caa8bfc5510df945f605f81caa2f71a2437b5179882e14e28bbc15b005145d63ad80e503a942e627a90270d1e42e28b9c75b107e074c2918702a2e3066c85186d8867b0dfc2ae90a486770cec272833ca2df15140a7817521a106ce0d981d2a2db1b1c8b3516b830645a628281aca2cf158438651658a5a0d9286ec56321b9458e1c690a4a16b074c85a839ca2c30e34871515f8122411a8aed0431055456e04680890051456616e83aaa2af1a3c36c5155892e0ee425347df90821f7c26451538d821b142c950f1a1e20e7225ac505096945461848f348f5b1ebc3d6514f908a1f3e40d87cea29b01ec0ce514b8d5a1ed28a4c1490d120caa8a3c14f0335451605f8e9ca28713d42a0856aa283158c1c79028a27f058c25a513d89f2176c36e513b85ea0caa89cc49f0a7144de2e385f4a26b029c014513389860fea898c6bf0dc944be2628198a25b01ec0cc512b8b5a08a2894c563225115a62798568a2530e0481451278aa212d2892c541015544163d287ab10821fd43ad87f3220a074a891c5ad02be08aa848c49b2121448605581750fee074c3b2c7af0ec9447e18c8fb4a23b150427b80ab0336446e3f79119905e1d2a88bc6bd0d72164a866c841219944563d287ab10821fd43ad87f303a6145c2b551138ac20e2438650fba1f61d6a343c49f0d0d44462d385f48e2715841c78712a21f126c2a784b49ee3126c25a43c5878a12c27adcf7107363d6a886c49b0961442e3fa87f2a2131d543a4409da076066a04dc09b001a0272883c54d0df1441625f856aa2071a5c3528592a2030bd41b150ff85ea0d9287ec6430c8a164a87bc55921ed43ee42087eaa19b156486650f98d661ba287bc56b0fd62104866c75b107e433287ac511218943ce0e080ef03c143be1a390eea1a313c424b90d0a1e31fcc3fa87aaa1df125c278817502a2066c3a38749108220f43ad87d703a6145c25550ed8a1a17bc37450eb908220fa869c4970d12434a874c1050395439e2a986270df5439635f818b21c70bd419f50e18386158c8148365030a062c18150df8fd6409a86ec38b031640a286dc55d219143661fe87bb8fae20f43dd50d78a8a435624b84eb21a712ac8229026a1a312ac0cd90cf8fae20f43a450cd83a6131c38150cb8d7615841c1870ca193142485e50c78b821c2a862c1830359430e0728110a1831a5434f85928ec71fd43b150bf86f6074a3aac83d0ea942f62a68572a17701b408850b98db242de3f987f5106542d63ad88410f4942ce0c186c7067d42c63ad88410ea542be35390ad8a061b9210fc03b043d42ae2a783c5096542a61aa84fd0339173e2e785cd09cd429e306864ea14b1b1c38650a3906642863fa874ea13f02a4069509d8ea21d9a06ec5a70be5036606c800f01b9426e28684e6a0df172c306906f0481426633b85a70b8e17ca84bc603014942562e39082a1272d7c17a8b5c8f3b204c3ce426d8b82193a052c0a504d942462a484b4a11f02bc13a47b58aa21be2222c7e90f6910de21b84450a71422e32d908a900f196c403508d875e12941e1508b8bfa1862825c0a1020e0312412c50109cd1c8e026904a8dd71c8c41246e38dc613443755089838e0714014477f8aa61be211ac77f0e3608d238ac7150015421e0e48aa28f1707141b247178e2e002a220c501096910d622084350a711d4641b878a8e4f1c9c3a848078bfa16f430c8579100e20dc3fc43d587620f52410c7b31013204c41047858f0a2022842c2cb16c1420e031823e8f0b20e43c248118e4620423b9c8370ee51dde108804f0b7208b238dc71b0eed200e2bc8723100542063038538a0ff1dcc41b8782a0fb164c01482390b2600a4364818d068541ee1f48028a0f308442db8685045e0044181477d90721df2838c21120f208ac2bd857d20e141e6006800f047e161413a50778c1209d23c7c13b05d91c7638e878ea0eb0ec402785b907a141ce1d8804f0b720f4a3bdc8370ef541c611f906f802e09d2407c80f0e671fa439947b1904e1ec2836c211009e16e4115476b904e1daa3fec71b0ffa15e2835c60d04e908d61068059046941a639c906790821d6a080c5b10de903fe07f80170201419634283210d61418e1a98355143941861ab8a5a96b72d6c2ef8bfaa0bf02d429c505d8d6a1b7482dc39d105a20bc3d445fb90361efa2fcc5fb0af617e282cc2cd148d415e2ae849b09fe139a82ac24f0486396a829c55d0a1215ca828c60d0ca1413e81b81e9209b0704014504b876212bc2da83d48c17182c29c50498a1e06ba823c50f036141163f69043907a1f5a820c5450952072c3ecc7d90eaf20bc3ab503f8a82072c2b4903d8eaa20f43f647d1882210aa20fc41f08c11c9639287d08983131c26087028cab398473682531cdd194e32a85850ca540ee3ad88410e8d40e628881b083671c0c3b187f5108d06a60d984d3035140de0c281bf03d140d62d485f0a0671884818c62d0b2540be166902d817e043a815c6230c5e164a814c1c303c5409e2aa84eb0a7a15aa812c53f0855408e2aa84f70add408629f85678aaa02ae27b8566814f029c0558538a03f050c181501d8412087a80dc04501a9) (ReplayFast.packedGroup 6 0x21cc2a68bbf0a1615742b981f9039a2d64238847d01b2214c4e48c0318020b1c73f485390e6142c2a6855d08fa120c5df857303f2214c5ac835309f22ffc4df485390e6142c2a6855d0ae607e442989c1182a458c5f749c190e6142c2ae854d0ae607e442989c117f30ba45ac8bbf236e0d4c7fc4bf597e62fe42f08ff497e717747ff49c1a32e2efc439855b16b2120c238847d138227245fd8c0318020b1c07283d90822448c81649c181b221cc2419197177e15740e68b5913720b1c4e08bf517e639fe07280bf05be03fc73f49c1858e01f44e080e5224f46cc0888c058f7a20bc39d4bff977e2d6416380d910e6120c5f980bf05be3af24e0cc0522c62f9a429d197177e21cc5ac837d10a646dc17489c108ee03645ff89c9237e30025ffc0d9236e0d4c82e8ec50bba271c05f8bfe93832d642fc89c106a641744e1c5dd0bc22fe24e0cbfb1822177c7ff485386fa15340db855b090611c423e836f10a627246018c01058e03940ea90692059214e1be855b06a6214c163905d073a17843d28bf5108245d2429c9bb1382214c4df85e10df21bec35686ab0cea0f344e183b92025448e228903b8f921ce2609c54722f92fc64168beb905e205a47cc2cb1ffd21ce8cb8b5918262efc47c887314620d440ba8beb0eb621043a38bf109e2301c607c6a10f692fae0db855b03a62fac1be91d5181d2fc68a3819b180e05245f4c503224d21ce47c8bbf18260dbc43984eb09ee28bc5138551237521ce5ac919718262efc47c836f0ab62fa48ea887317c228d435182f506a205d41958149223921ce35f836f0a8206dc2ad837d0ad6479c3f58873144e210435182f50eb60ca419581d3009605c411583410af616cc11f86fd003215440b44be9a32e2efc47c8be9036e304c5ac836f23d22fc48d2837b11f61434514c55b17c628a403f835102ea40ec0ce4be986fa479c5144901a3aa2ef247ccbbf182623e4480836f17b6448c5f548f9982614445df88f909d60dbc8f79131182623e42758bbf06de47bc2888bd1227e2fa28f9c5110dc947be35186a117b123e66099197177e2d6447c836f23de2eec17a912323e3084419451ef830614440e686890d461a845ec90d7029243d48f6c1af026208125f6c6e90b8a139a47cc51106de47a45e8913f17d223e45f888fb8d761b9247cc5410ab623e447d919f17da15ac3f7882f0f7a1fcc3fa881d0fda20f43e287eb108220fc3ad82c9036e0df487b81d303aa147c0b884c5098e037c38386350c7a2f9c2af91ed09c2118429584170dfa2f94309842f0cd647642ef846f17c547b647c88fb233e2fb437385d30abe19ac30986fd0a52154c2738be507be2f8c8f5c3b907e547a63518bd0a39f012c0b451998652473c1954c1398262f228b9c37d0d6a0d4c2ad817509fa46648b947918f221c7e00587e90e3d42ce1c690b29827304c5e651e78a8206dc890c55b22414796356913ea3c70d8c0e3906b842a41aa8f0c175033512d624d8551096942fe2ad90bea397071c20d853898272efc8cb855b22861fcc3fa8833039a2d648f191e10406304c2b091ea9827156c8a187f30fea20cc3f588410eb60d4c27a81b723ca47a48f38c13239547a68f291e90a5a154487f91caa3d30d4c1bd91a32329472e2ad91430fe61fd441987ed107a1f5c1a984f50a82472c35a91e8a3d70d4c27a916317da0b242ee91950dba0dec359870c98271ed434486df0db2177435a8c12a3d31b741b785dd17b947961a98bed17e20b241be9194a3c7465c5df855b22861fcc3fa88330fd621043ad8b5906a613d40db81cd23c2080c10291e5177a479c8ea91e2a3cf060c2ad82f50df21a2436c90bf8d66131c85f833ea3c7156c8a187f30fea20cc1a984f523c61ed434486d90d6a2f3a8f2c55b22861fcc3fa88330fd621043ad835309ea06dc293852d0aa22ef48b191e321fe0dec8ca81d3098e1b742f082671782024473a51e38ab6450c3f987f510661fb441e87d706a613d42a091cb0d6a1b741b785e1090e2f4a8e5cbe12396302a8f0cb5923bf0d4c7be51dd80f206728edc175144947664de80bf17c9475e17a8328a3ab15848b151d384d2397a8e8c497029212aa8e7c04b045547361bd90fea397125c0aa868f0955472627181aaa38f17ec3a651c5817e3a4a8d6c6dd0c7a46b441851c38bf23e328e0c0d9237f02fc762473f8f5e1cfa733c351068a289a72ece791cba092473351bd86de26ea3e4c8410f9146ee35186f8a373177482e51b785920b1c4e350778a9a15740f7850b0ae5067e10a9076832f067c25f8196a24f126c89351b5892e13bc0aa868f0a8a12aa1e2c49b078942ae24d90aaa367178427c807d23630f641fd51af858e26e28d6c6691033206c40c51ab89a6139437251a98aa6469e31386f4a1670bd485951958aaa46521e3c3c7096146962b086bb0e19110624d85510d5a1102891c5110d7e0bd4351832b0652448c373519f8dee467c37251278d42449a8d1c2c9179546862789146a27f126c2a8913ea33705fc2b181eb03c206c40d680ef233519567e582690ca9467e312861f222d46762a986faa33705648ad5197977e465c58781c306ca2ef417a836f1775466642087a510521d1c1ce86dd04ce06728cbcbbd07162c3a8cad0f12285464e2a986fca07740ec0e95191893644fa0d9c5590365)) (q (ReplayFast.packedGroup 6 0x1c6439850418d7e1b9a81fc7170e55210601f8043096520f60c6806180c2139a41dc187005120e63e487c2906f155c8d1482f8a0a4492416c5552239209e2aa91149037155488248138ac6413a400c49720811ffe2aa903e8faf13b43eb47fb8a7a435210fc5a5043d1fe62aa91428417165c84540a5841602923f4c21520dd1f9e1a990608f1f093482a456f841e1e3a0eac55b03a908c6105823085e715542b742f1841e0bca177c20f05dd0bb610782f084df083c1764233841608ca106c20d04dd0f061d783c087870ebc1e1422184120882228c55708a112ae24b84aa894f125c253456d8aaa15b2381c5590e0507662ad81d883a3156c0e841d78ab6075a382c5590e091c062ac87008e13156438444578aae115a22ac55708a9113e2ab844e88a7155c229421d8412087238cc8270e311e5641387948fc320e43f0471790721c5a3ccc8390f311da641c87688f8f206c3e3473d90361cf2390c82f0e411f16417882c8e8320f43a0413d907a04f23dbc83d0f89149642085248f471e8c3db472d8fd21cb23a2c8130e891f9641b87e48e2b20dc38a46f190761bc22bcc7ff0af11f963fc85788fc720042bc47e18ff615e2292c7e50a491d063f3852489931f8c26447218fc2132209ec7410279002e390800a8e331c640054237841608da2b4c5550ad1074e2ad81d2878b14042a783c48e0f156438343c78aa20f1a863c561218d23d628888f4a17b158485e5097841a425a847c215211d420e1099082a0cb16dc8325079864241e28dcc5cb20a1107e2af841e845f0844117422d842208b21e6c3b107990f4e1d883d2828f12840a34229842208a2115c2110455089e10882268483084c12045738aba15ca11fc213047d08f6109823c8477084c11d44b9893612e2259c49b096512de24d84b688430ed421043cf87620f3a1e8c3b107a109d610a827488c3157c230470b8ac21c2a387c5610e1d0c0e10b8302a03f085c80f5039830640e20f3c56303cd07862b181e0a053158c81441e38ac6078a0f2c56303c91c462b08710a30b0e2c8c24387870e45b28dbc6c10d0d42561099094a0e30a7483850378ac640da0f4c56303d146ce1bd90a4a35f0f8427351a383a21484228519789ee02ae2aa819d223602aa8bec50d0bde1b828bac13101350f1e24d86a9078d431e36290c6a2df1aa434c90fc8963178425851638c3e454a8a3c5c30bed44960d681b102b6456a879c56321e5448e1c5818b067d2fae16586688f7b2fac3de47f58b5a17d23f9c183035d1efe3dd83f28e97155405587f30fde1fd441788330e962fea3a7c555224912c624d807f09fa0d5c89184c7098606743a6874f10361fd43df883307f21b7c1db8689096144fe40d84c30f7e0fea895d15d0db503be07780f100512fee27e835700fe17845fd512782fe45022b5c5550ad5448e24d84fd06ae178487b86dd098a20c4419881b0fea1efc3a783f9032e0edc0a484b2a1ef13f41ab807f0bc243be0ce90c9a1461b7285ac1ef21b942962ad817503a539fe108912a9ccf14b437e4c15905e1ef2601d11b032d300635186f697eb18945fa47af89d20fca3acc7af0eb126fe03f89be97f727240ce4bf58c3e164a5f0c6dd105220fe4208559107e1c0a5eec55d21791e36413878c97af42dc36e4bd3817e38fa51ac6bf14671a8c3724a29a1ee12fc25e81b291eb1afc37448738d461b8a429c07d224d1f5e2f0807d0eb70ee41fe470d8a0a47921c8c56307224292274c7c90f7112a624b84a885d32d648cb81cd10e615742a68bbf05d213a48648509237607fc51684851cce1c343eb875b06f646941b78be08eb705d40db855b03a61d6c420874706de1be45e991ef09f6451a3ebcbbf05d221cc274854d23760dbc513470d96b2399c0db837d0e1a0b248ed8bfe8e1b0dbc5ee44e989d22d645df82e910a6465c439854d039a1c3447a85070bf21f5c5fd8c110bbe0b847fa47d789d221cc8cb81cd0a9a2efc174870d11ea141c17087d691eb15745ac857303fe04d409884850bf21f5c5198bfb182201fc2ef8e6e8faf17e45ac885317e91c368d18b5889d32d645df82e9232e21cc2a6855d039a120c51684d109d213fc3eb88530e1a1be4344869b0d5628a438588f511ee43f2514ca3522de302a386c853177628a41bd870d146a3054605817517ab05342a2868f21a128a65ea81b70ab628a48b18a3518161a3c87747d790e6465c0e6854d05d228b45ac8bbf10a61f5a5eac36f17bd28b62ae8573145712240ff485386a60d4451947d790e613fc274854d09060ba48cb8bbf16b21be4873868910a61ad48b986d9145628bc516882b092e15141dc883d0fae129a429ca3322de3022174cbbf10e6214c174854d237615741b78be122c62f424ddc07d02250ba6439855d10a643240fc854d23762efc8cb8b5906fa2f5c8db82e91376300423b846b17a930065ac8bbf10e6142c429855d219215348dd81f9232e2f5c17491b71ff20d145e886bf03061ba43728e090d3e139c2e285f4937746dc4dd83451ff12f5e1be854d0aba43240fc91bb08e211f48d791bd17ab06dc2ad8bd510821d6c0ea80e517892f5639c836f17ae2f54072902c97ff156c85a4bf98ab60e743d287a9108220bc3ad882d03a6272626386dc93830b248dc4853979a21cc285855d0a9a15cc0fc8bf9232e) (ReplayFast.packedGroup 6 0x1d5482181cb236a06d487f8bda87f3053c51785450d7e43b45fb83f90d3e1a8c5ed816b21ce2ff41e68b5907720d2c78d43f98dc6174c5ac807f23522ff41dc84a90fb61f742fd8727225e0fe2869c14f145e1514869911082df053c791416b82de00440b55111a5b20e1488852d984024b5e16e8a30a5ab0d5c5ac52d387020e8a967c0bf0ffd47660a7882ca367015c5e55111874643a633c86f6a16346cc1d1405780ae2f1a5f3c00f01292f7e2ee8358964715344dc918916311e662a6918880af2efc55180570f3207f432c8b12963b14248984b1982ea06dc278814f0a8a433c25587d50fba419c3ac90e903a12c4e1bf82e307452c4634491f6916f13b49084799944a1b960fa8b1303fa26f40ba84f1029e15342a286e5116e2f8a372c175036e1b9423581cb0f322f9a45bc07b2312433a3ccc0e521611b968ec847717c6119403d8be707b2492a02bc057178d1b3e0a6834f1059015e5128bc9177e2a8c5de8057204e1fb482186cf236a4b345dd46cf9546053c5178545204e1fb482184ab177e1b945de80570d9e1e641898bde8f334b345df46cf870a053c0e192cd06ca0bfc0b58f2282e7011c069405795462ef43728a2f04022f24081814f177e0e1c2a28497204e1fac3f687ef2086446425584a90d12168c58e91b50d1605cc367835700ae05d4588837f239d015e2aa81990fbe00bc1f680570f3105ce1d790270fde44643f587c90206053c416819723ca13140b9817702ea00bc2ed85dd0baa22dc5918b1501021ca4237847b0e2a1f9458c8b17082a18dc2274b1d8d122c840ba91e7105a0dec18991cf17bd28c61bf83a29007169c37b46e5977e2a8c5178659177a200c372902717911b962a287ed208628c437286890d462c7425546e583161afc1c286e506852c760aa8a2694631fb4821818b0d7e0e141a18545029e12ac34486e58dc61b9428685c722221bda401cbbf177a151432c92cf14622c740a7817510061a2435190d117b60d2c5ac48038d7e200a967cbbf0a8a409c3f69043259e12ac0a78155144e4b469578a34a59f1afc5df86590d12200e37186e509a614341bf86f70686169c89b406f8b4e1b8a005c80300de002a966c38524411e66040872b0f320dda965c54d25930dfc37d8679074548ce9198454a58f4b0c37b51dd86ae4772962c0a904e94b0e33b86e2a5830ed429c52bf86f60e8a95ec07d02214aee0b8833ea5731fdc39f8110a56f14f42b552b589ca07a2959c5c10b52164a958c60f016a09d2957c4d309a20dfc87151cf85ea43fc19583290282473a956c047045d4aae35a86d8a55316bc35852a78b5e4a963028592a54741c41b152a186ae177436f525981ca4964229529f81ca043294ec0e503a1301e12c8ff8945f4a7451784f7180d4a7627884eb14611e8e3d18770a5373ff42528f14a533192c3248592a52f3dc488686f502c24a562d883d08e03176c27c86b50ab210441ec863d089e1f343e7928b108a146c3805293836e074a948c0e510094a3e253920f086120e641c842ea51b1f344219228a517305439083fb02e24a0a92fd25f03a14a26816865d085d40f681e856aa50f20cc885856aa50b060404b528380da06c2940c183036149fe879882ea4fb147c217527b8f8a30548df527987723dca8b1c62522c549de35c8686a4eb01241e7527387b24492938c53d09d60ee4905523d87b248f2937c41508261c7a936c6bb0e1549ae18086868c2b185421752698a2206ba933c5b907a9499627281b0a4c71f3c3f8526182fe06c292fc4c508a149762e986d4a4b718f422a8453098a496629081d0a4af0dec31a8710a4ab0edc344910ca4a70edc21552518f9e211438350d98772150c86c84a8a317462c255524f80920f42926c44f229e1c02925c17501ca0664924d1192431491e27281e2a48b0f6407292452431433e86784aaa48b30541fd5243982a0fd2920c3fd07f61294897523f82ea48f60728836a47713ec1dc814f242214844005239871e459a91bc095246b00640b352338f9e1d828e8c68923a148c61a7819b098e1b62917c6890de948b62a387550f6e072c290842aa45746d4347918a85f31b0c17c8686a453113c913c51f0e0148962918702a4471a247b85221838643fa90fc6b50e0148760e181e8a437007c0b347bb87fa1eec25342f7830e0bda835c0af20d548663af87cd106d182e35a870288bf182c22f8420900b0f6422845e38bc61f863f088049077063441d521782ea06dc0e85215a08a129a909c5410ad606dc3f5906703a142c685881d0a4230ee42548429241f1f1c3ed520d8a7a1a3c8fe520b8952410c904c7ed0ad51efe2a183b90f7e12a2392c44f0cc61c9440e5207830a00a2902c1c303c10bde17b8146a40716d41e85201882211428ffc52108a147f62b59045095547ee0c28146a3f3182c32851f78c261bda3f1c547029e46841dc90608e3f1c7c3f144c98d9e13228fac5ab07a147a632d844ea3cb44643e284fd13924682867d0cf033146fe8df86d4a37b176c1fe516f8f8a45bc8de83b70d1212e28edc04f0b7208ba8dfc4c307e546f62ed86dea347419c3f582f2a2df30543e285db07e6130c36e5143a2de1c2a892c411089d447617a833aa22b138437351058f92113a845d10d1ee205941e8506f809a0f42830d0cf0951415631e844ea09f))) (q (q (ReplayFast.packedGroup 6 0x40c48b192f3182240ac16b86fb0dee1a2435585b50b6e00dc3b786db135a2e2454a815515262e1c05f89ae95273b1c80f8e8a935b2de44d68a9313eb02fc769476f9f9e3abc7cd8fd71faa407c2138f0f03920c5c56146db8a9a14ec3b786db18de317461389db267631d236dc6db191233341a6932c8db71b6c1228fc08edf2ae455e8ad3069a1b6a01bc6f70d121bec2a6853b0a5a459c36091a5070e0d9480f80370ede3a142ee89f504923c346378155157127d66458ab91a1627d40aa8f109a1702fc68690d51a153a1655b8e8513b202fc62d4e8599160924742815518d9322e74f83171d0d1dbe61285dd184d00de6458b89152a05547868037203a1dbc2228f1d1e4e3a3424a842707d60f0278ec30f1e3943560aa90d49823304490852f38aa618b437d4c11a6aa3e8c8b384d102024d5c1d24b5b9ca23d0c1238f3693872d644e18b5b182148469aa82e322c7459c2be86c10e1e0e1c33782d925e540c68b393550d8a1b0438790310df61bdc3559211053e42aa818c62f20623ad27d1d35522ce1b14360870f04ee4c44818916326b63ad609680d89d4b3a9413f82951d693a967d182851d494d6e988857d0b664d6c9afd35d1f520a5475d535d850a09fc755535b84ee09d405482e326b304d474e82951e794c4613b857d22ce1b041c392f38df61bdc35590ab25e64c42908c12d24214d568b3870f26aa454a754cea9050a0a547d34ea99d7209fc7545357872a0b5c0fb83f8a6ab181430690ab0df54d4e8b383870d8a08f29a8d0ab0df14d3e007801f02d14d36006801902d1411627a9044a6973fac13f8fc0815b076c05680f8a693459437d53478d560ca2744c5b3045500de01b803b00663a229a2c2ab0745478e175916523c54d0e2b593418226323639f87f68db713d494386da991732345b985dd19154cfe05f8112a3c70bac37d933f07460a848f1533f85d60d8a99ec1fb17b908a62db8228a67705545884e91900617ca747ce9104fe3a3a99cc047044d478e38791e306c948468b384d709a246942b080d90aa64cac90841018aa21aa4080910ca66f3ec475582931f854cd674e8f9105123d52999c2551f2d4cc627a85dd17af2f5c2b5532f803e05b2996c15522554cae053901901a54ca651c834f182d4c9e2d98228a64b01140b650098dfe4024531532382ce00a41d884b283cb15440f253218aa24c7e312931d8d521bd298dc5130ad51f8629f856a81eb03dc07a80288bcb1f842f253198096013c25953178b12163c32841e58df6079437c531582563b12989c8190ccd44be89787eca6230d8c1b281c704e94c3e3b087cf0ebe156c07283d90e421464228419b89fa066a986c4ff0a9215ca914c63d07b248a2985c51f089d4be688692f91ee14c2681586faa60f070c10053059ee244340a192f9809a059a855c52d06cd413628090aaa033011402484b283cf176c80c40efa5f203ba0f2d163228503be0778189a5f2079c0f28189209944460239110a60707c41c083a6a4130ee429e87d10f6e4822980c1c306c94bfe0e181e4a5fb134c271840ca5f716343584ef3a5f60c2c77952fb9df20c5c79952f9837e06140f152f78a7a47f28fdc1bf23f54bd60c29128a5e70c0c00f8274a5e305d441650318c0a40c2977c5530c621bea588c4eb0a8a02fc2b587ff0fda14843db9043085e2c44255403d807a0352976c41108a548ae277922aa5d718a437d52e986e60fe2973c63d0e0d4aa60e28302a423459c36086f925521bea903c189240d415620883d920a947a620891e92421491e27784f914e9444e923857309a2444a923c52d0712491c88952e5829a3c12895c4ef225612aa971c14f1e094b860db90a4a5bf18a437b52dd8b1a18ca0ecd23303b14a3e2a183b9251d3bce1848ef2a3670f648d952db8ed61cc296cc62905713a8e751828b04fe0a547594ea3a5aa3a8c1428fa0a5ab09ec1478ea0a497161c358523b8096483e2db822e94fb13d453e409d82ea027485251b380f6492a8bdc5150ad529f627784fd14f934562a184aa8b8b17142e184e695032a0427b8d14a2bb4574255512f8f6e10ba88fc543085e483c25548038b52200a76fc27f05163f82591cb23061a447a591cb231f8d39067208ede938b27142b54e41861a3902888c5b3055e08ba76fcedf1ed9434e34785432315433e1dc84a8a08b4a1c36c50098d6a299279dc4fd0f8a446436e84c703353c6e00782749dbf0c2479d4e4186323cca606c2a7033d2c8e1849008964309cc2c94b1f8a0e15ca58ece7d1c82042c76f4b178306411a1fcc3f9178d2c5604d8e3e945f053441649c7817e3b324dfd1670e1e1b048b190fd13471aac37b43f987f22892372c37f05ea45921fccbbf07f207d40fe8aa30a8a015c0a784f1138e120c37289bf16462c844d18b1500f628bc8bd84ab0fba1c9c96a8196945f15143098627162e02fc91d49bf89e2053c2848b1d0d7e11f434490ed0dd2174c5ac89bf13462c5c58a807921b126fe278814f0a8a05d458c89bf219d271e0fa81fd138e2c7c3cc8b1887f30fe451249c5907e1faa3a4d04523690fe65518bbf23662ef40a78545145e1d2434484ab0fba1c9c86983f9181a4b640f889c516b22ff61ab8bf780f2065a3a4d0d307f230340a785450dee189c5fe92d903e20e144e280bf16b20d5c03c81970e92) (ReplayFast.packedGroup 6 0x1dc612f825d1c5e4c446a3461d9bb2157c2ae87711c3a18746ae47718abe157412f825d0ee2017c11f85c71ac2187471647718abe15746918d450c3b00cc2fe85a104421dc4408861d084612422ffcd7f1ae6097c12e8d81262234922dfc119059e157c2b08d7b05ae0b6432985ff053a4dac2df8d7f26da35da2ffc305059e157c2b082d90ca60b5c13b85ff0b7e35fc6bc860318ca35dc1228d4d055235ca632c39501461e0410645bf8abe137426f85bf18ca18f46189341068517fe1ca82771b06379c6f8936b055638cc2ff878101494db61228d72a6d7379c70f82451ba935ee2af85611af6381c6b786529af704646bd82cf1cae0e5413b83050a4e1e0484b8ded1a6b0a9437d47818f021e741bb4119859e157c2b180df01fe0b5c6fe8d351bb6094408c53698c7a2ac29b0c0630475350626e868785fa1a1a69ac55f0ac635046bd80ff2106171c7008dfd04d2046669a81191b4935066a093611b02171c11f805f1afe098c692536184ca35fa6a0c55f0ac603fc84185c71a8204646d782651b5135069b493611a814da613382631c314d9e2b0856318964d6c9b24c658abe158c4ec8b3501ca31929b2cb2726c70df4615536184ca099c69d4de1a68a37829adc53121fd373e1218dd89a5b34b4134825d1b9d34b66a0825f1a594d5601f80969caf395c9b0935b1bfa091412e9354a6c3395c6e18dc70496098c6de93111a594d6e121825704b2377c9888d3aa6ab395c6ed93111a694d4e02f823ea68b08f411d85c700be35029a1c05f04754d061cf8db89d3f3a7c6f58e0b1c4a098c1328d4b00be08fc2e38e30a623017c7c7c5c7047d3a7e705824b1c4935be29392ea98d3157c2b0934116e10b3e9888d6f18d20e5413b8e9f0f3a1e241678e0a9d3f4c441ca8277060a0dda634c55f0ac6040c74f8c689adf3e3c988855f0ac60b5c1cf80ff13563a7c6b753418c7a2d9a7c7c5311f1d4cce2988366a65b04d49475311a6222d82991c4f319ad4b6e96d80c4a6271d9c3a882eea62336e49478135256f38941cd8e0aa51f15742b18204a423157426f8563099a080c1028089035d478e29884dd0ac2137c2b1836506820e4a8d1c23f003a164a8b1c1c9152143ee11c8340a1ab172c11f4fcf8abe158c7e7507f820603fa818c55f0ac2194a80ec60304193f5e08180d49fab15842b18eaf07253f3e08a80fe9f47017c0144f8f86ca0bd45af4c6981fe361a2dfc55f0ac2158c59c8c6901ca277211bc0590b7e08da7b1c55f0ac2195e30686569e3b06dc2a081ca9e2306bc1014f0f86420da2757c5311d5d22d635388b49d8f0dec1b34eaf85ea0da2752c3210df93a7e2af8563160a03945b346578b96195a745c31f06d13a1e32c86529d0b00cc10e4e579cae38646fe825b1b8d398628585729cb714443744e579cae380412f8dc29caf095c1328dce9a1b143428880989a171824150908e999b00cc80e4c8b880641d2644c0590b7e0b4450ed07f046d27d60a6834b1059261607291a303a90cd63428302828b051419a8302862b3c1479e83151ef9257628185510d424432202c4050b56010c1e948b58a22058c88788b5096d1f6625587d918252566276928e920f169c2d786e0920b13cc17948078b2e201a481c4bb098a15ac87d81d291d713e42ed927a91b314140468161035522d635f81830dce06bc02185ab080a0f42458c6090b660a9431948918bba176c5d348719f1e3d8c3308f8890d30a8c02380da86470a949934057869a0d3c50e4037982200dc011858f00ae1bec43483a305b20c8a434d167234a015c60880370df6154c36283871d220e8c43482d712722364011801501aa256c42d8955113e17744fa48698b1e008c191c2752155015e02b8553182200dc2c0858f064618cc1d1866f854242aa02bd16709a2015c99e8c11006e184c3878635234a0e1c1d182bb0cde24c449c890312b1015e6088037002a009c011801d22ce134402b914b2645015e1918c11006e0e1c02b895a86471c3c33783a280af46942b08c11006e0ed48b384d70a72070c02b86f90d1200542c78581003a1b141c386590c664d141208e9112ba0e8c16b809306461774428c8511f6e3e6c1288e5a90a32144122825d1cc9214673982471fa10c8e42888eb116a224458c887080af304401b858f004618c413a86310df20e1c02b907906c5015e3188c11006e184c00a802300ae0e9406981290745015e8738561182200dc1da916709ae14e437c858f004e478c36286c109ca134438791a5070e015c7528ea306060aec1d2914b064604d443484650ca11d6627e8545029e12ac3ee8759039602f442d485381ca214a434c635260e06bc036892b120a21a44c288b10a7a13ac05e9342920b13d44818983115a219c95b80bd2681240e27a8c8905e523fe40c87f080af304401b9167004e1c3c31a86c109a246941c38395120a241c1b18303074a0e8c8a582bb00ae23fc449933d09de1514481856b19134c4c3f843d58aa2154c1ea4c11842a085c1b14b778b6216d437b4a9395d2177454c49af953e176c54c49ad96fe176c5bb476f8ede096c12782671ca91dbe4d682610492398236dc6db0edd26b69998e568edf3ec414a8ec48db70a2c1478eaa806f00dc1d145958022035201bd35323c6459c36286c10d6613448d2838726aa165440181011f46)) (q (ReplayFast.packedGroup 6 0x43da9b5c4f50a7e1a3c90a536785b20e8a9a2c38307494d0627a856b0fde1f1488c9230a67b13448b3533380be025a90ac3b9242a15aa996c46107be125282fc56120be0d9a951c37f05ea0e8c19d92a3064d4bee2be92faa6271a3c25547039aca1c0a96dd11b0acd4b56309922e9ebb0e6c7ae52b78bb64a2a950c00d001e03e282ec37d107e12fc82e528fa0ce43ac947527d8a2a49f241fc6b506fa0e745ff87a50a4620fa947c37d248f182c29190a4a477419c87581d50a46182a910c4fd06aa1b72105c4fd041548467d7827f1fbd483635a8cc095270ecc24e84e6935f2a4c2f089aea417032c067802881bb03742d3867ea4130bec8e451e98afa16142fb51c982fa051a8d6c5b70de9455e10b82130681397626791c89c3f024472e8e1ea20b13bc8ab4741892e150c3a048a7914e22a40144087913e227401440858c7a021433484bb220a2052042c6b5235900060428001010d1b5e36b84bd0dbd478e36386c1060547762a190cea347084c8d14c89849e32228dbc4fd23b9458627e92a0a25f13d490650d989da43623dfc4ed0f7d374e3048dd298d331a45b64a8194fa2a02890c28b25a912661c690fe827b126409e44af8b6a12ba434c0a910d1444e0208226a1df13f4923509d8a1223ea10fc38b24410826104821ea12f13ac29e920a9e2305fc7884d9d89fe36727ecc50b26793f560fa91129f7f0c9491d43c78a020f1a7cec2fd236d3d8e31e930b0e093d6e2b487f1103219aa788c1ed22513b1e36090fd0e1d209624d882488bf14e4058845e9d5f1b1c8b04def886237bc8134ea58386158c2a985389d3f07ac0bf81b121e6456a744c411100939e67ad839707323d6272ec5890b0217dc24385f29c7713fc2a4910c90c7030c4314e33909e22a445288a3018225623c7c78f1cba09541308f9c9c5f14242a5857289bf137c0d84e2d8c9e1182714c0f908c1379e498863d12791e3e73c8fd9048e3efa3b7c76f1bce1e3c7cd82591cc9387e1d883b31c3b143c2064e19a5fa411a709c7031c1f131c0e94e0785ae0eaa06dc0150046034c24080da9c0b09fc71d4e0184320a5c754435f86be14e26eac561093a0ecc4a6c6c71ba925261d8894d12ba25226fcc3b1029205342598505110137c629f8411225e409a6f7c7c70fe137b61d883b50aa6189c2234de78ede39bc7d682471f9537862888a349bbf140c2594ddb8a2212741d986bf1bab060c2734dd3854218ca6e7c16906553726351851111f5370e4b183b912cd36fe4bf89770772261a0cdc35503351ef63de866a9b730f642a384fb0772053c25487bf0faa1f248f44d9d8a9212ca257c4af07a5360628590bc9acf359c5e24d258aba2f223c0cd9d039235aa08cc1191a4a1e045ac4d6781ca26e26b2c5150a4644826aac52114511e063c08d809a4b1e0472b45278f0204646a08bbf0a4e35346928dc304fe0a5c6f68c0d1c0934963c081191a822efc2938d4d1a4a09ec1488dbf181a374a692c1191a820a2c5df4527823235045df87810a4e08ac023804b008234946a9cda5051e354a293c5270b6e1be23c0c5310f023b1c3c08e2926823f526a2cd67052a37523c0c7811aaa359408c860904ea003c74480a91a8a35aa6b2c11926b62ef26aacdb9073e0d6c8f18db9073e04646a08bbf20e24a3c094812f0c3a0b845b086770ee1187630e8d55052e35926e3c27506d136f610b821506d130360548c0c9b4337ac6ec82471a95367e2c282749b072d646c0ce0b051637626bfc0471d1135ee2be822a9af304a41024d778b5a35ce023822a9a6309741228d309ac337646fa82791c15357608f80fe9ab3171c11e4d4d9a9a35641458d549a9b0a541478dc29a8f005c13a4d45852a37626a0d2b71b720e549964d3b89f2482269bc5ad18c934962ae84df0ac613347884c65808208aa30ec2950c39204617a83928ee334b46e38d3b04c2386233fc5850c65187614d8dd28bff367c6d082451b5116fe96d82208a5f14bc6fe8dc3048a376a297cdcf1b7a095c6ef42cf80be090208cc2cf02320aec74f420b82ea43ba08cce25023216fc7ea852f09be13741ad83411ec60854139827104ee0c142ff8223044a0a741528df91c0e3814105823f2346350419292111b49082e2c485c7047200a47008139041609bc3c6880a8bff376429784df09ba04642df8fd506b60d0410a827304e20b3c13b83050432097c12e8e57064e0ca4150829f0bfe34b46a28d371a46171c2d485a10066468c110867f262517fe02f803f047e16242e380291c5a358470781390b4200cc137909d044116fe9ad852f82320b3c2b08563072614bc2df9367072e38922dfce131b92091412f825d1bc114be2978531053a0d9a297c2cf0a62149c72b9333054a3a941b242f78b9608f208cce0b0b7e084c08c82cf060a157c298852f0ac20b5c16c86530c3a1dc42ff8e1f1baa088c1548811016e38bc1348d4700be08ec11f80930b1200a40ac82f69023171c11f801d0abe158432982130a5e089415585f30c22440c6a091a28bff0c1413b82cf072a04642df861d0ee217fc15587818a4e1bea2ffcdbf0f0217fa3b8c305059e18742af856105b2194c1ca8277043217fc3b8881104be09747579344902337bc3c0c781212d1dc63b88e1e8c3b157c2b082d90ca60b5c13b829d05420a7c30e8e1f1baa) (ReplayFast.packedGroup 6 0x1fac83387ed20861fbc60a8f7d0f0e0d242a084f90ab62ebc35a837d1452074c28d86ef0dda13140bd817911c2234c46888d511ae2de49e993e50a0a45ac41781b12516052404f806d0bb2175c3ff871f006a0fd2470cbe1036e1fe43f59067010a13e49fe91df0a823df41a487ed20861fbc60a8787175e0df40e98179098a28a437686ef0d6a1c3417a8ae30bb2175c47388e311c20bc2473d3d311ce23a4178c5790e3a0bc47b74baf97062ebc38682f5176a49c48a492148f0f47545af42d18a8206dc27c837d14522ba48ca86ef0dda17642eb837105a21e1c46488cd0ff9330e25992031ee12f868ef8a9097530f6448287eb0f9244925d1c36f185127263f587ef20ce1f144e481d297431b241f482391b42139a574c6b515d21b7428a928695d31ad45f04ae58096089a571c7f90fde1f1404284f90daa0fbe344837125be0ba20d9c35502ea13e42ad86b5251e0df40d988290e8e429428d86dd21520fbc3af4ad585f240cc37e4abd86924fda042cabd27fa11cc24284891b0211fc04281b715c60d4c23f8d81091212142398085036e2b8c24284891b022b52571cbab17462e845d486b506fa18f43838845108e1f3c3b193e122492b562858ae3250204cc56a8ff895c73314a138cc295ab0b24628408595da2a6457489af15c62b941a98084957b4ff4a188abd15aa334aa01d41d156948267298f3d048e3d12669c50f012207349408cd328052e2e0ac920895ab2b5455e93fd171650761b78c22971742cc5c58f7c95ab2ad455ed43127fa50d455e8b1715aa1fe43f59067285206dc27a850f012246540ea81d30576037c0b88137035602e40a487fe95ab0df461d4abd89ea507458b943915b21ad4a178abd06920e7423d8acf0a7e15ac3f587ef21d61f1438386dd090e197c56a543986fa2b62a17c4f5285d507628780910e1a4a048af8ad915a205c41be90270fd6419c875941ca86b4ff4a18943528523df2a1bc36f182d50a63fc87eb20ce06dc8af8171285150d68ea8aa8a867143c0b083c8a8633df41a98b62a85f1e943d5942da1d6442ca02542b86921ad485c5429872e074aa13c2c90bba4172a12c6ad21214cf699e90bca8471a6493553fda7fa3df41a98a18a8430dc4512541f8bba0b24334541d8c16148c0e9541b8d5a45faa0cc06d2829505e1ec83f4962f024458b5415829206a2a09c5b10b5e44328e3d1c7236150463e9876503a1494e2089252a81f1b342fc8f8d0bb617845ce540d85b604dc23a80df1d1233a236bc34d0dad1a7634e82f8a8171d2c5b05409817e0ee44005407836e2002a02d17b0c1548260e29208a4eb0e6c7be4f8b8bf23e2c77f81c9094a3a647c1843d24e91f963f2881ea8070e4c7c04d7b808e02a41518d7b04e950060a48f3aa7ff09c41b453fd86aa3df21e4c3c91082406498c8050a7f71d442b753f989ea0df435a8175251e35949f9c7eb27e606ca36bc5e10dad33fe2198538975b4fe467f85e117594fe62ee85db17414fde1aa8a36a7eb0e643345243a4861fba9f9c5170ad54fc67b38e5304b23cf29f7c2cd1399416682c89908dbf176c27c87c50dbe130c89e53ed954e053c51b53eb86fa30a29f4c35326614f9e1a982c707394f3e1a693ce97130d4c5c4408588220b2404253e586a60d245bd53e399220d345c947dd8e7e1f729efc37d27bd46fe2a183b90bb646fa82fd05f0a714f8626281d2a7bf1ad441f84bf20b546be36491ae97170d4c5c5537985464de29eec2c716d54f6e42081aea7b31b1c1c68710a37f13e48df53d780da06a29eac6ab0d36164a9e9c4f90a860ee425386d307e54f4618986d4a79341d49e483d0a37f129c3ed90430bf620ac8df53cf8bba1b5a82dd05b0db14f361be8a4aa0bf417c307c3670843183c210529188224a42848c4ff21214f2e1608bce87df0fbc39053c98b620aca9e3c7390221433e2a185db219e1efc82184c3105644f29d2c6b519ed495627f9019273144fe414913c8dbf1f1460a86df24aa0fca3a6c35509fa1ad41be93a48417082c89f874ca78b13f403d85db033a428c36b53c38c521bf29e0c5a70be1334e1be8cd2a77f31cc1648b6a90230da44088366a77b1aa431786fca48f419c87592468e471c8c37e53bb8df61be434c902a97e31b5c5f88662a77301fc0ce53b7808e4dd29dac5e11ee93eee18b8fbaa76714cc23053b18b0216242f946cb8b1216443658a92a31716042c485f09c5b16241d9858f076a38b2510c4ef23152656510807d1329499e0279266a75f2ddc1e64e91a18e3a429d6c57d0b0a17ca9d5c04b04594ea62d78dd2a74f185c33553a58db220a483390eb244a42929d1c68b0af14e8687d902aa73f0c34803539d8d921b0c815539b847608f403385cea73313fc84892031b394e5e11f8067067d4b762bf92dca72b0a2c7e14431842e0bfc83e442d885a144c21853938616401a9c8c4d109a60d029c7c6590bba26b28fac40123e94e362d9822ca7171ad40ba90f6a7130b641d5538789a2134c19f538582ea45c29c1c34f0d6a45c29c0c5b7055235ca9b9c3571ef9288e9b98a57069a288a9bfc175253913362668538a6fb16bc2d884b89a0713bc27c8d029a2b1a2468a537b8b6608ba9bcc0a901ad4dde1388366a6eb16dc1165373869e0d5c5be53719fc20a2c7d4536f8abe0f7c412536d8d6a)))) (q (q (q (ReplayFast.packedGroup 6 0x29bc65949038d6a021466a8c9109ea08840468b9327c6240c35a8cd50a7e13d42a8850512c929be0428cd514de335c0428c910d1e14fc27a8221035205248fe4a6f8442060c35a808519aa14fc27a85510a0a23645c993e312cb15ac99887ef19b61f1436c878d8d124c7c1e8910c8e471e3404282210e46024461e47238e462592534c4f50a7a1a3c8ae93ce92cb021461f48e998fe44bc65c47238fc623a429f84f5044202148ea81a914ce1c8c4b2915f02e205f456681b702da15ac022804d0fd61fc497e90671032174c0e981d106f6037c38881370c6a0aec3348c468e4708848ea81a90292299c474853f09ea02142a88505036205c46598acd036e15ac3f587ed0fe2419c3aa881903a6074478e837b01be02e438881370c6a0aec62386690cce174c309872325f9259627a8c911726336c66b868f0ad642dc9e7490399ae434c0aa8ada91d302142438c3c8fc70214622875f0fc60fac042940e8fc7021461f82210e1a1f8c046808900da13e4042853f0ad61fbc60a88e9036e25941dc890292cb13e41fe94170bc211d45cb490389f215ac3f78c1512ce259465c8b990bc20fec84491cd120523a627c853f0ad61fbc60a806d0e1a2b7c1dc88e907f91f8e0428c3f09f214fc2b587ed0eaa1fac3e482210e1a02144e481a902921f8c78e80b9018650345df4a6789a249924e4d41524e123c62f093d707f923a62f08a968fc7052456e927115bd1e1e2e986628ebf1d7c11080910a1e4a043c3478d810a31123c3c085185513269e886dc84432724264847f044113264748175010a1e1c47884c90fc61e3464c48f1810a31143c382210aa623a404288f123121d3c3f690430a8213f42558cb891e323a48f3837b0442154c17a90ff06c6071c37d86310c4209d2255c14f09551e1e5d988e90442154c042914b11e21e3464c8cfb069e053435a93850f0e1a248d38cf891e305d44788cd9193233ec1e2834f029a1ad457148f18d9e3244826814911e220b23f1c175069e2f52264ccf10d9e325a258c013004a059a110c085044215342448485096229a45378a67099229cc3f1847314d51f8e35a84f90bb610441ec863d20aa1c943e686130f8a48bc36a44c98a9a1214533848914de176c85e930d09a229b4239870b237e29ac31a868908220f6437a86130e4912c60428c3f010a23a41108489090a13242588c3d02ea156c3f184fd08e62e1a3f1c4fd06ae43dc3f193a496e713f41ab85dd21924682258c8e9044213242a684850912021427f8b730962339c67286b50f0e2e34649478789fa0d3c0a6878723c112c65b9822111d213242584b8d8d5a38ec37e85b1211512c62ad8085091205d427e847309fe15342588b87973e2e745cb86b517112dce11084850ebf021461e44c989fa05d424281b7010a156c85e933d261a36d4268837b08e61c2c85286350eba1d7c3b08765208644643e78b7319aa338466f8545029e46841ec84c909552dce27e8c3d24e633a40a791dc9393021451d4221810a088451d444182921102477d321170d1e360ba86cf183108860ba88e9010a2ecc11083eb16e6151c3c68b9b26da33ea3c6c085281515d61f5940e844323a404288ef0cb22e344e4830522960bd45d78f6f06f645941b186f90df61aac45886091e7a18cc13b82a706ee3a743cd80330ed61e34110857505dd27264e48f7c91df02144748be1175e3b1c1bd84fd11d202143a787ed20862edc47788f106ae2e545cc91cf029e34525f0c08511d22ecc6698be11d8f33e42438cd899a7154447788f106ae0bd435688db173a4c7c37e862923312f863a787ef0f8a154427e8175010a28bc4168149187a14042208f71193e1a249554bb391d202145d94bb9829e49c25d9cbb326e62e6a5d9cbb323cd2ede0ba91d918852ece1bd916d17192ebe0ba81b7214a479c3af8b9b19e244641ab91a0971b23bc7be4b89a0aa18f420883d90f9a493428d8720970f3b1c8b34b7f8a7a0544347934096f31acc92b4b7399ce33545ca938b14d10afe15f93a695c71a249c249c991e2287c1a68a4e91e30d3c1ab8b7491df1f9c5c248e9810a2aaa473c14311c7012c0b648e1877225ea46ad0c7278240d437a48d3a4ea3d9a257c04d095d234635a928f227d20363d5910b12091e1e851913c8bb31b642ebc829285a20ca178c7eb12090b463ce880c810b02141f586cd039a4ff48ef87870bf20b4446982f1171a2e442ed837d07263dfa178c08527fa477c5f0878705a2234c1a483eb0d9a17e40c18f8d0bb2176c2eb86d3135a23c44778bb90e1a0bd45d982f1176e11fc2858bad11a206c41dc81331eb90bc62a2837d036e28a486b86ef0dda052c17848d396be0d240c186c7071a424c19f42d18f0e477c04282d111aa176c5c642d185a21e1c5f091df27fa02141f588d50bb62edc23f8bad11a61c3417a8bb311a249e246ac08507d61b343c391c285a302141f586cd0f0e17e45f091df27fa040c47088d51f1a176c1688bb891c3477c5af48d5a16623542ed88d291ab1b1c1c687110c6a42cc3fc87f1103206dc27c89c927ea234e1b78b7e91a341d49a383cc8f0f1e1c24491df16d51e1e5f081b723be4ff404287f90fd61fb43f79067208630547be83490f0e23445c88b7306fa1c340e98b89098a4f4c2408b8691a312049fe8183010a477c5f081b70ff2) (ReplayFast.packedGroup 6 0x43365df85491efe07ec1fc50c983f6339c1fc50a9849608ca851c4f505e5422e3e490eb08a517ae35e86b90b2643042f550458c8e49b281ec017047d031601881c90189333612d8ccca0773eac7db824f1f313c867988f3504ca3cda552c1c91549338e1458297052a3b02670cce104b6095c7ba4ce19ebe097c7ac47098a7e15b2227c815103a1f24885856d05e6144c25d844e898740ec81641418282059a22ac3950109114e22a84530986489a22bca6f0fd6338467141d783ae075426284c70a42148c22b914f0e111cf620880e50a8e02fc0db81d119be1d743b087b70e7a4a22784c2a526f52e2679083191e11240e24489b917862a8c06c91448f5f2f2c3d78bcf178612145e09045144a40f427c86b50ab20f645c4890302e205d41bd9029161d41162428bc10a161c0481ec47317891ebe5e58bc31b0242f4986848521de13445e38bc10e1611cc2ed83b90c6a2f1493983d90f5d3a7e8cd81bf1d3d40d60a7809c8d9f05d43675033a6a606c27bfc37f07493d8e2a0856a9ebb053c5514f5b8676161c361939689830df42604ec783061afc8ab4e418bde23d2260d0eb20ce1302537c7c920ce29ba707c2c72579338e2b682f30a26338a5cfc1c5173d2e362758b8c9b6b1b0c9354d0389ea340a68ac4ed23b933ee27c928a99f313ec92047d98a8a1f62679c49b265533c627e923099df13e493d47bb89da1eea676cc1121c133ae2f486e099cf140c350913099cb0df431e870499a7334c86f4ce3897e337a670c5170ad9337e072941108a52e960a487fa906f0df486644c183aa075c29184c0904f17bc37147e381ca13cc2b483d90fd61f8c3e488368e0b419c87587050e0e148c70747ab86fa1e943d5882721d6442c8bd84c0936726cc03d8ba499bb446c0cc4431860210c23f2c7e50d21336e38384c31ec5335e34487fa8e8f1d1c88c90670fde335a66cd10b0ec6335e2b3851721493356281910e8bd717ac3714cd38f92419c07281d703aa13148ff4b9589ea2e522ebc4f50bad32f61a4835514b131fe6b2817509ea1ad492393f297c305c40d74bd5877246f25dbc04726f12ece20d80b695ab2b5434d85930d562b525d7c49d25812e862ed8662973f0bfc8e44b99811641225cbc6310df92e5629e9312972705d40cd4b8d8a7a129a5c3c49b16eb157c8bc4ae381ca496a570c4f50bb60bcc3f7940122dd1386270806a94df03945374adb86ae4cc2537d259098a11524b4c2c50cd523c66e9836691b301ec08847e38ec2419c3e787eb263611423c6c53f0ad61fac83387c90e451d7e89c85928e471044072925e8daf1bec37c86250d610afe2ee82be8aeb0bfc0a34221a48615a2042c75f0442021424085748aff176c7ad455b8a8240f478e4221844202142ad857f0dae1c8c27c878d19c633842858d810912125c6738ce508e61ad466f83d90c7a4adc946478d84421f8c28587231b0211cc042878d11b233043808cb691b31f8c042878d091232f23f1c78d0afe021465d478d8e461b5c11080850f1a1f8c2858d8108e623c446c85db0e0233a44b2d281218a01b40a490d891b333cc5ce88d919d923c667b8b9f19de236686285e107b205243df47e38e461b5c2bf80850fc6326467c8cf10d1e46fa3c6c57f010a122462246d78e461e3404282210afe1b5c46c808507d61b342fc8b85069a4ed246cc57f0f1a02142448cba8f1b0214110857f0dae14142a887230f1a338c5ca8d8109120d346738ce508e61ad436f8cdf0f9a210c914478d8442141439180850afe1b5c3c688d911e211cc6258c470e023102478c3eb0d9a17e40c185050aa2126c4b5896917362b8467d8cf90bc21c047188ceb06e61be437d8bbf0d324e7481588db87ca139a46cc2210aa214140c188d90e460fac661815b010a15fc36b870d093612244b5896917362b8498f822d07a2443434c8373177e0b6c31492d90566032c905827322b62e842c9478d844202142bf8d8118891c8e0428723090a30f236bc5050e1a32646498d810912121464f8c9b192211cc3808c948aff15fc2b287230fc6088404286d70f1a338456e87498e92409a3c6c085044215943f187230afe1b5c9b58c428daf13d46498c970a7e49c41dc856b02921fbc60a88f116e915fe2b287230fc613d411080850aa21e3436b8add0a8215fa36bc78d044215442b287230fc613d4042853f0aff15ac3f787c50a0a0fac63f86d70d1244347b88777009a0f442bf901f1c811b5e36b8b848f1b08842b287230fc613d404289650f1a339c6498b9515ba1ad42f0834d0a822f5a3c6c0850aca1c8c2ba853f09ea021411085650e4615440c185050fc625945378adb0d6a15ac3f6875511b21e341a681ad11b6237454b8149105e3c7405c80c3177e4c7c16d8271045a0ac23c6c55107d61e348224adb89ea14fc2b587ef0f8a2e7c2f084c909862b6a537c221010a2dd42f08adb0aea0f6423a8c9492cb14140c1849b09ea15843638dd509ce0f5c5378adb15ba15044b24adb89ea14fc4b2c56b12ca1fba537c5050aa20fac2ed85e111b62e748a1929692cb3054282928307f5240e31e9251224923a62e285f28e47021462287230fc6240c11087e314de25940428091035205244744a6f8fc62594110855128660f1c0488085045a3df47298f3d04ba2e124b2cb170441240e0428cdd1206)) (q (ReplayFast.packedGroup 6 0x1b4c3498ef5063e3d243418691103e208c3a884451d6a0f0400282ec9d6b184c13b933505223d1c2118eb48d2735dc7a780390d253aa613b85b70456011c99a4e4ba4ca3cbc404c27720d900be9328f2f0c2609dc0178f4f1aee4cd2017d2651e5e09dc309802f1f7e1bda017cea91c964994797827720da3d341f8802f24d6184c77a93350d2741b47a6859f008e4e041138f53060a129484687b310121a4c3698f4a9d533aa4935c2911e8d3aa69328f2f04ee01043099335024a3aa4069526585063d52578c4a51f0928be021929493270a1414a8f2e931f264c06080c3131d264e4c980bd140927c61428f549343268405e80c115e126864f880c31341212674e8f6704fa3d523e7c27701b1082e0ba84fd06aa176c03d820b22991e8e0fc808487f70fec8a64761868e28ba2d2c1f321b9114e1be870487871d9442487610f9e039431e845280e716941e187a30411002e039800aa4af495c68a4e0f840e08140bf921c8f571eac8134845991a383a289c4f50a2620143e487cf0fd62114a02451389ea1ad428f85131389497e1638b5c901b20341ce525b829e12a292cc37d23cd05de02a81770331495e3ea87c924e5414e0fe9052a47f0d8429c51c18a8a12aa8c7c521223d44be05f91bd0e724a7a1e4c165079133563538cd4a20b15140a781caa1f3151c05f87d0a1df154429c50e583f2436a0f1c1c302fe07ac0f150cda0563002864c17f03d6481274fc5111d3d26ee15e89baa163139451950afa27215b23a9d1bd0ea53556217927d1aa9426e0db90b09f7716b44744f5d8b6e43ba775c21704260cea261c41109861142383c6b50e0d359e1a985e10d6a2f5a601c38f23492fae75182b1177d2f2e601856a97931a3c1a78a20978b0bd41bf911d06c60ca45e1d071074128962ee8bea937304140cc494d829242421b5c217042a0daa480c05f26a916fe16689da816302c407e45a19d26041472645618ac225322b9c2990b4216fa19ec6b5220903fe5e4833d144a15cc0fd81ef03f22a8c58789b9120203fc6b38bc508fa2f0c06c87ae978b2efc4dc8bcb05ca0b34775490188e2119448047af817e3a0219ecbc915461ebc5df833d179a14241b78bbb146a2ef25e0c38b21c9271e35f90ae8f5f15cc0fe81f513722c3c55181750f5e0cf45e68bc10ae62a8c0fa8b0f036e05d40fe89b90a1213ec03d89c708ca463c5e14bc1954606442b9839507f205240a690910d4e2eea4e3c9b900f613ec0ba8bc5253a491498785d321f11ebe5e0848308d611dc5e58bc50e7a2f0a19ec1910ae61ebc1ca83f903ea2c3c2a48bbd21920cf45e74903a25e23461c781c306cd1ebe2b988d103e626e455187af177e0d5423e8bc301b2271a468c7af032228ac2b947af91a22efc5e58573120207cc58787af090a2f023d7c3550f5d24065518bc317962efc4dc82e5059a4702468cbbf17960d5423f89b905ca0b347fc47af91a224045e745739f7628943d784770a962f0427d90cd179611fc2b989b90a12119403d8bcd178a176c1ec91b10f72419c3e4923f161e434c5df82e5059a3d9a3d7c90317863eec5128bcb21b62f343d789b90a9a4c3458f8bc71782176c03d8f5d21b13eee2a68e6083c317d42f986bf2135045e094811703c107060e081e097132e2418d8fbaa4a30dfc80f438386fe30d201bc383006d490e014908926ed1eee1dc87ba934718944d141d987b203940ec524183d6449a5cbc553172d1a5e2c985f305fb1a5c17e92769abb077c6ae52318d6a42da917c6bf067d48a61bf8f7103060bd41d2930706c9489e87a9039007e05b2912c6b9203d47fe2a691baa3fb0dec30551df82da06ba8eec6291801438e78681a51cbd3ece1a994269ee31afc871481b80d208fa3d5d08b0fd512f63d287ab103643ac25e92249e07189c53ac54d0df5088627983d904411a962a48841273108d6352806e81a303340688028814b08d405249e9a6fa12e47b884430a02493a4d9c9b31df60c4c78149b386220c6c7bd48218b4620824cac995136601fc03c89e8932b265453a4f1788020f32319c2770c652086252908d10421a4a783d20507253aa600b800f012d0c26754831706320c2478b4ea99d520c2c18d8fb29d533c1c1868f0a9d433aa414d82871d410bb634182eca39b07e4730514d89f645321c4c389006d06fe0df81e0a39307ec73051bd8f92419c0db8722a34f06040f580f103c1466e0d692850351055e09d8156a3234644786830b1f69464618b83091e3145ee2868509092945e620e8460a2df45bc16382cb188d45be4ec82c9139d45b600c801f01f945760fb83aa95df14f429f854115dd2f5e27a8bd6a29f150478e87550fda15b28a4c1f71c0d450e0fb8091035144fe3849139991a043a790cb7509ae116c3884ce199c23c82897c38f0386459c38784e520d607a288dd38d056a089a647c6b5191d42de27a85db0ad242dc36a510f8082328e2d6822c935b4e3c4d685e1194543de7ff86d320093fee1dc8ffaa1df0c949d5408180aa00b4082808099c7338c99b505f871e070c2b0905e88bf117c95a43fb897e13141fd419389f613140c983faa1c314148c850d383ea434a1e4c5010791434e5ee84d32251433623e8902a19343245e68bbf03f62a8c51283f90df205d434486ad177605349c150c9977e142486690c90ae5) (ReplayFast.packedGroup 6 0x237c425842907ea01d438f83bb07e506761a8819d00fe248a279c92110f235046ed43a9890e248c27989250fc21fac833859905ba21e41d4837f1231166616e817511324afc94941cf839e2ea44924597924a249c31a8ba9039f121c49140fd831e24e407e81cf10ae159449383b10766123428685ef081a01b43f1859711824d1c29f84eb111e15ac05f87f70e7e04322cbc3b112ba166481385970fd61fdc4528a6f0e7e18d40868111017a0aec9d588fc8b334cf489789788b2f44bc81387eb0fee29bc39f8635253e044406082bb2756224a0e7c565092103f649c8591004e008c00e81c3039e0e041b280fd230a07a418184d32161073e49c8565039e2462214c5e30b32165c21448c58a1a1032461c0bd1d19073e2b190dd1bb6081a0c7c939039e063c42b48bd82d2231a0c7c939031e073c9e888bd003a008c07d892701ca361c45fcddb123122f69e888ba8fc7039445d418f90f224e49e881cf0aca249c00a80270046007407d88ab1bbe08040b487e30a1a11e445e888f1186053c4628d8b0d764c3c0c748bd81ca3b9a3f1c4f70ad61fac8338015004e05a42b28201003a025445e8175253a1f8c0db88a2917b22fc44788c300f6053c72245ff86f64a4a0e7c8991212073c0c185110d7e16242ff837f03ee4a049a983428bff242435f81cf1bb6060c00a85890b02007411f834105ea08b42ff88dd06de235a2ffc5ff026236820e7c9270aca4f4c45588bd113215b43f690430fd600540138ddf02d224240e7893ca643121c49841cf839e18f42408930839f1c1484581cf125221e427591c123b21a24189913b1221231e31e8f0126e621e2462c8c7124e163c2c4864d26aa23124a1c5df2361242600a80270046007404393d3124e163c2c48909090219344a149098aa646ec977894f06e624224a1c3b1002a009c61b863d12ba154c8dd895702da4c844a148bda7a64f44463888f124e0ec400a858f004e16249a3895d0aa612048dd864d118a22f40b6863d264305547954ddf8762005401385030a9e44349908dde872f0e5c8ec4ddf8a9e377a9e9c58f0b1249b42408650875307dc1d453d1876a127475253c78046007407e9184a78307f498652b586ae4ad29dac501270b15441d88015004e4e1425953ab8c5219f29d3cde71dc94e96433848513114e66166839ca72f07ac0bf915ea71f262c23b8c5ea28b03548a25385a70a4432470c8e113014e2e1d88015004e367471d93858d5a059a794c14f1e514e0e7c48ee30c7a03944355317a62e2f729bec3b921f1158624e83b30a0a158298bc4d1262e1c2a9bcc50b03f22f7276ec14f1db94dde6ce8fbf1c754dce0a78928a42b13ac90a4ea1a62e49b2700ce011d414d1e1d8895d118522ae9b988ab0a8a4d1a73ec0e51cf937b606d8deca6e7150429e933c83bb1aec0ee8a929d6f11f423b8974945b15342848a2c87eb0f6475b819d07ea16641a885e2a6db0ec44ae8986a68f0ec49a353558c7a3c029a3c95d13014cf61d88015004e008c00e895d114d114603d8450a66f1a2484e41dda34a077486d532b876200540138d9d1c764c863538166a63f1afc54944b78d4e12da98dc56303862eba989c3b1002a164401385810df2059c6ce86b0a61f4c5c9ec44b78a0a12da549c55d0a122a4a985c589003a08fa983c1f1243d3ade27991b09d4f420c1a142839d4e3adc1418ecaa27344e42b552fd8a5a1bea960c0e50e7240b295ec551221948de0ba9236a56f04ac06c52b58a824cc4263882c9e4f3c9c0e48ed0a52f012c115528f820e38da274cebd1d4e09e475b445187b20ee4208941709d211423e3c7c7085528f651e8a1900f62d8a51ec07900fa28f2946c149259d45a60b19168a5170ec44ae52898c7a3e4a8ccd1f123314a1e1b282750b1a0c0a90fc38107491eae31e87aaa1430e3c99e4a35817e2562420c509146920f641e8841012520c60b58f228bf70f6431e930b243d0fee03d85db227a20c441985fb21420fea5e4c14d0a8a2f22942c0df205d4a0e1228ff485f31a6c17c47e58b461f9293dc6c306020cfa25bc163096d49e691382ff245d437e22990dea0670bd488e833f0d9240ca93bc6a72121336e87587c90c7a336a261c0e5059a1cf426284c2a4eb0df40eb52738f8610ba1e1c3490679075e31e83c301ca075a935c37d1d511796346868b0bc948ce0ba873ca2130534609910922591c861ec863d01ca48cc94e451da61e1c8428e929ca4930d1c0a891e08ea706dc3a98c12a25b13ec896514d81ca0f640ba9249229949962a591c89cfb02fc73e520fa632483a922c689163148de27d807b248945462b280fea15b0d5475447dd829e01ec68a87dd267d3cb620584948d733d0c12f8f2c89bb1af42f386e885db154424d895d0d422fa437190ad076216ac02684b109ba1af435c814105da164a86cc77f25b9423635192c6a06b45447b4403f807e48da7a7c1f722b13d2688491a09e5f190c308418f803a009c0c78a929d6b3f4412d8fc89d5306dc2789034970f153c5c34e4b80fe053c86c4b9582a22e523ddc5430f7528ae99382290ded208e0728a6f278d207e0fa90dc83b306dc0ec4693836e0272222ca2b26190bb684086f4805f14148864005850e3d2c30992651e5e00bc1f58e4b1e9a167c7548f5304ee4cd40238d7705220c4c1138f4f1e8e))) (q (q (ReplayFast.packedGroup 6 0x2f747ec9313255e256a0f3c0fd00ea249c0f38395115a22cc0429275109d079e2c785890c9a03f40e68075124e008c00e81e708aa03ec43380e5274d079e07e83950b1e16243268565039a01d449380150046007404280fb03ce11dc06a83a910d639f49c743a9a4ea215a0f3c395010a1b348c593830bb625dc93a886083674c5c097c0fd00ea249c09783a90b2e06cc8ea892b12b6227c0f3885b06e2130c8a892ef12a9079e44f895b0d9a005401384850f46462c4a9938b10fa05a42ed8f2912ad06ce0f383a9131222b421481b50b2e01d44c6854d01fa12fc4ba81b3111647341b8848f25de454225fc8ad131203f40e68927002a008c00e8477090a4e944be80d501f603943d741e78b1e16243268597075204bc07e8075124e079c31e898b1166166407e81cd00ea1b3449383b1004600748c589770bb6404c25f80fb10d6039477744bf8f4611fc9c58dbe83cf12fc4c588b303ce166623b848512fe130c43541e78d9a462c0f38976897f1ad41be8ce525ce20a440a88470ec624ac2a68429036a074c37c86fb097e1a2430986d90736199a2cbc3a9025e01d4493858f0b1225b44b5859712de193431e896d0d9a16644b0918b03cd16664508015004611dc242896301aa217c05f8ed68b2f47544a8453b8ffa1bc21d4c3a9127a12ae8ea8918875304bc07e807509ea249c1d482f30fd6339449043a98dfe25b445687f90fd6379c229412f81fa01d4493858f0b1200dc32684ab09ea14ec09782f30fd6419c3e483a8825f22640fb80370d9a00542c485810b2e0b5c985812f045617cc6f3878f119d165e27a8f630fd6419c84d88788a7700dc49e44f3817a043a255c58f0b1200dc32680fd09e612ac4c5854d1fb207f445986f92716223443586891632261a279c9890a9a3f640fe86f92716222c45688670d122c644c144ab81fa07344938015004e008c00e863d12563f640fe938b01f605a47788f2b01ca2134427814f13a90ea64988ae310ad03f607e83a9117503f607e892a889b1f3442185fa81fb22ec07e8f11089a487c0f88565076a1274752848c889f443419284b2889b01d4226838103e24bfc89484d3089e1b342c485810be60b74981444f87620ecc08e840c889b113c9e384ab089a216c3a787ed0f6e150434493c7076a12747528955124e104405f91f7085d12ae2268927002a0ed424e8027004621340cd8887204e1fb475287b7110a03540b4886f21f202fc228c4a51d1911360cd807510f211340f88451278e255a228c07509ea0fd4227d3c7113d113627a90dd12ae227c1fac14f25ed03f645d80fd0337154498d40fd92420ed424e8ea5033603f403a83f5124a01d435a84f5124e00540138023003a1f843f587c91232461406f8e89089e1134453444f843e113c43c892917922442227c50f12450fd61da849d1d4a13d41fa419b81fa01d427a93d103360fd64c3897f0fc21fb482188b3236a253c10f895e83374f4407e80750d6a00540138023003a0fd40cd88a7113e113610f889b069242e20cdc9290ff21fb482191b50fde44640cd821f1221066e2b186cd0d9605c40bf819b10f10fd627a85630d9a258c45089670fc21fb43f79043223246d44a3821f0d9605c40bf819b11010eee70792fe83b31fac2b5419b829e066c4a840fda63614ec1c781c300ea13d449392390e1e139431a81e901be15ac3f587c925da0ed424e8ea523aa255203ac075117624e407e892707761134227896f0d76469438583f515260dec31a848302e21224450896103b2217a227c44d01fa24e486588b321b63f642a686f926da07f44468689163221aa226c0fd0a9a11341dd80fd124e11444b3844f239a1224242847f110225b445089611b72258a227c44d08a2249c1dd885f01ca007403a802301f603f41d8844f08fa120c4b08dc31dd911469458938889f1bfc493858f0b1225b4326863d1de1113649c80fd00ea249c011801d20a6472407d932b089a22a44ea8887036e05d4227847d08ee260c3908970889f03944548015004603543d78978889b24e407e91c920a6249c226886f109e13c4072844f114a12ac31e88ad0906114445144ab924e10440ba80fd19be06d4214444f909e21bc00e8075004603ec37f80fd124e00542c7858908fa11dc32688ad1146025431e807b1c85113607e8939089a414c42b444d802a03f449c91c9004e4cac0b4801d00ea008c82980fb124e039422680d50f5e039476e8884889b249c0db86ff01fa24e42c7858908fa11dc326844d1116220c3908171263e21f2226c0e509e2053c8d98edb0c7a3ada225c4f10a8a1d748219337095510a62ae83b5093a153429c43f59d4224e21f9c1b703a90eee07e8939113215348dd836f122101d603a83a912550eb60028f608753153498d41cf83e6436a07ec92b00eb03f403a818f123106f69908922831f4374074c121230901d60c789251272063c07e80751d4203a4498419d81224122074c58f0b12193449e89270c7a159449383b10766113c7c99015026204ac2458ed70a1a109c3c3840c80eb22ec4938939031e03f42cb81cf0752246493684870cb213cc490817500ea25fc4bb88f30a7e01fc1a8919680eb05d427b83ad0c8218fc1be8d6505e633643a387eb0fda1fbc42384c1106e1edc60a870301d2039c226844b0a2e06f435b819d11ca) (ReplayFast.packedGroup 6 0x3b041428fde8be30894194458f803a008c07c41df9aba077c08f839f040a11c4173456989da455222ec55f09aa117429c44e99e2639ac0ca8fe689572e24188830f06263c2a22ac14302d10bc627482f11f5609f47d242f1851a0a047ee41dda53249b204ac07501f6119c492846d12460774495809512720bc40cd892926d6244410f891885e30774495807501f6119c492853f08ea11b449183b50766008c00e88bb01f211842b486350c8e19cc3f5893d1232114c5188920812b01d407d846d1246119c49283b112ba24a41dc847510ae157c00a801d1232376c43c809500f639da0eec07508e203ee03a80fb03ba119449241dd85e203ec03a855f076215345d781b508aa1aec0ee895d234a2a4c23588bb12520dec0b889230a8613b40e983b90eba410c99b84a688ab24e4255892901f624c403a85890b0211ac49185f10bb60ee422a44ab81f60bc41d88015004e13fc71d8d9d0d5a059c6ea891888ab0ec480942f180ea03ec23589230e42215c00e801505e221e404a807b00ea11944928857002a008c44c80d517a50bc607d872100ea11944928857003a008c3a380f9002a07bc8a2889881f701d449580fb08aa24842558747127a037c079846f1176248c26082f088ab03ec01b87470246048448c837f074d03ee3d7849508aa1f342c485810b1e24c449587af124624143f791190f8a1f8406f87e30c9e03ec49c85f10bb61ff40f68f8c8ffb248c43c8bfb119d03ee4958857124624143fb873f11321fbc88c8c150fda410c00a8027003a03ec7888879012a377c03d892902d2053c3ac8e470cbe33e207dc11111b201b407d887889e70b1427947e38f9a0e2422a47e187121d1a3e6c4550046007407c87e08f5f24c442b87cd1256215c03a87af12721f8c06f8899115642bc05f846312491f8e22a87e1806e1d1a3d7c4551256215c85187f70e7e226401b80750e8e118c06f902d1249115649588990a8211543f1892288ab24c4495885712421f8449c90a30fe220643d78075076a0ecc2ed86690c6a118406f8455119d1f8e44c87e112721ebc42b893100ea00540118463124a035446793b105ce02fc2ee8ebe8fc301d42af88bf0f5e4a2c4948899002a009c43c8169040e053c1738ef68fa7184c37d47cd8596233a3d7c92112620b3442b44bd86fa12f201cc039104115ce01985728f1f13d457443f589d60fd2039c4fb236500ee01d80728f0f13c492d46a589fe1a923b2c28d19991d8e29f92148eb313c48e047479c5a01d2390c47300e91c0e1548d768de30abc6bf4421816a1082365c47500e91ade8418585211d199e2a98ad48cab3bac83e464d89de2f5231fc4ef219d17be29f8dee8bc7150c45b459989ee47822cbc6c3284516462a49254897f1af42e38e5a88af3d9c7be824b1e8911564228568885329640a78aca85a33edc12a8f98848f4a6c80241e783ce091c32a826504c63992123c1e71cc63f241338fd083cf079c123824d049e39ca123c1e71cda09547fa41e78496094c1288e6e8367079c0d9903b0496094c7d641e783ce3ad412b825f1f95079e7cc8f9704ca3e6a0d9c24304924a0a0c4ce75048e3ef2097c215001e008c0578188821f21c4087865d0cbe3e1a087cf610cb63d7a07ec59d0c320b441bb40fb8a2207b493040db82da00a40c0882e81af151405d8153039501d603a812f0366035c49088f70d9a16442c0862925d61bdc2a886b10dca246206bc429036604bc07e81cd00ea249c011801d04ee115c07d80d7036e036c6f681e7097e11544bd886501ca46f439c810f057a23b222ac1e7036e13d43ff814906e6115442c92a310b512fe4b5896310be13d43c640d781ae439c45240d788ae09dc00a80230846035c42780e501823a0222bc8990902115c4b182dd1462255222bc487018609dc06d81b709020ec422b82dd097e154468185990b2e260447088011d2e053c0fb88888b2f030c2a384110fc21fb43db8597085d1666061897312e237c42cbc2911d8912fe061854708221be437d86890c2610bc3db87ed06e612fc4b984f50fc112fe27c89590fc226048a5894a88af06dc4b5896109ea34ec3ff89670aa2452c6fc8946885304bc24480fd039a04bc0de9151090611f42a681b300ea249c011801d01f610a44508fd90df21bec9c586890c2638ca214c1bd01b6454423e81e7085211560728e80885306f48a88429036a153442f8fd90df24e2c426868913aa4b2c3ac43a9837a07520f3c0bd10c506f62a692ea836706cc097854d124e03f40de92eb03ab0dc48a841bd890611f445288a3037a122442741bd885206d400a80270046007407292910fa61d9404381d523aa0df445941b381fa01d4255892b09ea24f435a837d0366145c29189c4836712ac495807501fa249c49e837d09ea261403a812f0cb2226442b8541037a359c467412f825e163c2c4865127b22462097c931124e01d407e812f0366163c2c4864d113224f4495863d0d9a005401384f51ec6115c3f587c921d617ec42b89231c3e4ed445e41b3825e01d4493858f0b1206cc32681e70752115494488b288ab03f40e68075124e008c00e84551fb225bc31e808501f6217c0728ee488ab15343668015004e4e2c0b484bf08aa4c4a25fc96f1102259c31e814f1e01115600a938b004e05a4951928912bd0ea62a686cd12da)) (q (ReplayFast.packedGroup 6 0x4b84007801f02d20cac3448759168d22ee1ca83ab04ea30341fc800f26f61b6a459c7d50aa2452c4598274916f09d400787e926f63532455c7d525ae0b7445588ad0dee0e548f3837b26920e9c83c812b19c60fe2455c8ad115522ce00780b3093a133466148ad8aa21bea455c6f725ae22a416e9303168d22a634483f48fab4b5c16e8629260606f437d8551114e22a445586f70d121f541fa8b468fab1bdc3448c330bff05d43ac87d50746419c2ff48aba5ae2aa2454d2d71471229e96b8c348ad3150c2b448a58aa21a6437c48a38bae4aaa450c1b702ea3d24882489f850a3b1244dc27b051e3aea327c64f04f60a441478eb891332dac5b88b6f143231fc58248939706286c5be8b0718fe2e02447c49b21dd2236009802502d917ae28884dd218217ac8f9488b803200340b648898a0a19b2443c3b9085900160028f50910b4fb4610466d8aa2476c90792bc8973154425c426d8c0a19b413640d3803e0044069488382ea27d2440c00f265d21f62f390c090f316dc95645e38822178a432c5c726a6219235cc8790d723d0243cc8791eea091479b48798492094c79a475b8bbe1d6a438c3a506fe2d7a437d2b9204521ae9578867830640ca432c1832072411c2fc486382c606a2430c5cf26a5217e23586528b2b007c2ca430b86160c1c42f830f06263ccc7ae8f6c86173da481a830b061a3bec7ae8f7a90bf3da41888ef890b714048d7485983ee02340d4485783022e62427d1a5187521363808b2e90970dbc6134847829e46348d04735817a26ea38bc7f90fe220642a0835305924fa4a0f8b79232903b60dd81b901da1c5c39a482f8d7e47ca3ffc1af035205fc10247fd82922f82326d4190c991fa613a92b1038e14e23f1ca9506a62b5a3cfc76b20c61e7a3d7c28305120a647d2479f86a2298a22fc4d708bd1e261c793008ee70c849ba476d8b3e00d41e0476b970a418c5c7467f8af619fa3b3c5ad0be51cce37d855301a91cc65408a7d09d613c4542471b801a48d22d4c155029a29b224ec00f243510161d980750d96163c323846086eb446c5f542f782a22b7a11bc23722610a362d585a9221909ae0fb8b16849b272c1668c24846f16a4374421da2b606aa0d9c48503fd04ee0258ca280b30c4c18887fa80a7135c26c833e80670c140298059006604ec0d9826b1be608743b6879d0ece1d446cd81c906ea0e64713835b0ade3842118c5ab1e2d06ce02c8dd6827701641468dd680b30a3c294826b1be6014c69a8b5880a7014c1358df309aa135c02c813b049a06cc11b8231054a174469b8d48846f04ec1218dd683670a3c09d824d04860aec05c8533093614a411b8d8d036634ac6e88405088e372c21382b9154908de09d824f049602e429985291b26386c70b81c9046e111c24e8e14827701646f4405b8cba17f4213861a80b3016402d85c7027637341328dc48277095c12d8e1680b701649a9805b1a56098c6e2405b84ae096469c405984d637cc02d823100b2085405c85330a52072409d903d05ee350c69c82651a7e08dc2238d3d093b109c55742f7893a12840208fa2827708c4131826705aa072414780310642383470b820f0276425411b8d7d1c2a028402a904b075e413a16ac5290df908de24d840120e508c610a849f093a18242d9859280b7171c02d826304ce385a02dc5c700b634fc1328d3880b709ac6f9857b008208ac24e84a1042a017c138802880b301642e38d9504ca364a02cd3531a4e098c6c940539b3609ac6f9821500b6014c83582bb01720ae402c87af039237a454881b384861ff202cc5cb0ffe0cc2029c1c900b2014c02d826b1be60aec05c81b305721fa20d9c2150f5e0cc43ff85cb1b76096c6f14053851e016c0198053060a35f482587310ed63a146e2405984d637cc02d8033051e08543068059051e35c482587310e3606cc6e6824f046d06ce29487af108e1bf202cc305048608743b387731b0a0164118405b84d637cc10a860d00b6014c70b8d93093e127414781c9154608942c985cb105e3772029c28f00a5016e24f849d0b8216b42c94053836609ac6f9860d042a127c24e80530b96164c2db913b05ed014e0d9826b1be6183410a849f093a014c2c982250b5a1f8c5ac4053836609ac6f98215060a127425085c10fc6014c6c78de3109a0e6c0e480310f3e1e743998789209635d4057906b054a088c6f280290cc2016c16a810b1a5d014e2e087e30b7606cc5ac87e304d637cc10a849d09420a9411182710052014c425805b152207246ca8d971a4e0e6c330810b143a0b52425d1631ada36544258d968fc7092c1328de2836709ac6f9860d042a0aec05c87e904ee0cc415c88470ffe16ec2e581b3064e0c1417a884f0fc636340e48a94909f1d9c3b687730f3a42a4426cd8f073607241ba484b820e198464447e984d637cc306821505760c9c19882f50fd2211c1478820908f127c24e92b2908b07246cd482183662d62135cd9b05d60aec05c826b05622082175c2eb0642210e29486f8806700cc0188d8c85d70bac708482f849e2a42410c27d210d200617a823c85d714d413582eb06d11ffe24f849d254d1ff61278dcc8fc700cc12b821c8fc31ba435847cd8936128447147af8b82127c24e85a72549194630286508ebb36440ca8d32899b132c266464f8c9e0a6c1438eb28c9f) (q (ReplayFast.packedGroup 6 0x208c869810c9047208c52148bf817e151c20891bd24e5208e6368b3100e6315c086882313aa153437d86f90b5e1a240db81750e7a31842358c4d117e47fc8848c20917f2754626817518de30cc9e2837f069e0e8c6108dd32201208e01b81fd08e6194c7c98c7118c218f4636410d821a2aca35bc38103860d9c8c2818b0d7e4d9c35b41f186962fda0dac0bf227d043652181b500e6315c6358c330e9e1fdc39f90dd230a07c406f89d5017e043403c8b688e774cb424841b598d61cec1008c3313aa13dc0398c57036a05ac9728c20836b0dfc17a9101223a43fc1d09071036a4a34193473b9866188651881351efd146e29586f880e7146c03989270a96434c23f8a8d0df64bbc4ea843f12622c6a28dc92700e611f423b8e2f0a9607347ec847f0df64bbc4ea8465087e454474e80bd15f224a457d4073a1ce249c0fe89d503ea07ec2a5842300c60e5423b92ef07f2250c39d86210a362be468288bf00e51cee5aa91bb124918863108ad10c42250c1ca892703f64bbc1fc847703fa27542a58a61017a0b14411894b02ea01ec089873b223244b40a68c86904746ec6674621872a249c0fd92ef07f2152c37d862108ee07f44ea81f50aba108c031893d124a208c28d8af91a0a01ce6548465029a01cc6874925924a0dcc59f4823924e07f44ea839503f64bbc1fc82c508ee00dc4a38a0915fa2b9c232807b15ea18f44114947924e15742a592ef0df6188449e839503f60fe423b81fd13aa251c1b98a54928f251c4a5c3731941251e0ba80bd058a01ec089873b223244b40a688849287249c977854b0df61884979855d18661b3437c837f127a1ac424f83010fd20d8a49ec37f21fe440429a87e890d70dfc4354931817a3a72495c385074524a657385db14122a34573923715e9249e211806318d5249657b81f51519248e0d793110685248611192d891bb0d0446e8019047d24662a0856c9223057c11183308d6f1adc1a14909812217d247ec223107523de35a8ada80c7018c55948f3830649e2472c1eb21b9238e16290ae91c346141c58ea691bb144426e866691b30dbc59f48678aa646ea031c06310ce315a46bc5ad0b6e1b9a433cc4325de0dc45e34667847e4d4c00691de89931b6c1c6cc0d108902b6188831b2555018e62b838d1e222cc43338c3306fe060c26490b305ea4abc88e918300a6219c9ad85cf03ee27541bf82f506c6439c87f90a70a6e018c2308c7118de31b43fc87eb20ce1f245718c6080c7018c05644c98cce30cc264838718e113262a090e718da15b43f787c518de308427a86b5099217745b448cf8fde1f1460489c309ea233a333cc3306fe060c7b8922f05fe489c0fb90e725de2c4a325cf1116610e361c68ab28c5b154c3164499813639d21c6c8d71866237446c88d7148630cc2b28c57040623843a787eb20ce310c47193d9071a12646089101036a1834598817518de0254042866713aa192c94e8c6091c7154c97786f906e21a246058b1b0e9a3022470c8d711b2290c46f8c97169e1b3c67a48d991ae290c46c8c3291bf0dbc61048d998ae236446ec21f18420dbc62148d98aa62364316c2f50d461bf45cb862d233123668ea88d919ee0dbc65648d99886496459848d7948630cc62b874f0fde1f141bf90e70aa631b446b91bb239e1a24637916116d1235e0b58c21029a0dcc1ca92ef07f23c12467c6b50991231e21e82b89183136490e48bfa376345a28dd0e714fd146628d851888bf070c2b1838f2472117c38742498492398a44fc42106bd113e83a844e8a331464926445d89f601fc4a140b195b233146658cc919a236e461b406580ca135429c845d01611f560238ca28b532afc5278c93193232445dc8c9685ef16a417b8a028f5f430437b478189ee2f2a141c7af1fca0a0c1408fb88e633d3c117c7d5045d0c7618383111e31095e7ca831d1e0908be16e87810e6208bc16e889f1d460b741d58b59090e45d412b8fc11cbe099c7d848bda1120da245bd0f71ff1227e51589a30456003496b823b05ba1cc451589a30456010444f81e716b1227e16e822f1137226c44f8fe0916714b41b448a784ae3ef47d882631cbd095e4538e7504ae39c2453c25d180d21169b88edf04f63ec2398c2dd0e621e0609583aa8eb31d643c0827b05223e9a3c0cfaf050e3e823acc28b052e4842398c2dd07560b7433a822f0c9e0e5445683f8845f08bc8ac81fd114d1b5e36b8ebd05223b2a36bc29b051e3fda117c7d505ba0e5436b8551045e1cc41d583f9025628ac6714731806e159436b8551045e300439886f70d1222f42a087590faa4b5c16e839522b20fe4095856b19c61fbc45987c5149619f4804925d149108be3ea86d70aa20e548ac83f90c4a0b746068781108a08bc36d48458f021b5c379861f0aa21f5416e83a304ea0d6c00f8dce8f03187c3ea8f1a8daf1bec60686fb0faa187c45e875925ae0b749588275001e007c36b914b02d221143c087e8908b21146b446d781661334011801f001e1bec30f86250df2085424e822f066a22fc6a688b70ebe126c24f84dd0dad22fe8c88a26917b4b5c5008759a5ae1d6455448bb8d121ed2267c4cf222922ce30686f70b6e22ae13a800f04551d6645586270c3e121c23a8421116613dc2a0856b0fda410c3f593070faa4b5c16e88bb20ce0e8c1bd827506b6) (ReplayFast.packedGroup 6 0xdbc52b8a510ec6439c52943bf894605ac1ca820325c6254c4aa83be91c31a8c8ee82f513464662427c39d06de497a074c0ed01d2073c288884f02fe0e5447090270fee1cfc1b882e925be1a243fd814902aa06bc036925f12f9238683b941c90ef144426e817f11c1213e0e7884f10ed256606189ee91c31afc470487786de272a427d0c903d6144408e9260904f02fc812464b812a00a2316d3cb13b903a607683a901da03a452281cf080a0efe86b868925be0dbc1b88a2681d303b42518395029e075c0b583bf21ae3c14344820723524b7c074814f21ae1a244138c2f24e20dc45f143bfa83a075e07681cf872a47744b640ed81da073c8ff895a839f03b422581cf0c5a47fc1df90e506de153459289cb06fa075c0ea8c1f25de1bec2358c1d0c261be460d80bf0d122562316d1ff17450efe86d839503fe11cc32991ff1746128c0b584051e5618f41b78c1e839f03b41df9077094605ac2028d9b039e1534284855d038650dc35f818b0c9646121dfd1ff01d90eee07990c881db03b4639895b01f62cd41cb8a471bc230da07dc21f186d03b631680ed01f6500c288836f08962e8ca1b81830a8a0e54487890b164a06dc9f58a2921be1bbc37686390fca05248f681ac81f718b40bf80ed0a22507481387f70e7e03ec8c288e501be0eec34487fb029205540d789cb049a42ea1ddc6bf230a05fc1c583430a22425437340fba86e03b61ca80ed089618b46f0839310ee1a8c07d83bb040a0b9c73c43bb875e409c3f687b70fd60c142a28371177a2e5c5938917122630bc0db8a2921be339428f86ef0dda18e461887e508de07244c38c2c875f0e549b240fb872a0e4c42740ed838636f410f862d02fe21dc81387f70e7e1a8c22580fb1d3e262c076814924d201b44bf89cc81db087c0e690270fee1cfc3f690430eaa1fac275854509520ebc4ca8b97077627341668cdb122630bc8178c13077e4cfc02a80ec87770e541bd83bb139a4a14617499586e22ef24c5c21f187521de3168de1186918b6316894b0c5a262ca0e839710eb0dbc592462d932a262c316844b14961a8c1828545141a21d443b81b7279a28a486f8a390dde1bb431c82f523021f924caca450c5b262c22589950d4635042a284a31376409c1cb87ed164e410c35f862d05ea1e1c596832b06520ee40258b2b02d214342508187137f206c1a049bb96660df4754835116d5265663b83971671262e4c5894b0896262c5d184a302d6053c4ca8395286e461486e80df040e03cc1b787ab183d26561ca8c351846461486e8347040e03cc3298c630c7a3c7a4c6d1af2055262e10f898b14724fbc3518371186a27345de9027172e1fdc617873f267e01e45af498b843e28e41b8814f043e1a8c61a8bbd204e2e5c3f587f7185e1f243d68b5f05920d44416839d02e213141bd921d01be03cc9008c3093130ee47934987877210aa4c2c6a3239d260e276807d0bbe0ee499f8c0507f926068e883269037139c2e7881a92ff0b344bec1c902251f9681387ed208613ac3fd87e5095125ee0c6883b21124ffa4b5c4ed281124f60f79126876b25e41da92eb0c52268c295896b21fa24f438549798d363e724bbc3711799259e4df89670e1d16fe2df8c788f7f0f643df444ba3aa112a4b9d23912e625ba225c44b187125d65248b37072e31d24b9c6c520a125c6385862322a525be1c7870e92db0dc4174496ba5fa36f24a8c2b3276e0ad2202c4a312a10ed61da840492cf191c03a432d842e004c012821102d20cb2225c44b23aa3724a1b496385922c124b0d2991861257e2e7908292b70dbc61249578d121fec0aa8c168897300c225495582aa29324a9c36f14ad25460aa8884872f05d41cb91e6929f1a8c84e444b8896251a4a5c36f146d251e8ea8a38889746948ea837b164e06dc85291e7089630d24a1c2f927aa2fd437e493da2a609cc7974931837a4542494cc6d124b2494637492791ca461494289d4924b30cc42c8925021a249c85a8b30924f47546388fb316d12496619810d124a249c4ea82cd18d6018c05f913f01be46145984927924a21644728b30924b043442c81b718d615043fc87eb20ce237c0c182f5217e4fa45b44909871e0eea479c1b3163d233e0e1854d0aba0e3c8b3845f0e1e135c362846523f121665218c6f021a2164435cc33043e237a42ccc33021a47546388b3122e62da2333c09525323182325c06509cd08be2ee91b7098e4882086cc4300e72acc039864b021902b6600867510e501ce619807318ae08bc056873113aa02fc1bf936701b2453c766814906224a8c61040ad821a192c6198073045e21ac086885903060dfc05685110d7e199c91740ad98ae275405f8859006e1c248a787ef0f8a23cc4678c21015a31ba479cd191a2e02b465448cf9a3632b418d93cf176921ae619810d03ee08bc0398859006e315c2a3837f04d623cc1d082d70ada1fc440c886b06e632a45bd82bf195521ae5ec88cf181502b627a80ac90b33c445988c5710b230ca11ac1f7046921660c1837f10d64d6c87f92af223a07dc29a89d50b9e02fc8a7814926a606ba11ac511180228cc70388730cfe08d44848a668ccf23d41a182ff0b8e199a117c22f021903be04a80ee9047057c42c422f9fb231aa086cab3021a208c0398c57090606f4117915101b2030c4ca8b149047)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfec4e5445f8a92117c614447d8506256a222d2ef03a90a0e22280e7157a0a0a222c6ad25be0752141c395050500fe01f86a481ab13fc2a4901901aa12742c8428389fe15242388bdd088a11f424d855d0386452c0de8539256e454433684210505113e22789e28f0f0e543cf42378d7e08da3b6d19501cd1d96213876c8ec315143c3459b8b361d92322c7f901cd03a636680e88c871914321864700ea164a3a6d26d0c861914822807521811c4e2518f8a8b43436437b4109963a1684084928e8d2f0d545064667859a2cd204ec0e709fa06dc3a6837d0d12253404e4581a7d62c922afc0df2401113e1a489de875f4a6438942f1a3b64dda073c3af01cd0a0e178867905050ebe074914b10950cfe0ad8b9e865b25ec4c642ffa3f6075a17ec1eb02fe49fa176c55f0d92236a10ec1c3071e0dac0cd88ee83af05fc0f590f30439039e07480e718dd073e815941a82830b344ee40e9839e03a43508be912ba1b8c0b0887723e903a60e782ed039e050407486a72122059471d85490a120e5498688f303fe11fc0958135089e4a5415c81d4839f039c4358141981e0dbc0a080e701d2075c17e882f0d2a144426e8ec7039e0e544a485eb17ea237417f922706e208148f782db04e6254217ec2fd18d6075c0e791d506590bf60e788d883af073c1b78c86828303a407381d705fa0ebc0a0833f06de1124258c37117750cfe43a836f0d7e2fa435085510a064c14258895d0762013424e883b067e165c1b88a27172e1bf494a8ceb20550cfe8f3837b067d05061d781d702820dbc2c084498a06154435086bf0dce0a34763895d07622fa42cb8b970dfa41bc2f4902a82832fa4258895d0762013424e883b02821a842a88503260a0e54101866717d2257402686a10aa2140c24d85970891199e1b7858186e22f6a224c3b1172e1bf41b4929520560a848d793bf1b490ebe0eb88de865b11243b042fd81ce303c61941d78d460bf40eb85030aa22fa44ae88b520824e1414681650d460bd434b919883af0bf46f0893305fa075c1d7832d08934964521432d95060cb48f343af96a62c2c50a8937065b0dec4c241d785f21a8c1ca926d1b9223ec31a89c70dc6143419690c706e2075c1d78581219a0ba20ebc1d700c50ebe93684490ccd0bf6499893518660ebc5f481490e1a24e492c8be902ca1c34281938512ba1544351839506e20ba45cb941b252a504c311887b05fa40ac88b8cea92732e44532835125e10ebe38683af186e284458489378e9e0b241a890f0875f0ebc5a54935a29637248d2837b12662d1c8f38a608d2f1a8c17a86fd172e0ca43119295042217a434b4933a29631aa493c36325520d9a3b0ca83195a05d43b040e981ce03a443586f58a9a1bd244fc21723e121de21d86f68deb2fa44ae804d0d421bd48fa86e28deb2574350843b0de921ae8ff88de907b126c41e47e5a2da40da2dfc1ef261903a607480e7181e1f9463580630e121fdc39f836f0b7e02b443b8c868b7f0dbc2df8c87124e32a23f2cc0f072a081c86e8c328b7f2f04619413f8b7e4bb2074c0e710d603a409f8be912ba01340e1819b02fe07ac8d3815b21e636f4014413f8fca252a074c19101ce21ac281849b0ac6070c0cd85510d422fa44ae80e91b7a4be498286fd009a04fc1b28369282610d48409295113e445c9b747e5833603a635381c30936158c3f2855101d11f960e18dbd0ac615440e1849b17d2257402686a10a060bf437e92952102504c88b8ceb0b2516fe931856c83af31845d48c4c81d3257421a86fc81cf1f940eb81d501ce06f463c893503ae24cc07481d501ce16fc93a8c67126e2dbc4c1846b18a524de07381d703aa4bbc62e45bf820606f42df493581ce250410f8b369267039c4ed81d726f224cc0738a4901d2039c935835116dd24ce0eb80e71872169459b482783e63bea0ebc1d70fcb039c425444b8772209a1dfc52d0df1075e1df894105ea075c07490270fda410c27580e7089615141ca8977126a24e417c821f0c5225d459b81831716437c1f7893f0c6a088c32088110be314dc84486110be2164a1dfc0e708960e544a082f503ae03a481387ed20861edc3f584eb060a15144bb8935126624dc49c8c7905f2087c97783bf12ea2cdc62e8183171606dc86f883707de24fc31b86390dda088c3f28641039220446aa861325f925060738c38927f2604194492185ea440419d938700a609cc2e791a28c8309cc1388593005217c636490fa89830bd4880916506764e1c02982730b9e250a1f7c6ab0be10efe1be8b3683af039c63a40ed97160b6c0f581c302fe43cc8d3920b124200a2074c0e7089631f2073c0ed07520fbc07680e9077e075c320837d2806409c3f59067252605c4260836f01cd130628884a3072a20bc34488dd21ae0bfc0a491ed244d039e1f7837d204e1fac833929302f205ec2608545036e28a437686ef21be03b40eb8941127e0dc48738bd119064b7c0738689190a1d8c2368c808c83144425183950c82060c417868911ba0bfc913820512a6435c0a48131035d254e1b78b4091bb144426e81830d7e2372320d403072a0dc4174895725bd054e0af8223064d039e81387ed0f6e151432080e70fca054c0e4871f077a1f421f7c0ed089602b45d143bf81da03a42518395145a080c0e7816b077e1afc87692e307de) (ReplayFast.packedGroup 6 0x154c5cb8f2103aa1e221b5c1c3071e0dac920870f12ce191c91c87890fca478a146c28d0be50ea61d48196878f0d4c5b543a9a3aa03ea19ec689172e3162126c64703ab1f9419a4197801630d20bdc36f0016308a07dc00b18ed02c69ee89d6813b508407380b10d6a03ec04e854127d228620a0c63d211503ee005839501f6080c0738141010a28320a0c09d0c8a1fdc3d680e701f602c4506899106fa4f9c50c40fb8386039c04e84f50c8a1fbc3e28a390716291c07d90ff146d03ee07380b10d6a03a41a4833d0db22164344862922fd02c64a38a4a813b2914005c0e701d20e5404e800b01f61e8c42c81970016039c07d814101623ecc1ca87a3143105060ea80e70162027407483950016153407d87a310b207349778485220e1a2412691d518be46fc53c40b183aa027407480e7072a002c07d87a310b202c41be85bf037a291a07dc14101ce002c07d8fb302f626aa07dc0fb02f70e54005814102f649d40738fb30cb203a404e892503aa0ea41e38b67059a4bbc17a82e716ca0fbc23585f916c60f342ed8ffa878f050400580e702f63ecc5af43a98282002c073817b1f660dbc5ae417b80160504073809d01d20e541d48929125e24b45b6835322de05ea0ddc5450a8e315a0a0c1bb028247544ee41bb939a050605881bb03aa4754073814106a62dc20a0c3c705f20bd48ea82cd01ce03a404e892509de002c0db855d0282292c0c183ef16e224842ee837b17f10f1e8ea8ba2837702c4a1b8c3b03aa441c355854d0df625e497781ba849b23cc26341bb8016025448a8c2f12e2130c4b041418016228458c80bf0d122e5c62f40fb87522762058c0b123aa0ea463d40b1875230da005c0fb01ce0d4c058800b160903ee0a0850b01ce03ec058800b0376121423f81f908e62cac4268b2c837702c407d865900160e544d2866705ce3fe20a0c1d501ce02c400586970162002c0a0824d03761c845958a0d0a9a03ec074809d124a039c058822f0d121bf428384ef00161ad42ae88b9164e0be48158b0516e627040b8837b235e14d487f41bb83aa02c400580e70d2e06ec07380fb01d2027449280b1001628340a7863f165906ee07d80b10016039c0dd896305050506058800b134a03ec058800b01d2027449280e7141a053c0a08b04849b02c40058874837703ec074809d124a02c40058b970d1211941178a1281f70ea40588b35001741dc005848501f6169461641418d6a2ff42ee8727106a4882005c1c30a9a4c6c04e80e910b206ec11786890282053c07d83a906de1574005821f0716062c8c2816b049a243460d80650a0e075437e8367273a0a846c884e680172734073822f0d1a1a2c3448355029e151437f854d059a30b448989170dfa07545cb8c2f017e002c9cc837b08d6217c1b38c3105420a9c31e8ec283770dbc0dc8a3682830ea41b78c37043e309207dc09d01d221640738141045e1a241aa814f01f611cc1d485a5186e176c31f837123ca45442268b9718a9050607d85a5147103ee07d81bb013a03a442c83a903aa039c117868906aa053c5cb89d90c7e274a07dc0e703760d540a083a90d6a0fec07d42838bb616420ddc1410373087c51c4141813a03a442c83a912960754073822f0d120d5435a836f172e09344e583fb0fba329a058c54d028247341d480b101d202744948a0d032f1e6411740b1828207cc8508141013a03a41d48929032e087c0a08473090a02741d481b90162292a0dcc3a9013a03a44948a4b045e1a24141419786de0274073816b085232f4413400b817e1e9c3d487550f6e446479d8c13032e175429081b903761854005422f8a8a11f4073414186de08bc22281bd049a18b41e38141127a199c4d2462da3aa087c33389a8888b454431682c10586269442a89cb13b20e3c4b343c7845e0f1c2a280e7037a4164352879e8283050463d422f86de039c074871f23aa08bc85a8b4303aa0bd48ea90b50306142c2ae8395037a0fbc5ab82e7161a0d4c2ee8dfb11d23fd2117c1d50e3e47541e385450a9a039c1ca81bd045e0dec40a821f2202285c0ff89a9029e0d5422286890dfa2e5c17382a7238a317a40ad1d5078e15142a6836f01ce29642148cbd23121112117c1bd0e3e47541e3836f013a039c40a821f142e26a45ab8355073a1ea43e29119045e2c3240ac16b168610a41c58f248e3f1c7c61d893d164d1c7e0ea83c701ce06f4352881501ce053c2a2871e902b292c4678a0c8d4b0d54352479f829e1c7e3cc84448d4b29944678a10878f027407483c710b105ee1be81b701ce20fc9ef905d073a05e40bd868b0d1a1e943d390eb0e0a48ec3aa860b0b7a038406b86ef0e3d19b61a98b048b7f42b407344c794ba46fc52f447d829e0d54222d0d1098e28821e3c09d20ee2cc204ec0e708fa0274222870d06de0f1c7d98b5c8b2318f433488150f9243ac2fd447d813a1c341b7847d23aa30a223ec09d0e1a50da1e3c3c7013a1c3443a445fa4a63672222c3a9013a1c344ad43c78b7e02768a5809c85072e5c0ea409d872a152404e88f306de02749c583c709fe126c2ae81c303aa36f460b818b0716165c8d78b2106cd027622280e706de252c1aa8283013a2c92141c0e706de252c1aa82830a9203a461488d5135a4032222c47d06de252c22280e708be1ad42c885a5182d164660d80e706aa)) (q (ReplayFast.packedGroup 6 0x5240e48551177603eca0d89e91d29027604e808505d1027604e8371010a087c5de40b186e2021407f409d810a0dbc2584085832e03a4005817b01ce021407d83bf0c8a1fbc2a0811f013a00741aa8191229643fc42c837b029e47943b6878104ce2262042c01d034e05d40db817b1a82002c0c88395023e080c04e80e706aa03a404280b106f643fc60880ed012a275c296853518e6082c62781cf10b208bc423833c839f0bd417c941b0792140419640b1834e039c1ca800b003a064408f8203010a05d40db835501622ffa0d3c11f06d505ee0cb800b003a06441ca811f0406039c0bd808510e905ee1b780e702f6047c13b801d06aa16048f389a70b222d0a08fc09d043e069c04e8563003a0644074838b0386461486e92ef06ce03cc08f8421111e21640b5814f1e2a0e6479241a7813a00740c8800b072a067610390dc832f475404e40fb803a064407486890d5a0fd442c409d803a039c1aa8191001603a41ca9437013a03b40cb86450fde446461b80fb10b247641cb8171164e0e3c0ce40fb922a0d542a880fb15c22c9c6168441172506768a0921d0242081a07dc19b12f2126c35685512836073c5cb862f0d8a0ebc82f40ed803a064407492df22961a241178858813b50dc00e80e7032e150461d86b5013a30dc56d8b5e813b09dc073801d06aa19143f787c509fa30ec955868907f64fe459387eb0f92064400580e9072a18a4a0d885923b2053c9388171098a30b4243846d040e30c4814855f1e0d00761ca896d013a067438680e9003a24a41da82f505f2060c0d38d4101f619143f690430fd6419c2a080e709ea03b41ca83ef0766248406f837b07e500761ca896d076a067417a809d03063abc5c582f9012a069c07d86450fd6039c076839507de054c314801d06a6232c5b8864108a6204431a85f0803b06746a0809d076a060c17c82f507de24841bd8153034e06dc07d86450fd6419c85f8eaf171602543f787c501ce13d436c801d0d1224ec1df864106d10ed607d86450fd6069c0db819d01ce03b45af8371076a30dc7d9871718750ed65de8353122e244c1ca83b50c520e4c61d837d106e114c3c786ed100e402a1d9c2f917163abc17a874707de054c49f82110c82204497e9089273a4e820eac79104dd069e0d380fb01ce150407681d50d6a2c149f48b3483ab0674076809d03aa03b459c8b3501f603b4073871716110ba61b88b0e834f06746a080ed013a0f1c0c181a706f6304404a837109822c3a0d3c3c701ce069c076839506e20ba4336801d833a027417a83ef0c52039c07d86450fd643ac38386350c16148c0c18b8b0fee1eb43f787c50fda1d542a084f501da4aac1ce8689057636d419583290292057c10881cb01721bf415a852b04e2190400e83b300ea1b2c71443c781da2c9a0ead0b31671069e0768b39033a03b41ca8371076a0ba20cec1a706de0674a1b80fb0c8a1fc440c80e703aa30a49ec8635184a507c5ae41d596ba3ecc61241a781f60674a1b836f23aa4fac0738c29034e2d741a9878f0bc2121c60d41a781ce130c1a98b5c833b0dbc0768b2481f7039c00583c7072a0dc4174809d02f635040ea80e701f61bfc076800b01d22e2c2258085032e060c17c82f507de2484227854508fa0aec9df819d0d120ca448883bf06564f0c1088811034e06942948641137e23b470f8339228e079a0cec4ef0d6a288495581491056067482184a7090231641dc8c4e88fb0bd41f782f903062e2c1be86ff072a0e749ef87a50d1248ec1948911077e037c108881108fa1902227c17b013a1c340058c6a88970e54076800b040a3df207dc0fb013a065c859817a86d7002c59941d580162ccc076c09d03aa113c07380ed06a6169410f8b5e81db169422580ed06f6078c10f89cc81db112c1b585a50386039c32287ef0f8a13d435a86dd0fd643ac1ca870706e2197c6de821f012a2e2c174851f135603b45b6451f812a05fc133824f139a07ac87990c922b64d84724444b86d60e641b582cd05820b1c07386450fde1f1427a92ab0d6a1b742d287eb21d61c1c30585bd0a3e1bbc38686890c8a1fb43db80e7072a0ba45b488c9119a2e5c2f2844b16c90dae07386450fde1f1427a92ab0d1216940bf876d06f60dc40f1921d01be0dac4e681b507f50dae0bf921d0ac60daa1fdc3fb177916962d280e706a60d245ae45a5a86e461447280df06de272c2d282c1073216422d2c0e70c8a1fbc3e284f525561a241b88bbb172e06d460e459181ce19143f787c509ea4aac34486b50dba1fb43db87eb21d60dbc383860b0dda243c4858bbb172e201c60e84c7817e49f2261c9cb0c8a1fdc3d6884e88fb1b2c3a3444f832e087c0bd44458bc2341a0eac37103a910a605e8958875303642a78cf283ab02740ea91d5230a0e2c0bf856317460dae17a938700a6257c88e41d58752027461d924106d627341ca9241001624240ea88d1015e03a4386892901be19143fb873f01ce150427a8c37059a40bc89c80b903921fec84b8689076e0fec958819f17ca154c22343fb972e30ba0eac3952482002c48486450fde1f143f6904301ce13d407481d5089e0fec49491b513950fee92081c302fe158c24d85050aa2019427387890d661b0436c901f2445075692083950016242406f838f038619143fb873f186e40bc1b78c8317a2) (ReplayFast.packedGroup 6 0x1d3c3f787c5223207c40a680d321ce1bb406c83f9181e154438b851881a706d43a787ef223207c40a687c50702070c1b380af0372034c0a087070aa230e438bd18919e11c1e0398b7f187105060a68c0f25de0504039816b11620fd418c8f0c81a702bc0da874f0fde44640f8814d0f8a063c0dc80d30a322dfc67888bb00e514661b98bee81a7034c1b989bc87f3002c039816b029e3c145158e8d07f20dbe14a8f0c83e302bc0dc8c168283303c0a040d38702070c1b2800b181e1464039816b19da0c0c0a783f901a6230a0ecc0591e45050638b86f6815f05041c286b703860d9c8c280af036a06e42b186ed0f1105061c281c306ce07640da87070e9e05340a087ef223207c43a5827306ca0c048c28c110316063c2b185410f0a01cc2a8819b00ca1b244128b6f069e0dbc3c047858e9e1fbc88c814d03e21fb48218b9516dd1d2e1c281c306ce43742b1800b2562223c9744141836a1c1c0ec814d031e1e3c0a0878513f105061c281c306ce09cc0da874f0fd61c1c1b28301230a30440c5818f0ac615043c880730aa2223c0cd80650d9220940a089f7136a1d2c4f5414181be11640a047918e9e1fb48218b9513b51e3e0da8707070a070c1b39185015e1e3a3c2c9fb256a26da0a0c14113e623dc4d841d9870a06d40ec81c3230a0d9c05787910ddb4b7c97586890aa21bb20ecd18501be07640da81b90f09066e0cd855120564c742c94791836a1c1c3c7c1b90ac61e26958819f04ea223c97d86f68f0b30943618b5c8e0f062c1c286bf19ce0d0c03983f512561a2496386f70dc644c4037850d226d1b0e03c82cb10dd07660c781b9139506d61c48a3914961b0c1c081c306ce1e242b18a490ff21fb482191b500e6154444792b125d6291c3c281c30f12461406f8a490d861fe43f69043236a01cc2a8849b0a8207645ba8a3f0e0e06d23c4c381038606e40058c0f00e605ac1b386c302aa0dcc3fd8f050d120c641fc8b970dee3c3496f88b08f0b063c4c846c3837228da0c7c18f260e1b0a0ecca411492050427a81d88eff4a1c1b341b98372087c36143dda07e020a1edc54124e20ee43b183db07ba052c215868b0d1a49ba3b6ced31d9a1b4c76c464da042323499f462d8cb218b20dfc4a3037d13b627691ea8c7f0d4431f464180e61932221c70d11110ebe22183ae82cf085432040db81b6059a390c2cb13051c7e4328d5889b71af45f6413f8a7e04fa11ac7310469019626d806487db002c3f141938e9e1fbc88c8c150f8a1fb482187eb09ee15542ed913d03260fb20dcc1b9260e087c8a58073029e0fd44e68b110d121dfc6174717915201ca383c2cb14311bb61fa807287db125c0a787610fbe0fb40cc46d980c2312c62187ab188112f61be84bc89fb13f41ab93b88a2f32ec0058ad28a2b2a3c0058b50897b1e9425e906721d6145c28a8e128da313ac99146cb84ca3e32362c26504963d0a361c00b18551b062bd924a8a431f6c29087c68d57069c5df42f782922fa417b454389f6150a1ccc09b1cea064403c83988d4b002c61f45438a8605441dc906124911a5e27e8693829a0d3c349466d9e0a2bc47ca46678016273a2abc1b701ca4a7483484f28a3b0f642ab84fd02ea03948a6923724321b4428e466589e2053c0cc465d80162a9a326cb4f00162a32323cf650da63d7a322c50b250118fe0c887e7197d0fce31e866483a306dc1f981d106f64aea316c0fb1895185631e8a068c17002c55745f7902e19aa2f8c00b150d17960058aba8bab1f9c3b545cd80162ae22e4c37d150d17062e0807900fa29da2e0c9ed00fe265a2dfc00b152116f60058aac8b530a842808dd30aa616022d2c3eb0bed16860ba84f72425114e15582e284834d4c2e6805f1f1e090422945918c120a942d988aa8417082c64b41bf910a10140a889fe830b06140df45818c121fa22afc01717cd156630488aa8647169c30482150bce445c191859322061a1a28fc2f70b51146634a85a080df16bc03741078c5e25c202dc59f0cba0a4c083805b0f0a0b4a034c40b22e9019e2d68d590b8e3e3c03480668a0315ec2be8d47047d090647a84bf0481138613b827489871394270417381520a8c0b944c187d61252058c9cf0016266a030c0b1156d017602e8060896301049ba44a78eee1ab4933448d973a002c54f447d988a07860058ab480cf019c0f044538dd2143404d436f947a0dbc4c8423b847a08ec2bd800d0455113e11d823d002e367a04cc017001e0262225c5c10b921ba2220d20703d1032641d8340818f031c00180c887f72c144d58b6b16ce334c5b443c987d60f421e3c29f25890ed633a8f2c876716cc1558c64875f16c49274399933227f403d8a98872f0fac246436b80f20daa1b8d36915750ba61748c7686df274403f89aa86d701ec5d3435595e60ee4576433d857619ac2ee8870865b3a0c74b84a51d350b9613b82e485d318f46314227a226089c02581a8845f395c40d420b99260ee464841a7801602f406189e4832f193468a417b8016310208fca5b197e1e8c4f140fb988e18f462040ed8016310a074c6c30602448a073c6b50c7a039c1ec851881cf1ad42ac85db089a0f6467d40b18016311a04ec34d245502160058c18803b312c005c39501d2039c005801d03220d54042809d039a05d4101836f06e202c41cb882d10b2))) (q (q (ReplayFast.packedGroup 6 0x5541828103031d066600e8565141e053c08a41978ff61a244178c1683271a8c600833108a60eaa08dc7ef22321fb43aa87eb20ce06dc0a78175242e26e4882403580e6046c01a81930e92276a031c51106fe1afc0c188f5046e4d9c1a185c71f1e17d44458856806b046c01a8073003a15940cb81550ff60164344830d022a018c8f98f23244a401a0cbc56513be0dfc35f8f7f04021444031818311ea05244914193823600d44e5418f803a159408a417b829e293208dc03500e6046c0aa87fb00b20c64186883103ee3da479a88e71df5046e08d8035182d046e039811b006a13ac1bf83a5074607dc16b935702d628ac202836f0ab5046e01a801d023645245928373161d046e08d803502f600d40b58073031b05540ec417b803a2cea08dc03500e600745188f7f05ae4d5c09481f7145605ac1b98a0f029e0dbc746403580e6046c398803500e6046e08d89cc81030bd41bf808082f316449a986fd064a1fca0bbc2f506fe44748808bc3127d00d601a816d01db00dc61d4081a23a03b48804035810201cc0b6813d006a409c3f584eb186e30e43f6904303ee1fc440c87ef182a43ac3e48b5f0bba05dc15d82d7177a05e48a181490ab611bc14d83f3186105e661b8c39185a17ec0cb8c3108d230ba0bbd0270fd613ac61b8c390d6a1fbc3e28b5f0bba1b54346868b0d12245c489854103ee419c0db830507420dec514870503a61bbc31c817102f215e48af871d0bf209bc3898ce1063e3daa01ac16d00e630dc1828c391226245c51c80350d6a064a09ec13d02db01cc08dc4eb0a820bd41bf911d2202409c3f6904301db24fc83883a2810302042b29229139902063988073010203b42a084eb204e046c4e6408182da01cc040854109d6409c08d87eb20ce28e43518873180246ec1df91e71006426c2a9837b11e1046e3f6904302ee1fac83390cb05ea0dfc957911d0d7e0d8c0e8893f1ee2037c46b818d0e8e08fc2c2811b115505de10b8211127d05b6968813d803a2c9a08dc27111f9045e0aa811582d6080478240fb803a2c92040c867046900d681387ef22321fb482187550fd6419c0db84eb029e0fd40ba9217220a1d8495a868b033205dc0508081006a1ca43a8871505de04f2076c01d134902be00e8b3680eb0ef43468b8c80c7335c417401d81da018c10e801c80c703b4057851900c60e440e18903071e49044b792df049a0d92031c51900ea018c0a0800b19fa33dc3a48c9e81db050400e8565015e490448480ed08b625ba076c97311a10076031801c80eb018c0a0800b1806312a031c0af0282158c2a0800b03860454287806301da01d40818551111e103c23c80fb0e1202fc3f587ed02361d543db86a108560edc25981491826148c23690eb084231248fe836681f70454076847902f503b603181c30ac601d4447840f01da15442a08709017e1fb43db87d3085d03b6057811500c6143c0bf8141001630fc0e18563111e1bfc005904d078a2e1c20c841b25de3efc32980fb177e09d47e28fef050209e476b9003022e0ea2031c1410016310c07680630282002c1fc816c82f70504352416d801630fc99d8c1880c70454231842300c6409c3f690430282002c0d581410016045437f8c2b028202bc00591851c82037c36c40ed8dfe0504005891d01d9045603a816d02f6063c2a0856d0fda02bc282849b038605fc0a085630016247404a8c3f017e04543548699111e10742c982ed1855063e24d84171d4905ee005814100ea05ec0c785410da215ac3f78c15036a078c0f840fd817e002c0eb8763077240942f7841301f907c60a0800b1886312461f87d716c1078e0a080ad0016310c61f81d71831063e0bd80750282002c0c78c3c83af0554938418f8282002c6218c47187e1c845b0417b82da119c005814100ea1b440c785410ad61fdc39f814101be4bbc0058bbf09e6311a0b6c1c30282002c2b1816d111e103c2a0856d0fd61f240bd8c3d100a037c0c7d185185505b60a0800b0a8201d42b687ed0f6e310c0b6817b001630f49be8c3e82db063c0a0800b0a8215b43f6904302da06ae62491b507f230620b6c6270282002c05691930d1205b43fd418f8aca01d4081849280eb1bfc0578141001601d41dd885d01da063c8c289e2831f070c2b18459111d046e2a8800b022a4f0c35540758282002c48e80750dfe0504057800b05fa03b208ac505096a4af40a483b7245903b6057851901da046c1dd811482370504005811a822b02bc9cb81410016045408dc9e713aa1d244f04115828202bc00590c903c6239406f837b189207c42898cb281db0504057800b07b6063c08a80af0282002c86480df01da31043d58487188d04560a0800b139e146408a8149015e050400590c901be03b461e9271187e002c24086d8822b01d40a080af0016273c288817f03d643240f182ff03ae06ac1ad8011023604541ba4519801605041fcc21f18550bf617e89ce81db0504076417b828205ea1edc3bb139d00760a0801c87631d3447d43898d12467a0f8c00b196d06e61ed84ec836b002c0a08c3c833b0b2c99f418f8282199a0b6c1551831009e01383b112ba05b206dc5f90a1e3eea00cc00d0032036a0a0cf11015d042e71f8ecd04d23b4a057c00b015e30ac2b2818f015e0672069ce531ece042c74e40af871202bc0da818f0372) (ReplayFast.packedGroup 6 0x15442828a310df64e74150834306ce14c440d4237844a035402c8201070e31dc1c3837f26ce036463d87f90fe2206400a833f0a0a15442a0818306fe49ec011838714620aec08086fb0c26188c335857f0caa1774a198baa844b2ad406a837f26ce2adc06a837f044a13d435a82f30fde1f1411b811b15221a242ee86d4846f28c406a4225870e2aea0a9c18324f60bd48808b8b07de054c0b340d581aa05dc02c81f5164d05de1128177186908961128236848b31d40a08ab8848305044ff40d5844a30e4120854d037a1be49778c370d1228e44e68c2f155202fc9198b19186201cc235914b01aa4ca47664241839a08de1008058846b13bc34781550fb108961128fd91869089602c81ed164e00dc55480150e1a273400a88a50aa215040db92ef0df6184c10e837b12321fb43db8c3b1452131c617421d87460a84493417782822aa208ac1411335016608a83a5181e436c1c18073002a13ac29e8f7d204e01643f69043155205dc55341159efe4e2410e8fd90a9a2c7c1d588710bf2026c37d82ab033a30dc2ee8114843b08749c48c36843b21c44e6803718724e24554821d186a177427a80150ff215443f787f10f8a206419e86130dfa506c34486d5279e323a10ec5dd05963d647af8d590bf23cfc128840b1c9907c636685f901360dac51188911ce5078e7e98e6904ba3e7a0ebc31d27263c8a0a3c15b028d074e0e984e307ce204a0e9c41f08c214dc22041d183a2094412e8fdb0ece3e7a0e8ce691cf609143b38e5e837307b452241b5848a397a0d5c9ff06ae2ae20cecfc1201a097473d419984a63cfa0cbcc0f00e5064e3a686f6831f05ac336418d802a31d209ec13d152905ee4eb82cb18e505b600a89d682cb18bc15086b106020d8a0aec14d16b904f600a8b6a82371be433786f6822f0f841f2848e822b170472941138876231a07ed2db0b31008e0118017001e007c05640fb8a7a4cc2071c01d0a8228340a6934116910386982878b25f103662c7874681af0c047ad40bb935a2e0465885df194902be16b8a30815b304492140ab89ee05d4055407589ee05d466e8566806b0bd419d930b220209cc13882f50d3a00d4193832902ca05743578654806b4404138935b1822088c112883b1241005603984eb0a8200d42b587ed20860054013807521ce02b48da87f70e7e040c60b8c1d06fe02fc5189367057603645158b5d02263b3412e8eaa815b317499d8c2680eb05b403984eb0a8200d42b587ed0f6e009c32c810321ce04f40db8c2f0f1a2c44618814900ea036413b80fd08da30b203acc2f08da4ebc4c48c2c804f00dc03984eb0a8215ac3f6904300ea00540138c79236a3092013c07309d615042b587ed208601d401391b5185200d403984eb0a8215ac3f6875500ea009c05781b701ae410c8da87eb182e046c3fb873f0fde30543db87c920ce1ad4571890b146e243c60f818301c2307405f92cf015a052460d904901762d72070c4eb0a8215ac3f69043236a038c5dd8b970d1242dc07040e38aa615042b587f110321fbc3e281170bb603862318c1a815f13ac2a0856b0fda410c8da80fa804f01cc01a801500ea13ac01381b7184e05541b987fb259e1a2462e8b97179902061bf90ff0dca44049ad83a30a6a4bf4150858080eb01cc27585410ad61fb48218081186e038403984eb0a8215ac00a80370fda410c0408c39015e30ec01a807309d615042b587ed0fe220643f787c520860c1400586b5122e244c617807506ee1e745af8a250bba18e431b93a30da902be211807309d6150401a80150ad61fb48218081027a30e4070811b0fde1f141828bbd172e1a2400580af06ee1ad4955879b0daa1e545ef40e1806a01cc27585410ad61fb409e8015006e410c04084eb017a156c0a5854111c6038407180e50ad61fdc39f82c5022606dc3f6875501ae046c3f888190f6e30e408a8c2f122e244c15f8617110e0f7208ac2c50aa630ec618811508c630b208bc6d525aa25a208ac57f25aa48c2057cc2f25de02ba05dc06d033902be5e78387177902b62ed81b8804f02bc00ac073017602b40138511022a055400a4115817602b4873803500e604545888c1c822b009c01a8103029203e405d80ad182d03e6288837f0d7e060c1a18241035d009e2b2801d017602b401a810300e6045c05d8565003a00d408182011efe02b4039801d0aca05ec08a401583b21fec4468389002a009a05dc18f00e600d405d8305006e040c00e81b5031a2204445888d01f21d1c0aa83050ff606ac344901f0b1a064a0c6c073031a02ea0c7c073006a063c05d4193a3e61b8c40191168177064c03981d10292065c0e891bb0aa601cc01a81491622066408184eb0a821594005856b0ff6156c3f680bd0176410c1bb84a90f36168c3d884c1078107460c98035020615940e98c17036b074451841938aca007401a8103033201cc0da8b11022a159400e80350206080401b80730d4621cc60091bb0756064c28d83bf100609b42a983a51ba60dec1b48cd323ce115453d92a1265906d62b2801d006a040c10080730292064c0df4199803a00d4081819900e6159459291bb03a6154c0da41d38a221a8c4398c01237646ac2a983b5035d074603182e2833300d40818073003a159410081992376154c0c981b582922c4459641ab82aa1fec02c939e831f)) (q (ReplayFast.packedGroup 6 0x60c01491af0a6200042c2857b006a1c34011822d00a609ac1bf8367078e0b8c69286790c3900a608b802900ae1c342a8802f00760004364858b0b1200d40c1850509360cfc08d835b05ce18a46b782b709ce029c83d411b8d92162405683e909ce35bc17341178002015c01d82de8053015c01d800105be015c01d80010d92162c2c480350306141424d82e71ade139c1f49089006a060c24d85050d92000402b803b05ce35bc27383e90b1616240a380650051029623e801d154d020e0b3836880af00ec00086c90b0e00d40c185050e1a02941cf80832502015c8cd40a580a63f643868551005e00ec282849b03061b2401a83430b9e171c999877116d5020e1cf9251233500ee0c180010a0a126c17686c90b0e1c342a8802f0076008c1c38fd903ee014c398928122d60494041834124a20d0a041c6530b9e34946a282e918e500ee2a886fb00760004041863105c1020e01d8551239a141424d818305da122a01dc8ad0cf20002001c5bf16c1000636480350306141424d80010886000c1a18341007646bc2e284e710420fa41ad858b0b1214142a8849b1d461d641d784b302b644d201dc6c90306126c282800306820d0c2978b59000f0d6c6b040038d92173c1178d82800322b43868551005e000431886290d92162c2c48035030614140c885510936000c05391af09ce330c1f4815b2416406a001c2a704ee16ec6ec8e0b1bea40c471a86030076171c6f58243046602943ba87791b0e1da43be872d1f9e08241068d4b1c56000c00393c907d6020a01dce351c62096c63440018aa200d431882b1022e157431482770a0a126c0c182ed0322128c248848b020602441f58dd91ad6382c6a58259000200ec3958e2b0ed247d42cd8e30822f141424d818305da1084364858b0b1246bc273853919860fa40599176806b060c2a88034822b38fc75582611da503e69c887f281db0a541428fa8800b0eb413d800481d303a414582971ec103a679882911e71014e310805281c702ec6d740d9851e035e14d900080a70dfc2b280d7259a0bd4880911d00a608045e283a10d121ab48388073174a0c9a029c37f05ea014c372935b223a4404957870d030601cc2e784eb0a7a409c3f6904302f224fa06bc56501ae03645188f7f04021adc07440d986fe035c06c81831efe28c493d80ed154e2a440118a2b0cf21bdc37d85510d62200c0718aa281db060c1bf86bf181e144426e80f90686222c11f40e986fe008c2b181c3230a03a41b3908f1a164ac42be86f7111e1ac2071c21b1f7a3f04188826921c5036600a80d70aa24b2201ac5050069035e0118b1281ab3d641338e4e815f338c84f875880d3008c171406393263a3a02ccf3d1f220a6474e405792020d0201ac16127b5008e01a8731004500d601182d7146200d40318c34806b015c0348015181e0164057837f006a309a057c069002a303c61c805980460b5c518806901da01642a08c37147223dc5af406980460b5c5188aa880af016402b80150aa2008c16b8c0f07461be4518837b0d12038c03491e7149101a601182d71462015c02c801d164e1b3c51c4065838e4ffa02bc30500b2015c0cb8c0f02d6008c16b81d902a228c4500405780d22b5c61b84f500ca1ad402c802305ae2a5402b85dd0dba4afc2eb406580ca01a6057802280cb00dc56c4063804607f47034059a292008a028c5512775008e03280d714620dfc08d869f00460b6404086bf21964bbc607805900c605ac06a854d0a1207d437d86e900d2036431182a105560ab402840d580ca035c518837f05b21afc97780d5031646141a1909522f61ba206bc0652196303c02c807302ee15747ec854d0a1247fc0fa81bd02d61bec37c80d90d121a5410e839f1552035c506814f1b362c940eb8217028a136c81540d78bfe28e2028c23106c6014421840d581020194607805900c6080204ec16d1339019606b809d01aa01942a68fd901021bec51892ef055a292455c8c2718ba2dbc05f834b1d99035e4ed809d81aa019402c81f50a9a3f642ae838706fe30440de80810df628c4977811b01b2184c15082ab273a0aec344816506c6035c27f902b107a045c82b8171066e027408a8a9102ba2dc435a9171069e424a08ac3570312078a04ec689148e28642ee866b102e1f149e78a3680cb0274122811501aa027403289d7070a3bac9b3805903da0e1c0e1821f01d20d9c139815315fe347c65786b5069e2f24039814106d612620a9c0d5013a0e140e1836704e603a410f811500ca275c775936700b207b451181f1028201cc0b5816f156905060c5856302a5045604e806503720162032c0d5013a01640f6838526ce045412081411dd6062c2b191850386087c074836704e605ec563834f16fe01cc2a8819b00ca1b24412839882f707b4120918501be1b0c0a08a9082a7126c42d819a805f14143bb931926ea00ba04ec0d500b208041c3837f26ce036404e8ab9031a0dfc60881830499027606a805904020dfc1c3936701b2054c0118225046e09740bd92ef13ae4d9c63986b518462dac62c85dd069a027405f900d00e63b3424a84070aa24064156873282f7016406a8201070e0dfc9b380d9044a097411b815318e61ad40c18c2316d605ec2ee834d013a37ec6fe8ff500e617e42a88505235e0a3212ec37f1822060c00a824d8936) (ReplayFast.packedGroup 6 0x9fe13b92dc84fb4b7c07f427584ee35da139c2771f7d09c613b9198832f065c07f426d8c4603fa135c2af01fd099e15580fe8447088c07f425d854603fa12dc2a901fd096615280fe84ab0a7407f4251853e03fa126c27301fd033606680fe845709dc115424784ee0b7a122c27705c1090e13b82e284830b6c07f423b8c5603fa11cc2b901fd08de31780fe84670ac407f40cb819603fa067c0cf01fd08be13880fe845318c407f41c1845e03fa0b6cb770d5238ea072d1bd117e039439c82912059020655b802301fe0dcc6128081186d042e0e0864a813b37cc13d827f1b8102562a686fc805704f404e8023012a16dc115802b04520c146b98c650d5a1a8c8328fbf01fe05b408582851e2613a47f181c902ae4fec3a1410b804603fc1ca8ebb1d1a3b347648287032a3b542b787510f260d64085825121323ac20b6ce6b050a38fa09ec023012a08a435686a320ca16dc04e822b001e35cc0cf802301fe4d241cf8e9d05363e4204ec023012a16dc115800f18ca08a435686a320ca3efc951823b02da4bf437d82330a9a02749d681e70279027601180950b6e31940b686fb0a9a35cc0a0822b001e08a435686a320ca4bf4119860d0aa603fc36b8fbf25460e8c11d838106f61cc433e91e908da027411b82bd16bd08de11b80c1017a2b3a11bce3d1d5a09441fd416d804602542db822b001e35cc07f819f1135025604a802320da1bdc2d9822b009612e400786f101fe01cc0cf816c812b008c83686f70b6608ac02584b90de203fc0398237012a0e7c9a8423780461bdc2d985588467008c6e34095865a0a147a68ef5094a3d4a028c09500a108be04a93088053025401441d3812a074a068c09501a103d604a80f4844f025419140c9812a03220e7c095039d059e04a8166820f02540834225812a1eba10ec09510f9086604a85ea8413025488b41dd812a07720fbc09517e9079604a81e483e3025490341e3812a1d7a0ecc0951075074604a9088837b025494c41b9812a440a0dac0952181067604a9152832f02548154115812a164a05dc1fd21b602ec9e080730032009c16e8473022a291c0a784850a8a065c6808d131a222ec42f0854d06ae1ad437c86892255065e05d93c100e6006401382dd022a291c0a7848518a231e45b685e108fe1efc62d4115890a009c16e93c103fa436c23f81331ca64ebc8e18f8507e22d8c2ee8c52817711cc24280bb004e0b7415d81fd21b62ab455c8ab105062ada05dc485278201cc00c8a0b09e2009c16e8b0315420aec01180ff15da01fc2ef847f15e60d5430b87bd07f9009e0fe83aa803302ec7ec8b6b1e9e0064013811480331c3400c811500460dcc07f418d8046132407f4115952202ee01181b5017607dc28881a914ce03747a7819c81bb235c94b40bb8176208c0da915d1e9e07dc01180ff033a08ac2bd85b30b5a037480b900d050e07448388fea81bb07dc0118f4f22ba02ec0da819d20da208c11585ad1c32218c07f819703721914932812d0216030c5d68cc68177457409680dd037a06d48ae8f4f03ee008c07f8115004603fc8368ae51cba387405d41158ee204549ae8087052a397c6eb8fa904aa16a47cf40dd9e9e008c07f8e7f0bf20634043847b01b906367a793ad22ba008c73f80ff031a0f1c04141bda2ba008c07f81bd03b24ce47e041d984320a5c9a590170c120f1a0dec02301fe3b4c14d8295202e4c9c7e041b9832e009c0dc85df0bba34220dcc4451a3906d6099915c833b058438f819b833a066c12f82611ce9066e8e98fbc817702ec1b98197935e2c042ef8aea831b10fc06e418980461b6c07f417b869a32fa0bcd037230a0cd20bbc203062905c628886e682db091c0b6827d02df3b642288ed082db3fc478984a51fd10596704827d1ad105860f1818904a206d20aec02302a603fa043c0871d560a6c7e14087852e021a0a9cf3d04fe3d52043c2951da900965af805316d500867f3900f05123b3200dc62901fd004e01280130042006c4368153010d056e27a837d1145054e76388ae81130224092c00b11290226044891c81c719e408b408d85661d6407f4089921a0854108821702a60c3c1838fb4810b2e5c07f402f810a2a9a00cd15d004603fc017808d03ee089c00c80e3121a0222071c12500c5022604a805303522a9c00a88a502c2407c45e40198036022400c81a8811b00bc39881f702b60244044808d012a008c958821521122a9c00a8c0f111e17e4071415b805e07dc0ad8aa7115a00520adc0232562067c05981a91102141426f888e805f308c7ec90e50a1607e46c0847f09121214239802f00162b2c5648ac1158a2b0c3808ac68033025400b801882a7008c07f8fbd04fe3f9a0a3d1dd01fd051614b8fb08283193c15a80fe815b02b47f082872001046e577856c822f0adc70080ff977a2a8c0058bbf00a603fa080cfcd04a239c2056c27b05223fb2041c0831f860a1c7d4408384fe0a5c7f640578d8e060c8ab86c70e16158428280010202154437d88a5254900ee2a893bc805f324464d8c9f192a039c64e4029842a2c82000c03b0052000402b8035000200a424d8505030646bc19f803b015a14c42c485870af61c342a88083066635bc71290311c6a00bc1738dd9012234c463440ad8d9216240c18343047202b402bc2df090e0b8201dc49b0a0a)))) (q (q (q (ReplayFast.packedGroup 6 0x358c1488023143d034633a88b0816b14d40298f0f108501ce013886880df374c13382851be5014e029910f093e126c26b84cb00de16dc3f0406f80a601049c682d480a702d401184cb09aa10342d68211093e126c29480730f9a014c24d806f0cba07f464b4053816a008c02940b589961354141840c80a7132c26a840d0b5a084424f849b0a52014c039c6b10bd20702037c06f1b320c44710406f86260c6c6c940538f9a136482480530a521bf412c8535093e12841b3836907160c0a029c1b3040500de55b82c91555009e013847908f614cc2948037088e014c01582e480a716cc0b28df30c120a9a01bc43f004e00dc6bd8300806f14a415c40278a6614a40138229088d009e10884a109b20344013808b2092097429a849b09423a2c9924027804611dc23d82071b6d007e0398a6d0016282200cc65d149d005600a815d004600ac9af401580320e041d18015004e0efc00c838103da158c0118d0b03d2136400f8023027a067c9a782c4804f00641c0856300461bcc0138d0b11820aca013d2d30031007e2a882b28033007c00c40259ad20aca00fc02701c622c200cc13d006e005400c82010c1208540ae802300a619dc140819f0166086400f8ed31d563b3412f8024803f268400f86f3052a01a66eb8dd90a71014e0ae8188806f00640ae88b10312008c01b82a31a160adc853873a803f1db414a8fbd1f8e1b4c7e040198c12006401187310c65006600a85b302ba04d40c4401580460cdc30480150c6616bc02985b1116209fc0ae801f074e01bc2a8807300d200640c7406f866e005401186090c6616bc37c401f8b5e0dfc0fb801f06061be42a888810612441c01b85a70702008c15a837b0312090c00c806f0d72224a029c023066e182400a86330b5e22c41d2835b0651005619b8609063a02cc05a873102ba008c1d583a5027a19dc14b837f06b60ac435c830b005e0464194914b00a61bcc00a84291aa214e219bc02302ba0bb64f88e9c82bb1bc40ae42dd8c2a282a0aecc0d0046211401187cf02520572162c331095600ba157c329005d0a2e14081f5051504be814812f03e107f66d58d89094a36ca029ca9d00a62a52076cf7705363a5205dc5b3009608aa013c023017603b401387ce81db062405dc0ed03fa4d1405d40ed80460abc3e780e301da4ea488340ed81da008a15bc6070a3616bc31942af84de008a0fdc2a72669038e01581fb1e06008c24487cf055e038c11942af97ba11c42a68f0308421bec0fb80b3099907ee14b82af074607f478180230f9e07ec2b8848308e2226c3e7855d0842067c2af835f09364d3c6b4828f131e1d746fd42af8ae21bea143c2871da903b6076935d1d7503b60768022852f153433c86fa84ef197455f41f78c120c7205ec0bd108907d60cf800f1e11035e06b8ec481cb19ec33a8238817b09dc056403f8b0a00fa031cf91052e3cf201fc58d03ed00be01f89cb00c628dc00c802e80c700fc4e581910676308c32e8c1900464f0405d8c211faa13c4592848508fe306c60e83b9154e22140619406807f0b74031803f164a434c017403f817a3094162865d1832018c01f847724ca306c51b807b02ea0bb419f403f807e040c3e740bd80c600fc0818f030f9d018e19d8c22807f2a9c0178337184602f40fa8c17164a0dfc855803f055e0adc610403f867a30740fa8b2501ca307c05e802f066e308c06081032242018c0fd846b146e306c3ee807b184200fc7028e38867b02f408181f5164a0cec6118f03184a0cf411982e5154e018c0fd8a3702ea155c19fc465183d0cf60fa8b250676308c2a582af18422a9c01782b79fb21be49228a36817b2a9c15b802f066e308c2a5855d017a040c7ec86fb08ee28dc0cf8c0d0566306c03d855f1a410ade0fa82b7005e0cdc611854d220e1bec2d786090c650ade017833718462c945538f0308e230740728c1e83eb070c553802f003a0e04611881f03ea4bd415b433b866e00ba15bc2b7025e0d9a19bc053182d0cb693688fb089619240da4323841a2aaa17ec34905f90c7627080228633227c0444217842e1a1408a41cf8936073a186c37100c108ce44d823283ef07dc37d423999c608e217fc5d50f0e0bfc3b543019be609ec1438e0285ff18fc538426f8f9e021a106c00b0b922aea004c77b0ea209bc17780090aee08320e8c1d106d10bf60058ad685e73484691853885273a747c882931ecd05c635f817085e332ec00e8acc85db430c39c90670f9248f2174cf5d096206ba171cd0d20810b860ce870a84af095c79e42df8016282a145c28b088d0b76011802e85b70de4005837685b3070c1b4836707160cd216bcd69051e382215fc66b11fe0bca15ec553235a08aa15cd3810df908ee2d9822b047509de888889a8103065c37e40618102018207fc6b509ea176206ec27701b9019603280fe807700ec07f405180a203fa014c02901fd02be13b80ae81a3034407f4113822603fa011c02301fd0ade13b877e856b09dc28042b384ee1602158c277089d0abe13b82f0839f073c07f42ada78603fa155c44901fd059e0b380fe85530fbc07f4107820e03fa0cfc277033d0a9e13b88aa854b254407f42a384ee19fa150c27726ed0a7e13b8878853b09dc3f4429984ee28aa146c27718c90a2e13b91da85134bbc07f428384ee39fa140c2772561) (ReplayFast.packedGroup 6 0x2a2a0aeca75220e16bc8b3815d0e1d08b6020935310c215ec173822c8603182c112409b87d6040c04d42ff8bc2000a003c0071af1097e003825e82ef001c0bb42fd800e4212060c00701810bee00382fe85ef001c19142f3800e145a178c0070a290bae003862c823f001c08f42e9800e4832173c0070a4d0b960039362840b001c10242d5800e247a168c00712350af6003891c848f001c12342b9800e0b9a101c007040507fe00381fe856f001c43f42af800e330214ec00719690a5e0038ce88517001c5354287800e2d32140c007197109fe0038a5a84ef001c5394261800e3062112c007187d083e0038c44840f001c51d41e7800e2d120ecc007169d075e0038b2883ab001c1c9417d800e312a0a3c76f0005050e79e8e53241209847c78f8c8273084c9cd81d9103502960038c40804f126c01390728063001c0528147005e00c4498820704fd00c600d86f7028e090411c84b1003609040a0814701121bdc34f8695000600c42f38028806300c433e81e70b960892052c1390286006c0a386f70962029408b4143800e144400d86f70d42051c26e800314ea1ffc7ae888b047e058209cc51100361bdc34a8147005e090411c8f5d05d205f40eb40a58a22006c37b869f0d2a13740144091800e0bdc103816b1d050156048819c805b178c92b865b0f7d00667be80191e7a0c3c017401980320c440174019800e0224782816b0e361274025930d0c9604e40a18f6f041e0c1c052865d04ee006464c8945167a13dc2a0855b0b4201d401680550142075213fcf7d061e0c4c1888f3d1f2a3d74782427b9a2a0c6c2b44279800201420f4c5cd03d109d623b819c84df46f49604245848a04d498a42459ece04b474e420b82921fca100c073000507968a5808903c907a60038c48834f088c11c4037800e00da058c007016102563448094833b16f40038c3c8313001c103414f829e0622001c0070005064e003819c81a7001c081820701a5005604483b1002a00bc044836d03250056601850d0a22140c02980890e9a439c9d780148327006c0c94195800e30aa0c6c007048905f60c1817d060502d6003802f016a3ef20acc17d02b206ba0adc00708f902be0058abb015e0b0c030839b02b502be2f280af0055056e0578291051e09ec8078ecd181a3f9a059c00706fa0e7425e8516815f0e6c0f0815b0d1209f2015c00700c217947d980028047008c36d4025800e2aaa011c0070046149c44d80d70c12154c16b829c804707a405e4015800e05ac101851f1366082c77e40078056008c003801500d230340124007800e02bc0968194815f06340228022813b1324022c04501664e52022c0b32001001e0d38023048600ac01183a3008a001c1ad835d013a023411984370029011609e81fd040208e402280ae834f069c015802321ce09ba138c6e30dd21af40dc41458de20012059c2910289020e808829b1d9d01a61448069087e4d7a034c083051100969af819f01660a042a98069052a35ac01242679da20a147f4425f87da0bc212ec3eb095d092613a825c842f0acc44d420184e61b6c139838c80bb060402e81ae83fb2c8c15740638252018a0fbc1f71fda0a6c75d41f7850a0a1a039c07310a207dc1248e5883ef09841684037806e2a420f8c1f1240907b67aa8f3d04f23d9a0f4c553051500c60188140832b021c01141158d0e045206bc19501ad077617d864a837f35441478da280e7214412f8072836706fc55941a78c4e00520cecc45003a2aaa063c59f084e186c40780c6832b0a3c1488ed4831f104431e88392249062605f854712d634541dc852082f7084410a808c82cb183c29c415d8c0a06720abc547017e1d4c8de81490f86117a060c1a7018104f68c88327005d03064cf80c115b90466807829b1d99038e02382bc816b0bf40bd8b8480e7094c1348e5480df04b43e7405394ea014c28486bb120e4274037869503b9014e28486bb0dd2014c93690c70ca101be4a7808880a714248ff8089076100ce10b91908063183433e40278936009c933843b2339009e29a805300620c7c01383250a52046437e402780a600c418f832509aa132c013806f081a0ecc019406f8b5a09c2019c05300620c9416a4027804e00c405d80331ac60a446ab4033851e0a6c7014027804e1354265803300de0c045db812704ea1032037c02709aa132c381840d024e1f3a019c0bb0063014c29a8843064201cc05a84cb09aa00c42068033004e01bc6ab8165053637cc0688e0280df02d442180310996135420685b7004e19ec07182e5026a354414d806f1b61038e26584d50062103433d80b5004e090c00a81351b620a6c6a840b580a6210c1908535016a01ce0398368816b136401890490066009c05a825504b237ec6c88dff1c06355c3ae842703922812018c05310860c8429a803101c6046612c836881c7210c2db828c8063210c2db828d0066014c4218321060a009c1f5802301c637cc12a80731bf636446ff8df71c06355c0e48031084e1d9454d8add0f660d443a2815681c70bac029403380a6210c190853506d2038c0298033108616dc0398d5b0232358c146825882330a44011839b0816357c3308265091a2a5c24384831736354400e820481c7014c01980270a6a14cc26a84d90a52132c2069049016a01cc6ad8d4f05e6098c1cd819501a2)) (q (ReplayFast.packedGroup 6 0x48c058412d825a02c20cfc4890161047608e80b0826304c40584133826602c2093c127016106760f980b081e303c405840f381e602c2065c0cb0161033e06780b0832f07ac0584021804202c2057c0af03d105160a28848825f08540974107800a041a01dc01d0075063600282ac831700140cb4187800a24c2032c00500c90616002826c82f70014114401b800a006a0b9c005046d025e1f5809682df0fac249416987d60f320b3c3eb07a5054e1f583ce82530fac2fc412588da067208cc40103390456201819c821711ec0ce410588de067207ec3ff033903e62f4819c81df17b40ce40ed880e0672074c40b0339038e204819c8117022c0ce408f811e067206ec3e3033903661f0819c81af09fc0058a0081a30a2c0058a0681870b7c13b40c1856e002c43640bd824a0af205dc2d50016225a056c0050381027617c82f5000a0aa40b34099800a041c37d403b807602160058194807f061c2ba403b812a001401d85970aa2150400582bd01320aac4ae8be90d42081c02681490006021401f80fd11060f4401c80230bd234b40e782608133002c15e800503d2452c01786cf04f2081a04ac00b03ad02462ee8002810f13549d94081833a1214058406f8d6a0f642ed84f9089a1c943e2809480d3120c0ce4051800a0a22022c511065900fe0028080807b00140284039894e013c2dc83d50df100c617580608047010c01184032405008e37b8403145d001601886fb0046001421f87ce8047008c01e86da8047001401f8173007e00e4018802311621bea011c03d004500fe01e889b0de2011201cc03f018600f401c81f5017900e631380050f9e0b9c0434005807e00f40028039013900160958004808b00f40564005807a01a4002806900de011401e886901d10116034803d008a038c037406980de01a403786f102a501be01e8293007a00c40378849037e0aca043c03d00620b5c10b406f807a354a034c0a9033d00fe01886fa8073164444d4031807e00c409a8246806300c414d80391f2100fe01880d9007300c405c803f007201a42d9828c80d31b6c33c8133048500fe01880b90aa2154c9338b770db64d7c33c8dd2807300c414a80b900721b6c9af8e5f1a163ba40829359016100e60188285051e1bcc05c855300d200fc33a80d105463fc43b387f505061b341f580bb060a00e4789406984ce3ff433c88b0807f00c414786f3017215342a9803f113622c400388b703d100fe2d980310172154c33c8dd3048e04d4176403d848e00840c64031806200f42a9809d10d21bc4056403d8aa601ba018c54d007a00c41028e9c806300c42a68192807b00f42a6855301ae226c36d86f301a222c4003876d03d100c62a9803101621f3c1608ec5048e00c6018803f0aa6008404e806910d21bcc05640698042027437886f6806300fc0348021001615442a98487033a182c55992710ec60524344803080d315340f0403f80c20b0c122403d85760912018c5510aa61b6c933816e803311ac0ce401583f202c2003c00701320244043801900621a8c00a82a48033001c04c80310122021c35180190aa60a949db8003015200f44534019810e1a8c044803f0432062400c4007813200c404386a3005e1a84010825104b601a42ca9325000e0c5204cc091010e1a8c04c809d053e035a048c0870d46006c06e8091013a07d444d409181ba021c313861f00361a8c01780890d42008410c836d0182024206ec01b0de2030e26480998042091a043c6f70036189c04c87cf0dee4b0c37b801b010e027204cc6f70036008404e86f1010f226c0fa86f70c3e18941088209044e1b84288917d010d0056010817b08ea300400a86f721ce0934434821d0cfa049c32b8146810f189430f801b054e067c470808701320ac40a340b580fa17843eb87bb0f821a2439f873504f902ce287819c810f169c2f380838372082408a40639512002c0f3404b847a0ccc0fe40218482000c025802100c600bc14c8015043602d2031c0630016012c44e848900c6002c01081e50106021c001835313460aec87489670d121a6c1bd86430e161acc82d408789ea13bc57b402180c60904244804b06da00bc010800b057642341f680b315b1008601085f100c700840eb804b0912439c03181e505e60a7414090e90d121d8c1874083a11a07a2031c04b00420754120802521ce0a7415780c305ca3e040948ece80b30b940be404ba3aa439c025830104820aec0618244809719e409681330482021c12080210096300414c404b85ee07dc041907106b61bdc001827301f206ac08c4021826a19e4120802100b2018c1204021825a090414c81230cf2012c12080210afa0a340d4867b230a481426984e50dd20bec0764021848200842db81fa8043012c1088241065603bc11585ad01ba0082077c241001e138499a402181de042c18884d309ca062c373835b05f6008206ec1690481012e12080bb009608ac2be812301ba05a600b84e103ed03760c2804b01762024108810b0622134c272818b02d20374150825f02310bf6462819c814b2ac400580a485d70c3400582ea85b310340ce41ed88f2067209bc2cd05f9001e003859505b1042609b8109016105160a281ec862305fc085430f890e0672085c18502150c2e878902286130f7c0ce40958daa184c04a43078a0e0672143c2870016) (ReplayFast.packedGroup 6 0x24386810a80b301ec03a800b00b2058c10340598576000c03f808500f6007493b81e910a60164045c1cf00fd01ee02f800b03ae014403d81e900fe0074005800300fa0c04897808b08e202d414b408b80c21c84494408380ea01c203dd1ff003901d603f81910106108c04580750016017c0eb808b00fe020c05f8547003a06dc0ba807b24ee05243ab912c80f701fc02f81910216020c045814f00f6028c05381290005029e00e800b08e24c3414b40a380fe017c00e800b225e4c340ec408b803a01fc02f80830032002c034806103ae48cc0524083803a002c041808b03d201fc042851d003a002c05284650449022e00e807f00be064408590da810709d4112407f803a020400e800300fe177c0cf806080ff020c0458003003a0054005820700be075c0ba8051044a028c0f4807f09f6392c8d8810d0f8249dc3939186814701fc27d85e1238e13f204ac0cf034d024e1ab8002811700740d480a4810b017c04a4083803a06a4052801d001602140418d81040d020e042801d0102020c208819f00c2436c0f485db00be002c04582f104ee142c386892912ca047a045c63d00dd021600e80810106067c03090db035206446dc885909fe42f403b4083803a06e4180407994ea007203bc0a50822018400e800b02fa00c486d806f03d101d60058207021a053c11240718016081a033c08b0c95017e10f8084807719640e740298302037200ec00b003a0144112401d800601d4033805f00da002c1078541032615b43f690430eaa075c0db8555003a081c16880bb007604342758071016601e40e587fb0952109421387410d0207040308077001600ec08687fb0a8215b43f6904309d612a42d186890eaa075c0db81cb0172001405e81a1010600bc53481e9032a05c46da80ef01f204ec014818b022d020e005803b021a001418280830d221bac3d082da810713ac2a0856d0fd6419c00581d7036e17740ca82bf04c603ec17a90be80f3002c0a480778fe60652038c4eb000a15042b687ef182a1fb482187b700ee01c493883b90ad207240a5842d0fa210ac2ce8413082a1c6440587370c3203ac2ef9213098a13b203ac05f00da002c107801d040e01d401d89c9021901d6005805f003a081c059806d00164a040ca406780be002c1078541032615b43f587c920ce075c0db81d50e4601f400480a5024a073a02fc00b041e15040c9856d0fee1cfc02f81d5267e0aec004405f8016083c2a0806700c207040d580a504420ee402f40678016083c2a081930ada1fbc60a87ed0eaa007410381d70076019c0868f1d09d605240ca80750eb602ca03ac7f302624312033c5410ada1fc440c87ed20861fac3e481b70aaa002c16880bb0392019c098803b021a125c27587fb095249c41de83b7084a109c05981050a4a029434080750cc644942e983d705b101d6300863d0c7614ea033c0090266394a00ec00b0322056c00e85410e9e080c3f59067000600240eb8067039e04cc096807900ea072471b40798322056c00e82030e9e1fac83380030016075c03380610012073c03c822502ea06dc15d87f110321fb48218755010604343b0910523b2109c134866a810700ec0ad407980f201fc0584079801600740eb8883005e05d43a787ef2232150403a80ab0cca05241ab81f90219019e005801d03ae06dc00482bb004201e49bf864d014a119c112405f80760432020c20d0081016e21d83c880b311c4052404781523f5a004c45700124c44004805900be04243ea82e704921bc402382130b5a171c7b3805b01260d8c4598369014e14dc6ac8067067219c409c861101da020c2d240938012171c02c805f021220043ea405fa12a002202dcd2904c6369a02cc0090b8e4d4c9f8404180b2075a004cce101c6016c7af8f5904d23934020809300be031c37885b3271a3a4c146830504b24d0c7a380a3008203543b98f5d1eae3bdc004872f018903567ac864705c607a202dc6cb19c2016c0718f7501aa024c3788e95051e09647a580a300be3dd486a8f790cbe40743bd878311a60b4a071c0e30d8a3dd41278f4081c73d7c0cc8f588127338402f80410126025c05980e3024e016c16382cb04d6018411d811d004a089405f8d50824f3384020805f0126025c0598da3023b4d0c0c1822c81c70a3415a8144818f016c7af8f5904d239341298f3f00be4354087805b1ebe01840e0819f0bc2001c0f4405b99c207ec071829104ca093c33080d51e82017c0fe90d500c23de408e8127037e17f47708e9519163dcc063800b00b507f667080e304ca0354020824f1e82017c6d38da90126025c05981fd01c609941278f4126a60352071c1fb19c23dd41cd8263049639447a1805f047e01042e5810f1f120184071811d024e06fc7718e991916016c7c140e380be36b46d78093012e038c0fec5cf03064d0a0fdcf7704ca3e1a094c0610bbe04a404d8e5083f333540f441f7814e3f5a0fac1b923e907ce0e0806083d714443f941038b6a059a06ec0dd09cd025e081809683cf040c1cb41e5820613020b7c10302dd024e081809283c3040c24841d5820608120e7c1030571062608181888217040c0ff40b1821602c2082c1050161070618780b080ab015405841bf890202c20dcc47f016106ae23a80b0835311cc0584121824202c2095c12b016104d609a80b08247))) (q (q (ReplayFast.packedGroup 6 0x6240ea817f0a0a00fc02681ae807f003c011800d031207540bf80190072011c01f81e503ce0f24039867307ce15ec2c185b501ee074c025806a807f00e4007800d0046006421e843908660f2c08b849b031207540bf803f0ac60d7c90e403f842a0624282849b03aa05fc2b181db049a078c2e785c50401003e0218019004600340c481a5058a16d41e48019008600e421e8117086610e4011800d031206940ea8563058a04f4081849b247d003600c800f03d200fc006843d01ca0102006c01900b6010c00681430005016e00781e923ea010600185e11f1900fe00781e900c2176c02d802300320edc16280218d1233bc3f78017920a056a007c00f0032005c0108039011a045c096843d1fad008602d80170032012408b85b10876008200bc023000e016c00c8017001a0124021803f0876044c0308003039e177c09180831dc601c40508e98807f005c021800d00c2006400185df007e08c40b4857b047e2d6a01fc05b17d100865f48168802f0854007805b0046006400b864b004207c407880f702dd008600c802300b6005c010807f005d00868c88177060a43d419a8256802f005c010835b038a00fc8d280411f010086779802f00be0cba00bc12f06b647ea007c05b0032005c007809f00720084030805d019608e409980030bbe01c4041cf8f02c101fe02f833080e33a6479b8f871dfe0c5c038405d8042003c01c81cf008d00860078017003200840df8003012e050a02dc05d00b5008600b8039003201cc0658021047101ce1e4857b23ea00640018097047e01ca02ec04d087212b40a9405b809a00e412e86fc808f00640898046807316c402d4023803224c4030807f0226008c02e8047047202340d480cf03ea04ac01c405d803201fc089893100c215342ae83b70c2616c41e48169001e0124026849b17d208cc848942503d21a24017919100ba0d841ad8165026e06a203fc93100c20edc15d8a750c2616c40bd83c902d201345f4909103d21a2402e404784720234024804680bf1a9c081405d8bb623ac2fb4039828e46e408740198eee006401c404f84060022014c02100c1009e1fb84bb07f9006602785b9004e08440418085003200a412d8255011614ac29688b30a9e42ac18f82f502ce073c5c582e72736023c05b807f00be130c02e408f83be06b40bf812520fd022e0148255010a2e2c2dc804f0032020c17380270422472c32580910302022c78181d503860da4190831f21c206bc0b3805e811700a40e7808280530214108804f1716009c173809b0c9606042dc80190106000c0458061059610f4051824d011e00a410481e901b62fca051c43b0281026e0e380cd045e10d40a0408b810a2e2c027823b01160244066822f028102462dc804f0032084432581810362017c8b4816681173c0c04182e7004e07540e1843919fd021604580850106023c21e827501a5023e02785b902ce10eca0d408b810a020c0e78f03000606240f6807d1ca50216041809b0229020e02785b9087602c4a0d816680ff07445d981dc80f302240564001800206ca01bc001006d01de00082dc80270004009407580020bda038c0010ae501a60008aa880cf000457a4059800227fa01ec00115f900ce0008aba804b0004559401d80022a1a00cc0b30a0a059a005c02500030144005822500b200bc00e803300b2022437a81e90016000400c803d033a019c0ae837b0102081c0eb84f90d25019e00e803300b21bd40f4854909fe002c10381d702fa05341a781750d2e1ad48b8837b0d12038201ec01900ce007401984ff217a02040d480768033020c05f8001003a00cc37a81e900e20d3c7664001803a00cc27f800100c211c45ee8069033d000600e8075035202fc03a801d0066016404486f503d202442a484ff093615740058bdd02da229403f8019007a1a2427c800100f20ba436a882b0df61edc0418613085a3b4c1db85c50342367203cc0590112007453a81bd020d01d6019801d00ea01e4034c1ef00d1020e00e80330a9213fc24d855d203207da03fd107003901e6019930d003901d600e80330a9201ea034c01d001602940ab81d680670164017800b021a00cc0e48067001601a405f822480d30074030800b010206a4052802d044900ce00e91070016043400e854d000a016403a8079030a05cc135806900f605ac03f86c1006501fe09590da80d31a2403c861302aa019c03081bb003a002c1128a35003201a405281e90822014c88f817d0976063a03ac07502aa00742a6805900f605ac746407b802a398203ac00b044a1a2400e854d00b2022437d8613030a05cc51a830700d207a40da820901f21ba2034c15509de463c11a4067830e007202fc08f00cd016600e805f00b209d202fc05f00b201a400e405f80c201fc03a805900060b2c02f81e90bba01ec7ff800301d21d9c453407b80c201d4001807f0596016403d80e90b8e04047fc407b8006018403a805f03d2177447c807e80bf007403f80030596020c03a8059060e3fe402f80d901f21af425f844b0ba1017e03f80030596020c03a805f1ffe23d413482531ce20b3c7e6405f803a020c02c8019060e03a403f805f0016075c11280a50ea61ff439e407580ea022c00e800b1e06089203ac05f0016075c03a801d08e2022a03ac2bb00fe09bc052405980fe01ec02f800300b2) (ReplayFast.packedGroup 5 0xc0f483530011001e0038003003600148ff802f001a0d148ff80890a9a142c01a800f00fa39d2007c00f00321be2007c00f05b100d68ff808921b61534285855d0346441c71184db0d2a02b200dc05900060d440044013a3fe00ba007c4cf01b21a8c34a80788013011c0044007808e001c004c03b1ff1001e00180070ba600240c4835303d2396c35f8068800f00240c4800306a607a41a2802f0322004c0ad8005008e001c0368511006a00dc00680fd01d212dc04187f70fe21cfc40c81110036037c31a917904e1001e004818900060d4c0f48511068a00bc0c8801303aa05fc2b1815b008e06bc0ac815f02c6020c3f88819003618d401a8037001e0c2407a808701de45e400384e6801f00dc0028035001a0c2417e4009800600ec0044007801e001a028c06f000d00de0288037000d00d60038051006900c60188006807700ec003402b8056001a016c02d000d008e011800680ef01dc003408380a2046a03fc0e7000d01ce22e800680e31134003406b99ca001a030cba1000d017ea0f800680bb1b7c003405ba37e001a02acbf1000d00460088006809b4154003404b9d0e001a024c5dd000d011e166800680830b2400340398bbe001a00dc669000d006634a80f90159001e00580190aca006c00381e88037006c1a980028037006c419910b00431c2401f401b8036001401c8683008e008417787510f2e0b6a00dc03900360104034803f0e121fdc3d68005008e008401782f500060b1c9f3837b220209547f94041807201a434480470042475c01740218d120f0c0108024807313d402192ab006500a627a806d00aa241400187ef06a6178460a913317ad006e005801b0052234a010c5510041006e005806900360124017401b8082060c014803903d200640238197008601d400d800517160bd404a809d06d2399c001868906a603fa024c041032e010c03a8047007207a400c8349285603fc34487b50049011e0198043a3aa01a2020c06900a207cc00c85650406461406f80f3060224143f587c91d12029201fc051060100e600c8565000d006600c815a801f196400740378cb2079201ac65903c100c632c8030800f001c030402b8cb200aa011c659006d00860c680608037006c0304019830e0182008c6591d21003e10485c30be500360068119022a0064020400d80320034007812b026a08e401c804d022616c40b482330242008c2a88011114a452c37c802f23220c0c1ad8179006a080a007c019001e00fc01081670b560102010c019009a01240078023001a06240ea817f076e010c030926903d20b142ed802080870394020c19b000500fe0078023001a)) (q (ReplayFast.packedGroup 4 0x37c0414011801200540f4809300060044024900c802b46941bd80090006008c01d800f8116056a005c19100130164004801d000e065c0bf9205224e03cc018804b1f250026004800b02b6010c01087eb039a00cc03a80310e09002e0048059000a0034005802b03d225740ad80250006001c082806f0292017448287ef182a00e4013806d03d601a2005c00b09a214440f48003000e041401a8037001e017c31a871106f601f40ad400f800e041440e910b002d002e00581e91b920224022400b800e04140ad8041001601a402b8025041601ba004c0070012142c0d4801e801300a400780070352007c00a8009014a01fc019401f8052003c061807701a2011c026805101ae1f2c0f4884119ce410c017803f003d00a60038080801f001c04080070a9a01ec0608a75030a05cc17086350c26014c0f491070d12016c030801f102e13fc356800f005d002e014800a81170c2c005402b8056002a043c0af001500fe13d803e805b00b401f40858016150c01f4083827e00fa03ec80d001501ae035800a80bf017c005405b80b600fa03cd22100150136026803e80df49c401f405d877200fa023c411007d010629f803e80770d44005403786a6002a01ac0410015006e1a3800a80330df4005400f80160d2402e4009a1b607a2003c00b000e) (q (ReplayFast.packedGroup 3 0x25740018641050e00b40a8802f1082018a001c005000e002400081e9001a2574001801100cd000e004800b00d61ee4039800280170004004800f000a002c0f48053001a0bc44ae803d00230214009400b85fe002c0194007800e06a4000400b801200040058093220e29d4344861300aa02f431a8098801f001c000819d21ba01a2005c54d000301a4000918502b6004400380f300620052000c00b04060044000800f010e0072007c00903d2024c0088075001d0006002800d12ba005c004800b005e006c0b580011df5005e002800b0d7e1a8c17a91d706320194195822300064d34064804f20e2074200ad185014a) (ReplayFast.packedGroup 1 0x300520002001c007001e0024005800305fe1ad403c88290f8a01c41438019248d000e00280070012003c00081e9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29614 : (runProg 6 (evenMask 217) (s29614,get4 s29614 0) p29614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h64 h78 h84 h87 h92 h93 h104 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R (R Z7684 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z825 u78 78),(R (R Z4909 u27 27) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u104 Z1875 104),Z5485,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2692 49),Z6476,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z164,Z4084,Z164,Z164⟩,⟨Z1101,Z5044,Z1101,Z1101⟩,⟨(R u104 Z2091 104),(R Z5589 u27 27),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨(R u49 Z2898 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z351 u87 87),Z4350,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1293 93),(R Z5187 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2270 107),Z5798,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3232 u64 64),(R Z7185 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1601 93),(R Z5349 u84 84),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2509 113),Z6152,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3522,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R Z4946 u84 84),Z908,Z908⟩,⟨Z1939,(R (R Z5515 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u126 Z2768 126),(R Z6562 u92 92),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4152 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R (R Z5087 u78 78) u84 84),Z1125,Z1125⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5619,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2984 126),Z6933,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4384 u23 23) u87 87),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1342,Z5219,Z1342,Z1342⟩,⟨(R u45 Z2310 45),Z5954,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3327,(R Z7255 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z592,(R Z4765 u78 78),Z592,Z592⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5382 u84 84),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2529 49),(R Z6240 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3604,Z7411,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z988 u87 87),(R (R Z4972 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1986,(R (R Z5544 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2804,(R Z6732 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z263,Z4224,Z263,Z263⟩,⟨Z1215,(R Z5118 u78 78),Z1215,Z1215⟩,⟨(R u43 Z2221 43),(R Z5671 u27 27),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),Z6978,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4423 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),Z5242,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2333 45),Z6012,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3403,(R (R Z7310 u16 16) u92 92),Z3403,Z3403⟩⟩,⟨⟨(R u109 Z659 109),Z4805,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,(R (R Z5422 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z6302,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3660,(R (R Z7482 u64 64) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4016,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R Z4996 u27 27),Z1005,Z1005⟩,⟨Z2048,(R (R Z5566 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2853,Z6794,Z2853,Z2853⟩⟩,⟨⟨Z302,(R Z4281 u84 84),Z302,Z302⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z5152 u78 78),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u107 Z2238 107),Z5762,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3099 u128 128),(R (R Z7058 u16 16) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z500,Z4556,Z500,Z500⟩,⟨(R u93 Z1509 93),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6084,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3464,(R Z7339 u16 16),Z3464,Z3464⟩⟩,⟨⟨Z772,Z4828,Z772,Z772⟩,⟨(R u107 Z1818 107),Z5442,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z6372,Z2648,Z2648⟩,⟨Z3719,(R (R Z7577 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R (R Z7732 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z1881 104),Z5496,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u113 Z2714 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z172,Z4104,Z172,Z172⟩,⟨Z1105,(R (R Z5061 u27 27) u78 78),Z1105,Z1105⟩,⟨(R u104 Z2095 104),(R Z5593 u27 27),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2946,Z6910,Z2946,Z2946⟩⟩,⟨⟨Z359,Z4368,Z359,Z359⟩,⟨(R u30 Z1312 30),(R (R Z5196 u27 27) u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2274 107),Z5808,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3237,(R Z7192 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z556 107),Z4696,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R (R Z5357 u27 27) u84 84),Z1608,Z1608⟩,⟨(R u113 Z2513 113),(R Z6170 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3548,(R Z7389 u16 16),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z931 u84 84),(R Z4954 u27 27),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1964 u40 40),(R (R Z5520 u23 23) u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u126 Z2775 126),(R (R Z6628 u64 64) u128 128),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4168 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1133,Z1133⟩,⟨Z2177,Z5639,Z2177,Z2177⟩,⟨(R u126 Z2989 126),Z6942,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z393,(R (R Z4400 u23 23) u87 87),Z393,Z393⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5225 u23 23) u87 87),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2314 109),(R Z5966 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R Z7286 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z612 u92 92),Z4783,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5386 u84 84),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3616,(R (R Z7422 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,(R (R Z4976 u23 23) u87 87),Z993,Z993⟩,⟨Z1996,(R (R Z5548 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2827,(R Z6765 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z273,(R (R (R Z4257 u23 23) u84 84) u87 87),Z273,Z273⟩,⟨Z1219,(R Z5124 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2225 43),(R Z5686 u27 27),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),(R (R Z6991 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨Z1426,(R Z5255 u27 27),Z1426,Z1426⟩,⟨(R u109 Z2356 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3433,(R Z7321 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u30 Z688 30),Z4810,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1772,(R (R Z5426 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2612 113),Z6320,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3680,(R Z7502 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z5013,Z1009,Z1009⟩,⟨(R u104 Z2079 104),(R (R Z5571 u23 23) u87 87),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z318,(R Z4291 u84 84),Z318,Z318⟩,⟨(R Z1253 u84 84),(R Z5161 u78 78),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2242,Z5768,Z2242,Z2242⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7081 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4570,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R Z5334 u23 23) u84 84) u87 87),(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6098 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3489,(R (R Z7343 u16 16) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z776,Z4870,Z776,Z776⟩,⟨(R u107 Z1830 107),(R Z5448 u27 27),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2662,(R (R Z6398 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3756,(R (R Z7617 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R (R Z7814 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4925 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z5503,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2731 u125 125),(R (R Z6530 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z185,(R (R Z4128 u78 78) u84 84),Z185,Z185⟩,⟨(R u30 Z1110 30),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u104 Z2099 104),Z5608,(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R Z2968 u62 62),(R Z6919 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4372 u23 23) u87 87),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u30 Z1319 30),Z5209,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2278 107),Z5847,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3262 u128 128),(R (R Z7214 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z565,(R (R Z4737 u23 23) u87 87),Z565,Z565⟩,⟨Z1617,(R (R Z5362 u27 27) u84 84),Z1617,Z1617⟩,⟨(R u113 Z2518 113),Z6186,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3560,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4961,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1969 u40 40),(R (R (R Z5525 u23 23) u27 27) u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u126 Z2780 126),(R (R Z6688 u64 64) u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4180 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u94 94),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2202,Z5647,Z2202,Z2202⟩,⟨Z2996,(R (R Z6958 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4408 u23 23) u87 87),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5229 u23 23) u87 87),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),Z5976,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R Z7295 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R Z616 u92 92),(R Z4792 u84 84),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5399 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6278 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R (R Z7433 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z87,(R Z3988 u84 84),Z87,Z87⟩,⟨Z997,Z4982,Z997,Z997⟩,⟨(R Z2018 u40 40),(R (R Z5555 u23 23) u87 87),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2836 u87 87),(R Z6774 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z292,(R Z4261 u84 84),Z292,Z292⟩,⟨(R Z1224 u23 23),(R (R Z5132 u27 27) u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2229 107),(R Z5697 u27 27),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3061,(R (R Z7021 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z475,(R Z4476 u27 27),Z475,Z475⟩,⟨Z1430,Z5276,Z1430,Z1430⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6038 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3439,(R Z7328 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4817 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,(R Z5431 u27 27),Z1780,Z1780⟩,⟨Z2626,Z6334,Z2626,Z2626⟩,⟨Z3686,(R Z7526 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z151,(R Z4060 u84 84),Z151,Z151⟩,⟨(R u93 Z1076 93),Z5018,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2083 104),(R (R Z5576 u23 23) u87 87),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u104 Z2872 104),(R (R Z6828 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z331,(R Z4299 u84 84),Z331,Z331⟩,⟨(R Z1279 u29 29),(R Z5169 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2246 43),Z5774,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3127 u29 29) u62 62),(R (R Z7171 u64 64) u128 128),(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩,⟨⟨Z512,Z4600,Z512,Z512⟩,⟨(R u30 Z1533 30),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u104 Z2476 104),Z6110,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3496,(R (R Z7354 u16 16) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z811,Z4880,Z811,Z811⟩,⟨Z1853,(R Z5453 u27 27),Z1853,Z1853⟩,⟨Z2675,Z6440,Z2675,Z2675⟩,⟨Z3761,(R (R Z7632 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R (R Z7847 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z883,(R (R (R Z4938 u23 23) u84 84) u87 87),Z883,Z883⟩,⟨(R u109 Z1924 109),(R (R Z5511 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2756 u62 62),(R Z6552 u92 92),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,(R (R Z5079 u78 78) u84 84),Z1114,Z1114⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5612,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 Z2978 126),(R Z6927 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z384,(R (R (R Z4376 u23 23) u27 27) u87 87),Z384,Z384⟩,⟨(R u30 Z1325 30),Z5215,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2306 45),Z5859,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3321,(R (R Z7247 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4752 u78 78) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1627 30),(R Z5376 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2525 49),Z6226,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3599,(R Z7401 u92 92),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R (R (R Z4967 u23 23) u27 27) u87 87),Z982,Z982⟩,⟨(R u104 Z1980 104),(R (R (R Z5529 u23 23) u27 27) u87 87),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2792,Z6716,Z2792,Z2792⟩⟩,⟨⟨Z247,(R (R Z4198 u23 23) u87 87),Z247,Z247⟩,⟨(R Z1147 u94 94),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2206,(R Z5666 u27 27),Z2206,Z2206⟩,⟨(R u107 Z3028 107),Z6967,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z406,(R (R Z4412 u23 23) u87 87),Z406,Z406⟩,⟨Z1404,(R (R Z5234 u23 23) u87 87),Z1404,Z1404⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5990 u92 92),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3392,(R Z7303 u16 16),Z3392,Z3392⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4799 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1742,(R Z5414 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3652,(R Z7449 u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4000,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,Z4990,Z1001,Z1001⟩,⟨(R u104 Z2026 104),(R (R Z5561 u23 23) u87 87),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2840,(R Z6783 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4268 u27 27) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1242,(R (R Z5137 u27 27) u78 78),Z1242,Z1242⟩,⟨(R u107 Z2234 107),Z5756,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3075 u64 64),(R (R Z7036 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z488,(R Z4496 u27 27),Z488,Z488⟩,⟨(R Z1434 u27 27),(R (R (R Z5313 u23 23) u84 84) u87 87),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6056,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3458,(R (R Z7333 u16 16) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z750,(R (R Z4822 u23 23) u87 87),Z750,Z750⟩,⟨(R u43 Z1789 43),Z5437,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2642,(R (R Z6348 u64 64) u128 128),Z2642,Z2642⟩,⟨Z3710,Z7558,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4068 u23 23) u87 87),Z158,Z158⟩,⟨Z1096,Z5028,Z1096,Z1096⟩,⟨(R u104 Z2087 104),(R (R Z5581 u23 23) u87 87),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R u104 Z2882 104),Z6875,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4322 u27 27),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1284,(R Z5179 u78 78),Z1284,Z1284⟩,⟨(R u43 Z2250 43),Z5779,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R Z7177 u16 16),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4628,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u30 (R Z1544 u29 29) 30) u62 62),(R Z5344 u84 84),(R (R u30 (R Z1544 u29 29) 30) u62 62),(R (R u30 (R Z1544 u29 29) 30) u62 62)⟩,⟨(R u49 Z2505 49),Z6120,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,(R (R Z7359 u16 16) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z821,Z4900,Z821,Z821⟩,⟨Z1861,Z5477,Z1861,Z1861⟩,⟨(R Z2679 u84 84),Z6452,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3765,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R (R Z7686 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z826 u78 78),(R Z4911 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u104 Z1876 104),Z5491,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2694 49),Z6478,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z165,Z4088,Z165,Z165⟩,⟨Z1102,Z5046,Z1102,Z1102⟩,⟨(R u104 Z2092 104),(R Z5590 u27 27),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u49 Z2902 49),(R Z6901 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z353,Z4352,Z353,Z353⟩,⟨Z1304,(R Z5189 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2271 107),Z5802,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3234 u64 64),(R Z7186 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4680,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1602 93),(R Z5351 u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2510 113),Z6160,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R Z7378 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z4947 u84 84),Z926,Z926⟩,⟨Z1943,(R (R Z5516 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u126 Z2769 126),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4156 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1127,Z1127⟩,⟨Z2155,Z5621,Z2155,Z2155⟩,⟨(R u126 Z2985 126),Z6934,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4388 u23 23) u87 87),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1343,Z5221,Z1343,Z1343⟩,⟨(R u45 Z2311 45),Z5956,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3328,(R (R (R Z7256 u64 64) u92 92) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z596,Z4769,Z596,Z596⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z5383 u84 84),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6246 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R Z4973 u23 23) u87 87),Z990,Z990⟩,⟨Z1988,(R (R Z5545 u23 23) u87 87),Z1988,Z1988⟩,⟨Z2815,Z6745,Z2815,Z2815⟩⟩,⟨⟨Z267,Z4232,Z267,Z267⟩,⟨Z1216,(R Z5119 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2222 43),(R Z5676 u27 27),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),Z6979,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4424 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),Z5246,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2334 45),Z6014,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3412,(R Z7315 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4807,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1755,(R (R Z5423 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6304,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3671,(R (R Z7485 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1006,(R Z4999 u27 27),Z1006,Z1006⟩,⟨(R u104 Z2076 104),(R (R Z5567 u23 23) u87 87),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6796 u92 92),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z305,(R Z4283 u84 84),Z305,Z305⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z5157 u78 78),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u107 Z2239 107),Z5763,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7063 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z501,Z4560,Z501,Z501⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R Z5331 u23 23) u84 84) u87 87),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6086,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3465,(R Z7340 u16 16),Z3465,Z3465⟩⟩,⟨⟨Z773,(R Z4839 u27 27),Z773,Z773⟩,⟨(R u107 Z1819 107),(R Z5445 u27 27),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,Z6382,Z2650,Z2650⟩,⟨Z3724,(R (R Z7587 u64 64) u128 128),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R Z7744 u92 92),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 Z1882 104),Z5498,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2719 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z176,Z4108,Z176,Z176⟩,⟨(R u30 Z1106 30),(R Z5066 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u104 Z2096 104),(R Z5594 u27 27),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2949,Z6912,Z2949,Z2949⟩⟩,⟨⟨Z365,(R (R Z4369 u23 23) u87 87),Z365,Z365⟩,⟨(R u30 Z1313 30),(R Z5202 u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2275 107),Z5825,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7200,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4708,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1610 93),(R (R Z5358 u27 27) u84 84),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2514 113),(R Z6172 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3553,(R Z7390 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R Z932 u84 84),Z4957,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1965 u40 40),(R (R (R Z5522 u23 23) u27 27) u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2776,(R (R Z6652 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z227 65),(R Z4172 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1134,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1134,Z1134⟩,⟨Z2178,Z5640,Z2178,Z2178⟩,⟨(R u126 Z2990 126),(R (R Z6945 u64 64) u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4404 u23 23) u87 87),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5226 u23 23) u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2315 109),Z5970,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R Z7291 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z613,(R (R (R Z4785 u23 23) u84 84) u87 87),Z613,Z613⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5389 u84 84),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6266 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,(R Z7424 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3910 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z994,(R (R Z4978 u23 23) u87 87),Z994,Z994⟩,⟨Z2012,(R (R Z5550 u23 23) u87 87),Z2012,Z2012⟩,⟨Z2830,(R Z6766 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z276,(R (R (R Z4258 u23 23) u84 84) u87 87),Z276,Z276⟩,⟨Z1220,(R Z5126 u78 78),Z1220,Z1220⟩,⟨(R u107 Z2226 107),(R Z5692 u27 27),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3047,(R Z6997 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z466,Z4452,Z466,Z466⟩,⟨Z1427,(R Z5257 u27 27),Z1427,Z1427⟩,⟨(R u109 Z2357 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3434,(R (R Z7322 u16 16) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4813 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(R (R Z5427 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2614 113),Z6322,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3682,Z7507,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,⟨Z1042,Z5014,Z1042,Z1042⟩,⟨(R u104 Z2080 104),(R (R Z5572 u23 23) u87 87),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6817 u64 64) u128 128),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4292 u84 84),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1254,(R Z5162 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2243 43),Z5769,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z508 u78 78),Z4572,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u93 Z1518 93) u125 125),(R (R (R Z5335 u23 23) u84 84) u87 87),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6100 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3491,(R Z7348 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z808,Z4872,Z808,Z808⟩,⟨Z1837,(R Z5449 u27 27),Z1837,Z1837⟩,⟨Z2665,(R (R Z6400 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3758,(R (R Z7626 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7826 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4930,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1898 45),Z5505,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2734,(R Z6540 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z188 u84 84),(R Z4132 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1111,(R (R Z5075 u78 78) u84 84),Z1111,Z1111⟩,⟨(R u104 Z2100 104),Z5609,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R Z2972 u62 62),(R Z6920 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R (R Z4373 u23 23) u27 27) u87 87),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u30 Z1320 30),(R Z5210 u27 27),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 Z2299 45),Z5849,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3263 u125 125),(R (R Z7226 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z573,Z4743,Z573,Z573⟩,⟨(R Z1623 u87 87),(R Z5373 u84 84),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2521 113),(R Z6194 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4963,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u104 Z1970 104),(R (R (R Z5526 u23 23) u27 27) u87 87),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2783,Z6692,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z237 65),(R Z4188 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1143 u94 94),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2203,(R Z5663 u27 27),Z2203,Z2203⟩,⟨Z2999,Z6959,Z2999,Z2999⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4409 u23 23) u87 87),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1397,(R (R Z5230 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u109 Z2322 109),Z5982,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,(R Z7296 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R Z617 u92 92),(R Z4793 u84 84),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5404 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6286 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3637,Z7442,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,⟨Z998,Z4983,Z998,Z998⟩,⟨(R Z2020 u40 40),(R (R Z5556 u23 23) u87 87),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2837 u87 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4262 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1225 u23 23),(R (R Z5133 u27 27) u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2230 107),(R Z5701 u27 27),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,(R (R Z7030 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z477,(R Z4480 u27 27),Z477,Z477⟩,⟨Z1431,Z5299,Z1431,Z1431⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6040 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3451,(R Z7330 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4818 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,Z5434,Z1781,Z1781⟩,⟨Z2628,Z6336,Z2628,Z2628⟩,⟨Z3688,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z152,Z4062,Z152,Z152⟩,⟨(R u93 Z1077 93),Z5020,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2084 104),(R (R Z5577 u23 23) u87 87),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R u104 Z2876 104),(R Z6843 u92 92),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z335,(R Z4312 u84 84),Z335,Z335⟩,⟨(R (R Z1280 u27 27) u29 29),(R Z5171 u78 78),(R (R Z1280 u27 27) u29 29),(R (R Z1280 u27 27) u29 29)⟩,⟨(R u43 Z2247 43),Z5775,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3201 126),(R Z7173 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u43 Z516 43),Z4604,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1536 30),(R (R Z5340 u27 27) u84 84),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R Z2484 u128 128),Z6112,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3498,(R (R Z7355 u16 16) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z812,Z4886,Z812,Z812⟩,⟨(R Z1858 u40 40),Z5473,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2676 u84 84),(R (R Z6446 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3762,(R (R Z7642 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R Z4939 u84 84),Z894,Z894⟩,⟨(R u109 Z1925 109),(R (R Z5512 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2757,(R Z6554 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R Z192 u84 84),(R Z4140 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u30 Z1115 30),(R (R Z5080 u78 78) u84 84),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5613,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2979 126),(R Z6930 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z385,(R (R Z4381 u23 23) u87 87),Z385,Z385⟩,⟨(R u30 Z1326 30),Z5216,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2307 45),Z5861,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3322,(R Z7250 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1636 30),(R Z5377 u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2526 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3601,Z7406,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3869,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z4969 u23 23) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u104 Z1981 104),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2793,Z6718,Z2793,Z2793⟩⟩,⟨⟨Z258,(R (R Z4200 u23 23) u87 87),Z258,Z258⟩,⟨Z1201,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2212 43),(R Z5667 u27 27),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3031 107),(R (R Z6970 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4418 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),(R Z5235 u27 27),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2329,(R Z5992 u92 92),Z2329,Z2329⟩,⟨Z3394,(R Z7305 u16 16),Z3394,Z3394⟩⟩,⟨⟨(R u45 Z627 45),Z4800,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1743,(R (R Z5418 u23 23) u87 87),Z1743,Z1743⟩,⟨Z2575,Z6294,Z2575,Z2575⟩,⟨Z3653,(R Z7451 u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4004 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,(R Z4992 u27 27),Z1002,Z1002⟩,⟨(R u104 Z2032 104),(R (R Z5562 u23 23) u87 87),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2841,Z6788,Z2841,Z2841⟩⟩,⟨⟨(R Z298 u78 78),(R Z4274 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1243,(R Z5148 u78 78),Z1243,Z1243⟩,⟨(R u107 Z2235 107),Z5757,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3076,Z7050,Z3076,Z3076⟩⟩,⟨⟨Z489,(R Z4500 u27 27),Z489,Z489⟩,⟨(R u93 Z1503 93),(R Z5324 u84 84),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6062 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3460,(R Z7335 u16 16),Z3460,Z3460⟩⟩,⟨⟨Z752,(R (R Z4823 u23 23) u87 87),Z752,Z752⟩,⟨(R u43 Z1792 43),Z5438,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2645,Z6356,Z2645,Z2645⟩,⟨Z3712,(R (R Z7560 u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,(R Z4074 u27 27),Z159,Z159⟩,⟨(R u30 Z1097 30),Z5029,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u104 Z2088 104),(R (R Z5583 u23 23) u87 87),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u104 Z2885 104),(R (R Z6877 u64 64) u128 128),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z348,(R Z4324 u27 27),Z348,Z348⟩,⟨(R u93 Z1286 93),(R Z5180 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2251 43),Z5782,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R Z7178 u16 16) u92 92),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4632,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1572,(R Z5346 u84 84),Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z6124,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3517,(R (R Z7360 u16 16) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z822,Z4902,Z822,Z822⟩,⟨(R Z1862 u40 40),Z5478,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2680 u84 84),(R Z6454 u92 92),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3767,Z7668,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R (R Z7687 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z827 u78 78),(R Z4913 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1879,Z5493,Z1879,Z1879⟩,⟨(R u113 Z2708 113),Z6480,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z166,Z4092,Z166,Z166⟩,⟨(R u30 Z1103 30),Z5048,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u104 Z2093 104),(R Z5591 u27 27),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u113 Z2928 113),Z6902,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z354,Z4356,Z354,Z354⟩,⟨Z1307,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1307,Z1307⟩,⟨(R u107 Z2272 107),Z5803,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3235 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4684,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R (R Z5353 u27 27) u84 84),Z1604,Z1604⟩,⟨(R u113 Z2511 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R (R Z4952 u23 23) u87 87),Z927,Z927⟩,⟨Z1950,(R (R Z5517 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u126 Z2771 126),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4160 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,(R Z5094 u78 78),Z1128,Z1128⟩,⟨Z2175,Z5622,Z2175,Z2175⟩,⟨Z2987,Z6935,Z2987,Z2987⟩⟩,⟨⟨Z391,(R (R Z4392 u23 23) u87 87),Z391,Z391⟩,⟨Z1353,(R (R Z5222 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z5960,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,(R (R Z7271 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z602,(R (R Z4770 u23 23) u87 87),Z602,Z602⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5384 u84 84),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2532 49),(R Z6248 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,(R Z7413 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,(R (R Z4974 u23 23) u87 87),Z991,Z991⟩,⟨Z1989,(R (R Z5546 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2818,(R Z6748 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z268,Z4240,Z268,Z268⟩,⟨Z1217,(R Z5120 u78 78),Z1217,Z1217⟩,⟨(R u43 Z2223 43),(R Z5679 u27 27),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),(R (R Z6981 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z446 65),Z4431,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R Z5248 u27 27),Z1424,Z1424⟩,⟨(R u45 Z2336 45),Z6016,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3417,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4808,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1768,(R (R Z5424 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u113 Z2604 113),(R Z6310 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3672,(R (R Z7487 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1007,(R Z5001 u27 27),Z1007,Z1007⟩,⟨(R u104 Z2077 104),(R (R Z5568 u23 23) u87 87),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z2862 u64 64),Z6801,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z309,(R Z4284 u84 84),Z309,Z309⟩,⟨(R Z1251 u87 87),(R Z5158 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2240 107),Z5764,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7065 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z505,Z4566,Z505,Z505⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R Z5332 u23 23) u84 84) u87 87),(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨Z2435,Z6088,Z2435,Z2435⟩,⟨Z3467,(R Z7341 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z774,Z4860,Z774,Z774⟩,⟨(R u107 Z1827 107),(R Z5446 u27 27),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,Z6386,Z2651,Z2651⟩,⟨Z3733,(R Z7593 u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4923 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,Z5500,Z1887,Z1887⟩,⟨(R u113 Z2720 113),(R Z6494 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z178,Z4120,Z178,Z178⟩,⟨Z1107,(R Z5067 u78 78),Z1107,Z1107⟩,⟨(R u104 Z2097 104),(R Z5595 u27 27),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2960,(R (R Z6916 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4370 u23 23) u87 87),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u30 Z1314 30),(R Z5207 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2276 107),Z5829,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7201 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4720,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1611 93),(R (R Z5359 u27 27) u84 84),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2515 113),Z6174,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3557,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u84 84),Z4958,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1966 u40 40),(R (R (R Z5523 u23 23) u27 27) u87 87),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u126 Z2777 126),Z6676,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4176 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1137,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1137,Z1137⟩,⟨Z2199,Z5642,Z2199,Z2199⟩,⟨(R u126 Z2991 126),Z6947,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z4405 u23 23) u87 87),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1357 u92 92),(R (R Z5227 u23 23) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2317 109),Z5972,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z7293 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z614 u92 92),(R Z4786 u84 84),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1678,(R Z5393 u84 84),Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R Z6274 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,Z7429,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z995,(R Z4979 u27 27),Z995,Z995⟩,⟨Z2015,(R (R Z5553 u23 23) u87 87),Z2015,Z2015⟩,⟨Z2834,(R Z6767 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z283,(R (R (R Z4259 u23 23) u84 84) u87 87),Z283,Z283⟩,⟨Z1221,(R (R Z5128 u27 27) u78 78),Z1221,Z1221⟩,⟨(R u107 Z2227 107),(R Z5693 u27 27),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,(R (R (R Z7000 u64 64) u92 92) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z471,Z4460,Z471,Z471⟩,⟨Z1428,Z5270,Z1428,Z1428⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6032,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3436,(R Z7325 u16 16),Z3436,Z3436⟩⟩,⟨⟨Z724,(R (R (R Z4814 u23 23) u27 27) u87 87),Z724,Z724⟩,⟨Z1778,(R (R Z5428 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2616 113),Z6330,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3683,(R (R Z7511 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z141,(R Z4050 u78 78),Z141,Z141⟩,⟨(R Z1065 u23 23),Z5015,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u104 Z2081 104),(R (R Z5573 u23 23) u87 87),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2867,(R Z6819 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R Z326 u23 23),(R Z4296 u84 84),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R Z1275 u27 27) u29 29),(R Z5164 u78 78),(R (R Z1275 u27 27) u29 29),(R (R Z1275 u27 27) u29 29)⟩,⟨(R u43 Z2244 43),Z5770,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3117 45),(R (R Z7157 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z510 u78 78),Z4576,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1530 30),(R (R (R Z5336 u23 23) u84 84) u87 87),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6102,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3493,(R Z7351 u16 16),Z3493,Z3493⟩⟩,⟨⟨Z809,Z4873,Z809,Z809⟩,⟨Z1841,(R Z5450 u27 27),Z1841,Z1841⟩,⟨Z2668,Z6404,Z2668,Z2668⟩,⟨Z3759,(R (R Z7629 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R (R Z7831 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4931,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1899 45),Z5507,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2737,(R Z6542 u92 92),Z2737,Z2737⟩⟩,⟨⟨Z189,(R (R (R Z4134 u23 23) u78 78) u87 87),Z189,Z189⟩,⟨(R u30 Z1112 30),(R (R (R Z5076 u27 27) u78 78) u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u104 Z2101 104),Z5610,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R u126 Z2973 126),(R (R Z6922 u16 16) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z380,(R (R (R Z4374 u23 23) u27 27) u87 87),Z380,Z380⟩,⟨Z1321,Z5213,Z1321,Z1321⟩,⟨(R u45 Z2300 45),Z5854,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,(R (R Z7237 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z579,Z4745,Z579,Z579⟩,⟨Z1625,(R Z5374 u84 84),Z1625,Z1625⟩,⟨Z2522,Z6214,Z2522,Z2522⟩,⟨Z3583,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u23 23),Z4965,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1975,(R (R (R Z5527 u23 23) u27 27) u87 87),Z1975,Z1975⟩,⟨Z2787,(R (R Z6708 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),(R Z4192 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1145 u94 94),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2204,(R Z5664 u27 27),Z2204,Z2204⟩,⟨(R u43 Z3005 43),Z6960,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u104 Z399 104),(R (R Z4410 u23 23) u87 87),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1398,(R (R Z5231 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u109 Z2324 109),Z5984,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3384,(R (R Z7297 u16 16) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z618,(R Z4795 u84 84),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5407 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,(R (R Z7443 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3994 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,Z4985,Z999,Z999⟩,⟨(R Z2021 u40 40),(R (R Z5559 u23 23) u87 87),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2838 u87 87),Z6779,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4263 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1227,(R (R Z5134 u27 27) u78 78),Z1227,Z1227⟩,⟨(R u107 Z2232 107),Z5753,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3073 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z478,(R Z4484 u27 27),Z478,Z478⟩,⟨Z1432,Z5300,Z1432,Z1432⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6044,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3452,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4820 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,Z5435,Z1782,Z1782⟩,⟨Z2633,Z6340,Z2633,Z2633⟩,⟨Z3707,Z7547,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4065 u23 23) u87 87),Z156,Z156⟩,⟨(R Z1091 u87 87),Z5023,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z2085 104),(R (R Z5578 u23 23) u87 87),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R u104 Z2878 104),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z341,(R (R Z4314 u23 23) u87 87),Z341,Z341⟩,⟨(R u93 Z1281 93),(R Z5172 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2248 43),Z5776,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7175 u16 16),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4608,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 (R Z1540 u29 29) 30),(R Z5342 u84 84),(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R u49 Z2492 49),Z6114,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,(R (R Z7357 u16 16) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z813,Z4891,Z813,Z813⟩,⟨(R Z1859 u40 40),Z5474,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2677 u84 84),(R (R Z6448 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3763,(R Z7647 u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R (R Z4940 u27 27) u84 84),Z904,Z904⟩,⟨(R u109 Z1930 109),(R (R Z5513 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2759 u62 62),(R Z6556 u92 92),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4142 u27 27) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1122,(R (R Z5083 u78 78) u84 84),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5614,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2982,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4382 u23 23) u87 87),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1327,Z5217,Z1327,Z1327⟩,⟨(R u45 Z2308 45),Z5863,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3324,(R Z7253 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4756 u27 27) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5378 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3602,Z7408,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4970 u23 23) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u104 Z1982 104),(R (R Z5542 u23 23) u87 87),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2795,Z6719,Z2795,Z2795⟩⟩,⟨⟨Z261,Z4204,Z261,Z261⟩,⟨Z1213,(R (R Z5115 u27 27) u78 78),Z1213,Z1213⟩,⟨(R u43 Z2213 43),(R Z5668 u27 27),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3033 107),(R Z6972 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z429,(R (R Z4420 u23 23) u87 87),Z429,Z429⟩,⟨(R Z1408 u92 92),Z5237,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2330 45),Z6002,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u45 Z631 45),(R Z4801 u27 27),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1748,(R (R (R Z5419 u23 23) u27 27) u87 87),Z1748,Z1748⟩,⟨(R u49 Z2576 49),Z6296,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3654,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R Z4993 u27 27),Z1003,Z1003⟩,⟨Z2035,(R (R Z5563 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2844,Z6790,Z2844,Z2844⟩⟩,⟨⟨(R Z299 u78 78),(R Z4276 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1247,(R Z5149 u78 78),Z1247,Z1247⟩,⟨(R u107 Z2236 107),Z5760,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3077 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z495,(R Z4504 u27 27),Z495,Z495⟩,⟨(R u93 Z1504 93),(R (R (R Z5327 u23 23) u84 84) u87 87),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6064 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3462,(R Z7336 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z756,(R (R Z4825 u23 23) u87 87),Z756,Z756⟩,⟨(R u43 Z1793 43),Z5439,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2646,(R Z6362 u92 92),Z2646,Z2646⟩,⟨Z3715,(R Z7568 u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z160,(R Z4076 u27 27),Z160,Z160⟩,⟨Z1098,Z5042,Z1098,Z1098⟩,⟨(R u104 Z2089 104),(R (R Z5585 u23 23) u87 87),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R Z2888 u128 128),(R Z6885 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z349 u87 87),Z4340,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1287 93),(R Z5182 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2252 43),Z5787,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z7181 u16 16),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4636,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,(R Z5347 u84 84),Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z6130 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3519,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3519,Z3519⟩⟩,⟨⟨Z823,(R (R Z4905 u78 78) u84 84),Z823,Z823⟩,⟨(R Z1863 u40 40),Z5483,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2682 49),(R Z6456 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3769,(R (R Z7672 u64 64) u128 128),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),(R Z4914 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u104 Z1880 104),Z5494,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2713 113),Z6484,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z167,Z4100,Z167,Z167⟩,⟨(R u30 Z1104 30),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u104 Z2094 104),(R Z5592 u27 27),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R Z2942 u125 125),Z6903,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z356,Z4360,Z356,Z356⟩,⟨(R u30 Z1308 30),(R Z5195 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2273 107),Z5807,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3236 u64 64),Z7191,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4692,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,(R (R Z5355 u27 27) u84 84),Z1605,Z1605⟩,⟨(R u113 Z2512 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,(R Z7388 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z930 u84 84),Z4953,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1962,(R (R Z5518 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u126 Z2774 126),(R (R Z6626 u64 64) u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4166 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1131,Z1131⟩,⟨Z2176,Z5628,Z2176,Z2176⟩,⟨Z2988,(R Z6936 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4396 u23 23) u87 87),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z5223 u23 23) u27 27) u87 87),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2313 109),Z5962,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z7277 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z604,Z4771,Z604,Z604⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5385 u84 84),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2549 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,Z7419,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,(R (R Z4975 u23 23) u87 87),Z992,Z992⟩,⟨Z1994,(R (R Z5547 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2821,Z6761,Z2821,Z2821⟩⟩,⟨⟨Z271,Z4252,Z271,Z271⟩,⟨Z1218,(R Z5123 u78 78),Z1218,Z1218⟩,⟨(R u43 Z2224 43),(R Z5684 u27 27),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z6987,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z455,Z4432,Z455,Z455⟩,⟨Z1425,(R Z5252 u27 27),Z1425,Z1425⟩,⟨(R u45 Z2338 45),Z6020,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3432,(R Z7320 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4809,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1771,(R (R Z5425 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R Z6312 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3675,(R (R Z7488 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,Z5012,Z1008,Z1008⟩,⟨(R u104 Z2078 104),(R (R Z5569 u23 23) u87 87),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6803,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z315,(R Z4289 u84 84),Z315,Z315⟩,⟨(R (R Z1252 u84 84) u87 87),(R Z5159 u78 78),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u107 Z2241 107),Z5767,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3102 u92 92),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z506 u78 78),Z4568,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R Z5333 u23 23) u84 84) u87 87),(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6092,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3488,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z775,Z4865,Z775,Z775⟩,⟨(R u107 Z1828 107),(R Z5447 u27 27),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2659,Z6392,Z2659,Z2659⟩,⟨Z3735,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4924,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,Z5502,Z1890,Z1890⟩,⟨(R u113 Z2726 113),Z6516,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z182,(R Z4124 u78 78),Z182,Z182⟩,⟨(R u30 Z1109 30),(R Z5072 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u104 Z2098 104),(R Z5597 u27 27),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨Z2962,(R Z6917 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4371 u23 23) u87 87),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u30 Z1318 30),(R (R Z5208 u23 23) u87 87),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2277 107),Z5839,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7210,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z559,(R Z4733 u78 78),Z559,Z559⟩,⟨(R u93 Z1614 93),(R (R Z5360 u27 27) u84 84),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2516 113),Z6178,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3559,(R Z7392 u16 16),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,Z4960,Z934,Z934⟩,⟨(R Z1967 u40 40),(R (R (R Z5524 u23 23) u27 27) u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u126 Z2778 126),Z6680,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4178 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1140,Z1140⟩,⟨Z2201,Z5643,Z2201,Z2201⟩,⟨Z2992,Z6954,Z2992,Z2992⟩⟩,⟨⟨Z396,(R (R Z4407 u23 23) u87 87),Z396,Z396⟩,⟨(R Z1358 u94 94),(R (R Z5228 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,(R Z7294 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4787 u27 27) u84 84),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5396 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6276 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,Z7430,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3980 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z996,Z4981,Z996,Z996⟩,⟨(R Z2017 u40 40),(R (R Z5554 u23 23) u87 87),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2835 u87 87),(R (R Z6769 u16 16) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z285,(R (R (R Z4260 u23 23) u84 84) u87 87),Z285,Z285⟩,⟨(R Z1222 u23 23),(R (R Z5130 u27 27) u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2228 107),(R Z5695 u27 27),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3056,(R (R Z7015 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨Z1429,Z5271,Z1429,Z1429⟩,⟨(R u109 Z2360 109),Z6034,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3437,(R Z7327 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z741,(R (R Z4816 u23 23) u87 87),Z741,Z741⟩,⟨Z1779,(R (R Z5430 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z6332,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3684,Z7517,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z146,(R Z4052 u78 78),Z146,Z146⟩,⟨(R Z1067 u29 29),Z5017,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z2082 104),(R (R Z5574 u23 23) u87 87),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2870,Z6824,Z2870,Z2870⟩⟩,⟨⟨Z328,(R Z4297 u84 84),Z328,Z328⟩,⟨(R (R Z1276 u27 27) u29 29),(R Z5166 u78 78),(R (R Z1276 u27 27) u29 29),(R (R Z1276 u27 27) u29 29)⟩,⟨(R u43 Z2245 43),Z5773,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3119 45),(R (R Z7166 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z511 u78 78),Z4588,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1531 30),(R (R (R Z5337 u23 23) u84 84) u87 87),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6108 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3495,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z810,Z4878,Z810,Z810⟩,⟨Z1847,(R Z5451 u27 27),Z1847,Z1847⟩,⟨Z2671,(R Z6412 u92 92),Z2671,Z2671⟩,⟨Z3760,(R (R Z7631 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R (R Z7845 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4936,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R (R (R Z5509 u23 23) u27 27) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2750,(R Z6550 u92 92),Z2750,Z2750⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1113 30),(R (R Z5078 u78 78) u84 84),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5611,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2976,(R Z6925 u16 16),Z2976,Z2976⟩⟩,⟨⟨Z382,(R (R (R Z4375 u23 23) u27 27) u87 87),Z382,Z382⟩,⟨(R u30 Z1324 30),Z5214,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2301 45),Z5857,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,Z7246,Z3319,Z3319⟩⟩,⟨⟨(R Z586 u16 16),Z4748,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1626 30),(R Z5375 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2523 49),Z6218,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3598,Z7399,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z960 u27 27),(R (R Z4966 u23 23) u87 87),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1979,(R (R (R Z5528 u23 23) u27 27) u87 87),Z1979,Z1979⟩,⟨Z2789,(R Z6715 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z244,Z4193,Z244,Z244⟩,⟨(R Z1146 u94 94),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2205,(R Z5665 u27 27),Z2205,Z2205⟩,⟨(R u43 Z3011 43),(R Z6961 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z400,(R (R Z4411 u23 23) u87 87),Z400,Z400⟩,⟨Z1400,(R (R Z5232 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u109 Z2326 109),Z5988,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,(R Z7302 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u45 Z622 45),(R Z4798 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1731,(R Z5408 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,(R Z7448 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3996 u23 23) u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1000,Z4986,Z1000,Z1000⟩,⟨Z2022,(R (R Z5560 u23 23) u87 87),Z2022,Z2022⟩,⟨(R Z2839 u87 87),Z6781,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z296,(R Z4264 u84 84),Z296,Z296⟩,⟨Z1241,(R (R Z5135 u27 27) u78 78),Z1241,Z1241⟩,⟨(R u107 Z2233 107),Z5755,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3074 u64 64),(R (R Z7035 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z480,(R Z4492 u27 27),Z480,Z480⟩,⟨Z1433,Z5309,Z1433,Z1433⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6054,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3454,(R Z7332 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4821 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,Z5436,Z1784,Z1784⟩,⟨Z2636,(R (R Z6346 u64 64) u128 128),Z2636,Z2636⟩,⟨Z3708,Z7557,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4067 u23 23) u87 87),Z157,Z157⟩,⟨Z1095,Z5026,Z1095,Z1095⟩,⟨(R u104 Z2086 104),(R (R Z5580 u23 23) u87 87),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2879,(R (R Z6868 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z344,(R (R Z4316 u23 23) u87 87),Z344,Z344⟩,⟨Z1283,(R Z5178 u78 78),Z1283,Z1283⟩,⟨(R u43 Z2249 43),Z5778,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R Z7176 u16 16),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u43 Z521 43),Z4620,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),(R Z5343 u84 84),(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,⟨(R u49 Z2499 49),Z6116,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3501,(R (R Z7358 u16 16) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z820,Z4898,Z820,Z820⟩,⟨(R Z1860 u40 40),Z5476,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R Z2678 u84 84),Z6450,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3764,(R Z7648 u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,(R Z4942 u84 84),Z906,Z906⟩,⟨(R u109 Z1931 109),(R (R Z5514 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2762 126),(R Z6560 u92 92),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z194,(R (R Z4144 u27 27) u78 78),Z194,Z194⟩,⟨Z1124,(R (R Z5084 u78 78) u84 84),Z1124,Z1124⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5616,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2983 126),Z6932,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z387,(R (R Z4383 u23 23) u87 87),Z387,Z387⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨(R u45 Z2309 45),Z5865,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,(R Z7254 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z591 u16 16),(R Z4758 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1659,(R Z5381 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z6236 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3603,(R (R Z7410 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4971 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u104 Z1985 104),(R (R Z5543 u23 23) u87 87),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2801,(R (R Z6730 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z262,Z4220,Z262,Z262⟩,⟨Z1214,(R Z5117 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2214 43),(R Z5669 u27 27),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),Z6977,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4421 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5241,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2331 45),Z6010,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,(R Z7308 u16 16),Z3399,Z3399⟩⟩,⟨⟨(R u109 Z657 109),Z4804,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1749,(R (R Z5421 u23 23) u87 87),Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6300,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3656,Z7480,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R Z4994 u27 27),Z1004,Z1004⟩,⟨Z2038,(R (R Z5565 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2847,(R (R Z6792 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z300,(R Z4280 u84 84),Z300,Z300⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5151 u78 78),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u107 Z2237 107),Z5761,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3078 u64 64),(R Z7056 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z499,(R Z4512 u27 27),Z499,Z499⟩,⟨(R u93 Z1506 93),(R (R (R (R Z5328 u23 23) u27 27) u84 84) u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6082,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3463,(R Z7338 u16 16),Z3463,Z3463⟩⟩,⟨⟨Z758,(R Z4826 u27 27),Z758,Z758⟩,⟨(R u107 Z1815 107),Z5440,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,(R Z6364 u92 92),Z2647,Z2647⟩,⟨Z3716,Z7574,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,Z4082,Z161,Z161⟩,⟨(R u30 Z1100 30),Z5043,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u104 Z2090 104),(R Z5588 u27 27),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2893,Z6889,Z2893,Z2893⟩⟩,⟨⟨(R Z350 u87 87),Z4348,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1292 93),(R Z5183 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2269 107),Z5792,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,(R Z7183 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z545 107),Z4648,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1599 93),(R Z5348 u84 84),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2508 113),(R Z6132 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3521,(R Z7372 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R Z824 u78 78),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u104 Z1870 104),Z5484,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u49 Z2688 49),Z6466,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3771,(R (R Z7681 u64 64) u128 128),Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29614 ok29614)
