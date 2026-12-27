import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s30051 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 878304192522305566) (lf 548875) (lf 548875)) (node (lf 1071961176328683662) (lf 138549069316126) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1080987069898670284) (lf 8855392028460266979400) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 68727329300565)) (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (node (lf 1423172670715281452) (lf 8265006128515753967656) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101305037) (lf 104463134605326) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703836)) (node (node (lf 1269907) (lf 1135020366734786638) (lf 1269907) (lf 1269907)) (node (lf 55531042054213) (lf 113261912113206) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257831) (lf 1704016) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 31338833174565) (lf 1144014369366392856) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 9371810780636921724982) (lf 59928551710789) (lf 59928551710789)) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 918841537642201128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104730989123407757334) (lf 9297996769550045495326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 9298113889528636407886) (lf 974937) (lf 974937)) (lf 2089207)) (node (node (lf 13892706439) (lf 927841589735833654) (lf 13892706439) (lf 13892706439)) (node (lf 35738356244511) (lf 123156845821996) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272273) (lf 103365099356196) (lf 15101272273) (lf 15101272273)) (lf 140204511772862)) (node (node (lf 1302559) (lf 774706000279355416) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 112163071557696) (lf 5302198343) (lf 5302198343)) (node (lf 132506789388457) (lf 107764756545596) (lf 132506789388457) (lf 132506789388457)) (lf 3473729)) (node (node (lf 101716168319113) (lf 918844280247222296) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 7527136375461634375738) (lf 1695823) (lf 1695823)) (lf 13503584176538450182222) (lf 3416479))) (node (node (node (lf 2617368583) (lf 878304193461829676) (lf 2617368583) (lf 2617368583)) (node (lf 31339772715033) (lf 9298086841542593069086) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 93467615510536) (lf 5973385241) (lf 5973385241)) (lf 1108019664322756792)) (node (node (lf 801725406134829203) (lf 1080966176089964602) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 140200686117023) (lf 7822257251347178405932) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 114360618450986) (lf 1925283) (lf 1925283)) (lf 3162383)) (node (node (lf 352291) (lf 927833887449874456) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 131955086458956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846266603) (lf 3457357)) (node (node (lf 12550758539) (lf 1144030862041055256) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 7822347331036307374138) (lf 53331750412365) (lf 53331750412365)) (lf 1974385) (lf 107212987154456))) (node (node (node (lf 4899282953) (lf 12214362166) (lf 4899282953) (lf 4899282953)) (node (lf 138001394393267) (lf 131952670539816) (lf 138001394393267) (lf 138001394393267)) (node (lf 1558312547454107674) (lf 103363220307976) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 16846315707)) (node (node (lf 12282224791) (lf 927851485340483656) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028284) (lf 9298086849239174463532) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 107764756545596) (lf 15638241477) (lf 15638241477)) (lf 3473695)) (node (node (lf 1026915284114751620) (lf 12885426200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7969930299079227113608) (lf 139654083887216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68726792233005) (lf 3408225)) (node (node (lf 1062952877763674276) (lf 7379472335485979164702) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 7822347334334842257472) (lf 6510223433) (lf 6510223433)) (lf 132507124990184) (lf 131952334995480)))) (node (node (node (node (lf 1204357) (lf 918823944785068062) (lf 1204357) (lf 1204357)) (node (lf 133603213631667) (lf 7379517371482252951582) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 9298167929425630068808) (lf 64327135043605) (lf 64327135043605)) (lf 16443662549)) (node (node (lf 630789) (lf 16912449571) (lf 630789) (lf 630789)) (node (lf 12953559227) (lf 7600977385056530694184) (lf 12953559227) (lf 12953559227)) (node (lf 16980353237) (lf 114358739402766) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 10671579275) (lf 1135023667417153620) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 138550679928886) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 130857722298476) (lf 15503777959) (lf 15503777959)) (lf 3277113)) (node (node (lf 57728185999399) (lf 927843783054671896) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082885) (lf 7600977392753112088630) (lf 114912724082885) (lf 114912724082885)) (lf 9298240007368015970476) (lf 3457393))) (node (node (node (lf 303109) (lf 1144021519011135528) (lf 303109) (lf 303109)) (node (lf 101717107957911) (lf 8855301933377975222302) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 9372026966613175435342) (lf 974871) (lf 974871)) (lf 16577880247)) (node (node (lf 663567) (lf 1080963977066709046) (lf 663567) (lf 663567)) (node (lf 69823350956063) (lf 6863008545114027376684) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 1343524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371)) (node (node (lf 1288063580368977934) (lf 864777994168942616) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 15503794375) (lf 131954281152576) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 8707800055974254477374) (lf 16175145161) (lf 16175145161)) (lf 3178821)) (node (node (lf 1044936279962468516) (lf 1144024264971190296) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12322920481182758518798) (lf 9298023806540972556346) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 132507192058063) (lf 3539325))) (node (node (node (lf 13355786375) (lf 954857689941966892) (lf 13355786375) (lf 13355786375)) (node (lf 12953526455) (lf 9298239963929923944478) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 103363220307976) (lf 15101272277) (lf 15101272277)) (lf 8523849851)) (node (node (lf 1243006692703223812) (lf 1144021520219095098) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12819325087) (lf 9371783753541599313964) (lf 12819325087) (lf 12819325087)) (node (lf 8929278100447367282850) (lf 1392682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065)) (node (node (lf 1400995) (lf 819749693805658136) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 123159127523406) (lf 128106595147973) (lf 128106595147973)) (lf 16040943819) (lf 3539279)) (node (node (lf 3020251173) (lf 1144046255204073496) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434569) (lf 9371873833230728282170) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695761) (lf 1335320))) (node (node (node (lf 92368171745412) (lf 13087752250) (lf 92368171745412) (lf 92368171745412)) (node (lf 138001260109995) (lf 7084369471799921393704) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 107761266884616) (lf 2056395) (lf 2056395)) (lf 68727732084797)) (node (node (lf 31337759285257) (lf 1080973874818842696) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575609) (lf 9298113870836938735660) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 130854501072956) (lf 15906676901) (lf 15906676901)) (lf 3195173)) (node (node (lf 88859811120682653817520134) (lf 14227767320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443753096) (lf 7527109351664846848054) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127639757) (lf 3514795)) (node (node (lf 16040419495) (lf 8855211861385427648542) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 9298113881832055013440) (lf 123709085573325) (lf 123709085573325)) (lf 132506990739664) (lf 139648916504600)))) (node (node (node (node (lf 1204359) (lf 1008913529518686238) (lf 1204359) (lf 1204359)) (node (lf 1089971177395601554) (lf 9297978755151535980574) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771141) (lf 8855365009061525962828) (lf 134704738771141) (lf 134704738771141)) (lf 16443547861)) (node (node (lf 2080497675) (lf 17046683683) (lf 2080497675) (lf 2080497675)) (node (lf 16980091067) (lf 9371900844932887904296) (lf 16980091067) (lf 16980091067)) (node (lf 2072797) (lf 1212436) (lf 2072797) (lf 2072797)) (lf 1720444884832141374)) (node (node (lf 1269909) (lf 1135030262339436640) (lf 1269909) (lf 1269909)) (node (lf 125908377247941) (lf 112162668904506) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 103366038880306) (lf 62129453998121) (lf 62129453998121)) (lf 3178813)) (node (node (lf 57728185999369) (lf 1135009369000722456) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960662733) (lf 7822347328837284118582) (lf 130306960662733) (lf 130306960662733)) (lf 69826572574827) (lf 3178869))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 7600959365160463040542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 9372081013107238862932) (lf 1777815) (lf 1777815)) (lf 16577896633)) (node (node (lf 1204243) (lf 1144021519950659638) (lf 1204243) (lf 1204243)) (node (lf 69823216672799) (lf 7822239236948668891180) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 101166210285606) (lf 1876163) (lf 1876163)) (lf 3260675)) (node (node (lf 12819095695) (lf 954849988058529816) (lf 12819095695) (lf 12819095695)) (node (lf 15503777927) (lf 113263120072776) (lf 15503777927) (lf 15503777927)) (node (lf 8855486620552901755048) (lf 134153170223166) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375433)) (node (node (lf 1400875) (lf 1135019264605519896) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 8265042167208377647162) (lf 131405666967695) (lf 131405666967695)) (lf 16175194319) (lf 3441023))) (node (node (node (lf 13356032135) (lf 1080958479508570156) (lf 13356032135) (lf 13356032135)) (node (lf 1531963) (lf 100066832859176) (lf 1531963) (lf 1531963)) (node (lf 1843417) (lf 127552476479496) (lf 1843417) (lf 1843417)) (lf 8523833403)) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 8855337969871575646252) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 103365502009386) (lf 7047258181) (lf 7047258181)) (lf 3408153)) (node (node (lf 10773348921001831055364) (lf 927836086473162776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 123159530176596) (lf 128107132035269) (lf 128107132035269)) (lf 9224444023324234301610) (lf 3490133)) (node (node (lf 7315234853) (lf 6862945487022662680606) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 9298167921729048674362) (lf 7583965263) (lf 7583965263)) (lf 1657386792662171728) (lf 107214866432024))) (node (node (node (lf 109962438189188) (lf 13087801408) (lf 109962438189188) (lf 109962438189188)) (node (lf 9224227824150619963546) (lf 7379535391378320605224) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 6272631653468280750094) (lf 1810525) (lf 1810525)) (lf 14020088513050675216444)) (node (node (lf 10330573028832560988168) (lf 954875284275494988) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1556542) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211559)) (node (node (lf 15503532199) (lf 17046683672) (lf 15503532199) (lf 15503532199)) (node (lf 99740291179273090748661770) (lf 8855274924974350483510) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507057823949) (lf 3228003)) (node (node (lf 12819161231) (lf 102265185058846) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353743) (lf 7600977402648716738632) (lf 132506252353743) (lf 132506252353743)) (lf 16846332147) (lf 774706000279396382)))) (node (node (node (node (lf 1335435) (lf 1144021518340046878) (lf 1335435) (lf 1335435)) (node (lf 34638441930803) (lf 7527109338470707314718) (lf 34638441930803) (lf 34638441930803)) (node (lf 990910679573102740) (lf 9371954907919625748556) (lf 990910679573102740) (lf 990910679573102740)) (lf 8523800691)) (node (node (lf 10671480971) (lf 878304194132918326) (lf 10671480971) (lf 10671480971)) (node (lf 16980091053) (lf 109962706092076) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323098192) (lf 93469494558756) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 140204578889919)) (node (node (lf 1810581) (lf 1144052852273938467) (lf 1810581) (lf 1810581)) (node (lf 8412634141899923931268) (lf 131953878499386) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 7010609525898806263864) (lf 15638257865) (lf 15638257865)) (lf 3350935)) (node (node (lf 101716168335525) (lf 927847081589604376) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062963875027697860) (lf 9298113876334496874550) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 69826572574799) (lf 3187075))) (node (node (node (lf 13221666949) (lf 878301994438541356) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 9371846796239801221150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254427353238) (lf 90169080578056) (lf 135254427353238) (lf 135254427353238)) (lf 15638143161)) (node (node (lf 10403094675) (lf 918841538850160698) (lf 10403094675) (lf 10403094675)) (node (lf 12953575607) (lf 9371765739143089799212) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1359910) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 1843393) (lf 11274616856) (lf 1843393) (lf 1843393)) (node (lf 44535120437257) (lf 139651399532616) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255299691) (lf 130855843250256) (lf 8255299691) (lf 8255299691)) (lf 3244363)) (node (node (lf 12550774955) (lf 1080977167783411736) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416623758) (lf 8265060181606887161914) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114718439) (lf 107212987195422))) (node (node (node (lf 1677795333) (lf 1144008871808360492) (lf 1677795333) (lf 1677795333)) (node (lf 33539064487979) (lf 112161460944936) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 8560090965708674318344) (lf 761883) (lf 761883)) (lf 16980598971)) (node (node (lf 3691241495) (lf 1135012670153392192) (lf 3691241495) (lf 3691241495)) (node (lf 1581121) (lf 8855355984270085161004) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 134151828045866) (lf 7852564517) (lf 7852564517)) (lf 3522841)) (node (node (lf 774711505958748292) (lf 1135001672419213336) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595131529) (lf 131956428636256) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930661) (lf 3359067)) (node (node (lf 103365704237220) (lf 9371702681051725103134) (lf 103365704237220) (lf 103365704237220)) (node (lf 62128917192781) (lf 9372080998813587701818) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107217) (lf 113260637044760))) (node (node (node (lf 10403045515) (lf 13825761358) (lf 10403045515) (lf 10403045515)) (node (lf 35738222026797) (lf 8855274917277769089064) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820749) (lf 114358739402766) (lf 6241820749) (lf 6241820749)) (lf 139105067245805)) (node (node (lf 2080595979) (lf 1144026466477916236) (lf 2080595979) (lf 2080595979)) (node (lf 1630403) (lf 102266795671606) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1605700) (lf 7449927719) (lf 7449927719)) (lf 3195179)) (node (node (lf 15503646887) (lf 927841584031383576) (lf 15503646887) (lf 15503646887)) (node (lf 15772278987) (lf 7600923349557583544374) (lf 15772278987) (lf 15772278987)) (lf 132507057627309) (lf 3211625)) (node (node (lf 130854635782310) (lf 113260301500446) (lf 130854635782310) (lf 130854635782310)) (node (lf 132506252353737) (lf 7822347338732888768584) (lf 132506252353737) (lf 132506252353737)) (lf 16846315699) (lf 10940039198))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307491057238046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 139648580960286) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670280) (lf 9298113886230101524552) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1675407238955417700)) (node (node (lf 909820593553129611) (lf 15033983072) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1423205656064114732) (lf 9298023796645367906344) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16980386013) (lf 7674728318260832927758) (lf 16980386013) (lf 16980386013)) (lf 1139548161054703804)) (node (node (lf 1269899) (lf 1135020368882270286) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 116560447045686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 129757942218856) (lf 16577847527) (lf 16577847527)) (lf 3506487)) (node (node (lf 22542605918217) (lf 864793387331960856) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996997) (lf 8855337975369133785142) (lf 5167996997) (lf 5167996997)) (lf 9298240007368016167116) (lf 3375473))) (node (node (node (lf 2483101701) (lf 1008913530189774888) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730988573316399126) (lf 9371783745845017919518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729111) (lf 9371900865823608832078) (lf 729111) (lf 729111)) (lf 2023655)) (node (node (lf 13892837519) (lf 927848737836482614) (lf 13892837519) (lf 13892837519)) (node (lf 69823350956091) (lf 131952938975276) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709823844560) (lf 114360215797796) (lf 123709823844560) (lf 123709823844560)) (lf 140204511707326)) (node (node (lf 1288046537603203086) (lf 10603446296) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 6912811079) (lf 113262583201856) (lf 6912811079) (lf 6912811079)) (node (lf 15638241481) (lf 114361826410556) (lf 15638241481) (lf 15638241481)) (lf 3506497)) (node (node (lf 128105521160357) (lf 927851479636181016) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920481182758551622) (lf 7600923351756606799930) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 140203907735787) (lf 3441021))) (node (node (node (lf 9597689991) (lf 900827139401121836) (lf 9597689991) (lf 9597689991)) (node (lf 35737953443865) (lf 8265096195010743402526) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 8560054936911655288840) (lf 6510288969) (lf 6510288969)) (lf 135255501242552)) (node (node (lf 1220629) (lf 1080971125435793466) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 8264979109117012951084) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 127554758180906) (lf 1990851) (lf 1990851)) (lf 3375377)) (node (node (lf 417827) (lf 1134999473395925016) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 138552156323916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726091) (lf 3359055)) (node (node (lf 15772115115) (lf 1080987063388209176) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434573) (lf 8265069188806141919290) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946281) (lf 107213658325016))) (node (node (node (lf 40134926082057) (lf 13087719478) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001394393259) (lf 138549740404776) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810635) (lf 7674701293364533772296) (lf 1810635) (lf 1810635)) (lf 16846250171)) (node (node (lf 12282159239) (lf 927851487487967304) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028280) (lf 9371873825534146887724) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 114361826410556) (lf 15638241445) (lf 15638241445)) (lf 3490079)) (node (node (lf 1368103) (lf 13422362648) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 139654889193596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091627) (lf 3440993)) (node (node (lf 129754989961380) (lf 7600833264370896437278) (lf 129754989961380) (lf 129754989961380)) (node (lf 7583965257) (lf 8265069192104676802624) (lf 7583965257) (lf 7583965257)) (lf 1085498367919587536) (lf 131954482479128)))) (node (node (node (node (lf 1335429) (lf 918841536971112478) (lf 1335429) (lf 1335429)) (node (lf 133602945163411) (lf 7527091324072197799966) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544308438262711230532) (lf 9298239987019668127816) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 139104664576213)) (node (node (lf 630829) (lf 16912769148) (lf 630829) (lf 630829)) (node (lf 139101174472891) (lf 9298077839840896450600) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810645) (lf 129751902421006) (lf 1810645) (lf 1810645)) (lf 1139544861982818492)) (node (node (lf 12550660251) (lf 1144030864524427348) (lf 12550660251) (lf 12550660251)) (node (lf 112713432342661) (lf 139650191573046) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 1933420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 57727112241161) (lf 954865381221548056) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 8265060179407863906358) (lf 130306155323595) (lf 130306155323595)) (lf 9298226494919463764140) (lf 3482023))) (node (node (node (lf 565253) (lf 11543085091) (lf 565253) (lf 565253)) (node (lf 105015777091735) (lf 9298023791147809767454) (lf 105015777091735) (lf 105015777091735)) (node (lf 1540295949652901910) (lf 9372081009808703979598) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 17114783975)) (node (node (lf 5435940873) (lf 1080971125167358006) (lf 5435940873) (lf 5435940873)) (node (lf 34638576148511) (lf 7379517379178834346028) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 8707709969688055742500) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 10551816850382935736334) (lf 900806791724777496) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13490512007) (lf 138551351017536) (lf 13490512007) (lf 13490512007)) (node (lf 16175145129) (lf 114361960628286) (lf 16175145129) (lf 16175145129)) (lf 3195205)) (node (node (lf 1044928033423917192) (lf 927853678659469336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322920480632667160590) (lf 9371810782835944980538) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16175194343) (lf 3359103))) (node (node (node (lf 10134610055) (lf 954870334929666092) (lf 10134610055) (lf 10134610055)) (node (lf 12416639145) (lf 9372026940224896368670) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 104462731952136) (lf 14564368585) (lf 14564368585)) (lf 8389615675)) (node (node (lf 14295408787) (lf 918839888039215168) (lf 14295408787) (lf 14295408787)) (node (lf 17114325179) (lf 7527172396562072010796) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 97867943788586) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 1466531) (lf 837764092583575576) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 131955220676686) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787) (lf 3375445)) (node (node (lf 4094009387) (lf 1144052852273938456) (lf 4094009387) (lf 4094009387)) (node (lf 5436465225) (lf 8265096210403906191418) (lf 5436465225) (lf 5436465225)) (lf 13577312605488510992464) (lf 1597464))) (node (node (node (lf 109960357789828) (lf 12885426211) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010609527555859234970) (lf 7600878305864728363048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1663131) (lf 8707800026287440527368) (lf 1663131) (lf 1663131)) (lf 68727329366077)) (node (node (lf 10330428896601853558792) (lf 1135017070347386952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559225) (lf 9371900847131911159852) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 1540156) (lf 16443547845) (lf 16443547845)) (lf 3227941)) (node (node (lf 10847144912192639614982) (lf 15033171992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 7600896327959819272246) (lf 1663051) (lf 1663051)) (lf 139104127639725) (lf 3539297)) (node (node (lf 12819193999) (lf 9297933719155262193694) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595533) (lf 9298239982621621616704) (lf 132505178595533) (lf 132505178595533)) (lf 7852679219) (lf 139651063988248)))) (node (node (node (node (lf 1335431) (lf 1080971123556745246) (lf 1335431) (lf 1335431)) (node (lf 1089973376418857106) (lf 9371765731446508404766) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311307415701) (lf 9371873843126332932172) (lf 119311307415701) (lf 119311307415701)) (lf 139104664461525)) (node (node (lf 2080497671) (lf 17046986878) (lf 2080497671) (lf 2080497671)) (node (lf 12953559213) (lf 100067101294636) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 104463537258516) (lf 1843297) (lf 1843297)) (lf 1720444884832075838)) (node (node (lf 1548443) (lf 1135030264486920288) (lf 1548443) (lf 1548443)) (node (lf 117111747289221) (lf 113262180548666) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040680) (lf 104465550524466) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244349)) (node (node (lf 10920724715757726105608) (lf 1144016568389681176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130306960629957) (lf 8855364996966898057270) (lf 130306960629957) (lf 130306960629957)) (lf 62129856929871) (lf 3228021))) (node (node (node (lf 11074084997) (lf 819749693805658147) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925142) (lf 7822320294045380313118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 9298240000213807661152) (lf 2023623) (lf 2023623)) (lf 16443580633)) (node (node (lf 1543675923) (lf 864793393975787578) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405495) (lf 8264961094718503436332) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876131) (lf 103365233573926) (lf 1876131) (lf 1876131)) (lf 3293443)) (node (node (lf 855771350710796430) (lf 1080950779503951896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 114362363281476) (lf 1925227) (lf 1925227)) (lf 3408201)) (node (node (lf 10994736881380184383522) (lf 1144026463994478616) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1071971074416656582) (lf 8855337977568157040698) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 140203773485263) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 1080971124496269356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638710399027) (lf 102265856147496) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777865) (lf 129751499767816) (lf 1777865) (lf 1777865)) (lf 17114833147)) (node (node (lf 2080579607) (lf 1008913531800387648) (lf 2080579607) (lf 2080579607)) (node (lf 140200551833759) (lf 9298059827641410191404) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 104465013653546) (lf 7047258149) (lf 7047258149)) (lf 3424537)) (node (node (lf 10773348923200854310916) (lf 954857684640038936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 131955623329876) (lf 114912455598217) (lf 114912455598217)) (lf 1941613) (lf 3359063)) (node (node (lf 7315365933) (lf 7084306415907579953182) (lf 7315365933) (lf 7315365933)) (node (lf 53331750395977) (lf 9371954898024021098554) (lf 53331750395977) (lf 53331750395977)) (lf 1657386792662138960) (lf 107215269134360))) (node (node (node (lf 1138699) (lf 13423370312) (lf 1138699) (lf 1138699)) (node (lf 9224218816401005428890) (lf 7527109343968265453608) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 90169483231246) (lf 6510321749) (lf 6510321749)) (lf 14020088513050138345532)) (node (node (lf 10330573028832560971784) (lf 1008918479804039244) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 9298239971626505338924) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 114362363281476) (lf 7449944167) (lf 7449944167)) (lf 3326247)) (node (node (lf 100616656707719) (lf 837769590141796376) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893214411) (lf 9297996782744185028662) (lf 13893214411) (lf 13893214411)) (lf 132507057823917) (lf 3260771)) (node (node (lf 16040386703) (lf 105563719991326) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556937) (lf 8265060189303468556360) (lf 123709085556937) (lf 123709085556937)) (lf 16443662515) (lf 774708756708950046)))) (node (node (node (node (lf 1597579) (lf 13087604776) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 7822257243650597011486) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716052) (lf 9372081008709192351820) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 8523800679)) (node (node (lf 113810124955787) (lf 864791194952532022) (lf 113810124955787) (lf 113810124955787)) (node (lf 1135012671898730668) (lf 112161729380396) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 193520556802136) (lf 6936741473815424745508) (lf 193520556802136) (lf 193520556802136)) (lf 140204578824383)) (node (node (lf 1810621) (lf 1144052852273938499) (lf 1810621) (lf 1810621)) (node (lf 8412670170696942895236) (lf 138550948364346) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 114361557975096) (lf 15638257833) (lf 15638257833)) (lf 3375425)) (node (node (lf 128104447402149) (lf 1080969471201902616) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298815690) (lf 9298167919530025418806) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 69826438324303) (lf 3219847))) (node (node (node (lf 13221798021) (lf 837764092583575587) (lf 13221798021) (lf 13221798021)) (node (lf 1515577) (lf 9298077834343338311710) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 90169080578056) (lf 1777753) (lf 1777753)) (lf 135256306680024)) (node (node (lf 12013707411) (lf 927843788759089210) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 7379535393577343860780) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892515) (lf 114360350015526) (lf 1892515) (lf 1892515)) (lf 3178765)) (node (node (lf 15033958558) (lf 837761893560287256) (lf 15033958558) (lf 15033958558)) (node (lf 57729259970569) (lf 113263388508236) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 134154378182736) (lf 7449960523) (lf 7449960523)) (lf 3342667)) (node (node (lf 11611234443) (lf 1135020364117164056) (lf 11611234443) (lf 11611234443)) (node (lf 1071970524325265550) (lf 8855355991966666555450) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16040911055) (lf 107214597963811))) (node (node (node (lf 40133852209157) (lf 1144021519279570988) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638576115755) (lf 113260972589096) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 97865662087176) (lf 1007691) (lf 1007691)) (lf 17114816755)) (node (node (lf 10671546515) (lf 1135014321366990912) (lf 10671546515) (lf 10671546515)) (node (lf 35738356260921) (lf 9371864818334892130348) (lf 35738356260921) (lf 35738356260921)) (node (lf 6778560549) (lf 1458226) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 1026915284316102818) (lf 1144008871808172056) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 119311039013001) (lf 138553498501216) (lf 119311039013001) (lf 119311039013001)) (lf 68727060930637) (lf 3391835)) (node (node (lf 1062952877763674276) (lf 94568603549726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223437) (lf 8855355995265201438784) (lf 6510223437) (lf 6510223437)) (lf 132507192074449) (lf 113262784528408))) (node (node (node (lf 11476787339) (lf 13826023502) (lf 11476787339) (lf 11476787339)) (node (lf 68723839311931) (lf 9371783751342576058408) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369941) (lf 1163278) (lf 8389369941) (lf 8389369941)) (lf 139105067180221)) (node (node (lf 3959676955) (lf 1144026468625399884) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 127557308317776) (lf 16040927463) (lf 16040927463)) (lf 3326251)) (node (node (lf 15503515783) (lf 1008906378532012056) (lf 15503515783) (lf 15503515783)) (node (lf 13893197963) (lf 7822284278442500816950) (lf 13893197963) (lf 13893197963)) (lf 139104127590605) (lf 3342697)) (node (node (lf 130853293572238) (lf 116558836432926) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855446076609906966728) (lf 8855365006862502707272) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1126035163149394098) (lf 13087522846))))) (node (node (node (node (node (lf 1106053) (lf 900809546275553310) (lf 1106053) (lf 1106053)) (node (lf 11289920813158002606098) (lf 6863008537417445982238) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080987069898653896) (lf 9371900862525073948744) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1675403390463279188)) (node (node (lf 630795) (lf 16107462768) (lf 630795) (lf 630795)) (node (lf 1423205656265465900) (lf 9371810772940340330536) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1843421) (lf 107761669537806) (lf 1843421) (lf 1843421)) (lf 1139548161054572732)) (node (node (lf 1532059) (lf 1008922877850550356) (lf 1532059) (lf 1532059)) (node (lf 97926681115941660810297348) (lf 123157516910646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 130857453863016) (lf 16040911047) (lf 16040911047)) (lf 3178809)) (node (node (lf 57727112241189) (lf 900822184887795736) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315497029) (lf 9298059833138968330294) (lf 7315497029) (lf 7315497029)) (lf 9298240007368016167084) (lf 3408241))) (node (node (node (lf 4630585349) (lf 1135014319756378152) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091763) (lf 7527136360068471586846) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 9298167932724164952142) (lf 974919) (lf 974919)) (lf 2023607)) (node (node (lf 927828394254614662) (lf 954870335600754742) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35738356211743) (lf 138550008840236) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 127554355527716) (lf 876645) (lf 876645)) (lf 140204243271870)) (node (node (lf 1288063580369010710) (lf 819741997224149016) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4899528711) (lf 116561118134336) (lf 4899528711) (lf 4899528711)) (node (lf 15638241449) (lf 129754989428796) (lf 15638241449) (lf 15638241449)) (lf 3522881)) (node (node (lf 128104447385737) (lf 954873077803057176) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322785372643846045710) (lf 7822284280641524072506) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 16175194347) (lf 3473789))) (node (node (node (lf 10134560903) (lf 918828892922937388) (lf 10134560903) (lf 10134560903)) (node (lf 1405158271937331240) (lf 9298113863140357341214) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510288921) (lf 93467615510536) (lf 6510288921) (lf 6510288921)) (lf 134155989614776)) (node (node (lf 46730922074131) (lf 1135009371618508858) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911309471) (lf 8855274919476792344620) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990819) (lf 129753781469226) (lf 1990819) (lf 1990819)) (lf 3440913)) (node (node (lf 1351843) (lf 1144006672784883736) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485861384) (lf 139651667968076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726059) (lf 3440975)) (node (node (lf 8633913990596238000266) (lf 1144037459110920216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465229) (lf 8855364999165921312826) (lf 5436465229) (lf 5436465229)) (lf 62129856946257) (lf 94568939094040))) (node (node (node (lf 110512261111943) (lf 12483584058) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015911211163) (lf 139649252048936) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 104462731952136) (lf 2056413) (lf 2056413)) (lf 9372081034555501134010)) (node (node (lf 819742003734659206) (lf 954873085252239432) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223011896) (lf 8265096202707324796972) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443613413) (lf 127555966140476) (lf 16443613413) (lf 16443613413)) (lf 3522847)) (node (node (lf 10847144912192706764834) (lf 13690830872) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262138234951729288) (lf 7084387493895012302902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057873101) (lf 3473761)) (node (node (lf 12819194023) (lf 7822194193255813709854) (lf 12819194023) (lf 12819194023)) (node (lf 7584096337) (lf 9298086860234290741312) (lf 7584096337) (lf 7584096337)) (lf 132507124990160) (lf 138549404860440)))) (node (node (node (node (lf 1597573) (lf 954870333990141982) (lf 1597573) (lf 1597573)) (node (lf 837769598262853778) (lf 7600878300367170224158) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544200349672429617172) (lf 9372026963314640552008) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 16980549861)) (node (node (lf 1207006484530020356) (lf 16912449603) (lf 1207006484530020356) (lf 1207006484530020356)) (node (lf 12685107373) (lf 9371864816135868874792) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 7231862348601457147924) (lf 16980353229) (lf 16980353229)) (lf 2089087)) (node (node (lf 12550627475) (lf 1144030866671910996) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 105565599039546) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 1949806) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 57728185999397) (lf 1008908577555300376) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 9298077847537477845046) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007367613317292) (lf 3506545))) (node (node (node (lf 4630683653) (lf 11544059948) (lf 4630683653) (lf 4630683653)) (node (lf 135802505339063) (lf 9371810767442782191646) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777863) (lf 9298167936022699835476) (lf 1777863) (lf 1777863)) (lf 17114783927)) (node (node (lf 663561) (lf 1135014320695902262) (lf 663561) (lf 663561)) (node (lf 69823216705591) (lf 7527091331768779194412) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 114360215797796) (lf 1925349) (lf 1925349)) (lf 3227907)) (node (node (lf 10671546511) (lf 918821190502694936) (lf 10671546511) (lf 10671546511)) (node (lf 15503843527) (lf 139650862661696) (lf 15503843527) (lf 15503843527)) (node (lf 132506789159081) (lf 129755123646526) (lf 132506789159081) (lf 132506789159081)) (lf 3227973)) (node (node (lf 1044936279962468488) (lf 1008918473160097816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967755) (lf 7600959380553625829434) (lf 131405666967755) (lf 131405666967755)) (lf 140203907735759) (lf 3383707))) (node (node (node (lf 11208351879) (lf 1008900885470511148) (lf 11208351879) (lf 11208351879)) (node (lf 12953526441) (lf 9372080983420424912926) (lf 12953526441) (lf 12953526441)) (node (lf 1777877) (lf 107761266884616) (lf 1777877) (lf 1777877)) (lf 8523833459)) (node (node (lf 14295408773) (lf 918841539252813888) (lf 14295408773) (lf 14295408773)) (node (lf 140200551866527) (lf 7600959372857044434988) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315726437) (lf 7674692304856976687146) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 1351717) (lf 900814488306286616) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 138552290541646) (lf 114912455614601) (lf 114912455614601)) (lf 16846250155) (lf 3391829)) (node (node (lf 7315234859) (lf 92369580261406) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192783) (lf 8855392020763685584954) (lf 62128917192783) (lf 62128917192783)) (lf 1657386792662171752) (lf 107214597963800))) (node (node (node (lf 900812293645844612) (lf 12886237248) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9224227824150620029098) (lf 9371765736944066543656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056347) (lf 114358336749576) (lf 2056347) (lf 2056347)) (lf 14020088513050675347548)) (node (node (lf 10330573011789929414664) (lf 1144024269602144328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624304824) (lf 8855446056262632734764) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 114361960628286) (lf 16443547813) (lf 16443547813)) (lf 3326245)) (node (node (lf 12282306727) (lf 16107044888) (lf 12282306727) (lf 12282306727)) (node (lf 5302231115) (lf 7822257256844736544822) (lf 5302231115) (lf 5302231115)) (lf 130307900154029) (lf 3162467)) (node (node (lf 16040583339) (lf 9371720695450234617886) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573321) (lf 9372026958916594040896) (lf 123709085573321) (lf 123709085573321)) (lf 13651140118578579005490) (lf 756694358199435294)))) (node (node (node (node (lf 1597575) (lf 1134996726899245086) (lf 1597575) (lf 1597575)) (node (lf 8929061901273685835922) (lf 7084387480700872769566) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 8855446073854818779212) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980628)) (node (node (lf 5301854223) (lf 17046683715) (lf 5301854223) (lf 5301854223)) (node (lf 139101174472877) (lf 102266124582956) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555800657) (lf 114359142055956) (lf 53332555800657) (lf 53332555800657)) (lf 1720444884563640382)) (node (node (lf 12684845205) (lf 1144037463741677664) (lf 12684845205) (lf 12684845205)) (node (lf 8412670172896167502018) (lf 116560715481146) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 114361155321906) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3277117)) (node (node (lf 10920940896786378440712) (lf 900825483422728216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8707854109071898132676) (lf 9298086854736732602422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826572574823) (lf 3252619))) (node (node (node (lf 13221568645) (lf 819749701120606252) (lf 13221568645) (lf 13221568645)) (node (lf 9076626847213796245654) (lf 8855337962174994251806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 78074452492296) (lf 1630359) (lf 1630359)) (lf 16443580601)) (node (node (lf 3422724115) (lf 878307492936286266) (lf 3422724115) (lf 3422724115)) (node (lf 12953575611) (lf 8855256905078282829868) (lf 12953575611) (lf 12953575611)) (node (lf 1925351) (lf 114360350015526) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 1581215) (lf 1134993975837704216) (lf 1581215) (lf 1581215)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 129755526299716) (lf 7449976939) (lf 7449976939)) (lf 3424585)) (node (node (lf 10994736873683535806474) (lf 954876376337989656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 936862535504150670) (lf 9298059835337991585850) (lf 936862535504150670) (lf 936862535504150670)) (lf 17114718443) (lf 3506559))) (node (node (node (lf 1122313) (lf 1135014320024813612) (lf 1122313) (lf 1122313)) (node (lf 34638710399019) (lf 105564391079976) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 130851011411976) (lf 761931) (lf 761931)) (lf 16980599027)) (node (node (lf 1677910023) (lf 1080969474624847936) (lf 1677910023) (lf 1677910023)) (node (lf 17114325151) (lf 9371846803936382615596) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 114360618450986) (lf 7852630117) (lf 7852630117)) (lf 3473689)) (node (node (lf 95119098552453) (lf 1008900880973791256) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668906181) (lf 138552693194836) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930667) (lf 3424599)) (node (node (lf 130303739125925) (lf 7379454321087469649950) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 9298239979323086733370) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792527921232) (lf 109964249595928))) (node (node (node (lf 122891) (lf 13691543628) (lf 122891) (lf 122891)) (node (lf 9224227823600260169882) (lf 7600896320263237877800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 103363622961166) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 1269787) (lf 1080976073842098252) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 9372026947921477763116) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 127556503011396) (lf 7047274535) (lf 7047274535)) (lf 3424553)) (node (node (lf 127005875314855) (lf 900819985864507416) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772262603) (lf 9371783759039157452854) (lf 15772262603) (lf 15772262603)) (lf 139104396091597) (lf 3309923)) (node (node (lf 16040583311) (lf 109961766567966) (lf 16040583311) (lf 16040583311)) (node (lf 132505178579145) (lf 8855355999663247949896) (lf 132505178579145) (lf 132505178579145)) (lf 16846348531) (lf 774706001822973982)))) (node (node (node (node (lf 1335443) (lf 878304193193394216) (lf 1335443) (lf 1335443)) (node (lf 34638307680295) (lf 8264979101420431556638) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653250196) (lf 8265096221399022469198) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8523800631)) (node (node (lf 13892706443) (lf 900827140072210486) (lf 13892706443) (lf 13892706443)) (node (lf 1564735) (lf 113261241024556) (lf 1564735) (lf 1564735)) (node (lf 193520556802128) (lf 8707628904894762926116) (lf 193520556802128) (lf 193520556802128)) (lf 140204310388927)) (node (node (lf 14832607381) (lf 1144052856904466556) (lf 14832607381) (lf 14832607381)) (node (lf 8412670172895966150788) (lf 139650460008506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608430249) (lf 7231979464182001549372) (lf 128108608430249) (lf 128108608430249)) (lf 3408193)) (node (node (lf 101716168335497) (lf 1135012667535654936) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970472097464516) (lf 9371954895824997842998) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 69826438291535) (lf 3375485))) (node (node (node (lf 882795696851320965) (lf 837764099630121004) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 35737953558569) (lf 9371864810638310735902) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 91268592222216) (lf 6510288981) (lf 6510288981)) (lf 135256306679992)) (node (node (lf 12013723795) (lf 927848738104918074) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 7527109346167288709164) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 101166478721066) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 303139) (lf 864783491727163416) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 116561923440716) (lf 57729796874249) (lf 57729796874249)) (lf 7449960491) (lf 3375437)) (node (node (lf 15772000427) (lf 1144027563506122776) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 9298077849736501100602) (lf 1712209) (lf 1712209)) (lf 17114718415) (lf 138551552344099))) (node (node (node (lf 2751668233) (lf 12214255651) (lf 2751668233) (lf 2751668233)) (node (lf 94905178124558541550665754) (lf 116559507521576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 101164197019656) (lf 614427) (lf 614427)) (lf 17114816747)) (node (node (lf 12282159251) (lf 1144021520621748288) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702584) (lf 7822347323339725979692) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 114361557975096) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 8412490009117514285188) (lf 12214255640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035209) (lf 139653010145376) (lf 128107132035209) (lf 128107132035209)) (lf 68727060930605) (lf 3318163)) (node (node (lf 129753983303844) (lf 6715389548831227346974) (lf 129753983303844) (lf 129753983303844)) (node (lf 7583965261) (lf 9298077853035035983936) (lf 7583965261) (lf 7583965261)) (lf 132507057856721) (lf 116561319460888))) (node (node (node (lf 13624270987) (lf 14228414548) (lf 13624270987) (lf 13624270987)) (node (lf 68723570860077) (lf 7379562412976084877352) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369933) (lf 103363622961166) (lf 8389369933) (lf 8389369933)) (lf 139104664527037)) (node (node (lf 3959644171) (lf 1080977171206242382) (lf 3959644171) (lf 3959644171)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 129756331606096) (lf 16577798375) (lf 16577798375)) (lf 3162419)) (node (node (lf 8486322021408760414342) (lf 1080963973643681816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634004080183119200394) (lf 8265006136212335362102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127590573) (lf 3211631)) (node (node (lf 130854635782286) (lf 123155906297886) (lf 130854635782286) (lf 130854635782286)) (node (lf 1008921229322191048) (lf 9298086864632337252424) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007157) (lf 819744752982736926))))) (node (node (node (node (node (lf 1138821) (lf 900827138461597726) (lf 1138821) (lf 1138821)) (node (lf 102816619585683) (lf 7084369466302363254814) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 8855446071655795523656) (lf 1744981) (lf 1744981)) (lf 16980549875)) (node (node (lf 5167751179) (lf 16107724912) (lf 5167751179) (lf 5167751179)) (node (lf 106115557187757) (lf 9371846801737359360040) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832804045) (lf 8707800029585975410702) (lf 14832804045) (lf 14832804045)) (lf 1139548160517701820)) (node (node (lf 10671579283) (lf 1080980471888609364) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 131953610063926) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 1900648) (lf 16577781927) (lf 16577781927)) (lf 3227961)) (node (node (lf 31338833174537) (lf 918836583665713176) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 9371846809433940754486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8855504637150434525356) (lf 3441009))) (node (node (node (lf 172037) (lf 1144006675268616232) (lf 172037) (lf 172037)) (node (lf 101717107957927) (lf 7600923336363444011038) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 9298239990318203011150) (lf 581655) (lf 581655)) (lf 17114783987)) (node (node (lf 122889) (lf 1008913531129298998) (lf 122889) (lf 122889)) (node (lf 69823350956087) (lf 139649520484396) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 129753378816036) (lf 942183) (lf 942183)) (lf 1148555360443678910)) (node (node (lf 1288063580369010702) (lf 837756396002066456) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 13893181639) (lf 123158187999296) (lf 13893181639) (lf 13893181639)) (node (lf 128108474212521) (lf 107764890763326) (lf 128108474212521) (lf 128108474212521)) (lf 3547567)) (node (node (lf 828755251310133384) (lf 1135017065582231576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12322920481182758551566) (lf 8855301948771138011194) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 140203907735783) (lf 3506557))) (node (node (node (lf 11208302727) (lf 918841537910636588) (lf 11208302727) (lf 11208302727)) (node (lf 106115288719529) (lf 9298167906335885885470) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973286937) (lf 101164197019656) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 46730922074117) (lf 1135014320964337722) (lf 46730922074117) (lf 46730922074117)) (node (lf 140200551866551) (lf 9297996777246626889772) (lf 140200551866551) (lf 140200551866551)) (node (lf 1597603) (lf 130853293113386) (lf 1597603) (lf 1597603)) (lf 3457297)) (node (node (lf 1368227) (lf 11543085080) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 116562057658446) (lf 114912455614661) (lf 114912455614661)) (lf 16846282987) (lf 3457359)) (node (node (lf 1417261) (lf 1135039055815114776) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 9298086856935755857978) (lf 53331750412361) (lf 53331750412361)) (lf 62129856913489) (lf 107213926793240))) (node (node (node (lf 110512261111941) (lf 12482797626) (lf 110512261111941) (lf 110512261111941)) (node (lf 138001528610987) (lf 6863008542915004121128) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 7674728314962298044424) (lf 1810587) (lf 1810587)) (lf 2072701)) (node (node (lf 31337759301641) (lf 1008916280780783688) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575613) (lf 8855392013067104190508) (lf 12953575613) (lf 12953575613)) (node (lf 15906676933) (lf 129754989428796) (lf 15906676933) (lf 15906676933)) (lf 3178789)) (node (node (lf 10847144904496058220550) (lf 13825064984) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769480) (lf 7379535399074901999670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057873069) (lf 3490145)) (node (node (lf 11476983951) (lf 8264916051025648255006) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 9371873836529263165504) (lf 114912858317001) (lf 114912858317001)) (lf 132507124957392) (lf 138551552344088)))) (node (node (node (node (lf 1138823) (lf 1008895937332641822) (lf 1138823) (lf 1138823)) (node (lf 1089973376620322978) (lf 7822239229252087496734) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544308438262711230484) (lf 9372081006510169096264) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 16980549845)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 139100906021037) (lf 8265069178910537269288) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810637) (lf 93468420816916) (lf 1810637) (lf 1810637)) (lf 1720444884832141422)) (node (node (lf 12550627467) (lf 1080987068958376032) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 109963645616186) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227529) (lf 1998964) (lf 62129454227529) (lf 62129454227529)) (lf 3506491)) (node (node (lf 57727112224777) (lf 1080966172666970136) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 9371864823832450269238) (lf 130306155323589) (lf 130306155323589)) (lf 1957999) (lf 3391859))) (node (node (node (lf 4630814725) (lf 11543273516) (lf 4630814725) (lf 4630814725)) (node (lf 7010591510958326464662) (lf 7527172388865490616350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 9372026969911710318676) (lf 2023641) (lf 2023641)) (lf 16577896681)) (node (node (lf 149538950201352) (lf 1144014371850010678) (lf 149538950201352) (lf 149538950201352)) (node (lf 69823216705567) (lf 7600878308063751618604) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 129753378816036) (lf 1990885) (lf 1990885)) (lf 3252619)) (node (node (lf 12819095703) (lf 927828389891653656) (lf 12819095703) (lf 12819095703)) (node (lf 13893165191) (lf 112163608428616) (lf 13893165191) (lf 13893165191)) (node (lf 15638012073) (lf 130854635290686) (lf 15638012073) (lf 15638012073)) (lf 3293509)) (node (node (lf 1044936279962452104) (lf 1080976068271767576) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405666967751) (lf 7822320309438543102010) (lf 131405666967751) (lf 131405666967751)) (lf 17114734831) (lf 3408255))) (node (node (node (lf 13355835527) (lf 1008913530458210348) (lf 13355835527) (lf 13355835527)) (node (lf 105565532897448) (lf 94569274638376) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272265) (lf 114358336749576) (lf 15101272265) (lf 15101272265)) (lf 8523833451)) (node (node (lf 116558232961156) (lf 927847087293972544) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292319) (lf 7822320301741961707564) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 8707709972986590625834) (lf 7852597349) (lf 7852597349)) (lf 3375385)) (node (node (lf 88255274378863047984037892) (lf 918828887084204056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013061) (lf 139651802185806) (lf 119311039013061) (lf 119311039013061)) (lf 15772246187) (lf 3473749)) (node (node (lf 4094009381) (lf 6715371534432717832222) (lf 4094009381) (lf 4094009381)) (node (lf 6510223439) (lf 9371900854828492554298) (lf 6510223439) (lf 6510223439)) (lf 13577312605488510992464) (lf 102265520603160))) (node (node (node (lf 109962438189190) (lf 12885450816) (lf 109962438189190) (lf 109962438189190)) (node (lf 9224227824150620029082) (lf 7084387486198430908456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 137453719077018) (lf 129751499767816) (lf 137453719077018) (lf 137453719077018)) (lf 14020088513050675347516)) (node (node (lf 10330573028832560988180) (lf 927853686511222860) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 9298167914032467279916) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 127556100358206) (lf 15369543845) (lf 15369543845)) (lf 3162407)) (node (node (lf 11342766215) (lf 16912449560) (lf 11342766215) (lf 11342766215)) (node (lf 5302214667) (lf 8264979114614571089974) (lf 5302214667) (lf 5302214667)) (lf 139104396091621) (lf 3195235)) (node (node (lf 16040419471) (lf 100066161770526) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595529) (lf 9372081002112122585152) (lf 132505178595529) (lf 132505178595529)) (lf 16577896691) (lf 878294296917508126)))) (node (node (node (node (lf 1204363) (lf 1135014319085289502) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 7379535385880762466334) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 9298167931624653324364) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2023543)) (node (node (lf 9961593097067773902854) (lf 17047249022) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16980123837) (lf 105564659515436) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 91270471270436) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14093884496544902529086)) (node (node (lf 1548437) (lf 1135039060579942512) (lf 1548437) (lf 1548437)) (node (lf 7822338331541218279556) (lf 123157785346106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145191) (lf 134152364916786) (lf 16175145191) (lf 16175145191)) (lf 3309885)) (node (node (lf 10920940896786378424328) (lf 918839882200645656) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 990906280989769924) (lf 9371873831031705026614) (lf 990906280989769924) (lf 990906280989769924)) (lf 62129856897103) (lf 3449251))) (node (node (node (lf 11074183301) (lf 819749694678155308) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651826838) (lf 9298059819944828796958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 7010402333927667777544) (lf 2023575) (lf 2023575)) (lf 16443449529)) (node (node (lf 10134659219) (lf 900827140340645946) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117051) (lf 9297978762848117375020) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 1843359) (lf 1144001175226662936) (lf 1843359) (lf 1843359)) (node (lf 57729796874309) (lf 138551887888456) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 129756331606096) (lf 7315742763) (lf 7315742763)) (lf 3490121)) (node (node (lf 90068884532266470469812234) (lf 1008919572671741976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071971074416656526) (lf 9371846811632964010042) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 140203773452495) (lf 3539327))) (node (node (node (lf 1677795335) (lf 1144008871808172067) (lf 1677795335) (lf 1677795335)) (node (lf 34638710399003) (lf 109962437656616) (lf 34638710399003) (lf 34638710399003)) (node (lf 1007709) (lf 1114120) (lf 1007709) (lf 1007709)) (lf 16980599019)) (node (node (lf 3691192343) (lf 1080971125838446656) (lf 3691192343) (lf 3691192343)) (node (lf 9371810785588751548574) (lf 7600977387255553949740) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852564549) (lf 129753781469226) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 125905692598437) (lf 1080958476085461016) (lf 125905692598437) (lf 125905692598437)) (node (lf 119310502109321) (lf 139652204838996) (lf 119310502109321) (lf 119310502109321)) (lf 62129722712109) (lf 3490135)) (node (node (lf 130304812884133) (lf 7822176178857304195102) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 9372026955618059157562) (lf 5436448841) (lf 5436448841)) (lf 132507192107241) (lf 112163272884248))) (node (node (node (lf 352267) (lf 13691805772) (lf 352267) (lf 352267)) (node (lf 1548349) (lf 7822257249148155150376) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 104463134605326) (lf 8389402717) (lf 8389402717)) (lf 14020088509751603462204)) (node (node (lf 2080595987) (lf 1135019269370642508) (lf 2080595987) (lf 2080595987)) (node (lf 1614019) (lf 9372080991117006307372) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 130855037943876) (lf 7449927751) (lf 7449927751)) (lf 3162411)) (node (node (lf 12282290311) (lf 918834384642424856) (lf 12282290311) (lf 12282290311)) (node (lf 13758980235) (lf 7527136373262611120182) (lf 13758980235) (lf 13758980235)) (lf 139104396091565) (lf 3342691)) (node (node (lf 104465014505614) (lf 112160789856286) (lf 104465014505614) (lf 104465014505614)) (node (lf 132506252353741) (lf 9298077857433082495048) (lf 132506252353741) (lf 132506252353741)) (lf 16577880243) (lf 878296495940796446)))) (node (node (node (node (lf 1597587) (lf 900827139132686376) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 8855274911780210950174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 8855392031758801862734) (lf 729159) (lf 729159)) (lf 2023667)) (node (node (lf 10671480967) (lf 918841538581725238) (lf 10671480967) (lf 10671480967)) (node (lf 35738356244535) (lf 116559775957036) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556769360) (lf 101166076067876) (lf 193520556769360) (lf 193520556769360)) (lf 140204511772910)) (node (node (lf 120958896783508) (lf 756691601501437976) (lf 120958896783508) (lf 120958896783508)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 104466221613116) (lf 16175145189) (lf 16175145189)) (lf 3440961)) (node (node (lf 128104447402121) (lf 1144019866924613656) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298815684) (lf 9372080996614564446262) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 13503521126143666995278) (lf 3391869))) (node (node (node (lf 2617319431) (lf 837764093187670060) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558553) (lf 7822347315643144585246) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 91268592222216) (lf 5973385289) (lf 5973385289)) (lf 135256306548920)) (node (node (lf 12013756563) (lf 954870335869190202) (lf 12013756563) (lf 12013756563)) (node (lf 17114341567) (lf 7600896322462261133356) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 103365502009386) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 319523) (lf 918826688060915736) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 123158993305676) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040960235) (lf 3391821)) (node (node (lf 102815948431499) (lf 1135023662652096536) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523156041) (lf 9371864826031473524794) (lf 44535523156041) (lf 44535523156041)) (lf 9372026984762366017742) (lf 89620801110040))) (node (node (node (lf 4899151881) (lf 12215148598) (lf 4899151881) (lf 4899151881)) (node (lf 94905178124558541550600218) (lf 123156577386536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 8560136001704948105224) (lf 1007643) (lf 1007643)) (lf 17114816699)) (node (node (lf 10671546503) (lf 918844288233209928) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047702584) (lf 8855364991469339918380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 127555697705016) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 1026913085091496068) (lf 12482723864) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 138554572243056) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129722466349) (lf 3375457)) (node (node (lf 129754989961386) (lf 6862963501421172195358) (lf 129754989961386) (lf 129754989961386)) (node (lf 62128917192777) (lf 9371864829330008408128) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919587536) (lf 123158389325848))) (node (node (node (lf 11476885643) (lf 14228676692) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311917) (lf 7600923341861002149928) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305045) (lf 7674701296663068655630) (lf 15101305045) (lf 15101305045)) (lf 139104127525053)) (node (node (lf 1302683) (lf 1080977173353726030) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 130855843250256) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 1384489) (lf 1135007169977434136) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9298023804341949300790) (lf 1679437) (lf 1679437)) (lf 130307497500845) (lf 3244399)) (node (node (lf 130854635749518) (lf 131951999451166) (lf 130854635749518) (lf 130854635749518)) (node (lf 1080978823360118984) (lf 8265096218100487585864) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 68727329415253) (lf 878301993499017246))))))
set_option maxRecDepth 524288 in
private def p30051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32dc0c88d5a9bdb0a8406982df1bda380275ace030e393ace163810b1aba3aba758c2af1aa93abe0708ead821604ca746c37308dd08c623b86491d1908be1178437046135566aa81249d5718b47484ea988ca119c1374ea784f60b7a6f0c2c71bc13a960928ded05c53a8e6f582e08e1b1e843864ea185fe102a74fc7ad0dfd3a762da8e9a8ea71eb43a9842a9d37189c31584c88db70a9436d8e509d33080c10f4e979c4a0b8a74ac45f1c2538261fc844f09451b6e36d827b1c111c9639387249d271ecc3a3c78b0e8d3a4632986a09d1f017c0784e7b856239ea746c6911c3b387424d4e1186d2384224bc44307be125a708c2c304de09c41048e109d170f84744c05f189d3a1e32a86849d0b189431f4e838c92384a740c48107ee128a733c28b1ccd39fe21380ec9cfb017c0764e7b8c9209b61368d4a9cf3110c1f084989c7b122420d47678e361c8c3d687690db61d9c71e81249cef383c0698e758ed60494372c7270dc91c063cb87009ce703bc738c7631cdf1e5c3694e6d8c46187c2644e6b890a106a136c26d1c2539a6248865905221a123cfc7a10f3e19ca733c6590d0939963d6810b0cb21bfc10f82c9040609ba731c71b0e461eb43b486db0ece049422c849a9cc31eb437f821e9cbf0a9c705ce0b1c2937ae6f587aa8f27180c38987950f2539762d683b29c5b38b436d4e45888a03ec72281249cb7197432d84c89c47196c2fd46e38dc6388c1704e598cbe0b343534e57890e106a72ac48f023d394e18384169ca303647004e4f8e360b82726c4dd0b09392e3b487669c9312443404ddd891a14fc2eb8ddc9c8f02ec1064e459aae03ba721c0d31c01390616a80718b5e1a92037c06f000a01c271fc4830d0937de28f8df69aff13ec26e8d7e9c7b108c24d4e3b8a1a08ec3214e398c12184471bc5b50b72132271ac05f068138ce2d7869e8b4f1884303860d0ca6169a718c64309be1852717c64b04f619c22d3c69f0b47168c2d384c89c5b1eb43af4e2b89361d7c714c7ad0db61eac6fd4e279a9a0b7c712c7671c471da43914e2188a614a43214e1f8c9235347098e1d8ebe386e3d687aa9c3314a42f44e17891a15d43434e158c3a0a9c3484e138c3a0ac43484e1183861322707c445093538363488e0b8f5638263d6871b05bd37fe23b8de91bfe1e7c21087a10ec2126a703c32706cd38166b986709c071e843cf4e01854203ec092474d868a1d343d087329bff19246f486910f3e1e843d74dfd8e9a1e843684dfb9ae204926fcc2cb0d410ade32f8621056e1a826b9cd730f3d37de3108517099219742d1869e9beb02540574df38c2215242644df18c0e18342644def8ed21b8a6f6c6db1bd71eb438d4de98c9219c26f3c44d0c7d053e017814e9bcb112c6f1c48b0831142624383070831141e28485070871378632f8ddf8c5a1a8205fc4bd098202fc10946d78ed21b5a6eec4dd0b0d054609e815080ff01fc2374d9b8296366a6edc04b08713626216842f1b111c563c087149bb318946ebc4530a5e19026eac14b0bf20842397c75d0e5d374e37786e682a704f40a94dd186520d9a6e7c4f50a29373658682af13e5372e19580209b9301dc046430585e210241824dc785420a7c4f74dc5889610e26e1c4df0a6135fe2eb85308c8b00e46bf463d8c7a10bc322410f8a7e1612086c10f021a0082354c6a900051aae35580029b8313a42c24d41828a35021c9c393071a11ba37ec7990df91b6607886b98d721b62345c4690735057e0a284e302bd1a0e34184650d1536fe2748dbd828a057a6ddc04f08710c7617b831c80a3014421c4db989f614c26dbc4ed02b705140ad46af828a1aba6dac4a90de21e6c3b74d9b8176366a377c7990ddd1dde0a2803b09de057a35bc4a90d6e1dda29bc537036536ce2c18db18a8236be2a1846e823b04742374dad81c608da37cc6f10f361be26d5c10504dd05860a281609b530bdc01d84ef0631369e17b803b09de0c6a0b2c13f02c936960a284e302b51bde3cc86f6873f15142c34399873e118c1cc4da385ee0c74010848f06ee0e6a6d0cd79023d1afe3ae86be9b3f112c6cec48b08351cb63ca872c9b3717cc1094159828a05626ccc145007613bc0ae46eb8f2a1baa3b8c54f01020712357c4ed0be6084c00481608b1b1abc3b884a88b131624256858c9b2f1b0c6cac7ad0db5364e21586df0f2e1d526c8c14b020204141094d8f807e13d40b34d8d899216a42c34d8b80fa11ba6c4c4a10d3e11a41d94d87889210e26c2c3e906e60ed26c1c5490b7d360613983698cc61984264436386d210b41b14d7f85ee1054275831c9afb051427781608a9315242a3846e9af70de42378547077535e60808103004135de3b08d758f421d32084c109010535ce3d087608d3310e434c846e9ae310a43484d6f864e0dcc1f383b49adb06e40fe4d6b8cb206e414782709ad30fb46b3c3270771359632f86a29ac70fcc6b0c4810945357e32c86889abb18b432f86a703de09c26adcc3d188e06246284d5981e2355e36d87ad0d9d3556348826d8dc61da43da426b84da11b41354d5381b6041c099452782ae149c0d445698ad215ec2644d518ad615f42644d4f854a352a6a6c43d08e6126a6a5c0d9024935261f28d47888a127a6a2c47507b6350e22284969a8300dc0b04d3f8176084269ec13d029d) (ReplayFast.packedGroup 6 0x1ad635a80029fb314942644fd78bfa39a27eac4ef06393f4e3a387649fa3109c1d24fcf87823ce27e6c2ab01f6352a7e5c5531f813f262cc8fc787520e9c2138fc588ba048a7e1c32708013f0628685d49f7f386c3a186490b321a3c21283a89f7b16e42da8df09f7714fc2c34fb988660eea7dbc7470f661a523a6c2ff08f21d342064fb58b1e1a3a7d9c2af1dfd3ec62fc8d3e8e4f102c393866c8e73035c30e87390f6a1a3a7d7c3a31d261a3a7d6c0d3012a03b43a2ce6f0e893eae77b83449f530c8404a8fa90e8937f66fe840e9f533bdc1a14e7f9dee0d026d1c3450686102473f47158122024c6d146b18e2a1ac27d3c42701e13e96234839c9f4718943214fa1806a01aa186c44b0c220c3420b4f9f8c5a0b4c3534f9d811e04ca7cdc52f0a4a0c627c4c105052219647c44f4d81f63d327ccc0d31e3f025478f4f9785aa3e5632f86a09f271ec406b842a875b041432f83ac9f23197c7c7c6a10d3e0a742c78129074e3e363a386e09f173be42374f898d0e1a1423784e50a86161a7c3c6490d1d3e1621986429f070b3c7a14f8188b61a3a7bfc45f0d213df60e082709d2b365470d8e5d9d2a39727bdc6530c5a0b44350477588921dd27bcc03100d51d1636f87451e3d3d961588f651c253dde71e860f022e1a0a7bac44d1c7a183c061841701da0bf47b9c42706813dc62a985d09edf08ec11b4f6d9d763be43424f6b86ee0e5a3bcc32107491d0628987410ef13da627285849ecf0dd4237477381c61dca7b2c7b51bde04a27b1c45109453d862d883b69aef35343a7cd77081519ee33d846e8e7f0e1c39f874e875b1a7c1d6846e9ebf10346ba87610931036e06d80209ebb19243484f5b8ab617427acc2d51e693d5e15581249eab14343204f5389d60c627a8c37307653d3e047832107513d3632882ab1aa93d2e1b683a49e9312646bb840e9e8f036c0604f458d661d5a6fecdfd01d93d0e0b682369b5b05cc6d64f4182da06b279fcf3f01e135f601d8d7c9e7f39bc3b1849e9e7b1d7c24f4f3b8ca61a7a785cf0b0d3d3ce61b683a29e2f116c3394df380720c626d1c6a90e09363e0b6822e9b1b0e2c23747ad8b320e8a192c075064a1eb26aec4e106291eb635686bc8f431894320479b864e0d7a3ccc2411e2d1e5e018803508311e56071878f809210e23c5c311082d1e062ad85d48ef71394273863b08660d7a3bac47f09451dce06e80208edf0e1c1d187430e791db601c8da28ed318246f947558a7e36323a8c2c31ab914de1f78750829f136c0a742058316363a0a0c1410a6d050e0a1820482cf04fc0b3416b827e05aa0dac141036906de0a081b6836705040d9430385e20c0a39cc7690e711b263b486c88e6f1da439b46ad8f2a1ab2383c7950e0d1d063cd87548d571e6c355472b8f361caa374c79b0dd11cfe3c587408d8f1e2c363442b8f2e10aa37ac7970de917b63d085ec8e771e8439d47198f421cfa230c7ad08c11c2e3d6870a8d6b1c6435a475b8e321dea384c7810e111d663cc87588d531e6435446c18f321b022f6c78f0bd912a63b984a88eb31db425447578eea12a23aac76f095111863ac84608e771d6c230442b8eaa10aa39cc75708550dc639c83708d6b1cec1b840038d6a000a358c6b100051ab635680029d63194407d8eb082d304fc0b44f378be602f411482109ca7112c2438e529dd70fbc7754e478296391a6ecc24b1bb10c5617b831486370bdc18d415d828a05720bec14702f90df617d837c862f0bdc18b431985ee0c62199c2f9066507160a481c48427052c109421582960852108c14b042108360a5820c841f052c1074d3f829634fa757c2c51d5d3cd63298eb69d570aec7554e238c4e388a3b8c1490ee1358e2278d629e670c2c1cb4f31806a0e5a797c50d0c793cb607f8f2b81c20b3c0994f29889a183c31f4f27820a3842792c32908713c8e17f83409e430f642ad8d369e3f048c78ec45d07493c6e1b683869e3300440674f1781ae3c5622280f11ce2350a789c4450db2353275ecef91d7a0c62788c37307351b6636c876a9c8b034c7224f0f88a63c36294863a9e17184c30585a29e13158c74d4f07864e10e2782c2c50f0f038411947358ba61e1c39a47278e4e1e9a781c4e30a613c063108df98cbe37e277fc0d302493bf61e38ed29df739bc0784deb9bd60b8a77cc6570caa132277bc7970e693b36766863c9deb39c40754ef385ba3b140784eed8ade3bb2778c44701e11b4e36987970e3e0b7a777c4831c113bb62b184c89dd716c476c4ee98ca638ca773c6531db91eae3d687ab0d213b762d78edc9dcb194c771c6211c653b8632882ad0c3a1a42715ce2b1dbf108c2108d549bbf0b4c6ef4edd85aa1a8a76dc7430e613b660518d669daf105c729830d0b0d3b5629f8e9a9da70c841a147878f2e1e1a71ec44d1c7937766ee86829da3183c54f475d8c4218fa359c0030eba1aca767c0d301dd3b362eb86829cbb0ac46a54751864e3972393c7690ea11b2e39386ca9d97090c4a346c59cde1b12764c6cf0e871eb43a14ec789f616fa079c05d00c22532075c0f3084603aa762ce6f0e3d2b761e78adc9d871dac39282e48f131e2c3c44ec1886210dc31f4ebf891a3af62ba86809d77188c28b863a9d73147c2b785e09d6f18843504e3d8c1e38f237fc6ff0f5a356e38d82e28323)) (q (ReplayFast.packedGroup 6 0x3cbc6d14281952e04d414089e5156235243af8d951c3640e47e682b715810a0654b8135081e0bcc217902308e635343af87610ec6386c7018ef71cde20d41f2883700be2b4c4f587f10fea277481680d71dc2192430e8f130ea608c434783230432164418085ff0c02368c3ac85c30e220a043394ad39a9a1d7c6ca8e1b152e103c179842f106a2b4c8228ab695a72a5c20782f3085e20d45698a928f031e0403a4ad39c3e2a9a41bc9e115562b4c70f8ad4906b35343af87431b2a04d415b83e50d6b1ad435f89da90671a8438bc46508da047a35fc0d31e3e1c5c5548aaf01f63bfc14e86be8e2f3f3455f8707857e1afe2de86a48d6b27845558fcd15751ac627d8e5a85e7103c81182f3128d17b63e387c50c420adc4a58fcd12920aec2aac249064b1a84352875d0c86197432d84fb09be1322179c83505e62a7c54b81350aaa276a03ac05f0a2201d41a18325015d15566a687610ec639bc06983e50ed61b2c77b8e030ebe36542398217152e092431285ed0aaa3ecc55d8ac7107e20ec383455581a61d0c6ca8ad515ee216442b8ac900be3c7c07d864b01da413409184610cda031c06286b10122024c2aa86b48bdb189454b82491a9a1d843b18e6f07ca3bdc701875f1b2a11cc8288a9704a2189412480d307ca35343b586cb0ec639bc77b87611c0635d423982171532017c78980ed209a031c20582ff0d7e0a046f48aa485e72a5c09a8d490ebe365470d903905e6276a180ce031aea102c33885ed0602402c14042f39a921d7c6ca80d305e61c4e80f84a99c36365472e8ac901f63d5a179c0d3152e35243af83e508e61e643b18e6f1dee1d847018d751c361d0c6ca87130c2e1d4c1798717156e20cc55c8aab0c92017c78f83230d1e3c4c0768aaf0b22031c06284a90d62102c3368aad0e130bf42a9848f06e60e72254c5ff0c02368c25485110e12091238bce5d154d1c4e12880d308e635243b586cb0ec639bc77b87611c061d7c70d8d9507ca414472e8ab7106620dc55587078c92017c78980ed209a031c06286b10ce20a0435fc7130e2e1c1c35f904ea0a3041454b828901a62b5457b885910ae017c07680c3018e031482686b11caa2b6a826c5fd1eaa368a41aca97209a20d2827c0750489413615d862d0492190c31f86a109be412e32d8614906b2a5c09a82b707ca35243af8d95106a27945588fcd158120d631084730f3218fc32189db09be1884069904b01f6049414e82ab0d421a9441a88390b72396a825c2b71529412672d869ea08f0aac07d875f1b2a352a207c453081d411672e8af69f830adc553440f881e2a82578c5191be11c0e38187011bde2ace3d88e5c881f2a5c2078af115663f02820c16d149d3f067e089469f9703ec15786511c553f0654b8fc11a921d943c4875f1b2a0f9409a90410cb23f2a821c16d03513f2e14b84910c4a1a1c7e58642a0832a9c4ed903f9f662a5281ec13513b540e65758ab11cba279280fcab91f662aa27e0cd49026a2a4c3af8e1b1b2a2a9c72e89da95e32acc578884f109a3f02578caf1109621247e04af1852e194c24886870aa635343b2878907ca2bc27e0c2bf1dab2bbc14b8e918ca6124434384e51d223b543514af19f823f9a577c65309220a5c3424ab3a0460ba4577901f15e204d44f38ab3056233c2559c2491565407e11d901f12a62bac09a8d4913ca1d7c3b180d31b2a386c73780f11cba01745588247149d407e80f89468f3308ec3cc501f849211cc11d83e50f331e641268a4e95df0ba479a440f881e2a7a570c05d149d103e2078aa48ab3034c15d862d1bc21a9456380fb024602542de8ae0881f2a5c8118aef128e2a8454b8d4d07ca1d7c3b08d95026a276c80f8a93081e17f4742440f81a635d4415882f08f60cd42ac840b081e048c01680c5011e025481c8a9d1ade2a6a80fc47b203e387c5278aa70a5e3f9a397c7570e5e0c0a81bc007206d40ee32f826ea073380c3585037891e368281ac0e1026607cc11b407580ba02bc03a808c9f8b02547e283a6a06714bc321455988be03ec2ac5031824640be07a811e8d63156c33b866d08be192c091828100ea024c358479980ba3c543cc80d313bb04d44ee502d826a27b2815c1c304e140a604a81228e5b123c23745599c0635d423d840b081e19c4336802d0502156c2ac87130e5a0c0a7d9c0fb1f65409e15c82eca047408c4a9844515c9408e220843d12a9406e2ad8a9a95df2bbc1f28aa095df093452782490476406c577847b047604d4811894913ba2acc812c05d01a63c52811c47b203f407c4a34aef956e256457780d720430174789501f9542407602e8798a037254c5748ab115ca017423b8798a03333e42048c908b6f14ac31e45b38b6e16cc264501789ce0c6280ac33308713d3606c8f4ca02702543bc50118c3a403e21587b09fa33f4409140a1865e02846c2500d9b2a049a805c58d0e2540262758314a00f392c24d50058aea15bc18c50038cbe1a9a800c32707653ffe2b48ef90d013ff6725849c9e1315bc7844ffb86da11827fcc61f0bf53fde235839a9feb02540934ff386423ce27f8c473087a0f4c17f8f5e9fdf0c6c273839a9fdb04cc7f5c099013e00827f4c3eb06e63d8278fc3211e3d3f9e31086429fcb05bc0294fe38ca63f86310869e9fbf08242fd4fdd814604ca7edc61d1eb9) (ReplayFast.packedGroup 6 0x34fa561c2b5158306e41384ab7837209ca55ac4091a4d2ac619383ef06cd27ae1f2849c93cf041481d4851861e03346f247c58f8a0d7a145c28b10a1279612486251c41278e3d5875e93c338b43fa49dd891a15d41ca495988a614a41af49579c061b724aac00700d5254e1248e8490b30174057485780f60082428c2b305d9213626e868290970b0479a483f8b1e0dcc41ac0a30775000e35b805700051f1e2a28dc080eb2a5c09c80748eab18b403846b59f1a0ea2140c463094501d603a8a9705021c4c81186b5154204d43aa8953124225243e3895a8eab1d5454f47c79a9a1e6674a875e8eab04d44ed8835052e124441f8755053a0ba44258469109a17f433c879908e61f1c36e8d951aea1d7c20587f505fa0ef41ca47c781a604a43e3808f0b62213e1f583b6909b1a0c31e85750a5614a42ee8a4f00de03cc4248c4e9097385c3ccc7991dfe03ec54a47999b2a1d7c42587f48eab20d441f8473052e213432a87550cf20bb43cc8635077a17a23aac6830aea1d541768799077a0f6c1f085e70a522b2a3aac6830ade15d4766879907b60f3c42288470eaa2b5a426c2971c2e0bb4239879910970f6c54d484987b60f84565483f81a611cc57a8ab5158a187432882b11f6603ec36e86df1b2a37bc39d842b0ebe1ed41b5831f0fea1a5c1de83cf0b1e0ecc56f48359cd2181c14b84910cb204143f882b504dd1fc669f811e8f8f034c77f812901f6025455f47c5806a0c7235fc2fb08dd1ad657782970922194c34384e52046188415b8f350c0e1a7c174853f0d7e1fc441a86b50f8a1f1c2d18956906b213c576884d0b4d1fc642588490b4e2b9a35ac13508e61fc435a46bf88a63884321885110a62bc22f6c24705d90c062d78d6485032a5c09a902300ea0c044a9895512b2255c49084730502256c70f89491f9609243bd894a89530184057428188e6188415b894b01f6192c25482810bda252422982bb129a1a941f08e790b1e16b43af89510e860c8404a83a8895311cc36e8d950e761d7c1b587f51cf20f3c4a6853712a10c0654b813513b6408c18086bf09522a5c41a8ae915ca2bac23b88331f962b0241aca9720460c0435f84a9106a2a8241bc249204d20d62398833154e20d473c875f1b2a40fa41acfcb157520ce124877a8e131dac36580ae89532a5c09a89db0e122a840698a97026a11cc41b83e11cf21e643af883309522ae47e58aa88ef70a243c046bf86022a5c09a80750d7e09243128e2115ce2bb44f48625049211cc3bd8e2115ea3f2c562477b8c4a09242298289020a190c71085230a3221444298e108d7f2a5c09a89db0602408c35f870995d22b945588aeb0c3a0ac411846bf8602408c55080d308a601d454b84730d7e14a441a83bd0ef61c24710863d086617f41af82fd1aed1dee2948453051204143bd8e210c7a10cc2fe835f06ce13ac01a8055063a37f4247883b8186047a3bdc52908a60ba412685e70bd214fc3bd858b107618ec75d84330c3e0d7c1b382f7061613240098068907718542f885f304dd20d62948a9708e6034c22987990fea388431e875f0ec210cc2fe8d751c06102c17e835f07ea20d42548833952e0a244194835956e2ae45568649070a19b2419ca970f030ad417646bf95ea2bcc70f8ab486032a5c09a902300ea188435f82bb0d4a0c043c085af13d11e0631086a50f0216bc57347818c421a9415b8aa10f021fc61f083cf0fe11e063fa80d30d4a1d7c6ca878101f6048c04a8aa30b5a2a723f8cad10b5a2b323c0c7431b2a2aec5628f1f0b5a2afa180c62105761a8432d845306011afe54b8135204601d43c089db152e0adc35f8ae915ca2b3c5588ac108ee1fc47e646bf95262a5c15b86210d7e2a841f08a988d7f1afc7e68d950ebe2a843fac47309311afe55d8ac31a9a1d7c6ca87430d7d1fc66ca875f1cf11c263848a928f03188409a90230fe21e044f389e908e638843cc82e9079e1a942d689e28fe318845748ae515ce11dc710879905d22b742d686a48f032a4c0698453056e18843848e210c862b142978fcd149e1b7c02e82411df51c26069823b049a293c02e80f10d9e36547e68a94881f38b46a64075952e04e45508a97081e01d4384871384920a5c8134709a0461c243e287c7129a254c4a483df08e604d424c89210ebe365470d8fcd12960ad476a8e5d12b51ad624c875f1b2a1d0c35a4709826a15644ed8d490ebe365470d80d30e263f0472e8a928ab30afc79a407580ea2a82180c2490c5a38c43ae407580ea251a179c50d0ba50a0670f8fcd12b60adc4a54075952e103c179902305022a7c1248135086210bc2e08d4d0ec61d9477b878906020f9403a89e100be0ae411b816d149e01bc2888c4f068a17542028709080501d61f28d4d0eca1e243b586cb0ec639bc77b875f1b2a11cc218842f085a034c3c087f100be03b406380c5057208dc03a8ac71f662bda03acd950fe20f9403a8fb3107e20ec0b6855880eb1d0c1f280d31b2a1fc478f85c110b2215c5648ae301f6192c0918461011e0dac0b683b5149e10141bf80748fe32b547d98aba8f03034c218842f056608dc54c8aa5105620bc02f80ed02da031c0628559949e14443c0430193b60aec35086471a9a1d8c7378ef70ec2380c3af8d9508e6092406983e50ab22a6402f80ed018620cc13b86710bfa))) (q (q (ReplayFast.packedGroup 6 0x39c47075121885e10c486950bb81a63ac27b2c2a505422dd2511d0bb1eca288a88fc27b1bd9447675a82e0a237113c1f68e06a2330db404a81231f1a0e9255bc299020a196455b511781f60a847525115819603340105113820a0b0c6b5511184f609e45524ae381f60a8413c862693db27b404a8ae2a21f0b2c32f910d820a0a34560510b85f210e2884cd070bba342a1bdc10306f6020a883c2a9054627c27b2c2a11ec9335666a8d1504b2348a882c4790e7543be2d890008fff1ff43ff8020a1a3205440b8020881b11e42064f65853e0a8c5094f1988fa3c62608c0d91ec91d3621f874c82cf0a9c0b34bf197e230427a4c03100d10dc62398f4885eb0bd41b844eb89d6434286ac6491c29420e240908281370dec04d4f6b891e3daa831c4510eb9053e09e814e9ebf10f42398f5e8e1f112486a470d89063d8a351c59920c61a4a315c649055238aa12ec25d0e1e1c346f787af21dd189e3718126892f125c1ef87650f1217522d1c62b0c4e396c2d186a288c3192c07d84608edf0db43b7510382161964246846ea1470db485150958ca24252880c27b1e3143fe20388eea1f71114220890490ab43ec42a88f70abe245a87ec44d20d543ee87d855b0ac2214a87dc8f50aba211a87cc48f21e143de701866ca1eb112423f8416a1e7199423750f185ee0bec1ce50ef81f643b61578dfaa1d710a40924f1580ba3c52132c26508dd43a624882fb21cf041432c846e9feb0abc7fa48ef85ee427c43f48df877a25644ee88df07820f4c47148df91de0f1c46f49dd85ee0bec4ee50e588aa0e9a871c65321c30bec24880ff08dd437e17b82fb091a15d41ce4c3d987a31446528183196d256617b82f912b143762268de28833113420c49e193c2049286dc0e1046d436647d88ed05fe243286bd0a10b06150434f4f5b87ba3d6a3cdc3ef0f35435623f8418a1a705b41618236a1a3105418d50cf8c1e39a27ecc51b1fb1433627d8547099119de22883258c420c92337c66f08ae19da542c55d0ba129a622b845f1ced16ae54289d3056229a22d2c5ab0b4a1322829c14b029209ca111c61d0445081609f82048a27414c28950cb8292071425f8020a19310f43cc50c79d8635320d9c53d0365430607d8efea173138c0d2815d806605720cfc19f218105ee0de81bb02f642e40be50c586da192484a417b897205ec01050c3808e010c0fd50b3a16628b25b2c2af16c9430628090bf808e05f27a6c61d1e990fee19a83faa163374c85850bd88ee3f2a85dc2a9054e0a8c50250b9802a132285bc4731f9542d61578a8482cf0ac41568a14807f00fc0b350b385562eaa0b4c03f02d142c60208166a15f0aa453d416789f2059a856c5c1214142ae2b684c8a153127424f8455083e0e923fac43d0fe9429e1e7849e8e07010c052422381b20ac43818222a14b008c69e41af9b520c6401a81aea1470c841e383a49823428c5fa83c718212fc61ec83cd07be2fc2851c3c107a62fea850c53f0b05427e22684890c1e105a2d4c5a9065a0eca188c48706e60fac2b883110729026e04d81089f1712347c5509d863e163c1dd509b86b2138401a831aa1331374272863a8173110c1e3849880f302e403c8020a12f110c24f4e75883e109c73a8498a12b0f342cc8fb70d1e108421284991fa60e8a7dbc7b30f6a1d1c72583a3083e12623d6c5990f5a18747db50939942074467350918a4a1902847c03509c20d6418c508d8a8a13a40ea8586a1171e243b250898912123418e507f89ce13ac3414c3da0fe063c0c28c3ca10f333c675507fa0fe30e2667c1cf195132ae2d683fd0bd1326e65581cd193532ae65581c9199d32760e581cf1939334e12c8cd29e9310f47a450858d961daa4f0c43d13c1420e1f484a29937074464d5081855633c283fc18b192d41f6274815aa0f70f6c1f289aea0f30e9c83bc455093141d635186a50c56396a558c52d156141ce23a8498a0e311d41ec8498a0df00dc01d8418a0db017c59c506b8916105a3ccc79909353c2e3438f0b0d0941a61fa85750bd1419e23b84751685406e833855d2035419e5a1855f1549419636f83210855418e22d83a2a0c33544343505f88ca119c138505d82e2142a82dc3b9076e10d423581328a13112c2844f0b8ca63c247854fb184e23ec413550599d361a9282bc64b0ce1415672d8e9d8d423a743514af187c22bc2829c75b0dd9414632889e2881f103c6a5504f89a634f46e98166a09b18741184f478c3a087a083c1071e8d4116246903f8b021a1a81dc36d074d40e62bb8686a05b06e413550238cb209ba80fc4690d45402e2cc86949f5b035c06989ee81b7037c06d47ad87aa0db419087ac9eaf0b043504ac3850e2b0a797c2770aa619ca78cc55b0c9619ca76ac05506c11ad635a812a9d9b163c15f86a495df0c845774e858cba1a9a718c5610ce52bde7188af7161538c67188b1d0556280a718c2ad056227c257bcaf715f138b671681c9039e32fa716cca1039632626fec0051e31370601b8d7789da05826b2c007002e033a57bc2af13dd076e2bb81da95eb00e418e4af387de179a578c05f1e292bbe02f8fac95db115c24d4aeb89fe13f421c484d89be2132574c3e7072d2b9e30e89e393c61262572c0d701dd2b765008b0905622d8a56bce710935103617f840c95a719641378ac78be6) (ReplayFast.packedGroup 6 0xf3c04a845b204a0364709812312e2299422c8f14a04b2c244ae8a5108ee409278ec7431b2a02540948127084e3c72931c0d3025116a62d885a91d19498622291c48b5311a41f58f510b520be41b48571072a13842f1525f88e62cf292ec3770105496e247857f07360e741848402a4b3072c6645257a38a3534618525587ca127a275c29909d5494e1ce839906e6100a928c4771bd1493e1b983b6a36304148d8524d84fa1574925c64b08ee4714924cd730ce5491e239840aa3cf192c2ae91e697270f941e78b92a48b0b6c675524384fe0b927e8d22d14a5213e1b9884e86230dcc1f585a90621116e1e780950e86365422f845b1fa149067e6895c91570dcc455523fa45a29e26edc37307ce376a79fc3e100be3cfa7e4c0951f9148f6247923c9523163c2e84a7794ee3ecc548523d88d60e7291bd23724770f3c7e25239812a3f1a7b8c37307ce48bc1cd858f1ee148de21383a8a06340c407652358aba1752919c48f0afe078c277839c9e633cc408f523184aa3302917c37307ce40024bec0fb1f9a25f48148b92a45b0ae42f644eb86e612442c086870d060e6c1f384eaa457017c05752298922489e2ba922586e60fac1cd50778dc236543a3875f20ee0e92911c12301a625c2275c46d08d213ac08f52218d3e1a842c7829d20f2049c22c845d09323f4c1d3521b879e11d424c875f1b2a1d0c90d43118622468a90fc4590931487631682bb0d49486e1b680951fa13d860478f609bb7123c6ed50798dc236543a3875f20f146068c08396a433081c06051cb878e472c05c5217865a10e290ac50d0b953df60868f7d004122ce07d88b2a42705b40d3521189ce0c72829c10520a5483e22a83a2a41b01540d6520ba16e2d4a275c39d02e700e4275405382e6014a904c27905c1481e3b382e087bf0f7c24f50af854242ba7e7c321212e1d7c3a18fce9adb0b0c6b652058eee078a901d0070e45480615082a9163947fe01b8158a2eb45d44c351fd81b20a9409451fb8296051c11c4f6585523d928fcc14b029209aa8fbc03722813afe3298ebea3eb0c841df8340a3e701340be51f189ce139420b47498e921b9409151ef872e0e6c8f6c4e70b091d2e3a5840aa3d70aac73b51e9896a1612798c48f08d63cc46bc51e784fa19ca6edc307072d013e0278dda9cef11dc73b512388ee448a8f2c0d301b225fa7f7cfef072d478e15280d91d4947863ac8790a3bf365c057518f8cbe463a366c72505c1032636680c8a3bb03ec7fa51db84fe0b82571c4db02a51b8e04a8ae286270c4c37151d9861e1b8e3cb906f0079049637181249b1336242d683f108c611941d984330d3d3fce1df8ff2a3af05b431682d1046d47564c791d3a33a26e28e8cdfd1ef1473e1838362a2f70c1c2848f6b22f538be23d8e2e93cf0b2c4f351cd812a189a8e5ce7f0ec545ee428917b2229472614d91c78af20e6a8e2c4770935463e2d7918ea01b403438d51c387a20f8c4d151c18e863f128dfc5bd07fd46f60dc81dc9e970f047a551bb85420a9457c51b98642469a5b2c2b116c946de17f8b1ea3330db48cc51b588d60eca8d9cc57014e31ea8d3c09506da469a8d8c28d023d46be31682c7200546ae24891aaa2ff0a648bf51ad858644328d5c1050522047a718c47d04fe38c26afc2911abd46a622783ed0945469e0948f8d2331469675a82de8a9f153c1be51a386d211ba8d0c0930d51467e4c9828d12b5467604a836d08fa03ec150864b2312049a8cdc58f200546661e283a4a0270f5c1b6901286030b2c1804e6b889239aa8cbc44f064e0fb41b04dcb85f2372a0e1c65904e235ac0e18586a32b1b0c057519386423e623e2c3ed064e113c3e2911aa3231c7c171518f8c5a0b4435340718c5a0b44038518d9e3e2c4a6c4c5ad07e23624251518b86da025409191898e761b728c3c52d0bc5461631682d10d49460e324864b175544161b69104a1df11f48774e61840639823cfc71d08be1e7a784c6531e123ba28c0c46b023d45fe3299038a2fb040c237517b8ee6459a8bcc50702f945662559158a1e7130c25f82fb21e53f5601d8fd4a2ef176434f517585fe262a8b9d07f062945c60628f448d8b1b14057516f8702102a8b6c037228945ae05d8212a2d30cbc1ff4f53889239ac7a9870ea2cf0cac6e251658a8a07128b1c145029207628b0c297052616225ced161055e0aac5ce516197a60ac45b7515fa2ba139c23786630b05457627385430b05456e2a28582a2b312d42c151578be219928aac16f0355454e04a83a4a2a3010c034514f82da0376117823701ba084a0bbc177046d40a60699028a29b18b4352514b82da07da8a4c4af097a160a8a3c3c120e545162748160a28705d40d6514189da36f289fc2bf00e218b4582441d9b3e1072559c6df156544f619783baa277194c3435139891611ba89bc3271b8944d60dc81f8a26717842d883fca263303c7d98bb4970f017c5c3512f80be2d9a2d1c5a300e143be32590eea25b2d9c7d98b868acf159c2644cab99561782895c2bf00e144a61f785e2a1df09f4718475585761d52784cf090d0d22ae1f790ee915322a445580209f870d947e1836295eb139c57a512785fe34ca3a7c3d305fe1d3c24c4e85a1423a142c1441d9b521072892c3db20e5091e1238f40a063034c06190309daf112c76b51239d9e)) (q (ReplayFast.packedGroup 6 0x35348e2849f079e26a47a692572452308a4d4cb9924522e42455c5e50aca1d7c9438d4d0242124c09d88ab134a301422282af238a3e34601922917f122ae943919313523f2c23b8b368bcb15943af8d4d0242124c09d80f90bca17b44f28bcf13160a2c5b645e5a50e2ebc4c29193088a47145da45659b2a488c2b280f90bca22ac5e48d4d13162f0422290a6979314a41fa8121092604ec3b08d751792264c834898b087a0484249813b13224a0c70f82eb1aa92f2629487431b2a034c7978e9517920f3c93e8fc49e5f11143b18e6f0ec235d46aa823b049a0924078805d14cd355622985291c4218f421986250bfa0d7c6aa8b6c8bcb159407c918d175e48a42f24baf9a9a4a1c5d745e581f20484249813b0aca46341f587611c063fbc4c88993131611cc74a89730c92092415c85b105da3cbc2f24fef81f215948c683eb06e6123c58783971fde0f8402f803518d93e162168f84a31b257c94987431b2a034c8c68b0e8acb36540908493027617b42b2922381f643b494b8fe9011e488a4d4d2871352498460752979b2a43b44b8929581f6034c7b0c123012a2d3a2f6c44d07ea14a4183850906c60d7c21980490c8609347a445658242124c09d919301f2123c2f6837307d6159494a8f61250d4a565db8e95252915961f58373091e045c089845b1d1a0e6c2b291569ec3257c2228b1d1d2a4a5402f8f60a52b20dc5b345ed8242124c09d919301f24a4c2f69130a3270a5c2ba860f0d0544c6943849f088a26122f6c0f92526464c09084930276123c3b085ed1c0609dc08b845b0bfa49444c88bc701a61d0c6ca80951e3e048c89884591bd1464e3a18d9513262edc8c98bc88bdb4a4c2f69282a5270f3c1f08baca5073a544b9898904924a1414e82ec8bdb3a5458980d30e8636549428f1f0b520a745b385ed14e143b607d8e1b1b2a19448764f619ec2384a8a9c2cb1e693e3604a83cf2506127c22c8455083e049c7c691528e93108c3a4529188b212723a4c0950e920e9a947c2fd0aa6494a946c5bd20054a2e3b28789150948de04a83cf2506127414e875f0d4e36543a1858f246d4886350829d012a0f3c9108423083e3e3c22e86b48d9b1b343b552899d2a499a714c2a91c514a1e1f09096a50b0f3c78e5283879e127478e875ea50304141468e54a4ff15e40dc828d03bd49f62c785e6a4f7145c2f450038596400a93cc3cd150949de11d8f54a4eb14ac32147ab8f561c6a939cd951c361a4c34a845f21d549c62768614a4df0aa438d87231cc6386c7258aed1ae149b612586408b2f092c2cb526b83be36fc0ec52698c46190a933c75f0939499600f800d019d39ce7398d48a48f1464321523b9ce203b28d1c415234544f66e0916d0d112e5e2728614970f2e5c6ed8b86a13b14bc12350318c9219ca812c6591c2d3ff60198d76847b08f41714f998d2a10943514e838c421d7431d852b049d399e72591c481f303e40908e5d8926395e16c813a8d671b3c7378d950ec61aca708c6cf01e1355617e924694d30dcc89e40f981f2124c09082b70275090602e824090370f9480e47159c9637bc359ce0f08b23bfa145c44501a60ac430e879914d211646aa40f981f20484249813b091e0ad473386b304920a2a359c6590522041413785f31a7e46aa2cbc6250a564484320445b889a395a07cc45b01f20484249813b091e165c4b789710f9625b423b83e5093a1d7c3b1876b0eca36543a18ef70d961e247e4896706e61acc49c8f7112c6110c81246b386e6189412482b305120414247912102da36b484e822f035206b43208209006613b40358ddb0c29165e72e87631cde1d7c3a18d95088a034c14482b323f204142cb83e50d661d5c02e87151f9229923abc48f24c91c5602a805f00ba206c52d8a5708a648bc19383e70b760d841848e108d671d8c73780d3051204142479265056647e402a805f048e146c292852f10e638422cbc289020a123c2cb903114c1165e1448105091e499402a805f048e14bc59a40f988b603e44b7897112ba25b423b8e8307ca164e7fe87b481f30484249813b056a116c1448105091e034c2228e5d0ebe1d843b187151b2a1d0c6ba8e6f16c62c2c5b0847707ca4074532824d24ca2c2c1f28477203a299444b8891112a015402c805f00ae2ce4229852f035a05bc9338b5701f22d3c6b781f3245d03e61f2844501a6025491d8f990246165c2c9831f01f203dc1b286b305fa1d5c9235267a3f20414284911503823ec272ec4451a9247145af4715888a034c090849302760a24082848f0ebe1d8c6ca87431c3639bc72e8b0707ca3f24580871514a240c602e92648e2b0dcc431886110ba1d8c73780d3056a0a24082848f02fe42749338b03206203c40768e13048a031c0628714a063015402f8afd08a640c2933c48f1bb62bf402f9265907603b28d1cf690739016e02d80c701d942768fc851b0a4a468a818c32707ce0d9a812c0610a2202bc2e98343011e4272120c24101e11d5e2ff86010ead384e06987631cde1d7c6ca90308b5302542d4445b8242124c09d828908b61e0612487808b53111406987631cde1d7c6ca805d2061116e090849302760a24082848f056a47e42d487810476093422d875f1c260f3c5a6926112cd384e24f849d088a11dc4b7445b9c36116c5a68b011d062d3a22dce1b1b2a) (ReplayFast.packedGroup 6 0x1d5e31087568d570c8c6ca875f118209143108121092604ec22287570d56126423b8b4c8eaf02541e78ecd20f10c8e46082450c420484249813b01a603e419184530eae03ec7e690c102460a7404a86a50d42196c45588a107ca2e4c47f88fd114522ae22986211202240c5ca88a39c6e0924291864291430484249813b048a188446080f90646114c3ab90c1053a1a9406980fb02460254350865b08d211dc6a187611c06228412489530c86148c17681170a121852450c4771f9a0914090849302760b6424788a312fa228471b91e7061a496c03a47578c4222ac3ab8bc708ee350c3b28789057e2f1445e88bb1156188422284930d4a1a842c7846908da196c5428abf0526496c72a90cd0186190c11d91228647230412286210242124c09d80d301f2100c48c80fb1f9a4304091829d012a1a9435084690cba246c19186ab87ca0f845fd43238926100c2dc832317fa2e5402f86aa864711dc6a187611c0623841918af09237123c14991ee91c747b41cb48e188ee11a42498bfb11c2238c8f38e5b24b62b3248cc49311561d5c15f8bc7178a22ec45e86a50d4211dc2c785b908d2350c72d876524b61e245428abe91830484249813b0efa09122f6c62108a638841fa85ed0a520ba431d85e90d421394825477d8c4244aa3abc0d3012a048c0948459053a350c352875f0b1e4702382cfb90d491aae91686a980de313a2d0c2af01f602541e785a08b53146431d45a19fea39d483b45658b1e1a5a2abc5e7071e17822a8c30710a214242258f6b0186032c6e58ed501d9125e212869688b70fd470b857508d211b4341927b0c1a3e2a123c3750aa109162b28247048a116c4b88565048e091422d80fb01a6125c2ab8d490ebe36540918095011e35bc5a74557985e35343af8d950246023c04a8d6f1851125e06980fb1bb62d846a4875f1b2a3d8222dcfcb0ca20abc876847708e61d7c7c6845b12d2376c183909f1375116e38a8d490f6a1a4c2c7922f183e309c17ac60f1ca509161228121092604ec2b282470b5225c2122c5650242124c09d82470b521d5c07c80d3088a127c3af87631b2a39bc7e690c1053a091414b82f501e20c8e11d82ec85eb017c02e912d245a2a1a122c121092604ec2b282470b521d5c22d88c101f6034c222849f0ebe36540918093012202547e687650f121d8c7378ef705b20dfc83680f101da0bd4607891b123230c402d8473018a1aa435586bb0e0a1df412285110686174c24b808d0646155c2d042f58242124c09d8565048e16a43ab845b118203ec0698445093e1d7c6ca8123012a1d8470182d908ee192c8f380750526111424f8b57112a224417a48c18b522d823abc3e507c2303222dc44d088a034c07d849f0ebe1d8c6ca8e6f1f9a048c04a8b6108b638f430780c312a62e1c076445b891e1d5c1b980fb01a6111424f875f1b2a048c04790c1053a1d8c73787611c0603e446081170226116c23791570a8e15340fe48c1a1820a747e6844501a641b407880ed0476030c22d8b63091e11dc32591e716162ebc5534757888a127c3af8d95252916a67a68fcb21da11dc239875f250e16a44d28975134e17962268b908b5343b43af92871f9611cc23b8f4d01a635247588b831802302c30b82491e51091e2b280f9048e2c7407c848f0eae16a44c5898f1a9a0f943af87651b2a1d0c3c48fc91ee226222d4c7570242124c09d80f9091e0a2c2d483bd07ca22ac46188c116e22f341b98d6f245e09243128d4d0b1e1d7c939829d013a07cc11b8f330ee516a60908493027616a41f38d008b53111424f87611c061d7c3a18d950516114c07c85e50b5209dc14b89530bfa49445ea8fc9178d16a61458445093e1d7c2f287431b2a123c2d48fc9162516a62228bc5012a16a47098a7900aa42723abc121092604ec07c8ddb060e142484f80c3022e22ac3ab898f1312264404a84771f7e499a455c3e5079e2f123abc28b088a034c24f875f0ec636543a185e51cde03b402a805d247e3f2484e8a74848f03e458e80f912be03e42b28b6b22621d7c74a89a90242124c09d82d901a622ac5898247052e13ac03a8b0f00be2be458c8b151fa248b4239851100de125c0e98c608a770174538424781f22c6c07c89a90aca2dac89887611c060484249813b05b211dc324824704ee0a4c33980750aba2c62123c64901a6111407c856516d644c43b18e6f13521d84587805f091e0484249813b0ebe3a5457c8625049236544558b1306e61d943c48ef71c06386c709808f14ee0d0c1a0850d0a760ae482182471b5a00cc035453b81a6111402f80ed05fa192423b80f916d6124c29d84090cda154c91e875694ef0c7c2128fb5077514ee02f848f179a29dc2888345251e175217ac477088a034c3b287890ec639bc3b0848f06fe03b470980c5018e024404986a90d5a1aec3ab80f5011a1cec542853b05e92f0604891a0935303e42b28b1d01f226a44af4baf8c4a17f4304866d01ba154c0b69205073926a607c8b6b22621d7c74a8121092604ec4d48af89723183c4a94b6b87ca0f845d949a98c4a092422280d30ec639bc77b844d01f2123c321850d161e017c1a280ed05fa030c20c48ab8e8636547e48f1f176517963a18d9516e23f245b545658242124c09d85650ebe35342f288ab0bda27944d484230842111475889c09353)))) (q (q (q (ReplayFast.packedGroup 6 0x17b48ca4ffda2222a527bbd09f1eee139c7fe46c580be1b146c9522b81862b92785c4890ca63c2a738ce7115c90c160e38158805b00b41824143838e35f205ac0b5028548a60228068a15f42bc4e65223806a405a90fc4330c7510466a08d770c2a00ac208906ea40b0cd403551718bf2084a213c4271b2543963a190e49e8718947a14091855249ca02dc44101a6017c02d80af068603b404880930a1e45c248cc6e50f6e1b843a380950b3224628f7c7af0dba19446b88e00a3db114c312824b206547a615492731ab547860518b48a3b31084078400380b2000a8e5d1151c79471e14a9038a383036c21c51a18c3a1c042158221063e058c2855193855243b413d8e4ea32303ec13d81248257036430e82b10255463619083cb075145fe31083a5063e10e28bbc6510d254576248917ea2634214254468188e611dc5aa4393891238f4307909f0d0200e41c99016a25b042c237512b9d8a03aa80fc2fd06811c1680f8704a24701ac627511d89020fa41cb51018c42375a7decfbd1fc5434e17f91f49b5f12440828daf170d43367379190a163034c853c2431ab11b263648722a13b03ec73b509389c218ea83cc4ab09f6185431d4f0788a63c1a83bc14b028e08ba836c2a901a6469a825c2cd1e69405626e85828bbf3b7c2ef500f85aa028c353846908da0eec21a81329ffb38f484f80cd063101fe3b8854500fe07127fdc4011ca6100a313c0fb0c4d3fd6500827b13e13fbe0a5814904e93f7e4fa82ff13f50cfe1c385c3067d04ae832812a9933073464c4fd1895647a27e4c34d00920cca7e3c44715c93f16226831a9ab301742208d5921811ad619083cb012a1ad27dcc3d10bd9374e2ed8ede82d3008c0b48dd31a793ed62cc83d10c923d6c3c18f398e86386c79c84250d1d08ce124862504653e3622282309f17399c3d34d739ae641ca12ec65101f60abc12e437d81460df2799c10b1e653e260b690431ffa06b27c0d20305c13dfe21090068c0b47843024f758496475a78fc6531fc2120c3868f1f0c4211447de85b517221a0414c90990b0d3dc611d8ed49ecb0fc47b14f619ece1322799c2c91ad53cbe1f4924e9e3f194c31091770b4e1a0276fcdf70cb63f824d4c477088a480c4d44ed585a219da75fc71b24de1d9c70d8ea788423dfa749c2c904dd35561678d5489fb1a1431e863f09fa3be272fc23f1cbd240e48190ed0ebd3a3e05b80ce9ceb0aa49398e4e9c3f44741914e1788860c848e54e1388fe1e5c7a94ddb89ba18f2543c3c120e62a1c3af472f85e21cba6dac2b5038936b631086a49b47246c35341418dee050264ec1c70b0d054685881509937003c00380688437326c0e98c9c8287086c0a149a9847e26a2572c23f15c9364e2238e8e9aab03840518ca781fe04ca646c16303fd30be0c18cb88e571bf47e184048dfb114c2288404860700bc374872b029e157c181437986f20eea253c59917f5050e37786fd02d2129c0a1467f9b7e077c0ac467b8cfe19ea614cd070b8e3402613c5f3041d308e247837307d6471a610c6531bbd0816268820506061cac3784c1f983e07ac0ec4c1f806e36fc0f581de978b0f3c47f4baf978a2eba213c423084e0d0a073c447084e039c1a14c0d88964762605c5911b6930162a681c48d7f03fc35f4c0388521eaa600c6250496434a5fdc7431c3624622aac2bb0c5a11342aa4bf98b5a3f8a5e6c451090a128a5e4c5450a8209c2015c4190c29009e0148027005632325e2c1cf21252ebe65381d32125141e28390149723194c71f42218c3a08825c3c4910cb20a443434b838b4a17825b8c47507b612725b5c7830f1a1d0c725849d093e115420f83a2950f11d47fd4a798912194c34042c7858e19da53bc3e1245529c631686a692330ea41d384251f011d263a4900f0d211d2622f8d9302550eae1e785ed0ebe4a443a441278252049c213842908ba117c1d58e930d2d1f6e1e7928512321d7c3ed4a2383aa45124dfc2a71d4643524d4c29f1d4d269676189ea931703ec150812692fb194c2de8fe092eb188438349538b4e3afa48dc5230a32396a481c0fb0ca23b7c24f457587ea14a42ba85de8fcb2eac2cc8ba68fb704a40938423243d17b63a18d952471116e1848493024204ec12287e5079e0f841f287d90fb6268c4dc85ed052e116a3f2c2450926048409d855901f20c243f28989048a124c090813b137611dc24e84770fb61f6431084930ec2380c15f877d0d421a944dc84690cb6479c71b925b12a11f9612286210fca194c7f0858f24411f96122862111fa1d7c04a830901f2123c7c687f50c420a7435086a50cb6163c48180fb1232048c211849908ee26fc3f287e70f1638da48cc6e120f21d1c20f83a88e93127424f84550e91240e4c888ff88ee127247ec0951b2a1d0c78e829d0d4a163c7e348e1855223061e788bd9e3a1d7c7c643098926048409d82450ab2091424981210276188438383088f171844226878a91773d9451148ab8c523f7a451c38d22b9103621f840c914312247ba417b828e05ea3abcd910fe11aae2238da28c5712447c445b988ee18aa191c47d22010c261228121092604ec222848f11820c8c6ca875f0d561d5c2298621057e1a9435085b908d211b432d88a1077a0f9447f88fd1c6e0c2484c8394914312643fa84771842240448187691ca5) (ReplayFast.packedGroup 6 0x389c7f880e91c2d0f1e1ca84c304a212fc1d286670cca1afc2458485091e09ec32582f705460f1c48288f31cbe229c94e845311ce0bfc167811b1a390f1e15184c304a212fc33386650d7e122c24290fb04f61b348e243a590f60e5412884bf0986103c4ee865105460f1c40b866501fe1afc23884850916123c87d8913121223dc6a683c106da1d7c57389e30e8622b421282cf074a03847ce43c7881e1fec17b909f13ba0a8c43d813721f61ae43db876b1dc23d3c1e387bb114e239c229929c8f770bdc84f8d4d1042127a1e3c2f7213e04dc87d887b0f760f1c24f47bb866a04dc8a688a68d731ae443d813705ee427c4ee82a3120e40443dd88e51a9a1d7c70d8ee11e9e227447482cf11be34ac86f83fc8f7721ec151914d0f754a6e19083c725351eee151865105ee427c09b90fb078e127c3af8e1b0d221864349859b0b3a35c47a78ee10ec63bdc19082ef0f76017c94dcefd01e20d0426882430e8145360068015059e01ac02f8c64a023277448382f7213e21ec09b90fb0546003400a88e706424044453914d059e01ac632514d826e018c7c18822a023035c8088ee0920f1ae417b909f026e43ec229929d11060bdc84f82a30ca221ec8a6929b0f6a392c6a6849f079a241a94dcee11e9e2c1a8a6c45305ee0be446f8529093e0d943af80551c361a446b8861701e208ec71049dd881e0e5440c914d026e24546a6876b0e4a1b2c4ee50a781fe0a7414f88b101c24a740998453011e23b425488291f07092c7c149dd872a04dc48a80ff13ba0a7414f88b101c24a740998453011e29dc47649dd872a0b8c11d823f048622c47c18828881f21ec1ca82a11c863654372875f0f6e464420789dd1e9e24546a6890c9e9f19442cc869293bb390c6ca875f2322103c87d88831a9a127c484882191be241a207c87b072a225c22891911c861b943db80fb0542034c090865121763d343498f4f084a166491f840f214e1c341de8887223242c494b89dd1041429e15080d3122e4a5c8538824a3230bdc84f888ea29b0bdc486909f123923be17b88ee9e9f185c31288b105461a42477c913213e2412207c8ef12110e5620783951bbf034c1509190872b0e543fd4bf1801a007c00d801501ca4a7c5f887ff135220425f8c27b054203ec6f68e77047e229a207c3950c42007c00a8bf101ca48fc94f844d10c60a7c6ef88171226242407d840e9bbf0a7c17d8653092211bc44180f50ff6103c43f4bf19ef6223a1cac62110f6003400a81371e9e0e548718913115a4a6c229806b1c8223ac1e7805f0f0f100c62743959e9e04dc12888830f0e09ec43d8ddf08f6192c6a687611c0619cc2a98f4f026e188400680151c82453494d845300d6100c1ca8bf1189e269402f88e8872b0bdc17d848f072945364d28b069c83188472047878476188416a84c3003e084c3c388629e9f04dc95190e3111d377e09b92a51bbe438c4844ddf920a43ec31089a9238a22943af80e12536377c169874308a611b48a688e50266163c1e38f4ea54f090c17252a58c42113494d82f7213e04dc4478863254726a444149dd87ee2772950c10505ad4a7e228910aa53b189494dc0e122153bf62218efca1ff0a241354bd785422f5a283c0d30a0d159e2b98566a19b114431d4fe9834245027bbd1410c753b6e19082ff06da47d476d83a49edb392c47f4ec5a1fe3b12777d1c508423d72762c44d1ed9356e222904c827f04fc27c86b693db166479c405b826e016a417c0d7105d016e09c89db00b627b45524ad58c1e1a124f6ca9713da2a4a54cc2e31d8a364a4f6c0d9054a251c11f882f222e0b8c38d8d951d2a47f404a870d13da3f8c31085bd1bf22afa4f6cad507da27b2417c05f088e08fc415d0cd01e11e561538f991ab51b160698e95047e4a1202dcaa500b63dec553405b80b62a92351c7950f2e01a2315c0a31fd1016e4a3929902722a5c154805b1dde04e454b870d252e0ef41fb83f1149e3ddc76586c480b74a6409c8a970552034c38684510c4a0ef43158a950ca23ecc07d90bb21da1b8437284250c32186c551882b105e1cc436186cf0e8e1edc3518693153a3a942c883ed04762a6431f805b1da118ae2418659020a2e1c6c6862aa53304dc4ed41818302337a7bed0531ef94a5e312824b24e94a56312852b0496190a949c709093d4a462458105023e44540e0809d06f54a3e7378d929f8701547e152858d9e364a941c2ff1c6949f61538e95047e356a93ac45124e949ee8768e4ea4cf0f449334f999c361d0c2cc83d11f3149be09c8a96a4cf0aa409349198786156c32490310b323ce43ce41278b32246404a8126a4b7192413d82a31d473a8c3494f8381c218947c1412b812a04aa3a5c5fd0e9539f62238e7ca4af0c848364745812a0f2c19080d30e8a364a7d4c3cb1f5141be8378d768a0f111c02f8fa880a30144283524f8c46145c321523f802a007c072910a9de311343214ebd847e38463698d928d6318846d686b10d412b3e0318ef0959b0b4415f824e8d8b293c07986c5129a2b3456780d31e3a110470846c58d8a254404a8f1d0d8612a2362c0d30d8a025454e4ebb8922113484f860f1c7a3aec31d84e11e1e033475e5239888a090606b82408623121c1884f6da13e183c244907f1ed924864a480d9124148b61ed901ca01b403416e5111812a)) (q (ReplayFast.packedGroup 6 0x33bc3a084d1099a0e1a2d0c91d0b42245a3ebc8110f831f0472081230fae04d445a47d7824622e423a887b079e1f446a1875f1c36232405c88c705ee427c45f84930fae226494e8453116e0ff489347d79c2a191c87047c18926048c17b800d05f2005420087d68173124c09182f7001a0be400a80b908021f043ebc8d3116e114c1b0835f0a5e01a23e0c4bf0172124c200887b079e12e45e287650f121f5c04588230b7e1f0469c48238c423964887858f1eb6214a3ebc8f50faa188472c910f0b1e2a1442347d591ea168447d40b9826a21c4333887b024604d44118477079e204424e875f0e861a943b18e6f1c360bdc17c87d5017211143eb88b101ae08fc9168d9301e220a447680550a56212e22983648faf0f3c23b849d01161dac365875f1c361d0c17b82f90972005432490d51e7220e42c781b9059207f40fc808f02fa428c295889d08a60d9402a80ae8fab23ec86a889e8d4b21ec1e78493001a130c2588015253a3abc22684530c2a023c1fe806b0b2e313c35287d721461f52411c8b9116a208c3af87631c363bdc737884b117e10f446b8899253a114c3e888b700be434a46bd0d51c822322425c2f7089a122c94e87d108322264222922a8ef707fc25c801505121dec3c0824d02f9208623a90c48ea71e0c542472d8f96212c46f8821088a21ec1e788730e5a3abc047849f0ed61b2c53b472d90f60c8441088df250e1cb4222813510c61d8c737875f01ae364c06b823f0ea6187446e484b9042237c229884b253a0bec881844510f60f3c25f84b1091e1cb409a849f0ec61d94737878911ae4a0447448d7891e0bdc17d80c3073a154c47788d70b32174246bcb0715ca235a477c8b115ca2372474c58521e1237e41080f90ff5234e249812310f60cd420187d1066a0f3c006801500be448a411c3cf05ee2f14411484b87ea2562411c7f5118e427c45f4821824621a240fc5111da51fae243841881731f9c05c87cd0fd61d7c70d90d4902318847cb472d8cbe0bec082872c90070aac06c89e08fbf191c24b47dd8ca20ab44f147d381a635623e1c5770bc11f064438599112d1e1e15080fb012a403235cc65105461ad62cc8ea2874b41c47e98ff2867f0f343fa87631dee1d8438c847308860c841b682ff067e3f3a1caccaf0392335a160c0e1194d08763878dc121e9086607d80d32231048e1ca88710f960b040068015043a01ac1d2887b02460f3c35c82510986007c35a824d0efa0afc8eb87870806085402f889d1a56346c10c8d148d6b003400a806b10f60f3c3c386a580be017440f42c18d720e94091821d0c420b04218864310f60f3c352852b08063402352c4b909621df429842c181a2003400a821d00d621ec09183cf0fa60e9435c823b049a1a9416087d50f8601843c346a5801a0054035887b079e11dc3e0878685833c54578881e843b0e9443d81230c420bdc00682f9002a114c8858803043a01a41b2850d0582163c44383cf16d6174a160c01f002a487435282c101c90876229881082470e9431086b9072a094443d800d0986007c00a88d30fbe048c1608f571b5a11b435a82150fba114c10e806910230934819421d88a6229c17b82f9097200541b2852f104605f402e8c3f18ca087462d480388a60bdc00682f91c4214a4126922906c91f7635c83a5072a234c43d87df001a005403588e70796017c3c3c77d0f0d1ad612490348247188476688110fbe034c07d809502461b843c487470d6a09248c688e708a62794321890f0a1a0f442e946b58fbe204406980fb114e48fc15586b48fa70e9431086b9072a21ec79a8fe3053a163c3e988d30fbe3aac42588a7102248fc06b80fb0d6b114c35a88e68fa70e941ca887b1fc6163c32986210ab248847ac88028e9f10f43a747c18fce017c47545a190f612fc25c85c10b3216fc2008d388753025432883a8874b0e5435c8897074a168444143a987a20ea22d0c4771f9620821d2c6b91106225c447887b072a0bdc84f83a50fa61f7421e84730b4204d43e043a5888a0bdc84f887b079e19441ca88df11a204d440680fb055e4774069809524360ea41d248df888a11cc2d0882190e204d43fd47ef81f640a23f1c47d08f223ba3ddc2bf05d9047617d81150239164e2c98ee08f730bdc006801f00360054406909f21a11ae61ca813910e1125e069918a87531b943db86e10e8e1664157849707510e561ca87ca881f166469740b9817212743ea83bd079a25643f143c787f225621d2c2f7213e116c47a88f111be27821cac39510f60e941e38897054609ec3258e5f0d72103c3dc80fb1cee220a3dcc7bb048608ec325827b1cbe1ae415182ef0f7220443f78445238a08c46ff875f0ec610a430d86190bfa386c77b8e6f1bb21a4c7a788070b36204c94d816d0a5648323ddc2a304f6192c88f82df1c1a204439184211ccd103e1d2866704a20e5443d848521e603d41e3889704f6192c0068015081e0db423e89190f76204c94b87ef00d2044c02e8c608f770a8c39d91ee881f0e941ca887b078e103c44b46b9801a007c00d801517e21ffc30b90ba881f103c8c9880a881f103c238c4511d01103e8c988130b32496a1e3c4c3072a094425f83a50cce199413d887b0d7e11c4242848b091e43ec1e38915121a23ec4d491c5078222c43b5929d0d96114c85388ed21b2) (ReplayFast.packedGroup 6 0x195430586848b4b16c405c85a48417082c11c48f385162992357caa7152a3d344ed44179b4a18f2119d06f082d08be11988f3045e1abc48942338c4a18f432186af086208ca489c6251d8208da487c5b70cfa23d2481c9031951241e1ca81d11931240e0e48cc891f7074468548f78a2e37c247ac6070c1a14ac5c148f383363692478c10504e123be02f89d48e130f943848d4891db0f942ea48eb88da119c81f48e984d6375413848e388d21a6c1dd48df8b02123492945a78b4e234a46ec65f04e9236e170871b0e46235e70d8e4b1ddd234e22986211e1923362488d5e919303841678fec918f09347ec863c918743d46f98e6a917b111c77b8e6f1f4e0d0245cc4d3031e34f245bc6070bf522d62438e8c9163113421c48ad845610e2455c0b920aa16fa454c65b0cba38dc82c425b9a3e096c68848a7828e05240fc48a1a482248a12dc25b19a1227e1ec8d731e31216e8fb885a89bf113426f86110c7512669248498913b03ec8f544df89c2137c20b48999b8e46ec4f8487b8c2239aa42dc77709da00aa429c8e30b11210e8758f5c90730b247f648338ca20a8c16f8e0d1efe1c8a414c67d1ed1209626c815282bf068c0af4823806a484240ec33500dd20660238068804b0cec0124817891e0e6a409c4870735202e40581d3039a32fa405ccc50396339a403c3e107ca2fd237cc43f1d411a761ee83e517e513e6219869d076505a627c81688a7b120424190a084cf14f401f86f903690996133826490030c5480490928fff16cc7f147e7811e329a102c2a91d7d009601282048607136c18147e38542240a3edc4471e7d0c0622383008faf11d491647d58892384a3e8d0df12a51d3e23a874e8f2b006c3ca47c783aa1f1a3e6c4750fc51f0e31090cc805b135c016454f80663fa2040c0810a9d1e2e243878a8f83111c45047bd878a44623cac019206d0f7e22183de8ef71114767474185522d92396c4ab096e188c28d8ef10c291c161fa8e188d4b44c473c464f81f611dc13d92068bdb19844554313891e122c18e4191890e0c4a0c6d0191a1d062e65a8ca3030a33ea0c4c189032232c40c4c189188e062c66f41898312061c6284181831a060464f81891949063664b8cb1031a32da0c0c1850301071683d89c307ba26b20acc15b02b212b400381c486170e6c201830b0739133619a8332897316f4807449d85aa16f40518704881f0f345b59278878f121c8d1430187962bba147c4830cb20a3c81c42f38586229a05cc0b905e61fea091c2111d5102e60918871027202e2091c12310f60c041e3840f1192127403888c2893b1f44312809507a223f436180af00ba017c40e91ed116d103e1e38f01112d0f1e20780b9024621ec24e87d1118611c41e388b924ae22da24ec2a906020bcc43d801b002a029404a82c31901103e933887a860302e4091887b001a007c00d8015081e226418088a91e02499c458412787a2049a180c49d060222c224ec471113e0f1c44e832120da1f32207c2d901720bcc091887b01b20a9424e84cd05ae103c23883c7117246e445b440f8246232443d84bf0972230c2df840e899b1144310923e893b3c0405c887b093a133487487e7047e0bbc3a28917078e23aa266d0e91239127644b90d50f6a37bc15280d910f6025409440b98172220a179c0b9026e220a177c23f0f2908f623a928881731cb4091887b0036005405c80a5047a0bbc24e82f30b1e13341d58800899b163c43d83cf099a18847ca829d0fb6202c40b903b1fa62f12266c58f10f60f3c1d5880b102e2064324833e85e70f3c1798817118e168448e85ed0ef6236c15488bc85e70bcc2668801103216863109002899b168426688c08bdb0f3c14e88bc8b4322e478088fa899b0a7404584cd0b420a942f6889900e223222f6cf0110b635b445845a1916a2a5c88788dc899b1df40fe88c90372216a179c49d079e192417988bd11fe304414e82a90ebe1d0c26690130b4207f40dc88b71132279445a44cd899a22e22d0d0130116210c41c89e5152d13361e788bd0552227c41988cc85e7202c1798800893b0f3c04a880b1002205c78088190c920cfc2c782f385e6022c3fb433f88ea0db47db8f390d1e1d7c210849885e706e4006801f003600546b681fd0ffe0a747ed87b51c962f12177c23d002a006c0528493024621ec17983fd0a520bbc17b909f21d20f3c45c88bf0fea1d7c2f6858f01161f0c42042f385ee427c1e7895905de025464190e9117222fc17f88b685df43a4400423d90f60f3c249812305ee0be420082ef0cce08f404a880b1002204c3dc9153067e1fd440c88070eca1664229835f0f120bca11ec4930802005400d80a5047a21ea177c4930802005400d80a510f60f3c09184bf0962160c177849d0c42197c2668c870b42204c47a8475246d16861e785a1117a0eac14e919a8b43202c2ad8816899b0f3c04a880b1026205c801858f16d63d6a24ec4b1097e160c2498401002a006c052887b079e1f542d08f211912025440942ef896212fc2c188b9118e200446180950ab6321a11ec3cf191102e609a872d0f8202e411e90e911b508f639687c121d21cb43eb87c1017221ec1e7849305de24743de88f706da11d424e875f0ec21dac3a18e1b0e321c942d085c10d4a22b430e82a71c2a1a5411e864d0c9e167441282c90a56))) (q (q (ReplayFast.packedGroup 6 0xb2c46e50d7847e2c22788c1c705353bbe1b98f11072e3e9c7e884e71ddd376658d8e77140122b649a89c7090a499c4dd83e906e637646d88852845b08b4456498f924e263c93389889f2718747c990d49d6b38c475a91daa1a7380c71850d188fa2cf2866ca2b21762ea2862c4ab096a162a858d0711a5542ae21684332131411e2de80b90292411a853c0bd041917ee77c85fb1aa1428e0198dbca12f123c8c05093889a182431d507b81fe4a8275fc2f905f63afa4aac00f12a941e624890e69e63123c7985049892241ba27cc3b309f20cb482450199d364062838c4e51bb540a601890289ae715f46b9506f823e419607f813a99433284624818f19c931d604a8c74a0b3194c8225055866a10123c7c0450f1d3fde7d286869e6f3cdc21c468b88ca1a2a7d2c4651f49119e2338ff69b73138c6dc469d87c61a72289c4f309a6063c2898022a077138c81d504783da22a281fc633087140ee2de80b9029207b435850398c12379a81bc4b70a0641e281ad065012a498a819c0db0265085613485f904293e8e1258fa2846b1dcc11a500f8c4a093a6ddc0a5201e36ea814cdfd00d140662859048a0230444387500f80960292806c1310275400e19a83189b9307240148dc889f70d7427d45db86a236a227dc5db09f53ffe8459070900f0f6c4034f03838e451227dc4fb034a3c0a7f9c3f101493fc64b5823f16093fbe6ba86f88fe343fc0828ac30cc2417c3f848e38b5a238c34f4f3b884a41b2495c99500c224f2477c06f18c223bc4958061123d23be02e88ee97db034c5ebc0fb1e752e9e8b18d2e94973d3458340bf817e11ba4abc32312ae390a514c47d20612896512855b1455287e50f8ba717ae2fb250fca2914960a8c50f4ba785520abc5d34fe9855e0aa45d44fd381f646227e7c23b1bd93ede2268ecc9f4f12bc25e8584903f153433247af8ca244143d7881e9ee7017c2238ef71cde3dca754c1c710162ebc89e865918092f6e8f88ea8873f071c1cf455f97b615742af8bdc97b72fac2b08bda9f3b46dc590439f975e38b48f8839e9f2f0174529426d856209b27cacf4d163529f602f805d14f91f963f28ba29ee73dcc73e4739888e166419087389eff406c5514ac59e162b127b6c773226d321e62480a718e920e608588388de71664643413f827e1bca7aac17112b1368e7aa86e093cb017c030893a8c9f0a84327433f87820cfa352c3e10d49246623e8918917305144f246b785f21ada13ac65f04e9008e01188b8916f187c45b4795801e1e522efc9530bbd0e963108da284330f1410c418788860e9205ac1870169104627684109b5f198c6d74f69855e47ba7b3c2a12161141e1e585069ec3264c15089369eab1d1c1df4f4f80ba313a10ecd7d04393cfe16a88a8897318b425c4e9d9eda1c8a1dfc36d077d1ade25884c30d6d326617c82fb193122a64548e9c9e770a840924f21860e0e6229ec62108a2426429e47799e9a2c5a243c3db25110efe1df8778848f121c1238deb20dd3c5e1528b9e96d70a9c5b546c98d920b92744c3e31d113c3602e824301e13bc608582c91de13bee2fe863a9de716b47f04ef19fde3fb2777c3691ec13ac61fa8eb09db7188c73683691ecd3a36746866306d239b490b47ad854e1eb2769c6250496379a766d1f11b653afe1da80b89a23156c68845178a2e179a758c529239d3aa66d885849d4310fc1df8eda9ceb163c73a4e77855249ea70bc567170520d6311861f0acd1ade2d282fb106a02e22cecf8314bd10262048e168b37166c2ce86b69ccf12347ff4d838a0a360a71bcb5d1dc22c1270cc2a32411384e7ef89f697eb08fc5fa46ab87c61aaa706c50d0d5538161f48f509bff3e0c4ed4df99eaa1752560c10b05922b026e1c63f1b86190a0bac175035137ce28883449bd715fc8554dd9890237561f48f109b8f354c1084da58c5a0b4c86d4d6d9ada39626b9cf3b0ad63a6a6b6c2cd086e3ab213ac2cd021609d26b0c0d715e1356670291c49a5f16f405c8e369a57396c7f040e79cfa0f8c0734d1da3ce3ad490443c982e2396a031c3c900c534461ec85d08da708fc3698ae48a4315cc29085e8851f199c147805a99df017c1e580ae99bf035c11f82a71de5335e153882e874f17443c187850e86380c78b83a699a337e42178d60998b188484c90d6997f39bc1204cb58c7a187c30a4cb189f6190a657c5c719c932968239254993f43b43af9255084610847584605854609ec30246cd8d9a27aa486c46508d20e5a485c90d1216008264cc3bb0171325e1fa918699133db43d34c87879a2fea641c56d037a077a62dc5790bc1311e31086a6987f028c0fe4bf5854e111416f8e5f08ae480a111cc110446023c0b181f697e733e419d8c5697e3025478e91948c0b192423b84451bfe4714118875f0ec2186430d8e1b1c061a4c81884d50a6a18125b5ce15047e37aa5b2c24300ba0b84706871f0852108477d4aef83c607648f8915a903f0abc7a74063888e018c40f4ae7842208342fc912c93cb052471681d910590f4e1e9909693c737c434149e183e2142a4eed1451aee1a0a4ead25919d5020e23184670105270e66181cb19c9066e0cd850123e525662d281f892a70be417d83b3017124766028686922f10b490f46f988f21be248ac1490b49244e8ba898482a3136c0a844898912) (ReplayFast.packedGroup 6 0x2f84591412b8fb211f46e689f321a2154c3d9929502551ece53e806f0f66144c16b862510011f668668a2b17ca2ea421282188dc70a3410e41d7979a0fc42428e09022e04dc00c86e303ae1f547a98005000e1f3e05291b2835f36a494a852b035603940d7863100a1075e14d81d705ae22ec67847b380de1ecc63241d788a200643129297100201bc3d981d70a251ece02e805f14ad144e634838518dd075e0e385c10aa6075c2ec910918ae34342898ca88dc7121409b828d1c1209dc35a86491cbe022c4ed82a915264a5c161806f149e03cc63246b58116016a313c38519f10fde1fb801904ee189c09b8291132e26cc4968e77130d189e1fb801904ee04dc1488b2113ee173e5f68b1087ef00644b283f704ee00642288b4316422f3409b85cf07e22d1409b8019168227dc8c982a910862c422e7cb450c92397c59789f71676303c57f43f784ee00645a18b21090a04dc70491a907ee2d148788b4087ef00645a28137003233445a041cd839a2d821e5c3212026469c3a384290f663d7210ec08b152d0746223805f07ae3c8a0e6c3f1169d018e85a9242803304e4031896100c6358c13b83cb0d6a199c1488299043a016c8e1813707ee1b8c00c87d90c4d00667f1858f1e6a0a74310813708a2199c14c805b043a09dc04a88fd0e361e0c16e823b1fce14342e781cd03a2189c0098019028a05240528c708dc704dc3df86278ca6044c5e6821d01723ef45f58e4887ef0fdc49b892f0d72249a1fbc62707ee262235ac06307961ad45e683e9077a09dc37187410f9e03ec15091cd12cd1f3e31080b913121f3c47e871b05ca0b8411d829d0ced1d0609b89228dc7018c1e58f010d6b04dc5e683e904ee1ad44b786e30c4e26f473b89888c4f499c04a8f610c4e264a371c93721f6249a35ac137179a0fa42e0828d0d6a33444b846b5822604dc45689ca87ef39dc37143cb80c611c44b6421d89020f2a031c13700c60fdc6b18bcd08a20ef41f4821d05222c7c35a805f13e62c8c2e087e4843b11445e683e9026e018c6b18b1f043a1ad631089f30747141c591421d9ac60fdc0318137179a0fa42288b1f00be0ef45c087410902044c2e08277051a2a5c2ae83a3143e08745ed826307290f2e1b981130cf63752031c13707ee28c435a8621179a0fa413b806317da10bc1e58b131bc22c02031cbcd07d202e413b8f0113f22f341de89f10ff22f744f78ed5230a092c2c7806313991ad65e683e90b8209dc51c82910d6a2fb47d090d68d6b435c4f889f9220e194435a4a39979a0fa42288277147210bc5d68e4f19a243c2727cb4f1616303e3128506975b2d8c9338b4c94732f341f48277175a28e48788a02975b2f341f48a0119a2280a51cca4d14821ae45104a3187ee04dc5188d6304ee28e45f68f01161d28e66b189f494632f341f48d6304ee303c1488a3914622fb49338bac946328c435c8a16981f358c13b89f517da2c3c6b18bcd07d227d46078b3919a30a3413b910a981f303c9338bfc943f1dd42248113022e44e41c48de287ef0fdc50f8137179a0fa431084511ac62cd44ff8b4b0a0f1d1471d8506885f034c1528ebc87ef287c1fb8e81085e33442408ee9239211a471943cb812a0f2c47e9122943f11c45b08471026e449c50f8b2904ee4384727512788e204dc13b8291051a2ca48828b5e82cf22ec0b351238d8633ba5f5c38b0cf52f7611f80d7053e38423d7cbef17ba2ea45f58be917ca1ebc5154d8580923612868d183165a19cc3ce90ed1619365e23d90d0970328ac5f78be50b3244423f2cb810fca44425c0c7ef1b2e2e02875c4490f2e37d403550d792e2280c5f68b1c84bf194412f50d383760dea85ad0d30e3941762dd905c9f7f435c4b74fa1a1d62c626fac0450092361a5efcfa1072d2e061e88df493073efc3c147af81f61eba39ac983133e1cd44ce4741965a37345c090b487472cb43a083a28e6b1cd44944a2da3062f7c5168bab17ce11f407d84969703460c5c08dcd0d261ed46f78be1144e3ecc5d14be1961a1fbc4f943a38c9215745c08a850f061e143a18e1b1c061a3c818842508aa11ec1d18be0a16b2fbc515812717c91cd687689970f3a3bba031c5110e6a018a859c13916512e062cc8b2294df274c85a8a6e82572c945868afb163e2c8c21f80fb02551d061e88b2282cf059c8598b8082cf1d040b34bb793060abc4944a0787523eca0b3c167140d1e7e6f584c902ae46f2092c55d23b6049422c879e947328e45f68bb68dc71b8c4de50fb854619248c990faa207440c8c989189c3f0a344c98f611c3d44662cc83d115093bbe2ad8a2890870a340828649090a199c13b82e11d461c6c38e858f1b2a386c701884313b61fec3fc8e3113ee0fa477748439eba10a433388430252116404790311e5e406a885c64922160aa44ed89f90aba16641e88a850f061e143a18e1b1c061a3c8188425241d442e32482e11d461c6c38e85991b2a380c4fc8a9d12ce3bfc2ae84592061441632489ff15460aa41708ea30e361c742c78d951c36380c7ae8e3108522d04094808f012a3cbc5a54919925e24644965103931224644c350ffa1e6261a87dc6b5125d43ce170855b0e3a380c51450f1a20e192487586b5232627e2875c9f124ce2c4a873c9ff23262c62870cd9521bf25b44ff8fb31631436e1e88f1ca1b3)) (q (ReplayFast.packedGroup 6 0x3bba480cf730ec523f62fe83ac91f714fc2df48d793e227bc3998a028f332a4c3cc8aa6915b0ad445648d58a5241a2467c2c523f1232e0308df2918b3bac59148bb85d633aa45bc5c319fd22ce3118f2490372c64529881b15f122b614382ec90f30174384474b80aa1c22103c20707b21d2a103c9af079a26aa083c207020d210e1ec8c88902b194c7f186851bba18f23fac3c313d91f9600c8d2480a7038c02947df8c3e424a3ecc61f20711ade26386b68fab195445b44b580322e42123c4b5048d08be124822e864b0afc19241838032347a0b4c18302d11ece00c8cea8f533f6432047a5814602e47f546638cc640aa3c3ce2d22ca2eba3a5c3c113711d060478eac8e7722f43b147358552168a102c2a904091cce70e8ee08dc7023c35ac3cf10b1173e47d8ca88b671e7446b87a68b470b84102c71b040a365470d845908ae37ea24bc7150e460b82230c66f0bfa3b02217c23f218d1026239855d249235321d6c4771ab10e0e23b838287474a2c3fa43839f16415a160c05f081239f20eec47b0e7506be16982c082570f8c91a4019827206bc095801903ba2f347f18ee5237d07760d786670532016c0958485003246a404580b910ea3c7a0d7c01903ba0e8c2288383164206bc0958cc516562ca42ad862108a220045928f9d1a69077600c8bcd035e0e8c1ff84510256331424281170c42137c6f18e6b1ea60eb417b8da90c12002c14d85b31fc236b46958469065a07741dd43838b4600642178d97092e04ac31083a308a220045e681af07fe331424285cf12da156c69a83ad0706244c19184610f39189e2de91848b9f168c00c89648b4710bc24b812b0746114400c81af198a168c3138019179a0ffc09583bd166a2d4c02f82ff1e0216f458c91851c862c1c36f823f1179168e24b8019025609dc78085ce885f25bc24b83a3025609dc069888b166e223c2178b091bc22c6c1508f711c21125e00c8451026e0e8c500812b0c4220040d78cc513ee27fc2ad8fdf1a690e8e242812b022e09dc00c8bcd077a06bc8d483a308a22cac35a84971cd618846f183510c860d1c45880d10bfa137c05c873308fa1cd42ad86e3119e168a39ac277003204ac2288bcd077a12140d791a907462cac31086b5092e045c6f1834706a2190c73584df017223542d147338256188413b8019179a0ef424281af23520e8c2288b2b0d6a125c08b8de3068e0d443218e6b09be02e446585a2892f365c5908961017218840698b290ab61ccc591809506da3e3c323865f123622cc24b473381a618843e185fd16461b8e04a88fd06da1e747c786470ce91ad609b89f307471b8c35a83a3090a46a400c8451025606bc6628f0112ca189c8ea46e38d6a0e8c24291a90032114409581af198a09dc78085cf0c4e2c648ce8b4a8d6b0e8c00c8451025606bc662813713ee27fc313c55b1a150e8e24291a90256045c5e684510c4209dc1d184df1bc639ac1a883470c4e18842288643047602e478085a312021e1c4624627825618842288643090a045c73584df017204dc40a85a38c4238e44548fe11a562b341e4850a874725bc1d18485235204ac5e683bd003218847808b4301a62d545a68b1b08f20db404a80fb0fbe3e3a1d1c137140106be242812b026e38240d784511b1227cc4b0862107462c7a0d7c12b1b1202e42428e09022e114409b86210032189c26f8de31cd63d4c3ea8609000a002c0048df70b46190c0d78acc8c4f1214704812b179a04dc00c86271b2e1b8c6c480b9077a1884491896712c61f244b286b512d11b8e0958137090a3824313812b0c422f342428d891c12006422881370dc61ccc0958621179a0ef42428d891c12006422881370dc6034c39a80b904ee141c0458879153a374c14686431f9e2c4a39acb31233a0db404a8f91161d1cce6c480b90ff227e44fd89f51c26017c6e9844123ea1f0c39985fd1fdd1b8e59789f70a0e2cea313cd890c42114431346b585fe10fc6e988fd0e961f0a313ca01166e2d34283896e87ef189c68541dd83d60772095c139025508768048d5d0c79075e7578dc6825704ac14c83f70cce1ad20e6c31f234d04ae09583f703ae04dc13b821d039a272c4e48e1f0116256a0e6c1d7043a07344b7421d826e006413b899b043a0a3439a41cd88a22f341de8137003209dc0e686e305521d044b6919321fd1d0615487b28dc724cc777855b137e1e943d489250f121c9431285d51c760b920e6c137003209dc37181cd131e440c8e946e3923224ca0ebcbcd07e204dc0eb899f139626f449b808b233a467a0ebcbcd07e2121470483bd026e075c3a08995125226641e586e3176d1d065e683f1090a3824045874105521f641468967055246741e589848fb325341e5895083af24d44ce89a713760aa404a8f1d06421b0c8d384a923ca4a5c4a1412b87ee04ac09b827703ae08741468b2b08fa27cc594855b21a1075e09b82770fb2075c14690d68fb304ac09b82770fb2376488390f321cd0e061c083408fb30a3409b86b50116276c15481cd0f670a3409b8277108644120e6c28d026e09dc6689104825704ac5e683f1026e00640e68bef0dc628b20e6cbcd0b8204dc3d98b6314062c748ce81cc8f670a340ebc08b154d04ae0eb8bcd07e212147048451022e04dc00c82770dc61f6423e812b1cd617f46f4879d1b2a) (q (ReplayFast.packedGroup 6 0x21fc275823d219102d60e28223052a0bb4359821d0ab20af409c860f0fda183430384910fc20c2c05a8633050a15dc5c142858d16101427b8d00816b0714111830b0c461c4c359829505da0874613813909ae199c0e382d90f7e493c321806f0d161404675840509ee0a146368cbb192a346c68a80b50e21135e306860f0c0e124493291630fc2188c18591d109ae10b431991b303ea278226bc7bf183e46ca10ec1390446124414a81c505da0af435987130ab2199c0e382d90c7a1a0c342884d0aee160432a820f043a18fc3f486170ff6225c3e590bb10d1087622684530dfa13dc10e8d151a4634cc69d85eb050a135c3c947e99d8218f431f87e90c2e224c3e4886521761fe2345c581208a13ac201868a8fdb224c440887d10ca42dc3fc47e995d63be23f0cef920c11de622b826c89ef201c27b4705a3be498a354c17f00ba1aa234ec13513fd13de34e8c0707ae3052174c8511ed90a4e30d84f71f0d088e0e28293204e088a12bc257150d0a1e6ab8e7c844704e409a82231612088c58282230526071423b82e90c92257422291c50ebe1d843b18e1b1aea3bdc737828705da1acc14e82310d26185c21484250b1e38843828a0907c2017c1a18e7d0682143406182fd0c7a316c86e85fd14161be45074705888a3f2c8978b670612244c1f08b6901860d0417e82ff21ba2db2143c28713dd121e0618f72850f2c1c64f828715f10ba611182e91615088e2438b5b026a121c38289fd0c920a4c3bc82b5037240b410182228e0b121c1748b5c890f04d4382848714011c1624382e90e0a1f8409a844508ee235a382c7e90c3a1f8408282931f1a0a7438247e9890e0ba409a8a028fc3121c09a8922890f1f8424382e905162d8a3f0c48705d20a1c145889d16391c1656181b91f6211948d84487890e1acc1748704890f1acc17484868e0b3e545b144878e0a121a174c29305d11f7672a857908cd1f667e990c080f311fc00c80791d9a077a3dfc51b24d11eee65a86428f7302dc21c477b85f20bdc1af47078fb2184470b46d987ea3c8227bc4f708551ace0e288ac8633114c459430b8c46114c92342e9838a1eea158c06f22a23d2460641c5826a0712110ccdb04b233220e2c22109220a4c0e28577238e1a0c32a86350c1a245211ec47524bd071611086670526256c1748249049a04e4185823d038a101c226860f213e38f424487b90d0641fc01c83190b52203c3df87ed10121f5c3fe41c593fa1acc15881c513de1114399899b08e6275a0e2c927125a07144998931124a11d421e861d0fb90ac65098937125e276211ec24d0616088409c824905d20a4c4ad823b05621134307909f1c7a122434182f720fe00e418c80c30b52220411e86d9193e0abc72287e08db3209c3f488af0fae23e22d4c56b1aa239b42d4423d847a1dec73787631a8a29cc5b4898117750ac61588b9d162e25ac5a887d314bd0ac615886d9193e2c1c5a0896d0fae298236cc2b10db2034c3838a6d12862e3a383c4451f9a1b7c6ca8e6f0ebe48e48928a8c8db303ec0e289c91382200c49242b1847a0ac414589ae856329ec1588b74847b07144b98987047a264a185c139044212441498581208a13ac4cb846906151ace4e88919124d0ba62ac8221826a0882158c993177e035c4a142218db2256c11d82490272088415882e914022d6c8f2896f00ba111407886cf1b2a3ecc7e68b9e85d31acc5b942b18efa0ac2110c13905621df411089fd0492248c4c4847702fe0a4c2bc81e30eee0e641de901d13dd088609c824912b608ec110864b0e0a017406982e90e0e2e7486086df0dca2cfc5828b5d1cde1edc4c6861d1b261a5c5a48b330b1e2642383c0d31286206c1578b4485d30ba409c824912b60c245ce8cf08e0b25ac4b88245055e1c1a110c2e9027209244ad823b090e0174069870512522f4c5ce8bb916de26345e185b104421b3c6c98bb1132314a457942219b2a3a7c0948221011e32324c6c0d3078a3c748d386cf083e03c2382c13912b608ec611857906121c145e187451761121e4b58245090d26264f787d713ed246650e8a050fae286240dc47712321c1e23b84870c9603ec7158970890f11dc4c98973090e261a158c13505621b664ad824d14c6093409c8a5f0492093449c8a5314a222744e642b1826a0ac2359c99114422f443eb830917790ac609c824912b608ec158881b0d662c1c5cd8a1123ca1b62359c23b0d66035c4c487070db2291a4c4c6d917a1206e4bf8991126a1c1e155899c85630ba409c824d0492256c11d82b10e0e26f458347078e0e206c4ff889d16b1206e4c0908113f91c1e58b847710350ac6124895d12da1c1c4ce89b9124e0ac44c947078c4236b42c787072102248a383c927131a0eac38389888d6729246198bd5138e0aac35992389303035c36c492592f6260449249b9937225aa4decb0513de034c36c49b99246327c4b849819302327c4b946d9888a017436c8d48935f25cc5338b6d140a034c810491583be24542f0499f99a6344a4cdc99b1dc126761748cf0933732fc3d8499986520cb41ff49978d0645040f1499598ae30bc654498f871e078a4adc249050d1fc68d8926b006e0762143c2b5050e06e43f8494388ea0f6c78a492f8fae28f2494c4771233017422280d30db2383a489c44501a648ec70748439086) (ReplayFast.packedGroup 6 0x4760f082f7001a12fc258909f0b0a437487e8161075612fc258858500b60bec14d811d078e098c42a839483c302d4006801f003612c400a81e10b6a432c14485bb82c20eaa2dac0b500b600342588161120d07862da80b5097e12c42c581e10b0916d68748297016a016c006801b096205843c345a7a21e016a2aac29900b50eae5d7805a8567202c0efc1df00b508ae05c82f705f6447210ec27f137d086e14c888e83c302e41f585b112a501d60f0821b00b70acc10e822b154e251c02d82d905363cd41d5823f05a22a4a02dc05b128e11141158aa705662a5c03a821d052e2a9402d91c50ebe365413b86210b4e17f41c183ad107a210422f86470aaa1a847ab8aa9053a352c4ef45a7889a0874175875c8757124410e827700b6194c3108f351fc60a747138a9f0c1e38f484f844d09be392406681150c7619ec1c68fbb0a524012159c22b154e0eac02d821d05222a9423b865f0c420acc4ed4325849616ea15dc24b2425087610e8946856748dc9468a9c8463122c2f6421d84562a9c10e82b7043a08c4759826d00b50876192807504620c9454b82b309161d5431682bb089a09246d6897509be087483b85b511550c961158aa7152a0c9411885a70b8a1abc3b587251bfe1cea357c23100b611146a691c5093e35245b88a9f154a0f3c32986af13d22b7c56c80ff11691abe61087f31e1517b63298ad48b4f08c402d844501a6398c84e8e010e762a946ca875f0496169a2e2c0b909721fda2d3cd4d1da22052192c32505422a52192c32513b60acc02d8231088a308455291c504f61dac39285a705c90c96118822b1592277c19285a78476090c8208da4864b08c41158ac9064a1dac39282e518423ff2192c841107a08ac564805b088a35348e28d49153e2b14552423180b6124c118813b064a0eae40882b2864b0acc1188a9715263d6402d8aa513522a52188c58f075508c6118805b088a08ac81e831115722aa407d8309155a486c4ba8aae86230b6403a805b088a08ac18483111092127c3af87631b2a39bc7e682411592210441e8a4f089a0c92188c05b0456112c1888d450fae1d7c5278d951f9a2b24420883d064b0934192431180b611141158abd108e2b6c422889d194a2a942d38ad8856708ac55342319f8208ae11889db05662a94118822b153e1a3402d84930276179486786af15250ace02d868d08ee19247e58311152e0acc2fe82450b8a11143cc83ad152a09dc3c045c580b611dc7e5894b129e0a241ed92890f022522159c22b153e122c226841b022e044406190fd05ee08cc1888a9700b611dc7e5868d128e2a54416844512261e6402e85ed0566293a188c05b1cba08c64a38135046208ac54f8311154a433c54a4311952e016c22280ff0cce19248e2875f0ed6386c36590d50f2617f41d68ffd15263abc070808f180220b4418822b153e016c52785c510f20f3c1ed8aa3153a0c4454d479380b611148e2876b0d961c941158a9f089a2a5c07f848b21fa106c17b803901961ea40708ed30f260b1408b91f91fd91ea602d8445238a1d7c70d90d5152508c654b805b088a08ac54f82510ca20a8c22687a9154a3ff423b8231075a20cc30b85fd047618fa3d4c22b153e194454b80ff213e38f417b8039019620b45b588c915251d0e1f08901250d16ee2f691210f5108ae4a385bb00b608ac54b8a93087a11cc24d876b0e4a0a9c31945bb80b611cc3a185bb1f96276a2ddc5bb15291d0e2dd87428f27293c0708a9700b6252c12182e3053a35546538abf011e0f3c2e2474380b610f4239849b0ed61c941158a97152a0a8c7c1873b949e3b2c17145bb8b7635544a38a9d1d5e023c02d843d08e6126c3b586cb0e763e0c2e2473b879e016a2ddc05b045609b6249813a8457101c16c8074839b1a2c336405b954249bc02d894681e716ec702405b8e862a8439d80f308a2016c3338485094607341f985891efe342a0e6caa10e861cec02d8649039a08ac3628a9284572dac55541cd9542114424284a30e861cec07982a900b6199c0e683e90b1208ac5658ad10ab6255c69682c3157508ae550873b0e86189422880d30552016c00c9193153208ec1218643149e146c2928a95105a20c479341cd8e761d0c550845101e6189454e92670a0e2b42079c451055212142388f6307e238241de826d0c4a4a54527806f01e6034c570824318ca317411584391536073454e40f3949e25440798bf084db0aa4090826d1242253c4a891b9129909b61368aad155e495c555426d80b6192411f826d1d2a304407a86cf011e46cc242801900aa20ec0754743a5322a8239dcaa7128e1cec54b8aa1026e3c0402d874313b6447c54a4743847608fc41688311daa2a4a39dc13915410ace15982490cc63f6482147138b660b92359c3cd1d3a0b92345c5fd0cd637e2319c23f05c517ae1e7844517f63cf22e5c05f250e0f8439d45c990a2372c6e245c590b2293a2d9c71b0e461d0c72590a88ab330a468644f789ee33ec68185c51a0913de27b85c90b8e342227bc8b719f913ae1ba839a89af074c68542339afa08ca185c4770c9216cc336429587861fd42cc87830b9508d6004801f017608d2142c51b2285088e6138e87041d08763118cb0838b2d2c8d48b34816b088c14a81c505da0af438985590272087430780b50172218c3fd8883112e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c0378f79008a3002202c29b16b225b417d8b6103862d7c12e8b190552192406984850bfa114420280c3092a2d2c8d49083166a05cc5a08e7d1a4e11f4368838521ed1256154829b16b202541809263166a1b946b187b716823cec7ae440585362d64137c105090a006408f425d8c920aa413d825d1e9a447c5b28203160e08ec6c78a608387003417d8b6105520a6c5ac896d01a604842428019110a070c3438b870d06191c32b8b1921be1b7c37287b708a2183c3068df116a610142208f67096229820e1c1c30afa15ec25f41c3801a0bec5b082a905362d644b680d3024200644428405092a19e42288bcd0c0e183c1de8b530882130c082826f1792132426386cf1e3a2d2c84181c2898f0a6c5ac84511e1a29843df823b1e6e364c1948b348987003414d8b5912da048406982fb16c2101424a860f16a6110430384510552121400c88851632437c3288f670dbe1b9453087b7096215a43f084bf9682022c02d44b18f7e146c11d824b160e18742b291a0892b00344b6829b16b2121400c88851cd21a1486f8ef90dbe39bc228863f0c7608ec28c8d931669101630b84051cd242ec58c4405801a0aa414d8b59090a006444285ef0c4a188c7368631160e1f846d7823f00b62c6413c8d1885f7003414d8b590032221417d8e9109690f1e886805a85f70bec5af82c7080a0f1c58c4405801a0b1c14d8b59110a09ec33b823b05b90f1e32f910d23b6016a17dc2a11e022c62163c29b16b20064163839316520bec5b0813713fe0a941508b071632443c7bd91af020a016c5af85bd0ea209fc63a8b4a85f70a6c5ac82a905f50e4e14d813916b10b1e14d8b59090a0b1c00c871b1b2a04dc4ff896d205e3bfa163c29b16b242cc4b6800d05362d64061871f1cde1c6c70d8d95110a0e4c11d823f160e0eac4ff80d321823bfc9318b1908be0b1c5b092730d22163c21080ed011e0a6c5ac805f012a2cd46b48b4a87570a6c09b8b588727030c1c98b1907563c045b043ab85362d6417d871f1cde1c6c70d8d951dfe3a9c767439385362d6438d8d951c860bee09b89fe85f3194c24885ed0c1e29e41c98db105323b5a14dc29b16c20be44ff82fb165225b41d58b19054619445b58b0701c235541678f83194e2d2c530808f079e090c2d982e287570bec594829b16c20be44ff80ff12da111416483ab160e0a9c5fa80d716d6187411f827708ae191c24d826f1cc21d7a1d5c29b16c20be44ff896d088a35547c18eaf169629840478395879e0bde02e9292853725b414d89ff05aa12747ac8b4b16be2f141e7876b0d960bdc58380e11f06329c530808f10b10bde14d89ff1eb22d7c17d8b29093a2d2c5e2876b0e4a25b44d4823f1632490c2d3429b85f62ca44b6888505ee034c58c8e010542365484e875f16be353479a8b5305a238f4226829a85f71a744b682fb05ee2c645838fcd1b2a1d7c6a2830916810bee4b682f71632111417c8b611d562d7c8e2875f1b2a1fbc4ba8b4a85f30bdc58c865101f6221417c8b291c523f2c3f186cf08ea11cc24a83bd16822d4c4b680d30aa20f8459a42f985ee2c6452582f905ee2c642f2920a85f30bdc58c90bd16bd0bde17c82d905ed0be6090826c85ef2ca415b8b29016a016c122808b16810bce006814910ad0a6e0068fe30c42194c7238fbd0faa392484c8d2e84c70a3402d422b801a1a0c838848308a213f210dc2a50c650786943805f1de9047613e8382817309fc3f2406b9ffe344200dc0b50b9e016a006c01b1106003400a80b8803f023c53b401b892600340f086b7027500562428f64801b1f2c00d800d05ee02e48cb887300be315a006c4510172003400a806900d60fb4297877a8037221c00d844111060f9492a876b0eca1b2c3c4811d0aa6007c2e8829b0b1e32640478a7710e5047687c801f9106006c1f2811d003e21dc0f0855b070a3d7c061821b2092223a00fc8830036110492a87650f120f9417b88ed0ba214342c7895319321cac047874a8037220c22292550ec2380c00d90f90536154c115919108ee0bca00dc1e104c6111492a875f00360be443b401b9c36365417b800d003e006c00a909f092243a446888bf1c86203494e86bf21c622943238e1512150be617c919112110be63e6844524aa1d943c4876b0d961d8470183e504c60bdc2ad82f311da1744286858f1932023c0578fc304550bce17b82fb21fa17f433686470c9644e40828868853702e417b82fb091e2ba2131c1e110e2221c229844d03c202e417c813b0456098c47383e51a9a1d943c4829b21f2154c41f85d08537003400f84c70dfa1e9475f4263889a114c11581e10276003400a806b0862047417b805f07c6098c37e8c6705fe21da131c4c705ee003400f848f21f2237c35f855304c61e9405c82fb097e130c17c83bb194e0a7434d882f05e61992131c3e300be02e417d82f91a9a1c243b2808f0f122a441dd422b81720bec17c88e5120a017c1f18d490e121d94047878907763afc2c784050ba2154c87c41618c922daa08ec1e110e2058400c8883110e1f2c0b0801903c2016c08e83e504ee35243b0876b1c061c9417282e1047e21fc43184730c4a08ac14d888f0aba0e8c818858f112e396409d422b853a43a479a88690546225a0b0c4bf096205842c28587023a0784115926520910586258800d0b75) (ReplayFast.packedGroup 6 0x184c87a439f873e2bbc02d48038032183c84f907f11851f6632887d88fff444c02d47fd8afa16a23fdd1ad00b51fe6799805a8dff1bfc1538f468fef09e45eb4177858605da3f9c6fd0c811fa613c8e7682cf04dc0b347e5816a36dc3f240e98fd2072c07447ef927601844c247eda2ca2472074ccbd01d2323a3f4c1cb18811f9614b80b520fa1f940ac82b28fcb02d483e88cc8fc72c242b08afe864b110c4b1400d801a0c92174c00d05d11f8600687e08b5300342d44707801a1c1a03cc00d00f11e7e006879e8bf700342fd47cd801a42c23e5c00d203113e600684f88f93003479843c9801a0f223d4c00d20e91e6600691c08f2700348194787801a34aa3c0c00d1e7d1dee0068ef08ee7003441a4769801a37aa3aec00d1db51d560068e8c8e9700346b9473f801a278a39dc00d11ed1cae00688f48dfb003473646bf801a232235bc00d121d1ac60068fec8d5f003441c46a1801a22a234ec00d0ffd159e00685668d370034776467b801a3aea33bc00d252117be00686b08bdb003471c40db801a036a2f2c00d239517160068ede874b00341d245bb801a374a2dac00d1ef9161e0068b828af7003448d4577801a45ea2b4c00d1e11159600691148aa300343b94547801a3f62298c00d0ced13f60068fbc89bf003477c44c9801a37c2263c00d0ed113160068df68987003474d44bf801a396a258c00d1b4112560068d7886d300341b44417801a3602208c00d1aa1101600684c88043003401043ab816a421c02d41b98372016a1c0cb0716fe156c5bb42df866a14c2086c00d009604346c58020848f0a2400c8b1716ba0abc09a89fc8227003405a8fa704ea016c0e2811310522e5c226853f0a8215141238902822702d4089805b05be240a089c0b504ea13a42c285410a86123c089846e85bf1514726863c85a300347e88585098214fc69542c7897a437430a4299801a0a5c17582e7038a02d475b8dad0a8e196c20888c7082d09d68b081c3016a0a5c80d8d0a84bb006471f4239801a427c307844d038a10dc0708ec1214e137c31d824f0faa146c7338f9a83b715dc02d41c584ba21b43e48299038a219411c889305460b1c13a87f9040a03ec2dc888b03b608ec7e5847310fa42ec30b8f2884eb071443282390809076e0a4814505be09dc13c81db00b508e60e2886505320b1c13a82d10ff208e442f87c9053e26a411f888b05be457413c805a85a3071443282d1092a1f22168cee5053109d60e2886505a21fe4150827485a307144328299058e08e442f87c913523b9c4454275858e1c8c38a87c8838b04140e283ab1125071616381c5111609d43fc82a9051a22e214dc149028a01d2146c27711b509d60e2888b058e05240a5827511261f243248445238a1d7c3b58e1b0e4a385442f88cf058a0a3483b805b0476490a14cc2c7053612c443284bf04ee47e41c0829d11260a643fc88cf0f92356c42f42998536219425f8277058e0a642608149028a12cc07c82d0897f070c14d886509620b1c26187f9097e224c42180f910e9130e14d886509620b1c0a4814b04ea224c3e4844517ea471442f876b058641dc392823b05c912fe08284770292052c1c088dd051a0a7402d812508463e021d5c1490296436214dc29911160a6c16387c913520eaa14dc2c70ff20a84258847704f61b3414d44b18532222a24ac2a1058e4274445429985f2125414c82c71126070c64f87f8892b0be414c8405912610141d5c3ab10bd10163e4865116d50eae0708625059e47ea1c9cec324a90be60e28864822b124471e85ed022a0be214ccfe3098a12cc1c98299174d0e4e0a481451206016a0e2c291038908e6316814702960b4c07082388703197c82942fb91d6016a168c58300e90b2e08b88b8858f220400c88b884bb051405a805b0292240a0e2c65920a5070e0e183ab13fd070e4b683931652070c069829b16b212141638b61055204845e683bd038a2d7c12e82d1166a46a46b182cb16962d0420f809501163c74931805b0d9e1b7c786870114c247b458382d7156e08fc74c42d184ba0a6c5ac845107262ca406982c716c20aa422382d11682420c81a8b4a85a3017c0e28b5f05362d645e683bd01a6006444282d10dba1b7c6ba8ef71cde1f046c98b5304761be42fe822a85a307145af839316520a6c5ac8bcd077a0b1c5b082a90242437c77f8e69219e2e1c22c845d0bfa2d4c2a982ff0e7e1be212ec1c516be0e4c594829b16b22f341de8451038604841638b610c2e1084212861d05962c1c59a85071696420c5a0825d00be1cc436792830f822d4a0e2c39316520a6c5ac8bcd077a11440e182c716c20aa432481c50c2e1084212861d160e0b2c59a805f0a0e2d2c84182c316822c6423e8f6904f643b43ec8e0314521cc41c042cb87262ca4069829b16b212141638b61055246a46b18b4b234e2d020e2c2c716c20e4c59481c305362d6424282a91eba42ec3da8b191bde0b0c9318b07012a1b140e242c785362d6409c813712da2ca44ff800d03860a6c5ac888505960b4458c8b07047e447c5af8fbd096909766ca82c321bd070e14d8b59090a0b1c00c896d05f62d8415481c316be476c02d825d1632041468f84051a6219ac6968495250239ac649915f156a2d4a24ac96d04ba2c64154829b16b2030c24a8b4b23522cd402f86c518ca)) (q (ReplayFast.packedGroup 6 0x2c7a02bcf35165609dc1c185fd2496154c6a687631cde090452a87610c4221ac43780d71d06070c44f8b21074a2c7c880823b1e2603bc02c8057018a077435686bd0119077632580fd03ba0dac1b7839b07ce2c8a1d2c5fd1a9a1d8c7378ef700be1aac93b87da874707cc1d1429383e60a4c1d1c13516490a4e0f98293046e35343b586cb0ebe386c09a8b0d0ca203fc1d1869108520b3c31280e10266023c1d28f8314a90e966a6876b0d96017443c8f1314ee070c11d8e21163d0e8e070829d0266023c0518f8316461ad452a429388e607cc149813516190a4e15b8732846f04d457d41f3856e09dc0f9823705262fd457c8b03054619ea149c23703e60adc00c8277052611cc6a687630ed63bdc39283a316162be43108f591c82127458481c316022e4c9258383113e269495385530bfa2bfc11d8a51091e375c57e925300be0c8480f43a388e609dc11f8e27053e2c7472089a503850a4e11b81f316062c545ab89a91eb22d5211bc1f312ba257c14f896908e60adc13b86cd0e66070c720897083e70a4c31280e1056e03fc0e28277074625a42398d4d1f060b3c3b5893902661c940478f8105ca1a94151823b12c625c411b8453184207cc4b783a50c9610221d1c293056e03fc1d18d4d0ed61b2c23980e104ee3e04863829d0546090c099808f14ee0384312823b046e071413b8f8303e6299452b8f9f1842114c1d286471126102647e87a08747038413b8d551f060b3c5a38a5d02660f3c121808f0e250ade21e844512d10a4e07f8b151a9a1dac365895f01c235547c182cf1626294c371813284c304741308263056e0e8c144829310222cb2149c29105122cac3248afb0c3a258406b886b10de11cc21e82771a9a10241d6875f0ec21d8c0e185ff0c02386c7018e6f1f0e0a4c81882410b1e14d42c685530ac229543bf8b210b3e325c1608b1e87470a4440883a307be11cc21e82770e8210bc14e8f808e8308744ae442f90220e8c14883df0c9211cc21e827717ea49848638409075a2c1c3af87610ed608ec12185fd1c36380c3658a51206214ac2a987e3085e10dc30b8ead1f0e023c2c78a77192e2bf2217ce210c822bf4218874114ed0f7e13b896f17ea2c221d1c27712e210bc58542b784ee2c0c1448291164a2d54445896884c3047413b82c504c20a241488263164a2d544b492610ed61c9492192a704760adc52e426184c60474757808f01c20984148828902362cac4b083df165a463c8d781c30b1e0f941d143df9a9a1d84701847304ee192481883df0812154c2b08b230386489459043df9a9a1dac36583cf1802216452a4261823a18946a6876b0e4a09dc172823b1e0a098407082c5046e3abc047829107be225c0f98f9e912f1894392827705ca08ec07082c5046e25c4953816d14c90f7e6a6876b0e4a09dc172823b08e6189415b889307be225c49c86a512c5225e365872504ee4a9c53b8a569127298c121896e87bf09dc3248e210812070a15bc0e11e85047608e8249803204ea08ec2b7003227f41ef82490c4a248c222828913e202d45008477249a126c08e81c30ec617f47108ef71cde27d46f3863d00be0f8470689fa87bf0a5c1ef46d3887a19ee2398f8087bf248c15b83df1ef6280a1efc9f30aaa0f7c3b58725052227c4883920887bf00644fe8445056e07146a6849b13f611d44fb82f50c4a27d433d83df03850ade00c89fd04ee27bc4918445056e27cc11f889314020a4444c86d31c4e030c71e89fa912727bc13b801913fa248c15b89f3111708fc7619260856f00644fe8297056e280423b8923088a224a15bc88b052e280400c89fd1246111415b89f10efa49340e148938512235a447cf011e21222e4f7801913fa02d44f9855504c628044f888879352248a442c659052223c2441c0a718f1043e274810e9103042c164902290ff1754845849e90fb1bf445847ed83da1e4a30fc0191fe22c9a2d4c61f0c46137c208868880b716a402d41c7838e1fb2087c1c7021d0b460e382d090ef434c02d4233838e08ca383c70700b521d6816805a8fbb1f7402d407980f2016a3f8c7f100b521ce4c7805a816b02d402d4871838e4312436c1c71fa121a60e38bda8f3f1e7c02d45fb8bf6016a0aec1c702b9219682c805a90c7071c7d3485f98b6016a3b9c77300b51da63b4805a90af2b0402d474b8e96016a290c52100b52156822805a90a7071c4ee48499906016a117c1c7045d01fe0e3807e908f071c7264845838e214a421c1c722c905660e381588acf159c02d4841838e47fa41fc1c71b6d20f60e38db49077071c7c44839838e301241acc2300b520c689a805a905b071c6bb4829a502016a413d27f00b5206e8d8805a902b48cc02d480f838e45b2406cab700b5202e0e390b882f705ec02d4809838e3702403c1c71a811ff60e38d988ee3071c3b846559ad6016a208c41100b515b62b6805a8ad715ac02d415582aa016a0eac1d500b506f60de805a837706ec02d415b838e056a2bcc57900b516260e385888b17071c2c541e383c6016a2bfc57f00b515f62be805a82af055c02d45278a4e016a2b9c57300b507660ec805a8b0b071c2c241bf837e016a2c0c58100b516a632a86790ff912263ba847f0892006471e860f213e1224403825d0d0600e432b838f202e16a476b47e18fc2016a403c01920fe) (ReplayFast.packedGroup 6 0x11046cf8b50811b006c00c801f164e25ac06b82770119014600d8019003e2c9c4b581c31e5a2c1406b861f04ee014406e8b17011b0a7c16e871d0e3e380c737808c81bb006c00c801f164e25ac0e18f2d160a035c30f82770522098c5ad855d137e490c5ae871f0e420b346b68e6f0f123ab42c78d9308622a142e68b330a1a0372028c01b003203bc0288b1681df006c00c801f164e25ac02e8a5f00be2ccc0e182770522098c7578b5b160a26fc9218b5d0e420b346b687891d5a163c218852f01ba2a12028c0190036007c59382771e5a2c1414f91a50036006400f8b27053e031400d8019003e2c9c4b5805f1666070c0778051167d03be00c801b003e2c9c191808b0aaa2d6a06ec01b00320ef41e88e07169103160538c76811b006400d801f164e25ac6c98b3301d603c4061844116a238f42848b5b06462cfa028cd6f16920bbc16a8b5c803f014400d8019003d0146028801b00320a2458b8247026a27f4155913e80a333c400d8019057a27f414e896b05122c5c86086e5057e0ae43db8e36803f0a5c0628b5a8037037402880ef165a03ec595801b023a023400f401b81ba014407d8b2b08ee006c70789608037006c02880dd04c603ec595847701de2cb413b87611c0640c42b080f9164103ee148801a81df3c0400d40dd8512006a062c0b5052e09dc0e1855d1176044c685401b8036031409082488037006c3be80b5052e037406282e705d603bc2e7890320e21514122858a81df02d41178cf105560abc585401b84ea0a5c13b80ef003622ec089401b891e0a6400d40ef818a091413a40c581ba014413b80c5016a15544b08b2b088a192c07781c307ca227c00f8d49075a2c8422687630bfa41ac7298d9d05fa121c58f40ef80a20474077801e818b047406e805101f63c440838b2d022a070c0288961018a2c9423981dd0ed61b2c08d8afb01c20b3c7c18d55194e29543718b2282371944156811a83bb258473c8d43163e0f3c462411b8c3a035c02881c50ebe1d8c70d8e6f0d2e48e42c78a550a563ae435b85e1047619f42b18af10dfa3c3c58f411580a204744b080ff038a007c6a48e3d019a1d7c06586bf1c363b8457d41079eb23c4206ec051161a02d414b8b1b08ee09dc06e8b1d01f6257c707828b0ec22be470182b9045e40c42a985ce81f704d408e40dd80a22c3405a8297163611dc13b82bf0efa25d475b895f03862c4c32384450aba0f3424c405181f6014408e827701ba193c5f6896e81bb03ec0838b1b01ba014408e827705c208145b18621251a23045a6410781ba014408e827708ee236c24b82e11f021c7439187670886380c725845f0ce223fc2fe895f12e20adc4b188d31ca6188494682068183030401040dd80a2047415080fb04ee041c44c8b1b01ba092c08d40dd80a20474083920111320a7408a85bd14e2196c07d82a11636189413b80dd02da046e529895f24c23894953411580a2041c44c811d240201c40e180fb05422c6c312829d04ee2c4c1e688ff0ed61c9408d811514e2196c06e816d14a64a9c4af411b81f62c6c13b823b0d6504560838051023a0a841888b12820f014408e82a9054a041c7808b0a820f014408e82a91e0225c407d8b6304c609dc93087610ed6380c39292a714ca300412581070386165c295883a820f09dc2ae846081f70a44028811d01f60a7479a920081f703ec028811d04ee0b843918e4b0e2a35344b440fb81f60a44028811d04ee045490082e10e46081438a897081f7031424880fb244e014408e82910cce046c07d8bf904ee0774028811d01f62fe411e8fcb168a022c2aa40fb9dca041c11e80510cce0a4408d811d04ee03ec0eec5a3163903ee02886670522046c08e827701f6481a083c051023a041c0ee8b5711c22d1a0eec0510cce0a4408d82770da5041e0e287d080a30484028801e80b30c641fe4051889a014424581c5022e106c308878080a3048400f805912e201444af82a3051a041a02cc44d020e49843b08e0303ba09dc02c925083bb041c222805104ee2c740f98382820f04840838b63018a007a083c051020e25bc4af82a30aaa048400f805112be48243918e4b250e2dc44b182f512c9041e090801f00a209dc0838475018a2c6c1ef88331f06224a083c27717ea014416c81dd0916041c21880e107be2bfc02b823883bb048400f4107820e03145a14107822e122c2228e3d083214241ef82fd166e18941f0928700be22c43b1831f1cfd014607f8121038a0a440ee810712de2d8c5a1801f07be123c3c5844d01c218941628755022e106428482fd166e01447b785ca820f077407f8121038a041c4b88b45003e1114930848f0f1611343b1875d046e015c77b8647116a11bc5a783770f320c7c08b84190a120bf459c83cf1c69041e0908649003e113411b896500ae098c07f81c50e821afc08b8106846f09dc22283ad03e717f408b8d9c83bb022c131411b823a0aa41508899163a3dec58d40ef826a03bc7208b2c81df04d40468b2b018b045c71e408d826a258422282770c920eb402cc5fd0916045c226841a80af03340c8401f823a09840f9801f026a258200fc1f301fe0a4c00f80e1026a2cb41698133011e01c40e188791eea295200fc3a3052607cc11b8135165a0b540f982b71a9a1dac3658b0d01fe3cd4788811b00ae10c42298133003e))) (q (q (ReplayFast.packedGroup 6 0x290460691511acd0b1e1a983ed0e1e04dc51f42c581a60aa41718ea50e361c7c22f8e1b1cde476434841c988fe43aa089c1c902250b060e287f2857f12b41634235802e08d215ec3e311950ae633f82ac84d312ec13441758a3605d20bbc0e302ed09162fc8244805f00bc571409d813a21da157c83d01690ab671681d88533052c2f98404852f11cc1604293838a1db2092c27f02490a462be85fa851b13e43d442779b46498a13ac277090a382409b89f504ee04dc491827704ea335c146428f8d36137c343428d826e114494a89ee84ef0a3c146827504ee12147048471002a4a5c4bf8b95170a495c5c6428f851a09d42428e0908e200642289295100645cc67c8b0315fa0bfc57f428d855209dc2428e0908e20364146843b083e128c1f8828f052226c48d389ba85231b145fb906d17f90a3e242828d0876128c1f88e0908e2200c20f80d9055249f4147843f167a469c4da428f9342469c4d1428d9e9a03642428e09051a0a4400a927d08e20a4c4d0898501160a3a149c32112cd0a4606c828d04ee121470480150522269c19089ba85231b1459b428d8c3a10ac559427584ea24e413a84851c120a340308962851b1214704806f18ad09d609b828d139a1214704806f04e90a361548015051a02549318d950e360a4412182e285230aa400a828d090a3824228829114ad0a362428e0900de09d452d4277890a382400c801504ee0a4c14682a907960a5c02f86c5053201bc13a8c6118ca29ac13d82c314e90a662428e0904ee0a3414b86c505260aa41e58015252e2c0214bc4851c1209dc149828d05520f2c00a8966851b04dc49184851c1209dc2288015026e0a5c1468a0d054e08fc7ed80d7251e1ec2146c019026e12147048451052e09dc223828d052611f47b183bd0c92199c19082990a560714156823b055e163c2f0855305721dcc77d866c8573111c02f879d0f4e1e8c70d86d70e6e22f486a80eb25060bf40618419141d0abe190836d1f5e3ce42149284855b11440e2852b003249d431e924f0e0e1eec3b9815703c50a6603782751f26273a14bd29500de09d44e64293890a3d8c1de8e0904ee114400a864908e2006414c82a905260a5c4d5808f1e3a3044361897709524a5449f4299826e11c44fb42978c920aa414989ab012a31f46088c8104f625dc161898685270aa4362829117124a54037827515110a4622380d30a0e0c8404a86170e910a3613f8cea83c72ebc0f1428b838a04144788fb1051319840b6826912b2159c0ab8074850309ec5b24277826e11c400a89f512c60aa40698b31012a04a437086e50e8e1edc5979199084a3d7213ac05d18ad09a625b84ab1ea9045e18381170a11098e159880f1c5909862bc8398849315e40f1424794fa24aa122c269103d08f60aa81e2815702ac62780a91869046e403811e815702ac08d42399ef2047a105c07b02920bcc2a8820a846f0ee41db842d050108be86e9270840f09fc953420589020cd41b983e91d122f7c0218d8483e736543af86e10e8e451c20f8f4a82eb092c0ba41b781c2429a036c33500d906d625f86a6823b33e419b8d00815702ac441411b815a31e208bcf6b0ac9045637b81b6822700a403b8dc90d7a1aec37586f71a7a12940da410787223632015c5f3005503be64d806f07de1c0a046c4c307921a7a028c5b1187d007e245844d098e367200dc019003625ac00d801900a227f400f8b27020e187c13b80ef05220232077c01b003201444fe801f164e041c58282a50c3e2d6c0898b5d0c9203ba089c01f111e006400d801f020e187c593805113fa09dc131808c820f006c00c805113fa034c00f8b2704ee2fb458b829104c62d6c0838b5d0552192475182e1024a163c38d871d0386365470192631c62023c59f884f012a2d22083c019003601444fe801f164e09dc5f68b1704c60a445ad918f038646bc2c785bd16923ee41e88752811b37b458b40518032006c028808d23c103ee29b84691de5023600d8019003e2c9c4b5808d03860f44028808f020e1c8436380af00ba297c07d8b1704ee1ae45ae8f83160a0a7c16a8cf0820f006c00c801f164e25ac13b82e5254e167430f40fb8032006c04681c307a2014404782770522098c5ad855d01ba2d7432f82cd0c421a9c2c78a85074e43943c140dd87a2260c88c408d9c82006c00c801f164e0234582861f16ba0a9c06e8b170ca203ba06ec01b0032007c593829104c608745ad408d80360064046807116b9023600d8019003e2c9c7c18a5f12d6090c028808f04ee023459986c919dd0236229801b00323e0c52f86250a5218ec2fe801f164e25ac02e824300a2023c13b82e50e3a1c8470186c7015e045c1e28b3f0a1223545a88b5b08f637a2028c01b0032007c593896b00a2187c121859c80a3006c00c80511e5a2c12028c0190036007c593808d162e0a7c06e855516b6192c0778e4100a103be00d8019003e2c9c13b8e0b16b9037600f808d1e22014477382770036006400f8b2712d6023458b829f05ba1c6c70d8bdd16663c440288b5d0c3a194434b858f0aea022c59f408d80a2006c00c801f164e09dc1488eaf16b62c144df8b5d0b5e35b2028c01b0032007c593896b04ee070c08b8f2d160a187c06b805100aa023458b829104c62d6c2ae92430e3a1c7c7018e6f0cde364c07885fd1666) (ReplayFast.packedGroup 6 0x1c415b849b0ed61c943b18e6f0ebe386c6ca821f043a014400d81c502d643544b880c9047e09045018a6505c60a740dc885704d20da210ec071002a054c0cb8681056e126c3af8e1b0466435410e897084672d8c3998b1a843b11144d481891639065e0a98015032e087c06184930916087210fc01500e2087c5b1896f16d61114572845715ad087e00a8071043e25c415390d50f6a1edc7258725178a2dc48ed8967106a259210fc4451ce249820cbc21f0186065a10fc48b002a124c10ec2d903e7006c837419782a62c2400a895d24c21d8c7378861080e21740388b0b0c0a2be4222844d032e214400d80cb03e603b4786805514a23ac4558816b160223844f782c903720a2a0f9c1c5043d065e203801b038a07cc0cb885d10c22c2457e895d08864a1c02f86050ec62be4737821d0186032c06680ed043f03443578fac843b122c24982d920dd065e0cb8b3712de08fc10dc0d70fb507ce5858b63167225c423b823f1ac1065e153861d209a3e34192419383e23efc13f91db24a207cc58540f98036078a064c8951122086c7288d4f23fa2c7406480f91689062624d876b0e4a065a0b1ca5105b2093c4ae805d04863c340c982e301a2058c14e8ca722a206220f9c2a7047e25c20b5c08b04fe2d144df8afe80a30054038815300a215c42b9907109ca139c833823b21fa07c439182b7200d01460a98015003601c4028816b0d02147c25782b709361dac39281f1047618f49388bae83e3490c1718b09054e2d8a0e6c1ef03da329a0b5c48b089a08cc5d740518a3e005416c849300a2122c18686110f1618f412791330a41014628f801502a61a0415b849b0ebe1dac70d872502d6065c5848649039a0a7415482a313de2be40dc88270bc217a40288aff0b1e0ef479c8b00839b1a4c2c785e0832f0a9c826863312dd05ae0a980150d0201c415b849b0ec639bc28f801b16162d5c4b8823f01ae09047898a6500aa055c0d585e103d201d20a9c01b038a054c25584ad0ade1cfa0a9c1c50036072400a849305b2419400d811a802b005472b801500e22d7400d81c502a605ac0cb8b5b039312440ed86830d0e183430386570e76161a0cbca5f12d6006c3248b6b160a065458b82a30501065616781b920be1fc20b5c153002a25ac0388b5d003607147c18b051fe2035c30e82a702d62d6c32490d51cbe1ec413d8701162e087c164820310e905ae0ed872b0d05054e00a807116ba006c0a98f83160a08745ad849119d609e458b88811cd217cc3ab4153802a25ac0388b5d05b2006c52f824300ba054c5ad8649040e018c38f8b3f1cde123c09e80ea82a700544b58a5f00ba090c0388b5d003607147628b510882054c58280d70c3a0a9c66f824104f21b3c7328b1682a701c400a8b5d00360b3c6aa8153162e0a8c13c8d1e82a7409483c8081110904f6061906e802b04dc03882751406121422880151ec625c45a783f916721d14283823f0c4a2c2a08dc4910236421a06ac043047101c606a801b038a01c409e8b5b090a362409b8e0902d625bc5a68a01166e08ec3a2407182a6071411d816b01aa01c47f8416b8c4212142288f630b76190a0a9c0710cce188406a82d90036071472085af1e023b8c2e284650c8e196c32e815308e2114470487c30bfa36247b18fe7077a093c2f0855321322e5c04684050b16072428581ab0e2e10d40ea80c303f6023c0ca86df02d639bc13d895f15f23f1c58741959132065493189ef13f227d44fb8fc71d920efa0cac8a112bd05ae36e86e11c061d1c33a845508fa45fc59d415392d627f488f8b1681f709fc13c8b1a81ab390406a40f7847e3a5a06ac49301a9032607b80891782032206cc4910ca613f434240d59dca03540a9807102d63c0444c80d9162642744b340d9838a3b9406a80711e021884719865b098a197444c85ad01f603646d683bd07d623fc3b5872523b616b465585730ace0cb447181f10f9505ae78088991181054e77280d51e0201c44f8888713dd04f6248856881ab280406a8b4d0b5a071407d85a1166e2c6c22180d907d62d0c892875f0c4e36547288b0881b33bcc23485ad0bbe0ecc855828c81ab03545a185af038a3c0403885c516362c2442f80d90fed035604a81f3131647f458d918f1611031e11d81cc81670b0c8a54087a2560b8a000c05504860b8c38d871f0e46386c7378e4b01d6030c166842308521a447ae84570936000404391ab16b5021e3288b1680030b7412182e30e36386c38f86f500aa39bc07580c30e3a0b34211842901ae0354348845705a60cd432686950a723d7405987210d8e35d40bf900b0b2a0b1c06380870816054c301813d0f22000437786c102d6025c0ca85c7015d054e26c84cf032d04f6301813f0f22064c09e8758810f14e417882e509a204fc0c9813d0eb23d1439786e7010e054a172c2f1032e065426d813f827e05aa169c17f00dd0b3602a824301d6030c0bf80f1159e10843488f5d0ca20b3416982dd84ea070a169c44508820b4c16e88511c7a2f444888a47020a0b2464d91510f250b765e591ab18590b4e6048e3d17fd0b3621086910ca21a547ae84450882402c16382cd0b1e1114220806f245e0b4c1a98de514862f2c6168b3d01161fe2169c06f0b1e0b6476c813a859b307471e8c24858f163c03782c7090a04dc386806f148a)) (q (ReplayFast.packedGroup 6 0x46ca0adc54f0c6a21947f1860708223f541ff850506c905662288621213201d40e2800309fa0b420a6c1ed1fc1045e241913a80eb418c3e184b5038a000c3108451003205340ac81a30a36149412585ef0f0e01d42a38f011c46083408b8011066607b4841815a80eb152c29f807482b7331403a41598032000c3e1814d02b22b3483141599b5a35fc6dc81e282a7279429d414d80061f0c2918519038a17bc3c381ed08a212d46b18cc500320aca09ec78f0929032600d811e817b006c05e813d07560bb40648007144504f6126813d075501fe38b8491235601fa09ec0bd0a8a02d427487e50b1502f600d80bc8247338c0e78ca2823709343f241178c7210e411490a681fb006c15640ef8f1e01a204fc54509d2162a001c0030272027a064c545055d027e00d809f000602f64ea80b4813f000c00d809f049a02f40f1854505da079415781a7035214b44aa40bd800602d400d80bd0a8a288c274880f000e210c8d581051caa162a05ec01b0006027c12682ed000602d40f581ed0bc2202c8d9409f813e000c05a801b017a0564182815b10820ad40828009095e048c08f40bd8192000c05a809f017a03f408b801b03c6151408d82af19d604f40a681ef01de14a4037899481df30f407785e6829b078c0ff85d90bae062c0e780a918e504f605a81e703d204f4055819f0bcd04f60f1813d00de42fc1fa8870827b073c63980a71871046e001801b016a01ec64d8ccf190d045e52f8a51139a23cc49c40fd80061f9404f80b5003607140f1849101fa210c0078007002e12c476280ce81fb041415a8e6915a646aa076c4d719d5032609a8002813f027c00140bd8efa000a04fc01b106d000e001801b038a027c5938471026e121459089f31c12258458f80d300be0f5c22380bd164602547d4874506420c0475082770a1a08ec3de821901862c9414e87df08a2493c07a8b0d10f6198c20240bd890a38241f885b10946313c11b842d236a035204fc26d000602f459580ed019211dc0ee87611c062584249801b013e154c2ee866d0bfa18f411d80fd022e2c7c1fe81e1091e04f208bc5dd000607141fa8453164218ec045877281fb000c4b08d551dd62bec10d8b1e813f000c05e8b2b08ee07743b18e6f1dee1d7c70d80ff12c211147208b2d013e1784286852b0a52295458f824704823bf457d8d551645027e001809e81db000c32386491dba2cb2064c003017a2cac23b81dd0ebe386c07f89610006390459680c90bce027e2c785b11f0e2c8c30e85eb013e2bea064c0030a5614a452a8b1f07c21aa205ec0bd092203fc00d81c50192181c306828f0b4a145a064c68303b615bc08d40bd8006071400d8ec5164a07241de8491092641240618d6504c63aa41b88fd7108500561e08f1a8007000c72e80148163022c5a1409f811e3caa028cb4d04f62c4a001c00300a2006c167924519e101c616d8cec80a3000c6aa800301c203fc00a801b038a3cac04f80990c4a3e0c0288443088a0adc4b1893909163b142b2830d10a21724158852912de36f490c8ca104f6257a028c071002a000c07f8f2b011e3e0c0648625013e071405e896714b60bdc1de83e107b62cc40588b3b0aee1dac46a8b470d962d34863827f04f6014205ec00301fe3cac047801500360f3c2d980ed05c60a8c4af80bd0116490c4b2902512dd03b600a83cf093e1dac365800301fe3cac04785b31f06006c42c82e30546294c05e808b248629648128a62819325c45a78a65088a0e5205ec2cf038a1fec0dc82890329014600a88271626257c1e78a7700a22c3a058c1c5250e353424f83bd079e2cec5a381171661016615382e30e361c8c70d8e4b15da3852028c015003620d42bc824907ea1f7413086d90566030c01b82fd0eee3d7c64b845b1d1e07344fd4003802a01c400d815300a2065c0648b0b16062c246a687611c06000c57f80590b6202c45148553017a0c5457e82ff1a4102f6294912881630164038801502a6065c0648b09000605ac57f8b031a9a1d846ba871916161a042d880b115fa114c294879b07de381c41185e2816309ec57c83db003610343a782ff018619ac1c3871708ba215c2dc89ee80b300540388153032e03240018aff07b62c240b58b031a9a1dac39287631cde1bd43af843d16161924028801b038a2c044708a871e7227bc07a858f00b209ec57c82c910ae06e4418836903b223a40fe819b02e20534004816280b32c0421e864915fe2a1c07a8d4d0ebe0f6c79c87611c06218442e84930036071451483ad09aa17fc2cd86fb01620a7415181b315f20f1c0dc887506d2333447480bd00b102c6324843d075a17f44ae8d4d0ec639bc3af8e1b1eba35c45b28e270c2e0a5c528823b1bae2bf2001c01500e2054c0cb80c9160635343b18e6f0ec2380c3af8e1b0e1610f45848b0b0c92218442e86810036062458083cf11c227bc07f895d032615e441382491caa0acc57c80c3006e033c0d882a304f6492c12f8e2f016241446b8869309aa03f42ff861b01da14d40014193819201c400a8153032e25745818d4d0ed61c943b08e03161207c40c98207047617f42db8a5083130054038815301922c24585883504fe1cd431589ee81930324247801502a60b64249801b027a087a064c071002a054c0cb8681056e03240c48b628193054c00a81970d02) (ReplayFast.packedGroup 6 0x1012063c01b0f2902e600d80ec816706848514093898606ca048cd0700f3342c2e18d0c80df00dc0af406399c632bc6744019896613042c1829a80030094000897102b625bc324813712460aa4094800306fe3ad48c9800d12bd00060ad8025026e073c001837f0002280c5b189570ab62c7400c8a650122003200cc17f000200940ad8b63039e04dc5018957163a0414161855b01a61144242800306fe006402e809103721fec43a864700de3c34220806316ad01be1ee847d0ab6189436886d51c061b1c3c4866d0ce621647ad868b011e163c0c540638c4a11443518fb718dd00060ad8625026e073c00181c506fe006403c817f04860f7402e82c5140219247da806313f2027400082e90d52038c33b8ff511dd000609b807902fe017412181cf058a056c5008fb513f2192403183dd0c4a121403783ed189e40a4000881b220d01be02e817f08a20dfc0378fdf100231a203cc1cf02ca156c0ad813700060dfc03c89cd012200347fa87b28123162405c407982ca11f40e7855b0c92056c312845100060dfc00c82a901a6049404982c303721fec43a8469001a0f747da818314b6031c6ca809124c6163c0b5400d80320b0c43a87fb0bf206e408286630c4a114424281c502da092c006854702ee02cc0d69043023e0354033807924e1024e15481cf02ca255c23e855b0c92056c3128451090a000c10b837f10ce294c1ee816d0f6632e468580c71b2a386c04892631dfe3d742ca8591012603d430c813f099636ca0b2c15b0c4a04dc0e781c5042e0dfc444888d1402298c154816d04960f749338b4d046633b41618b1b17da09e40b2809d166e0ba429785270f8908ce09b8a01039e499c5a68a6302da0aa44468889090a085c00c83ed166e017c0b28b1b058604140bb823918c9059602f84470552390c85d90ed0dca109430d86190e621edc65c834322ee05942878c0a8253056c16c896f08fa073c2ad802512e2192409b892305521894228800306fe00641ee8eb50466464c4af82c303721fec43a818308d2031c6ca8e1b01223d742c78429025205ae04783bb1ad2062c1db89991b85031e38d87830f3a031c171415b804a04dc24282d9039e000c0e2816b00fe1224161819502b624e44b8823312be248c4b491a921da258c398843f05fe0af20adc1c500fe0654012816b053a000c244815b140627ec4f884410ca2273402e824303c720ac60182e2832b00640f1415b80060714244807f0c4a114400c80d302b608dc58a91170476090c321819514b908de0e79267004a05ac14e8003038a1224242837f003208dc58991a922e62c3c17f8cf8846f110423c80d30e1a0ef422880191ed243b488b87d91aea1e0c11d8643045614342fe916f0ba9056e0698003038a122403f802500322d5c58e8f67222e299411d815a83c7092c0adc15b032b21340cf416b80fe04dc0b58cf1032a441a0b5c13700fe280c67881952401056e125816a80ff006411b815b046e1514386800303c6183464e838b0cf2120c00c807f022211ba0f1c23700060714244801904ba06246b2807e82b7056c003885303c508de00c89d48467073c4b0897112ce499c49142319e2e29320adc0190906056a114c5450b09089e0f791b2843f2c3413e8b2a82bb06840ae421d8c16184c202421b8396330210cc16f218606b2103c29d229d08060198f0283fb06ec2b241f1888a39ca0f0c625213e1134936877683bf4a2422c877883bb07bc3f641db8eee14bc6d341d9891e0e720e7c00303850736324855b052907262f184f7038506ce823869e829b053475b4199833247da02dc68300b61a120d3c8550b023e920cfc48308a200643df822b0c0e1f820cdc5410cc9065e0e286090c2221f41988404832b19641e340e38c4a038c8b391691161064e00184888317089411382008313196441c416b8c4a11443214163a0f6047a0adcb87038d056615382a513b1054e164905e826718ec807863c80eb04cc0eb81b6804b1214012801903c611442518025011a01d40e280030c42006427681530c8605647f0878708d211b432d865d0c2a216c0cc87cb13320e7420a8e5482b301d427680250032411c159415380ea13b401281c50032054c28d878720760aca0a9c07509da0714012808d0032216c41f81df096e40ec3c3411782a61fba046c019022d009601284510c42426403a81c50006420c66286070d3900960ad802508a2188484c81c5159a1a82012c4510006071403a801902b200940ec81631ac6056c31a85450c424264823808d1fc21c5c0d5878f1ef1058e27e8cc482b700640ac802503b2114431081c50c8614c40f5815b03da1f3428d806f2365056e0e2853108a21884321857b02990096228815b0c4201d40e28019004a190c0b1865b0cba151c8fb871682c7056c01284510c42190c2518fe109f607147f081630a61056e00184650a7a3f82012c0750a9e18d411d815903aa114431090990272071400180190946056c1188609198a216c1bf8d63071e0e2c12581990fd6030c09b811108de197c0c48231004a17b435081fb053a023c0c58ff502d62cdc13d8b0e831727cc0b58b1e804b33846248ce5004a32ca0c4c95f12de248c4b086db12b905ae069828724c5056e22884a300ea153c0ac862121320714001801902b633145cb856d096e1e1c455816383ea)))) (q (q (q (ReplayFast.packedGroup 6 0xaae14f82ab0659107e682833b19ed106e04881ce883309c40928564882f33cc19d8cfa881f11340278564881b15640e1440b84a245aa1b2c3650019092612480ad017903160628c4a8813000452c4185837a1bf207dc4f5030a413a031c0fb00c5101e2c080f887ff03e48ad80fc87fb446c00643f580ca00321f8c0c301910fbe74b8d46864f0c9c00643eb9e0e003208bc55d022d0f9e227800c87c30ef41ea80ae879b0f34379875f1a8d087e0f780fc80c7018c10f43df80c616aa0b1c06302c5059e03181668703018c1c041f380c607ca1edc0630f5d08ce0318232879f018c83d43cb80c628921e4c0631fd10f16031900c8783018c2af43bf80c6460a1d6c06311b10eae0318a808277018c09d43a780c6226a1d2c06316410e8e0318b22873f018c5f3439b80c629fa1cac06317450e4e0318a268723018c5bc438380c62f8a1b8c06317490dbe0318b7a8687018c5f2433380c62fa2198c06314a90cb603189d2864b018c541432380c624f2190c06316190c660318ba08623018c595430d80c62c92184c06312c10c160318bee8603018c50a42fb80c628aa17bc06313e50b5e03182d685eb018c59642f380c62eaa16dc063175109e60318b7c8287050c07c426d98f602a4680426988a63f12092c1bb0251045e13f813e81ef0d8c00640f388c611a412e408d896a023427286a0815f400400640a1825203f403fc4e90b0500360e7800d00fe169c0578b0e80ff02bc00680a100fe412c587407f85e601fc079823f12c503ce006802516660bcc07989a708ee09fc4d240f385e600340128b3301e609fc59b40f385e611141c940af814202bc09b8b3281a703dc6a340af814200347ac8b3705e601fc14f847704f61b32050c9f5001a02840128b328143003431082f300fe0a944608b31014202bc9468b0e815f0bcc3278b3681430bcc03f82a511822cc44be800c80ff2bf403f800d801a2ce203fc0a1004a01fa050c025014218b41798b330c9e2c3c8d7858f0b4e4a342078b3081433dec59b407f93ea06bc2e082790972100c07f8269017a3d6405080ae80b307bc91880bc80af09ec0c1400d92c6045c0e782f3001a499c598400d84da0bcc08b82a900fe015c0e7800d23d20b8c2c7871b1b2a498c0478f2f05e60004597400d81a6041416182b3038a085c2e082f300b2090c333812514ae1fec006866101e61e7a136c063022e048409d411785ea01fc02b81cf1666258c4fa8eaf1f06023c43c8a5680ff258c1798057020a2bf493e8b6b054e27d4323820305b50166136807f166d015e17980590546015c09b8b33022e258c0e78d491aaa1d7c7cc8b30822f258c17980590ca22dac57e405985e6015c09b8b3301fe261422280af00b22d9a057c985166635547958f831662023c08b83cf015e42146a3427996660f3c6aa8b3081430bcc13d8b3680af27d402b8b0f05e6464c1548f4d21da1c6c17180a104da2cca115c1c5045509b617981c512c62bf459b8243032a295a050c06304d9015e001806305e604ec02b8bb3142e261415480d3024a01fc5da405785e61fa403182f304f20a8c09d8451090a201451a8e190d721c745988e0300fe28dc68e90ef0aba11ec517813f1466015c050849510d10bd609b89f485e7018c58f42a7854e08fc06b86fe85e326940e74059847e0162145c1c5051504ce0dd80fc8213018c09940c1892a030204cc09903760422135c10504d50bb60318b2681e70cb4079424f80c6093a175c0d31b25071e08f8809026a20b400382eb091a46ac0e342eb8f8e02e2174c1c5001e001c6b28270839711ac064411b89be098a031c063023504e60e58cc68163322c0538c6e80c704e4058401b8036018a173c01b212d0b9600d8ff68033006c00c41638036058a16ec01b13850b6e00d8e9282a7006c0a9405b8036016a0d3c01b034d0b6600d8daa847b006c11e42d380360bea168c01b1ca9071e00d81c6859b006c42b42c7803616a2115c01b04550af600d89e68447006c11142b980361f8215bc01b10e90ad600d88728567006c33142b18036321a157c01b0f910ab600d88488537006c1cf4297803623a2147c01b22750a3600d82b884b7006c12d428b80363b12144c01b0b690a1e00d87168503006c40a427d803647e213bc01b19a909d600d8fb084e7006c4264271803612c2135c01b082d09a600d875084c7006c342426180361a2212fc01b0d05097600d8686849b006c62f424980363122076c01b04e503a600d826a817b006c69140b58036347a058c01b016a02c408280ed003602d405e880f1ca902c605a80b101d209240c140e98036046c0748cea8237006c1d540e9803602d4058811b12d612444298007006e006c42981c7006603a2124cb1704fa2d6a058c0b5016204d600d89d48163006c0588491016a071c0038853210d02c600d80b1016a04d413e8cea826b092409a89f0849302d44af830901162c42058c96f049202d418480b0849304d450041d383a6314a123ccfd0036074c671410b8036042c164827084830ddc8be4239803623c211bc4530a323742119d0af14dd06ce196905c83170f940e74183803633aa06cc01b038a03620bbc10324b905ae26981851b9d059600d923d1ca9056e09b8ff2827f006c673412980360aca091c33502e5047e00d908681c7006c09140d5838a) (ReplayFast.packedGroup 6 0xd7a073c3e5167d03763c7806c81a303a400a408784960a1200ac95f010e00547cb4087802a294c4af8321010e2c5c0e783e500d604ea043c95f0642090c09b802513e20b1458e406b888a090c6a383ef0ec61dac14e8e6f0d963c3442c80d10fcd007643c81ce802b037400a8b11010e114419080e704961894035801d02da06b40d4878f02aa481200ec06b0642039c07a81c5010e06542288025049618940f0816d055a06b48ab878f055e019c11a801d0aca033a07ac08708a2092c31286410642039e00a8003038609741f18b1112be017c09b8025090a27c458e926716260dcc1f4839708b2313a035c00300d603761a0808680d7070c043824b031200544af802508a201ac16d8319077e157406e8395040a0fa412e832706be1e8417e83070bfa0dc4220845681bb062416d802505e6037404a8137060101ae0c4801500d603d45de80630312039c0e1895f05c21c6c7cc8bc7040a0fa419381371ea239d451040e7879204dc510406b88a2070c043824b0c4a09fc2ae813f06ce01ac10382e080d71574125871d0e42380c3c4866f0bfa1e84286812b04b9005600a8087058e09747d1401586420054737876307a6061c58b401592be111c1a28b17002a000c0e1806b0b1e0dfc82a80e70a1a10320c3c001010f021c57c4015839e0c8400a8087030e021c0ca8af8830f00045b940158b82039c1eb895f00be111c1bf8b1720aa44943848763011e3bdc0c3801505fe2c6c4af805f010e1f045b683419f0604ea00ac95f088e44943b18ef70ec21c6423a83d700be00541c3834106d60c7c1da8b12830f257c2238b17224a1d8c77b805f0e12023c2e0837f20aa0f5c2e18385030e1d0c1a080c3063e04ec07f80c908c612441da8bc681cf0f5c4af805f088e0c840e780e7068a2c5c8928763070a3eaa1a2c08708b62be207ac025010e2f640ca8b7481cf0f5c4af805f088e175443f87830f1a2c5c6ca8737084e1214012834501ce0bf417f80c3026e032486e8a1b01ea2f3c1548efe810f021c4f88321026e0fc2043c08707e20c82043c95f010e0c820e5c463039511761af805b00190f361e681ce88b7000419042d386e60b4a213c6d70e6e109a22cc7752135115e23d8726862f00d418b44558f1e10e4036834a838f071c16843058a1a0c12229c31f1e460c9a210c55b039d0fc64af8b170006034a0f8c6cd039d03ae38f8e6f07e203aa0f1c1e305c610843d540f1864e0d7a043c2a5047e0b8c38d8d9524c6478c07a80f1014e021a078c48507e1035e06d802106523f92069c4930276070c1f280d3053e08fc06b81f1018603fc1688217088a35243b18e6f01e20154229829d050e032424881c3188e163c58d806b1621114e0e183e509262bdc07f82d11a0246cc0518400889f03fc24880c888970b1c193800c8853028c795430585fa03da0b4c4d902d102661bb809885a70c9c1da419f8312067a120c189085107760a481dc846308c4182405180a20e8a110c221030508d62478240802b11d400a401d803a08d20b9c2d302e5101e0c48406813f027c0ea419583120652114c1890451069e0c481a6821f062408743c183120f02221c189108d105e0c4880c8823062432a440983121042201c1890b09018e0c4806287f306243fc42d383120b4a1f9c1890b110dee0c4886c86cf062443143638312160219ac33508050c5619a831486370cd418d4317866a0c5a006c36700190d7e1af800c86c30d84006430f861e00321a8c35100190d4e1a9800c860f0c1c006435586aa00321a6c34d00190d2e1a5800c86930d24006435d8a5a0032033c06700190d6e28e800c86b3146400643578a4600321a7c35900190d1e1ae800c867b0d3c006433986b6003219bc35700190cae225800c86530cac00642e586520032163c4530019082e314820a85730624422429183120ae2147ce7b01ea03220b9c491031216041728d6305a205cc12f428b83121ffa131c1890e960a3a076c1b901d9098620b8c6c84bb14bc0064195838a065211bc3f9001907861f9800c815302b40548c36821b31fc0538c6280fb1024198406580b606240a2803b09de3f546d4908900ca1ddc0af828b0c1e38f424482c703c201f472387d5021a08dc0d98ffa821b062426f826080fb062401d84ef21123f543078d5f03aa1964032815f028a0b1c14584891c7a36a402d807d068e371405b810d04b90986208826080cb0194081c03b1f361dda032c14509de3f5401d90891b52112c032407d8312112c0a28dd106ce0a4419580bb0042040c89c807d015509767fd813b06f6036a032c1890c1e0b1c320405b80b6019407c405ba44600d40c4857d2112208c307805a840304cc2a8405b889607140c4805a80cb423c0c484ef1faa36a422580650ad602cc30782c080cb04a46d48fd5006a13bc844814503121ddc03281fd83fa09c20c4c0b90312080408f421b843602f20c4c189023d071e07f813a831304d40018491038e423412e83370311071e09a80030922071c8d9826300f6062219bc07b23650b661b1800d06720d8c00682d9189a0cf420b42d9866e0cec62742898062079402382d901760a2220fc41f18a90ce667d8c51067233d20e9c1d3030510fe1c792108877358c00643ed87da0032217c1bd01f910ae24580c8885316242e7442390960032196c27b14c5)) (q (ReplayFast.packedGroup 6 0x4cc026817102b2035c01a900306560d2c0e280e682e3122c07f800f0266002c07e8407038a0b44097813101f202ac2b28413071a01240bb416782ce01360ac800b01ae00d484d804d0639059e0ac80350916003c099842f038a014c01081c50016035c09d815b8dfa37d20acc00b001e03f40f580aa8207000c2c140a9801e002c07480a903ca03f2074c035019703f40f380aa8153032c0a3800b01ae003c18980fd03ce02a41388047015502a600780fd03ce03e400580d7062604cc0a380e902e205bc2b28021092a0c6c57a80b7071a02a41a58337042610e2074c00f01fa079c00588190151032e14e80cb0016003c07f808305a203e407e80c903ce122c41180aa819703a40bc817114a20aac065801481d30a740a3800b01ae003c21780e9020605b457b81b901f9040e14e823306d20f1a074c4c30369035e27384e10391032e2d380ca819b294449c823f06610206074808080170194066843f000e035c09b800b07da00140528102819b035c00581e109ce08dc0668149037a064c2c141258a7e0de206bc00f056a049409d80a301ad0496005810386a646ca073c6fd0f31035e0018400819b003c07e40cb82b20f7a062c32d0661027e6a98ae68017000c005800f056a4152005c06509ce0e3c8018035000e00148d9815b001e400c18a800b000e00142f283fe80cb003c07c404d8aae103201dc3dd01cd003e0268103001e00ec2778313009a3f54801832b00ca1ddc001809f028a42846d98495022205bc10c841d03f618c402740538022032c138400f819a01347ea84ef0076400c19583130eee05140948125001e004419481670386035c0c280ab00a6176c0488025037207b40624185809a3f54277803b20060cac0a28185009d035e007801101ad059e1ae800d046e035e0f9813b02d2035a092c129009a3f54277803b062605140fe40cd809a3f54277803b20060c4c3bb814507ea1062026c777007613bc0a28125019a0b4407f804d07ea0124022813b0636069c6c3404d809a46ca062c1670189013606682d101fe0494277803b0eee0514026813b0526013c0ed831b1b3a18bc31881ac83b7078423381bf8ada1bf2066c111024a37f418384130006003c277803b062605140ed813701b60334098821507120cd4237832f14d206fc21c4215824a37f4209841509de1ddc0a2821506ea1bf416d4215902e15b405581a501660b020edc1251bfa104c277803b062604ec0ed84a28427205c10a846e83b704ec08881251bfa104c00181c309de00ec18980650eee05141c7838908de076c0d28df5012206fe2fa81be83b70514094854d2366013c2fa84c30372207a0bbc43908de099434c80d0824b00ec2778313028a09c40ed831b08261594092825f03aa05dc0b484a3027505a60968168824b051401d84ef062609c40ed831b0aca0e3c09241db807613bc189814504e20c1c74781db03c20d4c09d81692365076e01d84ef06260c1c10982e903b508562fa876883b700ec2778313028a09c41838e8f015605a405281db089505a6098816884270c1c032877709de069419b80b30f75070602791b282a7054c00a41bf8a92140c20241b78a22018462c824d04b2310a0d3c2ad0df9019607980648297071414840e18006061a06fc26b002903462fa881e8107026c00a8083029205a421b8435086203440e0879881a301d401891b280eb028c03a409b82d203841288e4705e6060a041c07502d2071404d821301b5020600a80d104b501d6040807502d2037c21b8435086203fc09b81c501fa00dc3cc8003080204b407e812909d2020c0558db300d248140d2845c810305a40968075010205a407080b7086e10d421880ff023211bc10a8149030646cc66d8cf10062094c3cc8015037e000c1f980b880eb05a407080b701fe069c0a5812d046a036c01b81b700ea09d425781b9000608a42e74235846a08540bb41a782d210dc21a843104fa04b40c180d12366336c678803104a61e640e0801481a3069c068421789ce100a106c30904f625ba0b4c0ff194e046418c8007001200dc0b4820d042e000c12081b8842f0c64109c03701f9083610b8183041a11bc10984bd06f9085e8b88183041b0bcc00a41a78642267a0b4c319006200dc01c8009194e03fc07e81a704fa03e408f857f030607bc0dc81e70d4200541798d9b048a083410b8107060205a218ccca7067a005413e8341063203a21a0c1b90172203c08f433d830633c413e825319b60c6605d87a484fb052c0a4827d002a096c18c832184aa094c66543198296052413e8015133e096a180c0ad18ad0bce678825319b50abe1578014819b03fc06580cd038a1ac216dc78f015505a669d8cbb18da34e40b48cac85270f9c224831a84bf0e64007801706ee204c14940f382460d8c07988168247097c246840709da069c1c4803b0246078419e8307027603fc16882db08dd048e20381a70076097c27681231c7a0c6a12fc36304bd0b86172835b06c90b6e0e284df05ca188c747843881db104407682c3158d0b4e1e1836d070e1dbc38c831f0f0a485400642c5873e3b841c842af85920ada142c1b9002909fe05182d284c3177428082de821b0fe400a40a981520432103c20704fe0e8a103c189169908160e1836507c64154130418789d208a40ea412b8dfa013a07ac431086a) (ReplayFast.packedGroup 6 0x6de001800f03aa0e620dac0ad03a506b61f3835e8357170447d40e981d2070a073c5c101cd038e2e080e2834f170482a419b8b820fea0ccc5c10801034e12885c101a50056144801481db03b400a41978b8208120c9c5c107fd02862e080a080ff170403f410b821600520c8c5c1045100662e08018817f094405f41878b82360a028c25100a1043e2e0810e830b075c00a417d859a00520bdc239002905e62e083f282ef17041c04175857a00520b9c251044505c615b801482df0acc00a416d8b8209441ed41658b820dea0b1c251214d056e2e08cc482b317041e041558ef600520a8c5c11d99051e2e0829a82873c0400a41358b820ae2098c5c11b6504b62e087c68257170480a412398020052089c81b0029041e2e09158820b170474241018b82228a072c0150b82457a068c4170029032e1458014818f0f1c00a40939d5e0052048ce690029021e128877080e7198400a406f8cb20052030c5c10b7d013e0828014807b082400a403384a2083a015c2c30029009e16480148027094416b400780261bf43c74005834a03e2001c11f00060784002881d055a07141f484710942001c09480fd0afe00cc0d281a1240a012c10c84c30a0623ea003c00303c2001440e811f07d2128415681c508e2001c07c823d034a055c025841b03da140c4554007823e06e4001800509420ab40e28123071615fc003802b08da024a003c11f0016000c091800503c220740e282ad026e06e4247839d050200ac088810103aa1bf4003817505ae2bdc6784007800607841f48137000a001c40e811f0f1e002c01382ad02fe11c42df8fc9087203940b68c7b19f232a465c81511a1900ae0f082d1020e1284018804b09860342003c043240a001c0524005800611c40e1813707d2078408f8005005646cc01e804f00be247c191894124ce00944a2404f826e0dfc0128c3b022631140f581b9046633c201ec06118ad00ae0e28005000604dc1f4811f01f203f42bf856d0dfa00ac8d9807b081e37f4052402b823e001407c856d0afe1bf40018451004a0fa4238848f001600f413882bb02de455402781631d8e07fa002c003091e047c0058145094201bc0b2857f0ada00140aa82710dfa0702002c11f001601bc0b281d50afe000c0638173094204dc1f481e108e2123c01582df04c2021c25b84ff10b63b04146824f000a08b405281f68057047c005806f02ca15b42bf81450dfa20a400a81d5018e000c0b984a108e2070c09b83e903c2123c7bb863b000a00ac05281b7018a0ac2037c00302e612841f4811f001601cc0ec8fa506ea0244271806f006e051437e863f23ee1cb42a382990c123a3c6fe80ca812301cc094800308e2070c113809080e700dc0398dbe810f2bac16f4073800604dc1f480730022005c3e740738006044408f810702fe07542b6857f006e05cc250814503c2002c06790f50be21da401287bf0a8e1bf4043819b03320a5c8d9840f03ea01cc20f8bf318a232dc1338cc28007047c00181c50256071c09d8083025e0f148d98339069a10e4094857f037d04ae0e38003091e04ec0888083025e0f140f6812b23660d1c20d412b86c60e2c8d98339069a05da001c48f023e002c001833506e60e742bf813b01fe0b44041812b00624814097856d065e004c06a412b827603fc1688083026246ca08fc0b900eb000c08f84e900e9018e1288062823b33e462b833b1a0d03a62bc806481cf110c10b80f681c7038c0c3821a80cb01941cc40dd87321ff42e740d7823a341a06ac87d1bf9032e37e851b0a8e09747fc84cd207d02de0a18398815309447fa82f680eb08a409a406d802600d40ad831a80a7123c2b684ea80971e3c902404784de005201cc00b001e00e40298047006a03a461e40478016003c217804701ae071437e4047808e00e4005806d01ae09a40bf8454808f003c0298039008e0604036800b01ae09a40bf842f086a10dc022850b049e035411680fd041607fa023c00b00da035c01c800f00ea12dc0bc80fd02fe09a40239179028e012a03ac00b01ae00e40bf826900da003c21781470dfa01d4023817d040210e203ac43508a901b600580530072003c0658c3c809705ec05b804a80a7003c01c805300da265400580d70072014c007842f038a1bf4134817f01ba0d3a036c00f01fa05fc00581e70156011c036834e80a700e4005800f006a03a44ca4039801600e4026c5e70819012e1898270807301d4054804d03f206ec41881ff114e002c06b800f085e039c01c804b09160c3c029812b0041012e005834f04920d2400780f9002a012c57a840704ba0312025c00b01ae039c0e583b30256029201cc00f01f201d4054804d106207e40dd81ff0016035c025831521360c6c0968579007210cc27f81c305be0a1c35383e305762bdc676404b8016035c054804d03fe07e40dd807501ce003c07c88a7085e122c0ac8d9d019211ac0258495014a06441d984ff080a08740b3c0032291012e025819682b304ac2b240e7885a0d54073812d862a0c6c7a880050149039e224813a80eb02a40268831002a07fc453800f085e01d407f812d01ce0b4400580d70192122c18a82c681cf0b4400580d7001e10ac18e8315006a03e412480c90922160c07381ab0189039e0058249001e03e457583490ace10e42fb82f2809b002c007842f02ce))) (q (q (ReplayFast.packedGroup 6 0x33e403b803f00f632440c6802d061a1ca413d811480f30ce4084403fa0d643d4001832a8013018400485530375002603081bb0306143403c8669001209ec099803f05da039c5b887650f1202aa01fc133001204ac2a185410a7e151403a850d090a083405f8081018600fc02881c9004a0bd201fc13303a609dc00583ed007e017c3a6830c810304ac2a280090a86150424280bf01020a741068061047604dc73580a9061a1f4c31c815b018a092c0094009820e071426e812b0a8a037c0b3854102f60894108800902be064a03cc12b0a82151426e8107038a018466c80790c72056c03d80b9090a035406f817b044a093a06ac27b04aa0bb418582f4817301840b380750262044c6c882591a2d01ee0888119026101e60d180fc80c3018403a863509ca05a4026800b09ca040c0b38b97057e122c088813080c303e405c800f0c6a153c03c822f0be218dc20d8de3206e0afc08e8635083618dc1b2832700c2053409440798a9e13b431a86310c6e05548fb82d9083601e403d8128814b000c06a407b883601ec1d7819680f7152c0cd82e1208e018203ccbcd026e46cc094807b076236ea034c4e50205010e0d287ba807f404489c402399520fb407e807b026e02940f381ef008632e46868c57132a00fc37886e90046341c1a88cf902ea053c03a8d0a804701e403a8022805300a40f48cb8805300a403a804101f500c63c780690062011a085d19300350116085804506ae0d6408d410b81ae0d92080c4e7020205a405740dd848601740f140d7922e0b943068607029501c666e8071017903560cc800b064e108a05bc3270331026e2c780dc813303fc04d80c8810f01bc063401b8132006c04380b701b200ec03281df028902de08680d3022d021e05b81cf022e009400d82a5047e20bc93e82e301ae1c6c38681c107da04e200dc1170036021c0cc810b01aa04b6090813a81ab355403240878036042c043809903120654005909f025a073c7b380d4839f04dc03241ab8356073a0d3c2d3039d000e00181a7039d066e0e78003033506660e780030331034e06981ce83af000c18b41d58006117202dc00300b5065e0018197039d074e1f081ce80fb000c03e4193839e000c0c940a1800602840e7407f839e000c03f407980f2073a00cc1cf000600620e6c1cd039d061e0c381ce82ef073c001817683930a540e741c7940e073a0e1c7f5039d05b60e7800302d9070686d81ce837f129c0e741bd80060f2c0e7415b8006056c0e74159839e000c0ac41b98e72073a0dbc7ad039d05460e7800302a1051e0e78003028d06d664f81ce835b20840e74131839e000c09841a985de073a0d0d267039d06461d481ce824f049c0e741819f32073a095c0030256073a0bccfb5039d05d618181ce820f073c0018106820b073c0018104820304040e740e5800603940e741678006059a0b8d095039d05a60e780032159059678c81ce82bb27ac0e74155800619120a4c599039d040e0018102828b000c5a2413d800626b209cc003182504d60018c188267000c1d2412d80062cf208bc00312c9043e00189768217000c57f40f580062e2a079c3c3039d03a61ea81ce81cf0f640e740e387ba073a030c061039d03762e881ce81af000c60d40d580062962067c0031365032e001892c816f000c59f40ad8ba6073a055c5d5039d02660018b42810f000c0658b4280cb000c4fb401b80760194386813b0036000c7c18afe8037000c386806d00362e2a036c2cf00d7020c22740658006019401d8b8d147604dc60b806b1f062a2a032c003024204ec3868b4280a7000c0e78179022d00ee0e780030076073c24283bd07c60f9c2514049800649f457f404584e6181c1ac8290806f2074627401b80d6294200ac0311bfa4812008c083050d001e0158170800700540dc80030022003c16c80450022006c0018015001e0b9c01b83990afe014c00340458876006a008c003002a006c02980fd0292021c022803500ca15fc14986fd027a0b44008834b00921ee40994049808a004418380150036021c01a800301fa01942bf82930292014c37e813d1bfa0b42008c01b000601140438035002a01942bf805300da4812003d2050022001c22480ce808b006c21d8003002a03f41cc808705ce00c42bf814900a64814024804501a9021e00a81b90006021c01c82d8810f000c10f80aa803704ec00a801b001e021c00181b901ad021e00181b9002a006c0268145001e0e642bf878101d209fc0d584b7002a006c0db8003001e243408582e70816088200dc01502d204dc04c80ff038e46cc018801b03ba03f200dc1b90006013200ac1cf0372000c05b80e3002a03f416e810f0b8e04e400d4015800602dc07183e507c60f440b2848f015a06e4079812d0322151427380e7026a3dac48682e706e6021c00a803102ea06040d48049035a2a3a05bc003016d02b60dc800301ba038c07a80fd05ba043c27485c702ba02b462a40f58006123c06e80e307c60f440b281b90322151427380e7026a3dac48682e701ea00c41b9808702ea00440248155035a04ea0bac1c50372000c01080bb040e05d4030801a81bb000c06e824701f206840da41bb9a1e060c3358d0a826704cc010416981fe05a416841b98372000c5e641b98372073c0018d0107c60c041a782e702d204ea0dcc00304d9) (ReplayFast.packedGroup 6 0xb46428385003e02c2016c0a30039009e00a801b06a20d1c193808f014e144c00fc1250255007600d83ed0275002600480150842342a004c01d0f66001400e827b008e0054002805304f60a1400e866702ce041c0e28009000234fc83880de803b04ec09b800500ae001400d819900a605f4051846901260a1401382af02a6027a00dc01501c63402002c015000a0364310801b005a00bc210847d0c96002400e8b710ec2380c33685fd003e0c3422690fd0c82003c2708192803f005400f801d087a00bc00d8b710ec2380c0b280e70c96108400280d9004a04ec24e82d50332014412b8d28803f0014012813b002a00bc210847d0036192c00e8b710ec2380c33685fd000a036400482d51bb6007a017c00501b20c42016c01b00ea0564031813e8057000c12e80a4803f188479a8104803b001401282ec8037050c002c00505e9006600180b68023005423a836d02e100160028308801b000c1f58198800b001409d8011001a017c00a800301c6313c7c1881c80230054002800d0006017c223813b01c60044328802d003a006c23a90730e661d8c77b8e8b014600642c783b9076e10b4219845308c6012c3cb836e80330054002813b001a111c0088651005a007400d84750e66028c07190730ec63bdc3af8e1b074e017c001801914a203fc349868f053a1094041905b03a200ac00f836e805b00540028149067e06e413c401d802a00141c1839108ea1cca008c015000a038c0068003003a004409d401d80ea056469b4019802a038c0bf8036801b0054002813b01c6003400c801b08ea00745288593021a009c192808b035a031c157839b00e6028c0c2401d802a0014071801b088a41cc3b287890ebe386c00c813b0d1a1f5c00e808b011e0b1c008865103860b141938017010601ac0e5817701360eea00bc29d025e005a00dc00505d9006600a800d000a04ec07f80e31e5a10a4047801907560e0c02e81bf2329006600e83cd0735003612e82c700320034002813b01fe1a3400d81890922029407b81d50896061c01c401b8622006600a8005027603fc071842108fa192401682c704ba18f432185fd086e185c336879d0f4e386c0e18e4b0d2223fc14e8fdd0705003600a80050276038c188806b053a04bc0138651001a0c9c16380170f6a392c6a382ec802f1a4430b8438801b066402d8491058e097406b835e800f062400b80bb0f3235ec3ea86230dfa1024264815709e100162288007005e121400c881d179a047c0058005009a003401690710086064a002c0070032047c40e8451005e04dc0028fa31a1606f40bb8f4d003500662288007005e121409b868d007e00c412e806707ea016401a835f01e210cc00c849502621394848802d04960bec1a18add024d00c6018805987da01641d181790029016600a800700aa00bc071813705f60d0c0a491108063003400a802f0d1a00fc01a803106ae05a40958543015e14340e683a2806b041c03a8101035600e2018c01508a200d4003813706be03c4219803100b2018201ac137005e0bec01f8451000e121434680350866185c1af90bb009e039201ac48501de00c43cb803501e205b201fc015005e04dc5e683ed007e0bec030c179072500fe5e683ed007e01660e383a2807f0054045801b850a04a2003c01508a2001c02f802f090a128c01f800b18d2006c17f842118de0c34026d0dd0222054201fc07502b231ba00dc01518d20bfc19990dd007e184403d8512800f0054003800d0116002c21083ed07ce013401780e3090a006c01e850d04ba0d5c1cd805d015631bc3c1813121da013a01ec365122e01847c2400d805e0c42003c015005e038c006800707fa09747a78324800f005401783ad0d1a013407181370686049c0e3808b189e0a7456e804f000e01740b7803d064a151c1258f40801b0054017848507ce0134071842108fa192402c8065189e01741cd825d005a03dc0068435086619042fe81550cda0a3c3ce839121da048a032c01507ce038c19383fd06c209740808c6b00ba0cc202cc01508fa05240d383050399013609b82f6805f0624242802f0093013c037809101da0322022c05500be0112017c13705ee1c340c4800b213e0c347d986dd0dbe06446ba8e6f005e0fb41d1402f802a0bac37c823b0bfa08aa015c6230a3606ca00dc0150c9211f421082c706da07340e1850d0e7a1e741c3866d05fa17f448b8364802b04cc00d8015005e04cc029801100c900560968117039e0094099802f028a0054154802b19e100be01781cf007604cc024827b0276013402c80b5053e03d46aa81990179016609982cf05aa03d40b08134809b04cc13d847703e204ec15182f1047600ec0a2829d093a06640384049805e04cc13d80cb026e04f401d847703e20a7414f82a30132043c06784651aaa3e7c0d7819900b100be01781330c9e04f4012810b019d00be6ef8132802305f40138010805b199c004401580920512004c11f005a03e401680610012013403b8cf9195200bc376875b1952060c01d8d01007e01e40018015031a011c13d830c80f3341c03c819d02d632e203bc009009a00b40308d071a1e315c5f98ca9099e063c85286ed0eb6145407e84f3044e3432026c4e7001605a4026402d8012341c0308009001e06ec27480e100fe05a40598533009a2fcc0c18d0f1992)) (q (ReplayFast.packedGroup 5 0x240018011002a33c4017805b0596003200ac11f010e0022008c003008e00240018cf1005e016c13e800d811a280a005c00b008900060008172800f0024001800f00ba08ac306819f00fa0332002c00309060022001c00f003a005c001800501022d72002c011003a2c2a001c11f001e005c0088015005e19440028a51003600ac02a807f00e2000c0da89ee8007003c08f8009002e0054008802f0ca20014528801b000600ac1fa81c503320274033802104ba0b1c00c800b001a124407f80a301b6001c060400d802200cc0b185f70019005e004810d02750056007800900de0054328820301a1004600f813a801b003400d400f801e004449140138002004a008c1370022006c00c800312d60b1c004806102ba1d7c70d849d021a124404c89710ca2005a008c00901fe12440cc80c901060b540118009021a007c030815d0ebe386c4b880111dc225e2011c9b70012043400f897b00b2018c01d8f59138a01d43288149030218741638faf0f060c7c056850d03a9007e0368008801f003c096401d81b20022007c025001e00044ae8f4d12e1003e08f800909060122004c11f006200742428009009a017c00f800b001e313c0eb8449028d007e0118009003e019467c4023803a1214224870f0222054403c401f803a0024012803900e60004021401d8012000c00d4009809604dc02580250012007c004804b003a00a4011806b0002009a004c023009600740288009007e01dc00080528013008c028804b0012015401d8069012a1c14000807a8047012c00e8035006e01a401280408013002402583e7090a128c01191b28013012c1f3811f001e009401e84e3010a012c09b8009090a047c6788013079e0a140c18cc900ae04c438881411a150216000804a80a30094025c01d00960664680404b83160144025401d823e0072002c0dd00090206069800480ff078c0024015854e0012004c00915b900060028001002901ee004823080f30fdc00a4077a4fa001203ac015036e0012039ccd7000901c67f8800480df2dac002406b83520012034c1a10009019617f801480c70db400a406188ea005202ec2430009016e150800480b30a7c002405780120a0a029c009172901460798014809b03a400a404b80123092021c0091731010600489ca807f00246154039801230c201bc009137500d60048934806300244b7402f85460012016c2e3000900a60048a40804f0024508401f8012293200ec015003a028c00d800b0242007c19383a107ee341c63d808501120494050806900fe343c654882500521b9c1dd86c10396025c041804103ca32e200fc015004e006c1a88347064e) (q (ReplayFast.packedGroup 1 0xbe4027800d053a00b4075805f07ce002c3864001800a002400180010006071400682210362004400940078476001a008c009000a098c0f68cc8801b) (ReplayFast.packedGroup 0 0x1026e000a000c00900020be40038003001e0024002811f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30051 : (runProg 6 (evenMask 217) (s30051,get4 s30051 0) p30051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h76 h78 h87 h88 h90 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u6 := (R (R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s30051 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4212,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1200 87),(R (R Z5245 u26 26) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2099 u72 72),Z5803,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2963⟩,⟨⟨(R u65 Z239 65),(R (R Z4450 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5377,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2357 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4666,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1745,(R (R Z5591 u26 26) u90 90),Z1745,Z1745⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩,⟨⟨Z991,(R Z5001 u76 76),Z991,Z991⟩,⟨Z1949,Z5671,Z1949,Z1949⟩,Z2780,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4284,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1385,Z5266,Z1385,Z1385⟩,⟨(R u43 Z2213 43),Z5841,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u87 Z345 87),Z4486,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1575,(R (R Z5438 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u80 Z2479 80),(R (R Z7425 u24 24) u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z724,(R Z4922 u76 76),Z724,Z724⟩,⟨(R u43 Z1789 43),(R (R Z5609 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2667,(R (R Z7781 u64 64) u128 128),Z2667,Z2667⟩,Z3617⟩,⟨⟨Z1029,(R Z5021 u76 76),Z1029,Z1029⟩,⟨Z1996,Z5709,Z1996,Z1996⟩,(R Z2813 u23 23),Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4328,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1421,Z5296,Z1421,Z1421⟩,⟨(R u43 Z2246 43),(R (R Z6806 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z455 u105 105),Z4538,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1608,Z5458,Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4945 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R (R Z5628 u26 26) u90 90),Z1859,Z1859⟩,(R u113 Z2712 113),Z3675⟩,⟨⟨(R u87 Z1082 87),(R Z5046 u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2051,Z5732,Z2051,Z2051⟩,Z2840,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4423 u26 26) u90 90),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1499,(R (R Z5348 u26 26) u90 90),Z1499,Z1499⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z6855 u64 64) u128 128),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z557 107),Z4594,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5492,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3464⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4981 u26 26) u76 76) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1885,(R (R Z5649 u26 26) u90 90),Z1885,Z1885⟩,Z2754,Z3759⟩,⟨⟨(R Z1146 u70 70),Z5213,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u8 Z2067 8),Z5768,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R (R Z2888 u88 88) u128 128),(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4222,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1293,Z5249,Z1293,Z1293⟩,⟨Z2175,Z5809,Z2175,Z2175⟩,(R u124 Z2975 124)⟩,⟨⟨(R u8 (R u6 Z260 6) 8),(R (R Z4461 u26 26) u90 90),(R u8 (R u6 Z260 6) 8),(R u8 (R u6 Z260 6) 8)⟩,⟨(R u78 Z1548 78),Z5390,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2361 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨(R u109 Z659 109),Z4688,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,(R (R Z5596 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2617 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3585⟩,⟨⟨Z998,(R Z5005 u76 76),Z998,Z998⟩,⟨Z1970,Z5680,Z1970,Z1970⟩,Z2784,Z3829⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4312,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1389,Z5273,Z1389,Z1389⟩,⟨(R u43 Z2224 43),Z5849,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z4498,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1582,Z5443,Z1582,Z1582⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3317⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4927 u76 76),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u107 Z1818 107),(R (R Z5613 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2671 124),Z7804,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3632⟩,⟨⟨(R Z1037 u88 88),(R Z5028 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2021 u47 47),Z5715,(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2819,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4346,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u124 Z1446 124),Z5308,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2269 107),(R (R Z6820 u24 24) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4552,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u87 Z1612 87),Z5463,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4954 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,(R (R Z5633 u26 26) u90 90),Z1866,Z1866⟩,(R u113 Z2719 113),Z3688⟩,⟨⟨(R u6 Z1101 6),(R Z5053 u76 76),(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z2055,Z5737,Z2055,Z2055⟩,Z2852,(R (R (R Z4070 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4428 u26 26) u90 90),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1510,Z5353,Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3165⟩,⟨⟨Z579,Z4608,Z579,Z579⟩,⟨(R u80 Z1657 80),Z5497,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2555 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3489⟩,⟨⟨Z960,(R (R (R Z4985 u26 26) u76 76) u90 90),Z960,Z960⟩,⟨Z1889,Z5655,Z1889,Z1889⟩,Z2768,Z3763⟩,⟨⟨(R u87 Z1187 87),Z5218,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,Z5777,Z2077,Z2077⟩,(R (R Z2892 u88 88) u128 128),(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1304 u90 90),Z5256,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2195,Z5819,Z2195,Z2195⟩,(R u124 Z2986 124)⟩,⟨⟨(R u8 Z302 8),(R (R Z4465 u26 26) u90 90),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u78 Z1555 78),Z5407,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4702,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1774,(R (R Z5600 u26 26) u90 90),Z1774,Z1774⟩,⟨Z2647,(R (R Z7704 u64 64) u128 128),Z2647,Z2647⟩,Z3598⟩,⟨⟨Z1009,(R Z5010 u76 76),Z1009,Z1009⟩,⟨Z1983,Z5687,Z1983,Z1983⟩,Z2789,Z3842⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4320 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1408,Z5278,Z1408,Z1408⟩,⟨(R u107 Z2230 107),Z5862,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3082 124)⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨Z1591,Z5448,Z1591,Z1591⟩,⟨(R u113 Z2509 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3323⟩,⟨⟨(R u80 Z758 80),(R Z4931 u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u107 Z1830 107),(R (R Z5618 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2677,(R (R Z7817 u64 64) u128 128),Z2677,Z2677⟩,Z3652⟩,⟨⟨Z1042,(R Z5034 u76 76),Z1042,Z1042⟩,⟨Z2032,Z5720,Z2032,Z2032⟩,(R u87 Z2823 87),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4354,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1466,(R (R Z5340 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6824 u24 24) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u45 Z3121 45)⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨(R u87 Z1616 87),Z5477,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2525 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩,⟨⟨(R Z907 u26 26),(R Z4959 u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1875,(R (R Z5638 u26 26) u90 90),Z1875,Z1875⟩,Z2731,Z3713⟩,⟨⟨(R u6 Z1114 6),Z5197,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u8 Z2059 8),Z5745,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R (R Z2864 u24 24) u64 64),(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4432 u26 26) u90 90),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1516,Z5364,Z1516,Z1516⟩,⟨Z2329,Z7069,Z2329,Z2329⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z590 u16 16),Z4628,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5502,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2574,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z2574,Z2574⟩,Z3500⟩,⟨⟨(R u87 Z969 87),(R (R (R Z4990 u26 26) u76 76) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1913,Z5659,Z1913,Z1913⟩,Z2772,Z3769⟩,⟨⟨(R u87 Z1191 87),(R (R Z5236 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2083,Z5789,Z2083,Z2083⟩,(R u113 Z2924 113),Z4193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1361,Z5260,Z1361,Z1361⟩,⟨(R Z2203 u105 105),Z5831,(R Z2203 u105 105),(R Z2203 u105 105)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u87 Z340 87),Z4472,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u78 Z1565 78),(R (R Z5434 u26 26) u90 90),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7411 u24 24) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3250⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4729,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1780,(R (R Z5604 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u124 Z2662 124),Z7733,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3613⟩,⟨⟨Z1017,(R Z5014 u76 76),Z1017,Z1017⟩,⟨(R Z1992 u70 70),Z5696,(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2795,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4324,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1412,Z5284,Z1412,Z1412⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z6781 u24 24) u88 88),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u65 Z437 65),Z4524,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1603 87),Z5453,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R Z4939 u26 26) u76 76) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1850,(R (R Z5624 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u49 Z2692 49),(R (R Z7841 u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3665⟩,⟨⟨(R u87 Z1070 87),(R Z5038 u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z2047 u111 111),Z5727,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u87 Z2831 87),Z3906⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4367,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1471,(R (R Z5344 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u45 Z2301 45),Z6834,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u43 Z531 43),Z4582,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1625,Z5484,Z1625,Z1625⟩,⟨(R u49 Z2531 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3439⟩,⟨⟨(R Z930 u90 90),(R Z4964 u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1879,(R (R Z5643 u26 26) u90 90),Z1879,Z1879⟩,Z2745,Z3733⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5207,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2063,Z5752,Z2063,Z2063⟩,Z2869,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4442 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1521,Z5369,Z1521,Z1521⟩,⟨(R u45 Z2334 45),(R (R Z7112 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3189⟩,⟨⟨(R u45 Z633 45),Z4646,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5587 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3519⟩,⟨⟨(R u87 Z980 87),(R Z4995 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1930 109),Z5665,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2776,Z3794⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R (R Z5240 u26 26) u90 90),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2092,Z5796,Z2092,Z2092⟩,(R u113 Z2937 113),(R (R Z4202 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,(R (R Z5246 u26 26) u90 90),Z1254,Z1254⟩,⟨(R Z2100 u72 72),Z5805,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R Z244 u70 70),(R (R Z4452 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5380,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2358 109),Z7152,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4668,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1754,(R (R Z5592 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3578⟩,⟨⟨Z992,(R Z5002 u76 76),Z992,Z992⟩,⟨(R u6 Z1950 6),Z5676,(R u6 Z1950 6),(R u6 Z1950 6)⟩,Z2781,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4296,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1386,Z5267,Z1386,Z1386⟩,⟨(R u43 Z2214 43),Z5842,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u87 Z346 87),Z4488,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1576,(R (R Z5439 u26 26) u90 90),Z1576,Z1576⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7428 u24 24) u88 88),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R (R Z4924 u26 26) u76 76) u90 90),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u43 Z1792 43),(R (R Z5610 u26 26) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u124 Z2668 124),(R (R Z7786 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3618⟩,⟨⟨Z1030,(R Z5022 u76 76),Z1030,Z1030⟩,⟨(R Z2017 u47 47),Z5710,(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2815,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4336,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1430,Z5298,Z1430,Z1430⟩,⟨(R u43 Z2247 43),Z6813,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z459,Z4540,Z459,Z459⟩,⟨(R u87 Z1609 87),Z5459,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2518 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4950 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R (R Z5630 u26 26) u90 90),Z1862,Z1862⟩,(R u113 Z2713 113),Z3680⟩,⟨⟨(R u87 Z1083 87),(R Z5047 u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2052,Z5733,Z2052,Z2052⟩,Z2841,(R Z4060 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4424 u26 26) u90 90),Z161,Z161⟩,⟨Z1501,(R (R Z5350 u26 26) u90 90),Z1501,Z1501⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z558 107),Z4596,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5493,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3465⟩,⟨⟨Z936,(R (R (R Z4982 u26 26) u76 76) u90 90),Z936,Z936⟩,⟨Z1886,(R (R Z5652 u26 26) u90 90),Z1886,Z1886⟩,Z2762,Z3760⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5215,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u8 Z2068 8),Z5769,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z2889 u88 88),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4224,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1296,Z5250,Z1296,Z1296⟩,⟨(R Z2176 u41 41),Z5812,(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z2978⟩,⟨⟨(R u8 (R u6 Z263 6) 8),(R (R Z4462 u26 26) u90 90),(R u8 (R u6 Z263 6) 8),(R u8 (R u6 Z263 6) 8)⟩,⟨Z1549,Z5395,Z1549,Z1549⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7169 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u109 Z660 109),Z4690,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1770,(R (R Z5597 u26 26) u90 90),Z1770,Z1770⟩,⟨Z2626,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2626,Z2626⟩,Z3589⟩,⟨⟨Z999,(R Z5006 u76 76),Z999,Z999⟩,⟨Z1972,Z5682,Z1972,Z1972⟩,Z2785,Z3830⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4317 u26 26) u90 90),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1392,Z5275,Z1392,Z1392⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z5852,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u8 Z360 8),Z4500,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1584,Z5445,Z1584,Z1584⟩,⟨(R u113 Z2506 113),Z7457,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3319⟩,⟨⟨(R Z750 u47 47),(R Z4928 u76 76),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u107 Z1819 107),(R (R Z5615 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2672 124),(R (R Z7807 u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3633⟩,⟨⟨(R Z1038 u88 88),(R Z5029 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2022 u47 47),Z5716,(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u87 Z2820 87),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4348,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u124 Z1448 124),Z5309,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2270 107),(R (R Z6821 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u78 Z492 78),Z4558,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1613 87),Z5473,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2522,(R (R Z7587 u64 64) u128 128),Z2522,Z2522⟩,Z3399⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4955 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,(R (R Z5634 u26 26) u90 90),Z1867,Z1867⟩,(R u113 Z2720 113),Z3707⟩,⟨⟨(R u6 Z1103 6),(R Z5056 u76 76),(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u8 Z2056 8),Z5738,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2861 u64 64),(R (R (R Z4072 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4429 u26 26) u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1513,Z5356,Z1513,Z1513⟩,⟨(R u109 Z2326 109),Z6870,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3176⟩,⟨⟨(R Z586 u16 16),Z4616,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u80 Z1663 80),Z5498,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3491⟩,⟨⟨(R Z962 u23 23),(R (R (R Z4986 u26 26) u76 76) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1890,Z5656,Z1890,Z1890⟩,Z2769,Z3764⟩,⟨⟨(R u87 Z1188 87),Z5220,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2078,Z5784,Z2078,Z2078⟩,(R u49 Z2902 49),(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4240,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1305 u90 90),Z5257,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2196,Z5822,Z2196,Z2196⟩,Z2989⟩,⟨⟨(R u8 Z305 8),(R (R Z4466 u26 26) u90 90),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u78 Z1559 78),(R (R Z5431 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2435,(R (R Z7271 u64 64) u128 128),Z2435,Z2435⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4704,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1775,(R (R Z5601 u26 26) u90 90),Z1775,Z1775⟩,⟨(R Z2650 u60 60),(R (R Z7711 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3601⟩,⟨⟨(R Z1010 u24 24),(R Z5011 u76 76),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1986,Z5689,Z1986,Z1986⟩,Z2790,Z3845⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4321,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1409,Z5279,Z1409,Z1409⟩,⟨(R u107 Z2238 107),Z5864,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u1 Z408 1),Z4514,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1599,Z5449,Z1599,Z1599⟩,⟨(R u113 Z2510 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3325⟩,⟨⟨(R Z776 u111 111),(R Z4933 u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1833,(R (R Z5620 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2681,(R (R Z7822 u64 64) u128 128),Z2681,Z2681⟩,Z3653⟩,⟨⟨(R Z1064 u23 23),(R Z5035 u76 76),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2043 u111 111),Z5721,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2827,Z3884⟩⟩,⟨⟨⟨Z139,Z4356,Z139,Z139⟩,⟨Z1467,(R (R Z5341 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6825 u24 24) u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u43 Z519 43),Z4572,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1617,Z5479,Z1617,Z1617⟩,⟨(R u49 Z2526 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩,⟨⟨(R Z908 u26 26),(R Z4960 u76 76),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1876,(R (R Z5639 u26 26) u90 90),Z1876,Z1876⟩,Z2734,Z3716⟩,⟨⟨(R u6 Z1115 6),Z5198,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z2060,Z5746,Z2060,Z2060⟩,(R (R Z2865 u24 24) u64 64),(R Z4084 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4436 u26 26) u90 90),Z194,Z194⟩,⟨Z1517,Z5365,Z1517,Z1517⟩,⟨(R u45 Z2330 45),(R (R Z7070 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z591 u16 16),Z4632,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5504,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3506⟩,⟨⟨Z970,(R Z4991 u76 76),Z970,Z970⟩,⟨(R u109 Z1918 109),Z5661,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2773,Z3771⟩,⟨⟨(R u87 Z1193 87),(R (R Z5237 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2086,Z5791,Z2086,Z2086⟩,(R u113 Z2928 113),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4264 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1362,Z5262,Z1362,Z1362⟩,⟨(R Z2204 u105 105),Z5837,(R Z2204 u105 105),(R Z2204 u105 105)⟩,(R u43 Z3016 43)⟩,⟨⟨Z341,Z4474,Z341,Z341⟩,⟨(R Z1567 u90 90),(R (R Z5435 u26 26) u90 90),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7414,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3252⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4731,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1781,(R (R Z5606 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u124 Z2663 124),(R (R Z7758 u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3614⟩,⟨⟨Z1019,(R Z5017 u76 76),Z1019,Z1019⟩,⟨(R Z1993 u70 70),Z5700,(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2801,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4325,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,Z5290,Z1413,Z1413⟩,⟨Z2242,(R (R Z6792 u64 64) u128 128),Z2242,Z2242⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4526,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1605,Z5455,Z1605,Z1605⟩,⟨(R u113 Z2514 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3372⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4941 u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1853,(R (R Z5625 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2693 49),(R (R Z7842 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3670⟩,⟨⟨(R u87 Z1071 87),(R Z5040 u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2048 u111 111),Z5728,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u87 Z2832 87),Z3926⟩⟩,⟨⟨⟨Z156,Z4368,Z156,Z156⟩,⟨Z1477,(R (R Z5345 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R (R Z6838 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z551 107),Z4584,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1626,Z5487,Z1626,Z1626⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩,⟨⟨(R Z931 u90 90),(R Z4965 u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1881,(R (R Z5645 u26 26) u90 90),Z1881,Z1881⟩,Z2748,Z3735⟩,⟨⟨(R Z1143 u88 88),(R (R Z5209 u26 26) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u8 Z2064 8),Z5764,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2872,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4444 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1523,Z5372,Z1523,Z1523⟩,⟨(R u45 Z2335 45),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3193⟩,⟨⟨(R u45 Z634 45),Z4648,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5588 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3525⟩,⟨⟨(R u87 Z981 87),(R Z4997 u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1931 109),Z5666,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2777,Z3800⟩,⟨⟨(R (R u87 Z1197 87) u88 88),(R (R Z5241 u26 26) u90 90),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2096,Z5798,Z2096,Z2096⟩,(R Z2942 u105 105),(R (R Z4204 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4218,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1278 u26 26),Z5247,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2101 u72 72),Z5806,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u8 (R u6 Z251 6) 8),(R (R Z4454 u26 26) u90 90),(R u8 (R u6 Z251 6) 8),(R u8 (R u6 Z251 6) 8)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5381,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7157 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4676,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1755,(R (R Z5593 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3581⟩,⟨⟨Z993,(R Z5003 u76 76),Z993,Z993⟩,⟨(R u6 Z1962 6),Z5678,(R u6 Z1962 6),(R u6 Z1962 6)⟩,Z2782,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4308,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1387,Z5269,Z1387,Z1387⟩,⟨(R u43 Z2222 43),Z5845,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z348 u72 72),Z4492,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1578,(R (R Z5441 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u49 Z2491 49),(R (R Z7429 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4925 u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u43 Z1793 43),(R (R Z5611 u26 26) u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u124 Z2669 124),(R (R Z7793 u64 64) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3619⟩,⟨⟨Z1031,(R Z5023 u76 76),Z1031,Z1031⟩,⟨(R Z2018 u47 47),Z5711,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u87 Z2817 87),Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4338,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5301,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u43 Z2249 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z463,Z4546,Z463,Z463⟩,⟨Z1610,Z5460,Z1610,Z1610⟩,⟨(R u113 Z2519 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4951 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,(R (R Z5631 u26 26) u90 90),Z1863,Z1863⟩,(R u113 Z2714 113),Z3683⟩,⟨⟨Z1093,(R Z5050 u76 76),Z1093,Z1093⟩,⟨(R u8 Z2053 8),Z5734,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2843,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z177,(R (R Z4426 u26 26) u90 90),Z177,Z177⟩,⟨Z1506,(R (R Z5351 u26 26) u90 90),Z1506,Z1506⟩,⟨(R u109 Z2316 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3153⟩,⟨⟨(R Z559 u76 76),Z4600,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5494,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3467⟩,⟨⟨(R Z958 u23 23),(R (R (R Z4983 u26 26) u76 76) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1887,Z5653,Z1887,Z1887⟩,Z2763,Z3761⟩,⟨⟨(R u87 Z1185 87),Z5216,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u8 Z2069 8),Z5772,(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R (R Z2890 u88 88) u128 128),(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1301 u90 90),Z5251,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2177 u41 41),Z5813,(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R u124 Z2983 124)⟩,⟨⟨(R (R u6 Z272 6) u14 14),(R (R Z4463 u26 26) u90 90),(R (R u6 Z272 6) u14 14),(R (R u6 Z272 6) u14 14)⟩,⟨(R u78 Z1553 78),Z5396,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2363 109),Z7195,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3211⟩,⟨⟨(R u109 Z663 109),Z4692,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,(R (R Z5598 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2628,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2628,Z2628⟩,Z3591⟩,⟨⟨Z1004,(R Z5007 u76 76),Z1004,Z1004⟩,⟨Z1975,Z5685,Z1975,Z1975⟩,Z2786,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4318 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,Z5276,Z1393,Z1393⟩,⟨(R u107 Z2228 107),Z5855,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u8 (R u6 Z366 6) 8),Z4508,(R u8 (R u6 Z366 6) 8),(R u8 (R u6 Z366 6) 8)⟩,⟨Z1585,Z5446,Z1585,Z1585⟩,⟨(R u113 Z2507 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3321⟩,⟨⟨(R u80 Z755 80),(R Z4929 u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u107 Z1827 107),(R (R Z5616 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2673,(R (R Z7814 u64 64) u128 128),Z2673,Z2673⟩,Z3635⟩,⟨⟨(R Z1040 u88 88),(R Z5031 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2025,Z5718,Z2025,Z2025⟩,Z2821,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4350,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 Z1457 124),Z5312,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6822 u24 24) u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u78 Z503 78),Z4560,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1614,Z5474,Z1614,Z1614⟩,⟨(R u49 Z2523 49),Z7599,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3412⟩,⟨⟨Z883,(R Z4957 u76 76),Z883,Z883⟩,⟨Z1870,(R (R Z5636 u26 26) u90 90),Z1870,Z1870⟩,(R u113 Z2725 113),Z3708⟩,⟨⟨(R u6 Z1105 6),(R (R Z5195 u26 26) u90 90),(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨Z2057,Z5739,Z2057,Z2057⟩,(R (R Z2862 u24 24) u64 64),(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4430 u26 26) u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1514,Z5362,Z1514,Z1514⟩,⟨(R u109 Z2327 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z587 u16 16),Z4620,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5499,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3496⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4987 u26 26) u76 76) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u45 Z1892 45),Z5657,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2770,Z3765⟩,⟨⟨(R u87 Z1189 87),Z5221,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2080,Z5785,Z2080,Z2080⟩,(R Z2916 u41 41),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4246,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1306,Z5258,Z1306,Z1306⟩,⟨Z2201,Z5828,Z2201,Z2201⟩,(R Z2997 u90 90)⟩,⟨⟨(R u8 Z309 8),(R (R Z4467 u26 26) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1560,(R (R Z5432 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2446,(R (R Z7282 u64 64) u128 128),Z2446,Z2446⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u78 Z703 78),Z4708,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1778,(R (R Z5602 u26 26) u90 90),Z1778,Z1778⟩,⟨(R Z2652 u60 60),(R (R Z7722 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3602⟩,⟨⟨(R Z1014 u24 24),(R Z5012 u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1990,Z5691,Z1990,Z1990⟩,Z2792,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1410,Z5281,Z1410,Z1410⟩,⟨(R u107 Z2239 107),(R (R Z6736 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u1 Z414 1),Z4516,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1600 87),Z5450,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2511 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3327⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4935 u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1837,(R (R Z5621 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3654⟩,⟨⟨(R Z1065 u23 23),(R Z5036 u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2044 u111 111),Z5723,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u87 Z2828 87),Z3885⟩⟩,⟨⟨⟨Z141,Z4364,Z141,Z141⟩,⟨Z1468,(R (R Z5342 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u45 Z2299 45),(R (R Z6826 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 Z521 43),Z4574,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1618 87),Z5480,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2527 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3436⟩,⟨⟨Z921,(R Z4961 u76 76),Z921,Z921⟩,⟨Z1877,(R (R Z5641 u26 26) u90 90),Z1877,Z1877⟩,Z2736,Z3719⟩,⟨⟨Z1128,Z5199,Z1128,Z1128⟩,⟨Z2061,Z5748,Z2061,Z2061⟩,(R (R Z2866 u24 24) u64 64),(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),(R (R Z4438 u26 26) u90 90),(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1518,Z5366,Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R (R Z7109 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5505,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3510⟩,⟨⟨Z971,(R Z4993 u76 76),Z971,Z971⟩,⟨(R u109 Z1924 109),Z5662,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2774,Z3773⟩,⟨⟨(R u87 Z1194 87),(R (R Z5238 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2087,Z5792,Z2087,Z2087⟩,(R u113 Z2930 113),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4272,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1371,Z5263,Z1371,Z1371⟩,⟨(R Z2206 u105 105),Z5838,(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u87 Z342 87),Z4480,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1572,(R (R Z5436 u26 26) u90 90),Z1572,Z1572⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7419,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3255⟩,⟨⟨(R u78 Z716 78),Z4732,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1782,(R (R Z5607 u26 26) u90 90),Z1782,Z1782⟩,⟨Z2664,Z7769,Z2664,Z2664⟩,Z3615⟩,⟨⟨Z1023,(R Z5019 u76 76),Z1023,Z1023⟩,⟨(R Z1994 u70 70),Z5701,(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2804,Z3873⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4326,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1418,Z5291,Z1418,Z1418⟩,⟨(R u43 Z2243 43),(R (R Z6794 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4528,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1606 87),Z5456,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2515 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4942 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z5626 u26 26) u90 90),Z1856,Z1856⟩,(R u49 Z2694 49),Z3671⟩,⟨⟨(R u87 Z1072 87),(R Z5041 u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2049,Z5730,Z2049,Z2049⟩,(R u87 Z2833 87),Z3966⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4421 u26 26) u90 90),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1489,(R (R Z5346 u26 26) u90 90),Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z554 107),Z4588,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5488,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2549 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨Z932,(R (R (R Z4979 u26 26) u76 76) u90 90),Z932,Z932⟩,⟨Z1882,(R (R Z5646 u26 26) u90 90),Z1882,Z1882⟩,Z2749,Z3756⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5210,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u8 Z2065 8),Z5766,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2878,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4446 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1528,Z5373,Z1528,Z1528⟩,⟨(R u45 Z2337 45),(R (R Z7144 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3202⟩,⟨⟨(R u45 Z638 45),Z4658,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1731,(R (R Z5589 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3553⟩,⟨⟨Z986,(R Z4998 u76 76),Z986,Z986⟩,⟨Z1939,Z5667,Z1939,Z1939⟩,Z2778,Z3820⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R (R Z5242 u26 26) u90 90),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2097 u72 72),Z5800,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2946,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1292,Z5248,Z1292,Z1292⟩,⟨Z2155,Z5807,Z2155,Z2155⟩,(R u124 Z2973 124)⟩,⟨⟨(R u6 Z257 6),(R (R Z4456 u26 26) u90 90),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1547,Z5389,Z1547,Z1547⟩,⟨(R u109 Z2360 109),Z7159,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u109 Z657 109),Z4680,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,(R (R Z5594 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3583⟩,⟨⟨Z997,(R Z5004 u76 76),Z997,Z997⟩,⟨Z1964,Z5679,Z1964,Z1964⟩,Z2783,Z3828⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4310,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨(R u43 Z2223 43),Z5848,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u8 (R u6 Z354 6) 8),Z4496,(R u8 (R u6 Z354 6) 8),(R u8 (R u6 Z354 6) 8)⟩,⟨Z1579,(R (R Z5442 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u49 Z2496 49),(R (R Z7430 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4926 u76 76),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u107 Z1815 107),(R (R Z5612 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2670,(R (R Z7802 u64 64) u128 128),Z2670,Z2670⟩,Z3620⟩,⟨⟨(R Z1036 u88 88),(R Z5027 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2020 u47 47),Z5713,(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2818,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4340,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1444,Z5305,Z1444,Z1444⟩,⟨(R u43 Z2251 43),(R (R Z6819 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨Z474,Z4548,Z474,Z474⟩,⟨Z1611,Z5462,Z1611,Z1611⟩,⟨(R u113 Z2520 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4953 u26 26) u76 76) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1864,(R (R Z5632 u26 26) u90 90),Z1864,Z1864⟩,(R u113 Z2718 113),Z3684⟩,⟨⟨Z1095,(R Z5052 u76 76),Z1095,Z1095⟩,⟨Z2054,Z5736,Z2054,Z2054⟩,Z2846,(R Z4064 u76 76)⟩⟩,⟨⟨⟨Z183,(R (R Z4427 u26 26) u90 90),Z183,Z183⟩,⟨Z1507,Z5352,Z1507,Z1507⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3158⟩,⟨⟨Z573,Z4604,Z573,Z573⟩,⟨(R u80 Z1654 80),Z5495,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2554 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3488⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4984 u26 26) u76 76) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1888,Z5654,Z1888,Z1888⟩,Z2764,Z3762⟩,⟨⟨(R u87 Z1186 87),Z5217,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,Z5773,Z2076,Z2076⟩,(R (R Z2891 u88 88) u128 128),(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4234,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1302 u90 90),Z5252,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2178 u41 41),Z5816,(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R u124 Z2984 124)⟩,⟨⟨Z300,(R (R Z4464 u26 26) u90 90),Z300,Z300⟩,⟨Z1554,Z5398,Z1554,Z1554⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7215 u24 24) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u109 Z664 109),Z4696,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,(R (R Z5599 u26 26) u90 90),Z1772,Z1772⟩,⟨Z2640,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2640,Z2640⟩,Z3595⟩,⟨⟨Z1005,(R Z5008 u76 76),Z1005,Z1005⟩,⟨Z1981,Z5686,Z1981,Z1981⟩,Z2787,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4319 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1407,Z5277,Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z5859,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4510,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1588,Z5447,Z1588,Z1588⟩,⟨(R u113 Z2508 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3322⟩,⟨⟨(R u80 Z756 80),(R Z4930 u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u107 Z1828 107),(R (R Z5617 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2674 124),(R (R Z7816 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3639⟩,⟨⟨(R Z1041 u88 88),(R Z5032 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2028,Z5719,Z2028,Z2028⟩,(R u87 Z2822 87),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5314 u26 26) u90 90),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2273 107),(R (R Z6823 u24 24) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4562,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u87 Z1615 87),Z5475,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2524 49),Z7601,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩,⟨⟨Z906,(R Z4958 u76 76),Z906,Z906⟩,⟨Z1874,(R (R Z5637 u26 26) u90 90),Z1874,Z1874⟩,(R u113 Z2726 113),Z3712⟩,⟨⟨(R u6 Z1112 6),Z5196,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u8 Z2058 8),Z5742,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2863 u24 24),(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4431 u26 26) u90 90),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1515,Z5363,Z1515,Z1515⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z6880 u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z588 u16 16),Z4624,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1678,Z5501,Z1678,Z1678⟩,⟨(R u113 Z2558 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩,⟨⟨(R u87 Z968 87),(R (R (R Z4989 u26 26) u76 76) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u45 Z1905 45),Z5658,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2771,Z3767⟩,⟨⟨(R u87 Z1190 87),(R (R Z5235 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,Z5788,Z2081,Z2081⟩,(R u113 Z2921 113),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨(R Z2202 u105 105),Z5830,(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z2999⟩,⟨⟨(R Z326 u23 23),(R (R Z4468 u26 26) u90 90),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u78 Z1561 78),(R (R Z5433 u26 26) u90 90),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7399 u24 24) u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4716,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1779,(R (R Z5603 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u124 Z2659 124),(R (R Z7732 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3603⟩,⟨⟨(R Z1015 u24 24),(R Z5013 u76 76),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1991 u70 70),Z5692,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2793,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4323,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1411,Z5283,Z1411,Z1411⟩,⟨(R u107 Z2240 107),Z6740,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z434 65),Z4520,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1602,Z5452,Z1602,Z1602⟩,⟨(R u113 Z2512 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4936 u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1849,(R (R Z5623 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2688 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3658⟩,⟨⟨Z1067,(R Z5037 u76 76),Z1067,Z1067⟩,⟨(R Z2046 u111 111),Z5724,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2830,Z3886⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4365,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1469,(R (R Z5343 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u45 Z2300 45),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 Z522 43),Z4576,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1621,Z5481,Z1621,Z1621⟩,⟨(R u49 Z2530 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3437⟩,⟨⟨Z922,(R Z4962 u76 76),Z922,Z922⟩,⟨Z1878,(R (R Z5642 u26 26) u90 90),Z1878,Z1878⟩,Z2738,Z3722⟩,⟨⟨Z1139,Z5202,Z1139,Z1139⟩,⟨(R u8 Z2062 8),Z5749,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2867,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),(R (R Z4440 u26 26) u90 90),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1519,Z5367,Z1519,Z1519⟩,⟨(R u45 Z2332 45),(R (R Z7110 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u45 Z631 45),Z4644,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5508,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7670 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3517⟩,⟨⟨(R u87 Z979 87),(R Z4994 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1925 109),Z5664,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2775,Z3774⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R (R Z5239 u26 26) u90 90),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2089,Z5794,Z2089,Z2089⟩,(R u113 Z2934 113),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4280,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,Z5264,Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z5839,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u87 Z343 87),Z4484,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1573,(R (R Z5437 u26 26) u90 90),Z1573,Z1573⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7424 u24 24) u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4921 u76 76),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1784,(R (R Z5608 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u124 Z2665 124),(R (R Z7775 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3616⟩,⟨⟨Z1025,(R Z5020 u76 76),Z1025,Z1025⟩,⟨(R Z1995 u70 70),Z5707,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R Z2810 u23 23),Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4327,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1419,Z5292,Z1419,Z1419⟩,⟨(R u43 Z2244 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4532,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1607 87),Z5457,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2516 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4944 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R (R Z5627 u26 26) u90 90),Z1858,Z1858⟩,(R u113 Z2708 113),Z3672⟩,⟨⟨Z1076,(R Z5045 u76 76),Z1076,Z1076⟩,⟨Z2050,Z5731,Z2050,Z2050⟩,Z2834,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4422 u26 26) u90 90),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1490,(R (R Z5347 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u45 Z2311 45),Z6851,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z556 107),Z4592,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5490,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3463⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4980 u26 26) u76 76) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1884,(R (R Z5648 u26 26) u90 90),Z1884,Z1884⟩,Z2750,Z3758⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5211,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2066,Z5767,Z2066,Z2066⟩,(R Z2887 u128 128),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4448 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1534,Z5375,Z1534,Z1534⟩,⟨(R u109 Z2356 109),Z7146,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3204⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4660,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1742,(R (R Z5590 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩,⟨⟨Z989,(R Z5000 u76 76),Z989,Z989⟩,⟨Z1943,Z5670,Z1943,Z1943⟩,Z2779,Z3821⟩,⟨⟨(R (R u87 Z1199 87) u88 88),(R (R Z5243 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2098 u72 72),Z5802,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2952,Z4208⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30051 ok30051)
