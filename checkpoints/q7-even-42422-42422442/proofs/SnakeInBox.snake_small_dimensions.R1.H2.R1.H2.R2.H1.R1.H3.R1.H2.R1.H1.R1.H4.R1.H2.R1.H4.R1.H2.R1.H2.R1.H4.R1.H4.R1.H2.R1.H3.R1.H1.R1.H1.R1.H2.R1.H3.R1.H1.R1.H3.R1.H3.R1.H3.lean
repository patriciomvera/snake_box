import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s34709 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 1044936280565940274) (lf 90117)) (node (lf 1946378259) (lf 6863008534118911098904) (lf 1946378259) (lf 1946378259)) (node (lf 1144019871287689398) (lf 7527136372163099492404) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1585320401457315920) (lf 1004410481794383934) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432583) (lf 100066497314844) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144912192639614982) (lf 837769590141796380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 7527172407557188288576) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925323) (lf 7674701293364533772296) (lf 1925323) (lf 1925323))) (node (node (lf 7600770206283894702214) (lf 900827140743299136) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879678096) (lf 6863008537417445982238) (lf 11879678096) (lf 11879678096)) (node (lf 8191291231262545068174) (lf 950356287794053132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523833459) (lf 1044923084413141012) (lf 8523833459) (lf 8523833459))) (node (node (lf 46732801187861) (lf 9371756716550672252944) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 112162266251316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 950357388916310052) (lf 2023641) (lf 2023641)) (node (lf 3227941) (lf 107762877890628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399822) (lf 918817894920978456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953460897) (lf 1144013269855305780) (lf 12953460897) (lf 12953460897)) (node (lf 1990891) (lf 6493884492663606050824) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 864780749256523806) (lf 9597722763) (lf 9597722763)) (node (lf 7046832137) (lf 1144016568389681180) (lf 7046832137) (lf 7046832137)) (node (lf 8560262138234951729288) (lf 7600977402648716738632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503584176538450182222) (lf 882793497290637324) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10035389090457605750796) (lf 1144030866671910996) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 7527172388865490616350) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395921) (lf 950352989393338382) (lf 53331750395921) (lf 53331750395921)) (node (lf 17047486656) (lf 801730904363253796) (lf 17047486656) (lf 17047486656))) (node (node (lf 954862087049461892) (lf 8265069165716397735952) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341803) (lf 109963645616186) (lf 4228341803) (lf 4228341803)) (node (lf 5973385241) (lf 950363986120392742) (lf 5973385241) (lf 5973385241)) (node (lf 3359031) (lf 8781415881189735350308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954585) (lf 86869471903772) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 918834387595395126) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876165) (lf 936836692550746120) (lf 1876165) (lf 1876165))) (node (node (lf 42333143932933) (lf 12214362166) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288703019) (lf 1144026463994478620) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 950337595827666952) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317119488048) (lf 828759097855049740) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 97317584773261) (lf 819734300642738192) (lf 97317584773261) (lf 97317584773261)) (node (lf 101716973740197) (lf 105564659515436) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229322191048) (lf 122607895740436) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293453) (lf 792727003643379754) (lf 3293453) (lf 3293453))) (node (node (lf 10671546503) (lf 1008889885857382424) (lf 10671546503) (lf 10671546503)) (node (lf 3959857197) (lf 116561655005256) (lf 3959857197) (lf 3959857197)) (node (lf 761883) (lf 950373881993625642) (lf 761883) (lf 761883)) (node (lf 3522881) (lf 8781695104366632828964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 107212047613968) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 13690830876) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 7527172404258653405242) (lf 15503843527) (lf 15503843527)) (node (lf 8121032807) (lf 7231889363602151653384) (lf 8121032807) (lf 8121032807))) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611185293) (lf 100066161770526) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 950367282642059272) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1071944681774759950) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 9371720687753653223440) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091763) (lf 9371765739143089799212) (lf 105015777091763) (lf 105015777091763)) (node (lf 972894631594852500) (lf 116011228725310) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3408153) (lf 96767761612848) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462601) (lf 9371720692151699734552) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956087) (lf 15033368672) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 122607895986226) (lf 6241820749) (lf 6241820749)) (node (lf 3457357) (lf 8781442906086034505770) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 114361558270032) (lf 77978150488493595035746308)) (node (lf 10671579283) (lf 8264979098121896673304) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 864790092555223092) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 1071972722542493758) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 107215269134364) (lf 110510650499205) (lf 110510650499205)) (node (lf 126455045701766) (lf 927841584031383580) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035269) (lf 900825486644019264) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 720654015100207116) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394254614662) (lf 927847087293972544) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 32439284441139) (lf 8264961087021922041886) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712209) (lf 122607895674892) (lf 1712209) (lf 1712209)) (node (lf 13946306040905086091322) (lf 828752501322055700) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 83418980840616371656237060) (lf 8264961079325340647440) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106115288719541) (lf 12080578612) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728663) (lf 1004407181514620964) (lf 1728663) (lf 1728663)) (node (lf 3227943) (lf 1071984265401319528) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 88521357582479) (lf 9371954879332323426328) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 837769594302578742) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 6493893499862860808200) (lf 1990819) (lf 1990819))) (node (node (lf 10403045515) (lf 900814488306286627) (lf 10403045515) (lf 10403045515)) (node (lf 10994736881380184383522) (lf 1008911876090232860) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302231115) (lf 8265069196502723313736) (lf 5302231115) (lf 5302231115)) (node (lf 139654017663206) (lf 6272631652368769122316) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 88520417992845) (lf 83572547584016) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929043885775664726162) (lf 8265060166213724373022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 122607895691278) (lf 5436416017) (lf 5436416017)) (node (lf 3252619) (lf 936838893184614436) (lf 3252619) (lf 3252619))) (node (node (lf 2080579607) (lf 1143993478646005776) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124557991190806554) (lf 123157785346106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901705) (lf 1044951123167608870) (lf 8120901705) (lf 8120901705)) (node (lf 3391803) (lf 8560081973902582349860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3244411) (lf 13221601413) (lf 13221601413)) (node (lf 106113677861009) (lf 819749693805658140) (lf 106113677861009) (lf 106113677861009)) (node (lf 7822338331541218279556) (lf 8265096208204882935862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 6493992579054663139336) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098442) (lf 12885426211) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288703013) (lf 1144030862041055260) (lf 3288703013) (lf 3288703013)) (node (lf 12248998395249496195084) (lf 950349690455752712) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577880243) (lf 8560081960708442816524) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817673) (lf 79172890492944) (lf 114909770817673) (lf 114909770817673)) (node (lf 828761849185206420) (lf 116559775957036) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 696403) (lf 1044951121959649300) (lf 696403) (lf 696403)) (node (lf 3293455) (lf 882798996190953514) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 4362510365) (lf 113263388508236) (lf 4362510365) (lf 4362510365)) (node (lf 614427) (lf 950357389721616432) (lf 614427) (lf 614427)) (node (lf 3260741) (lf 7674638259462424887334) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 983068) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 9371846811632964010042) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 7010555456314998652936) (lf 8121032777) (lf 8121032777))) (node (node (lf 43432789794823) (lf 17047249022) (lf 43432789794823) (lf 43432789794823)) (node (lf 3288702993) (lf 112160789856286) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 1004417075240370184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880247) (lf 828759097989267470) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 105562780467216) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 7600959372857044434988) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 122609506451536) (lf 729159) (lf 729159)) (node (lf 3522841) (lf 1044932980823097394) (lf 3522841) (lf 3522841))) (node (node (lf 119309428007061) (lf 105563317338136) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823216705567) (lf 7084369478396991160372) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 950373882530496562) (lf 778319) (lf 778319)) (node (lf 3490127) (lf 7674728333653995716650) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 12550627467) (lf 7527136356769936703512) (lf 12550627467) (lf 12550627467)) (node (lf 106115691389089) (lf 900818889574252596) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925349) (lf 1044951125986181200) (lf 1925349) (lf 1925349))) (node (node (lf 900799099506311300) (lf 123156241842204) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2617548809) (lf 1144014369366392860) (lf 2617548809) (lf 2617548809)) (node (lf 128106595131529) (lf 918839885153534016) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876141) (lf 6272559594774731063308) (lf 1876141) (lf 1876141))) (node (node (lf 44531361898509) (lf 1008911880586788928) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 8264979101420431556638) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523155985) (lf 1044951121422778380) (lf 44535523155985) (lf 44535523155985)) (node (lf 14093884496544365527102) (lf 828759098391920660) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99516071190661) (lf 837748703581650960) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992472) (lf 109963377180726) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2023623) (lf 1071972720797663268) (lf 2023623) (lf 2023623)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 105014032031887) (lf 810734797835190300) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 7600923349557583544374) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 828743704423596040) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 1144008871808172067) (lf 13624500363) (lf 13624500363)) (node (lf 129205167038635) (lf 954873077803057180) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214411) (lf 8265096220299510841420) (lf 13893214411) (lf 13893214411)) (node (lf 7449944145) (lf 8560027917512914272268) (lf 7449944145) (lf 7449944145))) (node (node (lf 97316511015049) (lf 7822104113566684741648) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557187621) (lf 8265096195010743402526) (lf 3557187621) (lf 3557187621)) (node (lf 114912858316945) (lf 950349691261059092) (lf 114912858316945) (lf 114912858316945)) (node (lf 3318163) (lf 765703206855852070) (lf 3318163) (lf 3318163))) (node (node (lf 2080563207) (lf 810731499300290584) (lf 2080563207) (lf 2080563207)) (node (lf 104466155454634) (lf 112163071557696) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564368585) (lf 950356289807319082) (lf 14564368585) (lf 14564368585)) (node (lf 3309885) (lf 801730901410463780) (lf 3309885) (lf 3309885)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 864779649745617040) (lf 1008900880973791260) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 1144014369366933558) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 13423108168) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292645) (lf 94568603549726) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432139) (lf 950352988990685192) (lf 14027432139) (lf 14027432139)) (node (lf 66528305913909) (lf 1044936278015803404) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674566190327676371080) (lf 6862900443329807499280) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101167217803412) (lf 6862999537914772619308) (lf 101167217803412) (lf 101167217803412)) (node (lf 1990867) (lf 122606553661476) (lf 1990867) (lf 1990867)) (node (lf 3457297) (lf 93469226729514) (lf 3457297) (lf 3457297))) (node (node (lf 10330573011789929414664) (lf 711652312061558808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1423172670513905708) (lf 139651667968076) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1826971) (lf 1004407182319927344) (lf 1826971) (lf 1826971)) (node (lf 3408201) (lf 1044936279760633894) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 864790088797028380) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 9371864826031473524794) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 828760197098258440) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365067) (lf 864791194952532022) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288702993) (lf 10604183582) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 950340894631034892) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144050111280365750) (lf 8560226076996030562318) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12013756563) (lf 116557896908816) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 8265096202707324796972) (lf 135802102669479) (lf 135802102669479)) (node (lf 679959) (lf 130856850292846) (lf 679959) (lf 679959)) (node (lf 3522845) (lf 114361558630480) (lf 3522845) (lf 3522845))) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691405471) (lf 7084387492795500675124) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827023) (lf 122608298688574) (lf 1827023) (lf 1827023)) (node (lf 3473749) (lf 855785096081817648) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 1335431) (lf 1335431)) (node (lf 1302559) (lf 7822320290746845429784) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 927840487338524724) (lf 12953575585) (lf 12953575585)) (node (lf 1925351) (lf 130856044626030) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 774706000279396382) (lf 1006739467) (lf 1006739467)) (node (lf 7046750217) (lf 927843783054671900) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906121) (lf 9371873836529263165504) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735147) (lf 747685508469276684) (lf 8523735147) (lf 8523735147))) (node (node (lf 26939175837705) (lf 1144021520621748288) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602945179827) (lf 7600923336363444011038) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465169) (lf 950340894765252622) (lf 5436465169) (lf 5436465169)) (node (lf 1148553160883421374) (lf 8560226080294565445652) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 810731505810817156) (lf 7600923328666862616592) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532897432) (lf 123157516910646) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777753) (lf 1004399485067329574) (lf 1777753) (lf 1777753)) (node (lf 3227955) (lf 6494019616045590200356) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 900806791724777500) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115943859833552900) (lf 9371810780636921724982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 765699906710355976) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 12080144436) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633913990596238000266) (lf 927853678659469340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246155) (lf 1008922872817385556) (lf 15772246155) (lf 15772246155)) (node (lf 202317522337872) (lf 7231889365801174908940) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 114910844559503) (lf 711647907975233552) (lf 114910844559503) (lf 114910844559503)) (node (lf 3557072917) (lf 1144001175227400222) (lf 3557072917) (lf 3557072917)) (node (lf 123709085556937) (lf 950352989795991572) (lf 123709085556937) (lf 123709085556937)) (node (lf 3547567) (lf 936839992696242214) (lf 3547567) (lf 3547567))) (node (node (lf 10268893319) (lf 900803493189877784) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 12885884992) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 122607895920682) (lf 14564270233) (lf 14564270233)) (node (lf 3408193) (lf 1071957877390688292) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 1008911880453030032) (lf 12214255644) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217785703672605851654) (lf 7822284280641524072506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 14228676692) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234469) (lf 8264916051025648255006) (lf 11611234469) (lf 11611234469)) (node (lf 114912724033677) (lf 116010825875464) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 765699907113009166) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 6641602564839673528336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 9371756731943835041836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632900) (lf 122607358967856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227925) (lf 882802294725836848) (lf 3227925) (lf 3227925))) (node (node (lf 84122774184073) (lf 6862963498122637312024) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244535) (lf 139651802185806) (lf 35738356244535) (lf 35738356244535)) (node (lf 122059885199514) (lf 1044957720908464176) (lf 122059885199514) (lf 122059885199514)) (node (lf 3342667) (lf 7010555475006696325162) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1677860873) (lf 94568939094044) (lf 1677860873) (lf 1677860873)) (node (lf 1026915284114751620) (lf 954862082686615580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 8265096210403906191418) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960523) (lf 936849886690279432) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124972175) (lf 864793393975787578) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477585) (lf 7084360459103108497438) (lf 4362477585) (lf 4362477585)) (node (lf 113813078204559) (lf 1004392886252634124) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693419988264583256) (lf 792721505279934484) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004497941) (lf 6715425569931664982032) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038938879508502) (lf 950352990869733412) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3473695) (lf 936853186835775550) (lf 3473695) (lf 3473695))) (node (node (lf 7969822190145161576584) (lf 7084360455804573614104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551866551) (lf 8264979113515059462196) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 127558315606120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490135) (lf 7674728336952530599984) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 101167016083506) (lf 90119)) (node (lf 1946378251) (lf 8264961083723387158552) (lf 1946378251) (lf 1946378251)) (node (lf 1144019871287689374) (lf 7600923348458071916596) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101272225) (lf 950373883335802942) (lf 15101272225) (lf 15101272225))) (node (node (lf 110510650499207) (lf 107214597963804) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875298439) (lf 864791188308672540) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614601) (lf 7600959383852160712768) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925291) (lf 7674728314962298044424) (lf 1925291) (lf 1925291))) (node (node (lf 927820697673220230) (lf 918839888039215168) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12886352016) (lf 7379517371482252951582) (lf 12886352016) (lf 12886352016)) (node (lf 8781650092566125297806) (lf 1004399483322499084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523833451) (lf 1071944682177413140) (lf 8523833451) (lf 8523833451))) (node (node (lf 83417800140907063963435012) (lf 6863008529720864587792) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076626847213796245654) (lf 113261777895476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 116010826104868) (lf 1777815) (lf 1777815)) (node (lf 3260709) (lf 1044949473497514064) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777367054) (lf 8265096191712208519192) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869299194036617376) (lf 7084387493895012302902) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925315) (lf 828739306377019400) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 11544059948) (lf 10403029131) (lf 10403029131)) (node (lf 1333122667527847944) (lf 918839882200645660) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 8560262142083443769480) (lf 7822338331533634011208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773485263) (lf 936836692819181580) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035389090457605750792) (lf 1144037463741677664) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 8265042151815214858270) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 1004399483456716814) (lf 5436448785) (lf 5436448785)) (node (lf 3162371) (lf 101166076919844) (lf 3162371) (lf 3162371))) (node (node (lf 954862087250813060) (lf 927820696129224720) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8254906427) (lf 112162668904506) (lf 8254906427) (lf 8254906427)) (node (lf 6510288969) (lf 1004407181648838694) (lf 6510288969) (lf 6510288969)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910161) (lf 1144001175226662940) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377247941) (lf 9371864823832450269238) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876133) (lf 1044923083607834632) (lf 1876133) (lf 1876133))) (node (node (lf 42334217805837) (lf 13087719478) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 1008919572671741980) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 1004380791356112904) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 7010555458514021908492) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817677) (lf 837748699420655632) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716973740181) (lf 109962706092076) (lf 101716973740181) (lf 101716973740181)) (node (lf 941365585509941392) (lf 950363984912433172) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326221) (lf 801734202898137130) (lf 3326221) (lf 3326221))) (node (node (lf 12282224791) (lf 83570937004056) (lf 12282224791) (lf 12282224791)) (node (lf 3959857181) (lf 123158724870216) (lf 3959857181) (lf 3959857181)) (node (lf 680011) (lf 1044951123436044330) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 6494019617145101828134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 774698303698001936) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 13825064988) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 7600959380553625829434) (lf 13893165191) (lf 13893165191)) (node (lf 8121032777) (lf 7674611221371986198536) (lf 8121032777) (lf 8121032777))) (node (node (lf 1171471) (lf 1335416) (lf 1171471) (lf 1171471)) (node (lf 792728653582860428) (lf 102265185058846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028331806735) (lf 936823494854443016) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523800691) (lf 8560027918612425900046) (lf 8523800691) (lf 8523800691))) (node (node (lf 3422740499) (lf 98965710602256) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 8264979109117012951084) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761551708308) (lf 122608298491966) (lf 118761551708308) (lf 118761551708308)) (node (lf 3424537) (lf 101167016443954) (lf 3424537) (lf 3424537))) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 139653010145376) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 950363986925699122) (lf 6241820701) (lf 6241820701)) (node (lf 3359055) (lf 792727000690589738) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 8560226106682844512324) (lf 1106053)) (node (lf 10671579275) (lf 837753101628162072) (lf 10671579275) (lf 10671579275)) (node (lf 4362592305) (lf 9371810779537410097204) (lf 4362592305) (lf 4362592305)) (node (lf 942183) (lf 1071979319612260414) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 109964249595932) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 954863182198259740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 7600977398250670227520) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925325) (lf 6493893502061884063756) (lf 1925325) (lf 1925325))) (node (node (lf 1187857) (lf 927847081589628992) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 819742001653530654) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523156041) (lf 950363984375562252) (lf 44535523156041) (lf 44535523156041)) (node (lf 2089087) (lf 8560027921910960783380) (lf 2089087) (lf 2089087))) (node (node (lf 99516071190675) (lf 819734305072136208) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 139650057355316) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827015) (lf 950373881590972452) (lf 1827015) (lf 1827015)) (node (lf 3260711) (lf 127554087190632) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 105014166282391) (lf 1143997876692516888) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630403) (lf 9371783759039157452854) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 828740405888663560) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 918828887084204067) (lf 11476787339) (lf 11476787339)) (node (lf 10994736873683535806474) (lf 1144019866924613660) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7181279307) (lf 1008916275747618888) (lf 7181279307) (lf 7181279307)) (node (lf 131407344877774) (lf 6493992581253686394892) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 97316511015053) (lf 6715299469142098378768) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061900174174208146) (lf 918821193455861790) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223377) (lf 1044957718626762766) (lf 6510223377) (lf 6510223377)) (node (lf 3260675) (lf 1044925284241702948) (lf 3260675) (lf 3260675))) (node (node (lf 1677910023) (lf 711652306021744664) (lf 1677910023) (lf 1677910023)) (node (lf 105015911276715) (lf 12483231802) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 1044957720237375526) (lf 5973286937) (lf 5973286937)) (node (lf 3178813) (lf 8781442902787499622436) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074183301) (lf 3277179) (lf 11074183301) (lf 11074183301)) (node (lf 123705863905425) (lf 900814488306286620) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412634141899923931268) (lf 9371900852629469298742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 828752500516749320) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 12886237248) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 123153356161052) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249052440094493458444) (lf 1004392885984198664) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 135256239390898) (lf 8781442889593360089100) (lf 135256239390898) (lf 135256239390898))) (node (node (lf 114910844559497) (lf 1143993478645252112) (lf 114910844559497) (lf 114910844559497)) (node (lf 101167217918116) (lf 123156845821996) (lf 101167217918116) (lf 101167217918116)) (node (lf 679955) (lf 1071972719723921428) (lf 679955) (lf 679955)) (node (lf 3375377) (lf 936842191719497770) (lf 3375377) (lf 3375377))) (node (node (lf 1261021641035644936) (lf 6862900447727854010392) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362444829) (lf 116561923440716) (lf 4362444829) (lf 4362444829)) (node (lf 1007643) (lf 116010826203184) (lf 1007643) (lf 1007643)) (node (lf 3293509) (lf 8560081975002093977638) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 17046683676) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 7600977394952135344186) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 7231916385199915925512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961376916589078724614) (lf 878307492533633076) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 401453) (lf 113260301500446) (lf 401453) (lf 401453)) (node (lf 100949364644900102929465358) (lf 1044951121154342920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783975) (lf 7231916388498450808846) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 109960827043856) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 7822320301741961707564) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 127557510103144) (lf 974937) (lf 974937)) (node (lf 3375389) (lf 1071954578587369522) (lf 3375389) (lf 3375389))) (node (node (lf 101715631349897) (lf 109961363914776) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216672799) (lf 8264961099116549947444) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 1044951123972915250) (lf 1040479) (lf 1040479)) (node (lf 3539279) (lf 8560172049193664806954) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 837756402512576650) (lf 7600923333064909127704) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575609) (lf 9371846808334429126708) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 1071972723750453328) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 123151745310748) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046750245) (lf 864793387331960860) (lf 7046750245) (lf 7046750245)) (node (lf 128107668971721) (lf 9371864829330008408128) (lf 128107668971721) (lf 128107668971721)) (node (lf 1679533) (lf 6493920523659648335884) (lf 1679533) (lf 1679533))) (node (node (lf 26939175854089) (lf 1008911876090257472) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 837756400163045406) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465225) (lf 1071972719187050508) (lf 5436465225) (lf 5436465225)) (node (lf 14093884494345342271550) (lf 801722105317441556) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117108257235077) (lf 9371783738148436525072) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532897460) (lf 112162400469046) (lf 105565532897460) (lf 105565532897460)) (node (lf 1630359) (lf 1071979317867429924) (lf 1630359) (lf 1630359)) (node (lf 3260715) (lf 7010510435711887654948) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 819741997224149020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55531042086981) (lf 7822284278442500816950) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 7674512142180183867400) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 1144008874291871788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837764100167843978) (lf 1008916274136809500) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980235) (lf 1008918474770874444) (lf 13758980235) (lf 13758980235)) (node (lf 7449944113) (lf 828753600296828940) (lf 7449944113) (lf 7449944113))) (node (node (lf 114908697059465) (lf 8264825971336519286800) (lf 114908697059465) (lf 114908697059465)) (node (lf 3557187605) (lf 954849990474891294) (lf 3557187605) (lf 3557187605)) (node (lf 123709085573321) (lf 1004392886789505044) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326211) (lf 792724804620124198) (lf 3326211) (lf 3326211))) (node (node (lf 3691241495) (lf 819738698689249304) (lf 3691241495) (lf 3691241495)) (node (lf 104466155454618) (lf 113262583201856) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564368537) (lf 1004399485335765034) (lf 14564368537) (lf 14564368537)) (node (lf 3244351) (lf 855785095276511268) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 1008894837821472912) (lf 94566053412892) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302198343) (lf 7379562422871689527354) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 6494001586253917896712) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 13423370312) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 6641602572536254922782) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980293) (lf 950356287525617672) (lf 13758980293) (lf 13758980293)) (node (lf 13724918087124272316468) (lf 7674728317161321299980) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7674638247921714299016) (lf 711647914015047696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1499191) (lf 7084360466799689891884) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 122606687879206) (lf 1728659) (lf 1728659)) (node (lf 3522833) (lf 801737501433020464) (lf 3522833) (lf 3522833))) (node (node (lf 1261056275853262856) (lf 9371657641756916432920) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1423169371576303644) (lf 116562057658446) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1728715) (lf 950367285326413872) (lf 1728715) (lf 1728715)) (node (lf 3424585) (lf 8560145025396877279270) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899020807) (lf 900827138058944536) (lf 4899020807) (lf 4899020807)) (node (lf 125906229502117) (lf 900818886352863260) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 8265069188806141919290) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638249672) (lf 7674647250169005228040) (lf 15638249672) (lf 15638249672))) (node (node (lf 113809185431691) (lf 878307492667850806) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477585) (lf 139648580960286) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967751) (lf 116009215295500) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528440393833) (lf 738678309751390228) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1008900882584829996) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 14161281140) (lf 974919) (lf 974919)) (node (lf 3359007) (lf 127555698163816) (lf 3359007) (lf 3359007))) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691372703) (lf 7379535397975390371892) (lf 106115691372703) (lf 106115691372703)) (node (lf 2089183) (lf 116011631575108) (lf 2089183) (lf 2089183)) (node (lf 3539285) (lf 936849889374634032) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 34636696838159) (lf 8265042148516679974936) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115288670369) (lf 8265096207105371308084) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990887) (lf 5239505895649074839560) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 774706001822973982) (lf 2885787659) (lf 2885787659)) (node (lf 3288637449) (lf 954865381221548060) (lf 3288637449) (lf 3288637449)) (node (lf 8560262142083443769540) (lf 8265096213702441074752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735143) (lf 765699906978791436) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361882121) (lf 918844288233209928) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816485367955) (lf 7822284265248361283614) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395977) (lf 122606285078542) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089185) (lf 747687708834709540) (lf 2089185) (lf 2089185))) (node (node (lf 954846693886673028) (lf 8265006115321614434320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532881048) (lf 12214796342) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 950357389050527782) (lf 6510288981) (lf 6510288981)) (node (lf 3277107) (lf 828755800930730020) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 918821190502694940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 900819989085880374) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908965) (lf 792721504474628104) (lf 1908965) (lf 1908965))) (node (node (lf 15944059559941) (lf 13087703092) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053944578863022218) (lf 954875276826345500) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 9371954912317672259668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317522337840) (lf 7674611223571009454092) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 88520417976457) (lf 774698303697944592) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852171301) (lf 98967589650476) (lf 7852171301) (lf 7852171301)) (node (lf 114912724066449) (lf 950356288330924052) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 1044926383753330726) (lf 3178765) (lf 3178765))) (node (node (lf 12282175639) (lf 918817891967795224) (lf 12282175639) (lf 12282175639)) (node (lf 4362559541) (lf 139650862661696) (lf 4362559541) (lf 4362559541)) (node (lf 1008925627771322520) (lf 950363986388828202) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3440961) (lf 101166076559396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 303139) (lf 12482723868) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 8265006138411358617658) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 15033172003) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11611234445) (lf 774706005379743774) (lf 11611234445) (lf 11611234445)) (node (lf 14027432077) (lf 122607895642120) (lf 14027432077) (lf 14027432077)) (node (lf 8121147507) (lf 792721504877281294) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 6715389541134645952528) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 6863008545114027376684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762089264516544363790356) (lf 116010423418930) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3277077) (lf 936845490254381104) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462613) (lf 7822194189957278826520) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244511) (lf 123159530176596) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 1071979318672736304) (lf 6510321749) (lf 6510321749)) (node (lf 3375437) (lf 7231916403891613597738) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40133852274697) (lf 1335324) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026919682161262724) (lf 1008905279020367900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455614661) (lf 1008908579166224442) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960491) (lf 1044936277747367944) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 927843788759089210) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751766673) (lf 8264952079822667284510) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717199) (lf 950350790235832332) (lf 131405532717199) (lf 131405532717199)) (node (lf 13872496543863466164312) (lf 801728704534691860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46731190542357) (lf 6862999522521609830416) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 102266661453876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 1004396186398179364) (lf 1777875) (lf 1777875)) (node (lf 3490079) (lf 1044939577892864062) (lf 3490079) (lf 3490079))) (node (node (lf 7969822190145161560200) (lf 8264952076524132401176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140200551866527) (lf 837768494790950964) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 130856045183086) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359067) (lf 8560172052492199690288) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 1044939579503476798) (lf 155655)) (node (lf 3959660571) (lf 819738703118647320) (lf 3959660571) (lf 3959660571)) (node (lf 1144019871287656606) (lf 7822284277342989189172) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101206689) (lf 1044951124778221630) (lf 15101206689) (lf 15101206689))) (node (node (lf 110511187370119) (lf 102265520603164) (lf 110511187370119) (lf 110511187370119)) (node (lf 100066766635142) (lf 900819985864507420) (lf 100066766635142) (lf 100066766635142)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 8560226073697495678984) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394321764490) (lf 918841539252813888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105564995944592) (lf 7527091324072197799966) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125265038) (lf 950357387305697292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523833403) (lf 6493992585651732906004) (lf 8523833403) (lf 8523833403))) (node (node (lf 83418980840614172431630340) (lf 7084369458605781860368) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 116560312827956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 122607895871524) (lf 1728711) (lf 1728711)) (node (lf 3309861) (lf 1071971071261786192) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 88521357615247) (lf 954846691940007960) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 7527109351664846848054) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 7674476113383164837896) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 810742494416699427) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 927847081589604380) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 8265060189303468556360) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773452495) (lf 1044923083876270092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389090457605734408) (lf 684626310076760080) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 6863008549520194945170) (lf 900806794946347038) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510223433) (lf 950357387439915022) (lf 6510223433) (lf 6510223433)) (node (lf 3187075) (lf 855774099891798052) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 1008885489422041104) (lf 1237015) (lf 1237015)) (node (lf 3959840811) (lf 113262180548666) (lf 3959840811) (lf 3959840811)) (node (lf 8120967257) (lf 950367284655325222) (lf 8120967257) (lf 8120967257)) (node (lf 3506487) (lf 7010555471708161441828) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954577) (lf 11543085084) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747289221) (lf 927841586850152502) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 87970057977864) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 12483584058) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 113257751363612) (lf 3020251173) (lf 3020251173)) (node (lf 12249052440094493458500) (lf 950340894362599432) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8255348851) (lf 7231916387398939181068) (lf 8255348851) (lf 8255348851))) (node (node (lf 114910844559501) (lf 918813493921284112) (lf 114910844559501) (lf 114910844559501)) (node (lf 99517816152213) (lf 112161729380396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322190992) (lf 1004407180440879124) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162383) (lf 101166479573034) (lf 3162383) (lf 3162383))) (node (node (lf 12282159239) (lf 1143997876691763224) (lf 12282159239) (lf 12282159239)) (node (lf 3959791645) (lf 13422755912) (lf 3959791645) (lf 3959791645)) (node (lf 1007699) (lf 1071972721200316458) (lf 1007699) (lf 1007699)) (node (lf 3178821) (lf 828759099599880230) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (node (lf 1368227) (lf 14227767324) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 8265042167208377647162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991337) (lf 8560054936911655288840) (lf 991337) (lf 991337))) (node (node (lf 17043571204107) (lf 1597560) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 105563719991326) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 950373879711924232) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523800631) (lf 8781388847497343172622) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422773267) (lf 100065222246416) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 837764096744439852) (lf 101717107957911) (lf 101717107957911)) (node (lf 972894631594852500) (lf 116011631378500) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3473689) (lf 855781796473192498) (lf 3473689) (lf 3473689))) (node (node (lf 101715631349909) (lf 100065759117336) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576148511) (lf 17046683768) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241755165) (lf 1004407182454145074) (lf 6241755165) (lf 6241755165)) (node (lf 3440975) (lf 855785095679164458) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 8781695128555888640080) (lf 1138821)) (node (lf 12550660251) (lf 9371783742546483036184) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028272) (lf 7600959377255090946100) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 122608298131518) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 112161125400604) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 1008906378532012060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 7822338327135587500096) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925293) (lf 7674485122781442850828) (lf 1925293) (lf 1925293))) (node (node (lf 9346855575561) (lf 954870336271843392) (lf 9346855575561) (lf 9346855575561)) (node (lf 92484965266054652776169490) (lf 9371765731446508404766) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412365) (lf 1004407179904008204) (lf 53331750412365) (lf 53331750412365)) (node (lf 14093884496544902529118) (lf 738671710534139924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108257235091) (lf 9371765723749927010320) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719513) (lf 102266795671606) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023647) (lf 1044951123033391140) (lf 2023647) (lf 2023647)) (node (lf 3457321) (lf 6272640672762163413028) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 105014166282383) (lf 774706000279355420) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 927836086473162787) (lf 13624270987) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 918844280247222300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167996939) (lf 1144024264971583560) (lf 5167996939) (lf 5167996939)) (node (lf 139654017663182) (lf 828752500785184780) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 114908697059469) (lf 6862873421732043227152) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061901273685835922) (lf 927828392710619166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 1071972719321268238) (lf 114912858317001) (lf 114912858317001)) (node (lf 3285391) (lf 1071946882005975076) (lf 3285391) (lf 3285391))) (node (node (lf 3691192343) (lf 774702701744455704) (lf 3691192343) (lf 3691192343)) (node (lf 105015911276699) (lf 139650460008506) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901657) (lf 116009617752102) (lf 8120901657) (lf 8120901657)) (node (lf 3244349) (lf 792723702155706404) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454617) (lf 918828887084204060) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 1008906380142968886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 7010501413119470108680) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136398098436) (lf 12885450816) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288702989) (lf 1144037459110920220) (lf 3288702989) (lf 3288702989)) (node (lf 12249052438445024641036) (lf 950350789967396872) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 66528306159701) (lf 792710508016173068) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114910844690577) (lf 86871082516496) (lf 114910844690577) (lf 114910844690577)) (node (lf 101167217918100) (lf 11543707692) (lf 101167217918100) (lf 101167217918100)) (node (lf 1745107) (lf 116008409792532) (lf 1745107) (lf 1745107)) (node (lf 3408145) (lf 1044928582776586282) (lf 3408145) (lf 3408145))) (node (node (lf 10330573011789929414664) (lf 7084261376612771282968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3557138461) (lf 123158993305676) (lf 3557138461) (lf 3557138461)) (node (lf 104576584825608356753915930) (lf 122607895969840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3342661) (lf 828760199111524390) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 900827137522073616) (lf 13356032135) (lf 13356032135)) (node (lf 3557138469) (lf 819754091852234780) (lf 3557138469) (lf 3557138469)) (node (lf 44535120437257) (lf 8265060181606887161914) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249700) (lf 7674638242969750470664) (lf 15638249700) (lf 15638249700))) (node (node (lf 81605370651179753903570950) (lf 900827139937992756) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 35737416605713) (lf 116558836432926) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929432590) (lf 1044957718224109576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114783927) (lf 7674638246268285353998) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 112159850332176) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 900814491527741484) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 127558315409512) (lf 729111) (lf 729111)) (node (lf 3391773) (lf 97867273240626) (lf 3391773) (lf 3391773))) (node (node (lf 119309428072601) (lf 112160387203096) (lf 119309428072601) (lf 119309428072601)) (node (lf 11732417495893935570974) (lf 819754096281436212) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 778271) (lf 1071972721737187378) (lf 778271) (lf 778271)) (node (lf 3375445) (lf 8560226092389193351210) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 1946329101) (lf 7822284261949826400280) (lf 1946329101) (lf 1946329101)) (node (lf 106115691323553) (lf 8265060178308352278580) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876163) (lf 1071984262045827155) (lf 1876163) (lf 1876163))) (node (node (lf 900803498022609030) (lf 10939727900) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288653833) (lf 900822184887795740) (lf 3288653833) (lf 3288653833)) (node (lf 119311039013001) (lf 7822347334334842257472) (lf 119311039013001) (lf 119311039013001)) (node (lf 128658162942124) (lf 828743704692031500) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 44531361898505) (lf 1008913531800387648) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619602099) (lf 7379562407478526738462) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510223439) (lf 1071979316256817164) (lf 6510223439) (lf 6510223439)) (node (lf 115457101795695841518534718) (lf 855785094202769428) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117110136316053) (lf 7379562399781945344016) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845495992472) (lf 113261912113206) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2023575) (lf 122606553301028) (lf 2023575) (lf 2023575)) (node (lf 3309867) (lf 7674593222366639472676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3342709) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 837756396002066460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 738678308946083848) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 12080021539) (lf 1155085) (lf 1155085)) (node (lf 1053944578930204834) (lf 109959216431132) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772278987) (lf 1144026463994839116) (lf 15772278987) (lf 15772278987)) (node (lf 7449747505) (lf 6494019602851450667020) (lf 7449747505) (lf 7449747505))) (node (node (lf 97317584773263) (lf 684626316250775568) (lf 97317584773263) (lf 97317584773263)) (node (lf 7852171315) (lf 1008893186003435550) (lf 7852171315) (lf 7852171315)) (node (lf 114912858284177) (lf 950350790772703252) (lf 114912858284177) (lf 114912858284177)) (node (lf 3350935) (lf 801732003874881574) (lf 3350935) (lf 3350935))) (node (node (lf 10268893331) (lf 837753097467166744) (lf 10268893331) (lf 10268893331)) (node (lf 104466155389082) (lf 116561118134336) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272265) (lf 950357389318963242) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 936849888569327652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 1008911880453079192) (lf 1144008871808172060) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6912811079) (lf 7527136375461634375738) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 828753600028393480) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 13691805772) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686315) (lf 6715389548831227346974) (lf 11879686315) (lf 11879686315)) (node (lf 13758980237) (lf 1004399483054063624) (lf 13758980237) (lf 13758980237)) (node (lf 13724904574675183108148) (lf 8560226075896518934540) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7674638256168252850316) (lf 9371657637358869921808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 8264952087519248678956) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 116009886548010) (lf 1744981) (lf 1744981)) (node (lf 3358995) (lf 101166882226224) (lf 3358995) (lf 3358995))) (node (node (lf 1261056275853246472) (lf 94568200896536) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1423172670111186972) (lf 123159127523406) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1728667) (lf 950373882396278832) (lf 1728667) (lf 1728667)) (node (lf 3457353) (lf 8560226090190170095654) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13745036271621) (lf 1144021517937393688) (lf 13745036271621) (lf 13745036271621)) (node (lf 810742502000967812) (lf 918833285130780700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527523827993837576) (lf 927843785873408058) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638233288) (lf 855785093397463048) (lf 15638233288) (lf 15638233288))) (node (node (lf 87420906365063) (lf 900827140072210486) (lf 87420906365063) (lf 87420906365063)) (node (lf 532529) (lf 6715425577628246376478) (lf 532529) (lf 532529)) (node (lf 131405666967695) (lf 122606285062156) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872496543863466164312) (lf 747685509006147604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 9664659472) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 9371954890327439704108) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 950350791846445092) (lf 581655) (lf 581655)) (node (lf 3408159) (lf 130854233047150) (lf 3408159) (lf 3408159))) (node (node (lf 7969822190145161576596) (lf 10201530392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200686117023) (lf 7600896326860307644468) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 116012436881488) (lf 1826975) (lf 1826975)) (node (lf 3359063) (lf 1044936280431722544) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 9371846792941266337816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526449) (lf 1008905280631341108) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 720652915320127496) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 10940039198) (lf 5033271307) (lf 5033271307)) (node (lf 7046832165) (lf 1008908577555300380) (lf 7046832165) (lf 7046832165)) (node (lf 7969930299079227113608) (lf 954868682172563520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927759) (lf 792721504743063564) (lf 7449927759) (lf 7449927759))) (node (node (lf 44533509398541) (lf 1144024269602144328) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213615283) (lf 8265006123018195828766) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448841) (lf 950349690858405902) (lf 5436448841) (lf 5436448841)) (node (lf 2089153) (lf 765702107344224292) (lf 2089153) (lf 2089153))) (node (node (lf 954862087250813074) (lf 7822320286348798918672) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1531963) (lf 139650191573046) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 116010826121254) (lf 5973385289) (lf 5973385289)) (node (lf 3309875) (lf 7674611236765148987428) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 88521357598865) (lf 954849988058529820) (lf 88521357598865) (lf 88521357598865)) (node (lf 112713432342661) (lf 9371846809433940754486) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 801728703729385480) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 12214255651) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 1008918473160097820) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1144037459111116896) (lf 1679437) (lf 1679437)) (node (lf 202317522141232) (lf 8560054939110678544396) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 97316510998665) (lf 9663905808) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852171285) (lf 100067101294636) (lf 7852171285) (lf 7852171285)) (node (lf 123709085556881) (lf 950357387842568212) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244301) (lf 1071947981517602854) (lf 3244301) (lf 3244301))) (node (node (lf 10671546515) (lf 927825091356753944) (lf 10671546515) (lf 10671546515)) (node (lf 4362559533) (lf 112163608428616) (lf 4362559533) (lf 4362559533)) (node (lf 761931) (lf 1004407181917274154) (lf 761931) (lf 761931)) (node (lf 3473729) (lf 8560145024297365651492) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 89619861569552) (lf 9597689991) (lf 9597689991)) (node (lf 319523) (lf 12885426204) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 864793391090106426) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 6494019600652427411464) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401546) (lf 15033720928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686309) (lf 9371720695450234617886) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 950363984107126792) (lf 13758931085) (lf 13758931085)) (node (lf 8523817079) (lf 936836692953399310) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 6862963493724590800912) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8264961094718503436332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726248130400632852) (lf 122607493185586) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293461) (lf 1044931881311469616) (lf 3293461) (lf 3293461))) (node (node (lf 88520954929289) (lf 8264916047727113371672) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956091) (lf 14228062292) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 116010288840752) (lf 6510321741) (lf 6510321741)) (node (lf 3391821) (lf 7674638261661448142890) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899086345) (lf 548892) (lf 4899086345) (lf 4899086345)) (node (lf 8412526040113556504708) (lf 98964099989532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 9371954898024021098554) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 1071957875511640072) (lf 7181262891) (lf 7181262891))) (node (node (lf 113810124955783) (lf 1144016570873266234) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995944592) (lf 810734802398773278) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405532684431) (lf 950352989259120652) (lf 131405532684431) (lf 131405532684431)) (node (lf 1693419988264484952) (lf 101165808386068) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801155093) (lf 8264952072126085890064) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 105565196386356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 950356289404665892) (lf 1827033) (lf 1827033)) (node (lf 3522847) (lf 936856485370658884) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 810731503863889944) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 9371783757939645825076) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 130856850489454) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391835) (lf 8560226095687728234544) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3375457) (lf 1044949475108126800) (lf 155659)) (node (lf 3959676955) (lf 9371765728147973521432) (lf 3959676955) (lf 3959676955)) (node (lf 1144019321196298398) (lf 8265006135112823734324) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013431976446263456) (lf 1044957721847988286) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 84122371432581) (lf 105564055535644) (lf 84122371432581) (lf 84122371432581)) (node (lf 126456052375714) (lf 918834384642424860) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311039013061) (lf 8265042170506912530496) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 936823497069035528) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394321764486) (lf 927847081589604387) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 7600878300367170224158) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 116010825908236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255266875) (lf 6567779561946705330196) (lf 8255266875) (lf 8255266875))) (node (node (lf 83418980840616371454885892) (lf 7379517363785671557136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 950363985986175012) (lf 2023635) (lf 2023635)) (node (lf 3162407) (lf 114359947657296) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282395) (lf 1008889887468552216) (lf 105014166282395) (lf 105014166282395)) (node (lf 614467) (lf 8264979114614571089974) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 720654014831771656) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 837764092583575587) (lf 13624254603) (lf 13624254603)) (node (lf 10994520700901422022666) (lf 954868679756480540) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663051) (lf 918844283200045128) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983758) (lf 87970326413324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 79724190736521) (lf 5829855753602429288464) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273753084066) (lf 9371846796239801221150) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750363153) (lf 116010825924622) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 882795697656070180) (lf 3227907) (lf 3227907))) (node (node (lf 1677910035) (lf 9371954874934276915216) (lf 1677910035) (lf 1677910035)) (node (lf 8254873651) (lf 116560715481146) (lf 8254873651) (lf 8254873651)) (node (lf 6510288921) (lf 950373881725190182) (lf 6510288921) (lf 6510288921)) (node (lf 3522871) (lf 7674638258362913259556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454623) (lf 810742494416699420) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167502018) (lf 9371873831031705026614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 13087752250) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 1008922871206674460) (lf 3020251149) (lf 3020251149)) (node (lf 100344237589254090412032012) (lf 122606285029384) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679219) (lf 7674638245168773726220) (lf 7852679219) (lf 7852679219))) (node (node (lf 97317584773257) (lf 1008885487810871312) (lf 97317584773257) (lf 97317584773257)) (node (lf 101716973625493) (lf 113261241024556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229187940496) (lf 950373880517230612) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244303) (lf 855777398426681386) (lf 3244303) (lf 3244303))) (node (node (lf 6715326495144419672198) (lf 6346391613663047041048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362510381) (lf 139651399532616) (lf 4362510381) (lf 4362510381)) (node (lf 1007691) (lf 116009886187562) (lf 1007691) (lf 1007691)) (node (lf 3227973) (lf 7010555472807673069606) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 810737552788455440) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 15033171996) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 900822188109135930) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 828759097586614280) (lf 860233) (lf 860233))) (node (node (lf 43432789811215) (lf 17046986878) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477613) (lf 109961766567966) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465414) (lf 936823495659749384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114783987) (lf 8781415869095107444750) (lf 17114783987) (lf 17114783987))) (node (node (lf 82814444134824463330082835) (lf 102264245534736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 9371783753541599313964) (lf 135802102669491) (lf 135802102669491)) (node (lf 117112082825364) (lf 116012436684880) (lf 117112082825364) (lf 117112082825364)) (node (lf 3490073) (lf 936846589766008882) (lf 3490073) (lf 3490073))) (node (node (lf 101715094446217) (lf 102264782405656) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705591) (lf 6863008549512073887796) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 950367285460631602) (lf 794719) (lf 794719)) (node (lf 3457359) (lf 1044936280029069354) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1044949470544724048) (lf 1204357)) (node (lf 12550627475) (lf 7379562404179991855128) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 8265042163909842763828) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 1044951125180874820) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 123151745048604) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288653861) (lf 100063611633692) (lf 3288653861) (lf 3288653861)) (node (lf 119310502109321) (lf 8265060184905422045248) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876173) (lf 720657313635139596) (lf 1876173) (lf 1876173))) (node (node (lf 26939175854093) (lf 1008911876090232867) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319406406334308386) (lf 7527109338470707314718) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436465229) (lf 950367282910494732) (lf 5436465229) (lf 5436465229)) (node (lf 14093884496544902398014) (lf 6494019607249497178132) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117110136283283) (lf 8264979093723850162192) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703129) (lf 105565330604086) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826967) (lf 1044957720103157796) (lf 1826967) (lf 1826967)) (node (lf 3162411) (lf 6494001601647080685604) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3228021) (lf 4630585349) (lf 4630585349)) (node (lf 87421577519247) (lf 10603446300) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 720657313366704136) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 94566053412899) (lf 11476885643) (lf 11476885643)) (node (lf 102815948431499) (lf 927851479636181020) (lf 102815948431499) (lf 102815948431499)) (node (lf 99740291179273090748661770) (lf 8265069198701746569292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654017630414) (lf 7674584201973245181964) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 88520417992841) (lf 7526956208386795044880) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482805) (lf 9371873817837565493278) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 116009215361044) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293443) (lf 90170691846180) (lf 3293443) (lf 3293443))) (node (node (lf 2080563219) (lf 10200776728) (lf 2080563219) (lf 2080563219)) (node (lf 102816351084699) (lf 109964048269376) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 122606687518758) (lf 15101272277) (lf 15101272277)) (node (lf 3277117) (lf 828760198977306660) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454609) (lf 954857684640038940) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172895966150788) (lf 9371954895824997842998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 13087801408) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020201997) (lf 139646433427484) (lf 3020201997) (lf 3020201997)) (node (lf 12249052440094493409292) (lf 1004393985495842824) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528306045013) (lf 936849886958714892) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 6493974569610265067656) (lf 6715326490739862650896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 99517749035156) (lf 139649520484396) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728707) (lf 116009483894820) (lf 1728707) (lf 1728707)) (node (lf 3440913) (lf 1071950180540858410) (lf 3440913) (lf 3440913))) (node (node (lf 1261056275853262868) (lf 8264852997332330070040) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11658630516849915559964) (lf 13691191372) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1827019) (lf 950363986791481392) (lf 1827019) (lf 1827019)) (node (lf 3293511) (lf 855785095410728998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7305658333200028598407) (lf 1144021517400522768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 837768490630152220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 918836586618650682) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 8560081958509419560968) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961593089371192508422) (lf 1144021519816441908) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4362477613) (lf 123155906297886) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644899552838074382) (lf 116007604486152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781943) (lf 792711607527800846) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 113259361976336) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 927836089292013612) (lf 101717107859607) (lf 101717107859607)) (node (lf 680007) (lf 130856044986478) (lf 680007) (lf 680007)) (node (lf 3440925) (lf 104465953980478) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007049) (lf 113259898847256) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691405495) (lf 9371765743541136310324) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843423) (lf 116011228921918) (lf 1843423) (lf 1843423)) (node (lf 3391829) (lf 828760199782613040) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 9371810764144247308312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575601) (lf 918833288083767348) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 127557509742696) (lf 1876131) (lf 1876131))) (node (node (lf 900803498022609028) (lf 139651063988252) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7046832167) (lf 918836583665713180) (lf 7046832167) (lf 7046832167)) (node (lf 128107132035209) (lf 8265069192104676802624) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 738678309214519308) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398543) (lf 105564055994432) (lf 44533509398543) (lf 44533509398543)) (node (lf 100617462112403) (lf 7527136360068471586846) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412305) (lf 116007872921612) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718399) (lf 101165002817556) (lf 17114718399) (lf 17114718399))) (node (node (lf 117110136283269) (lf 7527136352371890192400) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717040857240) (lf 116560447045686) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002143725928598) (lf 950352991003951142) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3162419) (lf 8560036937906308562980) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 864777994168942620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 864791192066850870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 747685508200841224) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 12080930868) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053936882281627786) (lf 1144024264971190300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 1144027563506466894) (lf 13893197963) (lf 13893197963)) (node (lf 7047094321) (lf 7010528436916257636364) (lf 7047094321) (lf 7047094321))) (node (node (lf 114909770817679) (lf 9371630615761105649680) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987412501) (lf 9371954882630858309662) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573265) (lf 1004393986301149204) (lf 123709085573265) (lf 123709085573265)) (node (lf 3514795) (lf 101166211137574) (lf 3514795) (lf 3514795))) (node (node (lf 10671562903) (lf 864774695634042904) (lf 10671562903) (lf 10671562903)) (node (lf 102816283967642) (lf 123158187999296) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272217) (lf 116010826154026) (lf 15101272217) (lf 15101272217)) (node (lf 3375425) (lf 1044936279626416164) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 1008911880453079184) (lf 12080021532) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4899528711) (lf 7600923351756606799930) (lf 4899528711) (lf 4899528711)) (node (lf 16577781927) (lf 7010510420318724866056) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 13826023502) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 6862963501421172195358) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432133) (lf 950357387037261832) (lf 14027432133) (lf 14027432133)) (node (lf 13724918087123332661300) (lf 6493920524759159963662) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 7674638256168252850312) (lf 94567664025616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437260579116744491030) (lf 810742498980167724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 64327135043605) (lf 116010289201200) (lf 64327135043605) (lf 64327135043605)) (node (lf 3178773) (lf 855780696961564720) (lf 3178773) (lf 3178773))) (node (node (lf 88520954929301) (lf 6715389545532692463640) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 13825409102) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1044951123838697520) (lf 1663131) (lf 1663131)) (node (lf 3490121) (lf 828759099868315690) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4899020805) (lf 89620801110044) (lf 4899020805) (lf 4899020805)) (node (lf 1026919682631049378) (lf 927840484519739420) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135754527527676485877768) (lf 9371873833230728282170) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255299691) (lf 882806691161735176) (lf 8255299691) (lf 8255299691))) (node (node (lf 113809185431687) (lf 1144021519950659638) (lf 113809185431687) (lf 113809185431687)) (node (lf 401425) (lf 6862999530218191224862) (lf 401425) (lf 401425)) (node (lf 131405532717255) (lf 950349690724188172) (lf 131405532717255) (lf 131405532717255)) (node (lf 1693419988264583272) (lf 765699907515662356) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46731190509587) (lf 139647641436176) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322675) (lf 1144008871808794668) (lf 135802505322675) (lf 135802505322675)) (node (lf 974871) (lf 1004393987374891044) (lf 974871) (lf 974871)) (node (lf 3440927) (lf 12349341812) (lf 3440927) (lf 3440927))) (node (node (lf 7969822186296669536392) (lf 139648178307096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911309471) (lf 7822257255745224917044) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 127557510299752) (lf 1843297) (lf 1843297)) (node (lf 3424599) (lf 8560145030894435418160) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3260783) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399830) (lf 8265060162915189489688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526433) (lf 9371954894725486215220) (lf 12953526433) (lf 12953526433)) (node (lf 1892515) (lf 6272523563778688778248) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 13087522846) (lf 2885804043) (lf 2885804043)) (node (lf 7046733833) (lf 102262634922012) (lf 7046733833) (lf 7046733833)) (node (lf 8560226109437932765320) (lf 9371900858127027437632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8523735119) (lf 101165808320524) (lf 8523735119) (lf 8523735119))) (node (node (lf 44533509398537) (lf 1144026463994478627) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602810945683) (lf 864777997927317534) (lf 133602810945683) (lf 133602810945683)) (node (lf 6510223437) (lf 950350790370050062) (lf 6510223437) (lf 6510223437)) (node (lf 1843393) (lf 792723705108496420) (lf 1843393) (lf 1843393))) (node (node (lf 7822230218758660702340) (lf 900799098364952592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341811) (lf 105565599039546) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 122607895887910) (lf 8120901717) (lf 8120901717)) (node (lf 3326259) (lf 8560054952304818077732) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910169) (lf 1008893184392282140) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377215173) (lf 8265060179407863906358) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 101165808287752) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 12215148598) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 112158239719452) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 950336496316022792) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385142991847472) (lf 765688910251900940) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114908697043081) (lf 810727101253779472) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 102266124582956) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085524113) (lf 116010825973780) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260685) (lf 91270203473958) (lf 3260685) (lf 3260685))) (node (node (lf 12282159251) (lf 954846689523630104) (lf 12282159251) (lf 12282159251)) (node (lf 4362559517) (lf 113263120072776) (lf 4362559517) (lf 4362559517)) (node (lf 1007709) (lf 950367284923760682) (lf 1007709) (lf 1007709)) (node (lf 3506497) (lf 8560226089090658467876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 79169333723152) (lf 10134560903) (lf 10134560903)) (node (lf 352291) (lf 13422362652) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 9371810782835944980538) (lf 13490512007) (lf 13490512007)) (node (lf 8121032807) (lf 828755799051681800) (lf 8121032807) (lf 8121032807))) (node (node (lf 918828891447050372) (lf 15033172035) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686285) (lf 98966650126366) (lf 11879686285) (lf 11879686285)) (node (lf 936861435992506508) (lf 1004407179635572744) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 1044923084010487822) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 774698308798349328) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 819749698234925100) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118761551708356) (lf 14966784160) (lf 118761551708356) (lf 118761551708356)) (node (lf 3375385) (lf 1071953479075741744) (lf 3375385) (lf 3375385))) (node (node (lf 101715631349911) (lf 774702706844860440) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356211743) (lf 139652204838996) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321693) (lf 116010826219570) (lf 6510321693) (lf 6510321693)) (node (lf 3440973) (lf 8560081977201117233194) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899151881) (lf 1597468) (lf 4899151881) (lf 4899151881)) (node (lf 1368103) (lf 1144013269854748700) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1144016568390189114) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958123) (lf 101164197511176) (lf 1958123) (lf 1958123))) (node (node (lf 711647915559436422) (lf 900825489529700416) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12886352044) (lf 9371756724247253647390) (lf 12886352044) (lf 12886352044)) (node (lf 8781650092566125297862) (lf 1004396184787566604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693419988130267224) (lf 936836693356052500) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46731190509573) (lf 810727105817378832) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 109963242962996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 1004399484933111844) (lf 1777863) (lf 1777863)) (node (lf 3178789) (lf 1044942876427747396) (lf 3178789) (lf 3178789))) (node (node (lf 2080612379) (lf 9371756720948718764056) (lf 2080612379) (lf 2080612379)) (node (lf 864796144299327646) (lf 7379562419573154644020) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457348688) (lf 14161477748) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440987) (lf 936849889508851762) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p34709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79474185651c66155c5fb50d982ba393c1b190d785263962867c41d214d432e0b68831808a0662304c31f02de09a40ae8e4f04b60c940ad816d1d0e38cc31b8037067e09bc3c188210eb6060c0e48390863f05747278269063e429a0b7d0a704d20574727816f063f0b3c16286091c4905be0ae8e4f1d0e18dc1a18e33006e0cbc853826904b609bc3bf88470f0e1e3c18f816f10620cb41a9836106c63a0472c80030c13398c16980a50565000e1d082a9054e18240018280906300740078e410e53050416f80d8889f155c7418641001e1ca20b7c31f02ba393c12d8e870c6e0cbc1a18e33006e09bc3c288050f961e0c410875b0f0220dc39e826919ca33a47128215219639641498e85219e0cb4007802502b605bc0c385550aae3a0c227863d089a11f4325862a889f184441884bd089d433e0ae8e4f1d0e18dc1a18e33006e3394674836506ce19cc233847d219d434e20783029063032c04d86831cc50c7e853832f068638cc743831902ba393c12d8637006e09bc3c088370f06208441890d1083a0e640e4831f0d86189c309875b0e7a09a46728ce90daa15542ab8e8321ae434c71250d7809211342dc84a3014e435622f8026a1a708540c18007018a042c18150d18c36184c33650cf9d0643362128557086d429e736815d1c9e0a3c72c836304d20a7485342bf84b60afc04f82a70f2220dc3c0826ea19709a41b1832d002e0a12864c2690c32188414680170659405633d9014a18f09a400a801d051a186c19650c582da0682861c099021e0312860c77f02ba393c019825b106a42fe13786371d0d19c631e839307360d941b381e908fa165c3268670a17b16c42cb50bb8c7619b285cc25b0c66429641a826ea13f01b4145483582ba393c19d8e868e6b1cd441a50958422083c0134ce780ce0a32671c25f0742102c84547238e460022401c21514891f1e10783b28f2f20dc3d64759814a4232394c5550aae3a0c316c42909ba113a261c5b10ac510e626985d882bb18b4736826302ba0af4321909f04f105767439095001e00a4023804f00963894741815d1c65057e423879682bb155c31a82151cf242943168e6d04c6339c671815d07aa0f4c205839d1d02057c41981611ce60d041b0832482bf098c36186c71ce60d041b0832882bb155c31a84250f5a1ca43ac87c7105e061c0c4843708721b540ae815f0b56130c25f86c50b9a200c3b4c1d30e731ce43b448338daa061c3988832a12b42e47198e791d0e4294131864304f209ec16c83411cc639cc12f83a50d8e058418990950f3220dc3c850ada15a1e5a85cce7904c60d1c321827aa13b42741cd50b780d2165a85ac429089d42ce03685968cdf192433750b1884a10e436a87c9215f20844185089a1120f42856c8470f5542ae0338288a1530a1414380150c320aea853c2870c9e3a12852c32f04c6190c13d804b1c660cf474350a384c6013c322827aa143192433647898e521e2284fc047059a389284ec1e51c81426e215806909fa194c23250998d02176284ac62d212a39b284bc62b004e0a0c31580270dde07141c25095a1260b84712509381360b0c153462d85ba18b473c507184c6424c13c860f0c2241c2849c00b001a0a2430c82b6a123193c336508f9cc6423634182b68f370584186472d8e5a1e6a842c2632109422e10a809b058e0f3c1539089a0f21eaa843c26304f142160238278a107105c17f5081a0f21cea83fc429009e1914225507d8e2e1c823aec429009e191422647318e621d7283dc6190cd941e6423878ea0ef1a0c34a50758c8609e213ac26304e941ce0a08e40a0e30a2400a82b6a0df160c1c24741900a1d02392c8370f8d18b6131906d1d0618b40068029008e012c7128e330c8609dc19783411ce63a1c13081610d8e155c10a81870eae1c943cb8313073a0e941598e628c5b41b4741826304ea09e41978347068218443168e331ce63a1c0b0855704c21b1c36a882d0e4a1e5c189839d074a0ad4731506d84c6013c3228278a0d720dc3c050698d1202c415c48178e52205c30650678156419634382b6a0c716bc303474b8e96041e4288772820b041400a8106a0c3393c19c8e329e170cec19e8f0aa0bf199c5b6505d8162176282dc0ab0d060aea82cc6dd0dfa415e206883d107e1eea82ac6670cca2c9281cc8290fa919d62f785b50a7e181a339c6750c1e19ca728c297051e3942246c5f1207111f6246847d0b2d414e34386aa9a17342c6868596a0a317cc2028d88a09f40bc11d84a58416009a24fc4a50afe127a826c6850bb1412e2dc81f6a09316e40fc50479012411642687ee8167082c0595043907e1dba820c5df042e17ec81fc76d109a20223f4c4a9098d1cde39b87e8a07b17c422d84b10a5a140281dc5ef0a6640e622d8504a06f116c2f785330a011abe34382ba8d5b1abc30c86aca06b074c819c77310a21d7a818c5ed040e1c1411081fb8e1e1dec408885883e307ec2c181f0a05f06f4104823a96c71a2c347862a94a32d8c54e83bd14a12d8e1df83cb16c540b617c8523205702fc09050298bda07fc81050278d1a1a443155025841a08d2811c30906b540861ef901aa03f0e4c0fa501d8bce166c2ed85fca03706cc10f50198bce14ac2d38600a02f169c2fc40a78146029c2ec501584be0e84154501382da0ca2808c04501b5) (ReplayFast.packedGroup 6 0x275459d81ad06b60c1c8a848a387ae17ac451823d2311228e0db85eb0bea08cc451918992ae2d2c1798b43a2b2452a451c5eb0dba03d44518b4b050a16948a5880f10221efc421840d0dfa19a415082971686023471b5187900e452c5a55185835a0d7414c81d2a13b0e2c84e506787f20834833917ca3070fa40fdc5eb03f5410e2f280bf0ec6410c10b5181a2ca1be28bfc197031e009a8bec5f50386083411d517b8b2616441c051518bce45448925179817e085a8bbc4b10bb142e62d2901d0da242e28bac773109e087c2e5870e86ff0c04211437d86fa16541bf5173a2721bd20fdc1fb043d45c60dd916f8b6607d2873c5f521cd45b610f90a5081945ae27a8104a2d30fe48775167811a41228b2d0451075458e0438081004d458636886f88f5321343d4515f90a21e828aed0f110711fd642887f50af1456e37386eb0c55456687a840ca1d3172c87445638b66158a8abc6631ee51f063e187c0a2ab215c3f3c8290fcd454e03d81d2a2a305d41a6514f82f6073a8a6c6e12045452e2d285df0bf945262f386e10e0a0f9c38790f30bf9419e83383b482c70d641af81630625451e2fa83fb204945160ca8562a28716a48a0c6630df917e62d185250bf144fe07c903ca27b029c013513b8d5a35c289cc57308ed44de03d81cca26b18fc13b512f8bea44ba899c5a30a4e17ea898c58d0b2a44be1f89024a25b177c872512b8316009a894d0e50352204c10f877d8f861df2893c53d0c0d1e8e41f87a2a24b177c2d390e5039e448e4059121907e1d8a88fc7b70f7e21444088773101e087c2e085fca13f427c427482f906e20ba88ec1ad07ca446a87dd0fb0ee5446e2d385e7040e440c10f5119808a066400e80de8d97154436551178be60fec38c511581f21402889c4510b2d44462a68562a21f10ec2af510d85fe3d52885c54d0abd4426408880ea20f05b419251058eda1d82881d033039d44060d490e0812f117c2cb4095812a002c04b50ff862a0ec287ec3150765433e2f590cea1f7214440350f98bea0fcc0e18234a19f17f440388510ee6213c86750f7841603c411950db8b42152486d47a78f861e9a87ac80f10221efa879c80721e3214442750ef862a0e02876c10d042d43ae2f586e507c21c3a874c5eb0dca0fac38750e787ee070c81250e58b4e17f2871c45b094543862f683db040e087a86fc4790fdf1fbc3e8c84d0fa143762a4859b0aba411c80e50db8aba073c86cc7ef109a1d82867c21f0aee1c3a860c1bb03e91dee408877aa17f0f5c10f476d909a1db285cc6f9214f203c4088842a14b1dcc84fc8510f6d42760dd86ed0701423e3b988510ed541ce0db9024a0c717bc8315061841608d2743c43b0ac13a0e2d681d29d0312dc81b4e338cb2195c2cb4e2d8d0e1aa2712c2650cb2427a0b7c26507260dc42cb865902dd339e310862502e20caa5fbc6250c3201841444b53808a037a41ac8430f5f20443b3479780ce0a123c7c683014a0b6c15c47878c9e339a001c0031cf11e0632a86a881c302bc2ec40dd81ba003407047598f2e1e02338c68305690cfe33d833e8c13193c855456581fe01942cb444f90421eba207c6490d510cfe04f82aa85a708b41ff416f80da0a220adc0ab056d000e853841d02b60d8c72c83611d0205bc18a8353214e09a419f80031cc60b4c15e840f0eb23892169c0031cc605748308e33073a113c3c088370f5a2cec1698e25042a0f4a227c15d1c9e38cc01b906104b642fa001c15d1c9e38cc01b906104b60b1400188470efe42fa19fc15b06c639641b08e8106a6429c0ae8e4f04b60cfc15e82d505be398c7128003108e430219fc16f02ba393c6728ce9089e3a0c3048e63058a33a467290a702de113c74186091cc6056c1b18e5906c23a041a9815d1c9e096c00188470efe15940ae8e4f0066389426e833e8c1319041d7868308721a522b2c16f02b60c546728ce90aca19c4742444f82b60d8c72c83611d020d4c0ae8e4f04b618e401d86091cc60b14227877f108e000e3c3878f0005113e0ae844f1c9d1826134816f075e1a0c6728ce90c110cfe022833e82b705747278e870c6e05bc1ce90a704b6056c10883af041a398c41a82c516a609bc3bf88470f1e0a9c04d809f1c4a38b416f812b01b2002c07f4b5382ba393c014803b00663a0c71284dd0f970b7c06f4729900a1f2a207c15d059e393a0adc16f073a429c0ae8e4f04b6103c15e82d505be398c712809b054e0574727803304b61e4441b87810aca3a140ad832f217d056e0ad826921a20ca2207c26919ca33a420786830c13417415b440f82de429c1da840f05fd15960ae90b91c9d113e12d90a4867f41cc070415b803a0cfc0ad4391830a037a19fc2bd04d2057472782c5211d061626a85d882b705740b68e3302de0c6c0ad800f003a0e748539061030a3a1c0ae8e4f006e096c31b826f0f021e0c41b88210f5a1d6c0c183cf039210241c8431f88ba128a0c2c2151c821ca4712416fa14e10740ae8e4f02de09a42b28e87064a05b4719833f063e096c31b803704de1e0c410875b02b618241ca82150392389422781848acb3a1c1b08e8106ce0d9418f816f214e0574727833b219e43647428a5702ba393c19d856517e22d4c1d08e6305a6389410a909d1c6515960ae8e4f0676339467483bf1c8219cc1cd847d0b72)) (q (ReplayFast.packedGroup 6 0x8de2fa8236901f16d4407517d87ee45f28eec6e70d951e3e133878e8c130994304506984ce41a2838c2d120e140be2fa902ea3b706d40f9423b8bea08ea8ecc45d0b2d405e0d685a70bce074c8919016a3af169c80e87698ed2204a88dc1a92235475601e808ea3a714ec24e4e698a9a39a28b6c17d22d9157e334855ea3a317c422d8596a39f07d40fc818d22c543de2fa90f6a25b0fdc0e18380a1cb155c6ee480f8bde14e430347a18bce1e823f7c2f70d7d1f463e887dc8fab1fbc23947638bce4394407880b102220fc421876323511d9e2f3912c8abf153403f85ad0ece15dc2b981d30eca20a43ea8475085e157a8e6c8290ae61f5423b46fba2ca1bea8e5c0f101ea009a8d4c5ad00fe19a48d451c9836e451a2fec5e70bf9471e026849ea38b1b8437c47678a9a16b433491c30dfa15d44208843105220443ea876708ea072c21781750ac1470e2d6807f0cd247060e991bf906a1bf28dec24121cd46ee2f7824120e546e62f681a9043d46de29286bea26b098c89a51b58cca1dca8d9c1750395427e84f840ca36305d488851af8ada1dca3e9c83f0fa51f0e89181ca8ee31f0c3b851ad90221d9c0e551a996da074a0b1c16323522d028d5c1b7047a02340f951a9877e2cfa8d3c6fd1072213e42885eb109e1c3a3ccc8370f31469685386fca3471c142f583e70dca1c3a8d0c5df0e0a08141f490cfa19e15b42b581faa2eb169438283e9219d44562fa845b0a6a44528a8c6e10df922ce2188478903b16cc40e466181aa009a2adc5490ab5058e4598163168219840ff871b22a22d3a21fc55f221e10fc34a515187c60bd483a856d035245444ef516d8da2436a8a7c5e316df05ec86d4b6980fa0492459c66102c62d040ff871b16d20bd45b7856d116641d62f6916c96df2ddc17a866503fe1dcc459c3df16c222cc1e48b5907160c5483a47738bda10343db87bb10a220fc3b9883d043e2db62bb86fc96d319840b18b410bda0f8c5b4914f060a2db42b6856b22ea214444d4b6da29e0f8c0ff85ed2342257c5b6889b10a21dcc8d182210a66039c5b751a38bda1dcc4278221043e038c073857716de1c4c34b848c96db19cc5b6905f0a523d743028ffca343453c1f1915096d30f8c2db85ef0bda092c8cc86070ce6142429b91a30dba46842b685a922ea2da4428869f05ea199441186bea3470bd482f82ff1eb946861f1919f85ea45423a7c7d3107e1d3a8cec45308ed41d61a5834d009641d28bcc5e522f1466e360883d107e20928ccc24b0ce9465e17a840ca32b098c1a5518b886211ca8c4c04b033509e61a58279069919863308b4a8e030f8c36e85ed035216b438091748e5f0024402872ea0cf0fe483346618cc22d32894c5df03fe42362f691288cc3058c5a082190e4217cc8c4918b0dda1c643308255211a0c5487e919387620844832c26720c9464631d862aa11b0e6c846518f8352073a8c6c28f1ea919868c4918b20ce19822b1c54d0ac542fe2f690bea3170f5c17a8b42a17f1b642bb90bf070146262f6914b100e21443b990291679461e03c81d2a03717b41f5901a84f3012c13c514583e207cc0dd83929fe3164c0f9479788ee40e43b2416382c61e5c5684ee9817e3a725a2c6fd0d3e451442047538f861d4a3f1c8510fc51e5e3cb820d1dd22d048c382451fe243f41cd85ef229e0bf44ab8dcb0bb218147f985190a462d1c2588b44a2a3199482c4ff18732453c17e8ff10e3645428c3d0e707324232774cb410f2e0fdc1cc908d048a08b48a782fd1dd2453c6e585ef0c0a3fcc4ab8111022a3b0473380a7221b00f406c508d85ea44323cbcb41041a17bc12085b7036e439c839860704660f5c28480e305fe0bd484689571eaa355c20683930bb21ef405684f11052040c3a8801900ba048c3cb81f305220d1c78f508da1ce06dc09981f9072606dc106813301e207cc0fc8343076e0756133908c839707542b681caa30b15242cf81810da2178c2ae510f8a9a443a743c54d1d0d454659e83e1169d453e1798956a28b1afc413c829104d1e860d6912482c7058c3d08ad0a0cf0c5484e4b438bce2d0a7e7c2911ccd1e863d08b4a9cd310fc2af47a187f608341d982691cd20ed45a683071f9e179c8a5880b107e1d8c40788111086201c42887a10b4a2cf44ea86e1230a1bf27e7c2690be608341fd81b7047602ac2f3914b101e204442185a5056e1a1c88b86d91ceb199437e44c38a9a130a734c6ed20ce445a0b1c1631699228e7348fc705223e9244dc7b7081922662d0914e903b15348a2428b836e17d411e823303f207d4078828a8f2f17d411987971e650a2e0c5916282c72d3c5a0816315a208341d98269060e0a2c18a866187922cea145c28b07c22cf2145c6dd0bd619841cc828b16ba27742d681ad06b61e84380c8510f6e20e43af840d0dfa0a840e9428b8b4a452c40788110f7e210c20686fd05420a5c14e8e751f9e3ecc030828b0082183c13c46618bea1b742f59073047a2d2c2d2914b100e203c42888110f421efc421840d0dfa0bcc14b835912b5058e0b183f715a1058e1eb86dd0bd60e74451889911362b6456a85a52296201c407885110221e8442787bf10861c3c1e4840d0df21bf438087030c5e198414b860d02c620743da879e91470f5c2f5820d230e21443d088a307321b741e48b4b167a) (q (ReplayFast.packedGroup 6 0xfa438290cea58b1b745b952c38cfe18aa960c6650dfd498e073926309d54afe10c8252a57b039c10e5247840e491a5b8c00b05192b560d681a912b6090c56a49dba57a276c2d38b70a57b16842cd89dca57701e48eb52b980f2405a351c6a50d4618aa95bc64108954ad610580fb04654ace33185a90dba12a4229869f09ce4a9c3f2501b83fe406a958c7e309d14abe0ff821ea55b11942cb51fd836647f2955c6fb0ab14aa63f2885524594a9e3ee86fc8e671ccc421526ba4d60872952c55708f14a8e3be8844a07f40fc2fe52a1a21217f294fc1b901214a7605080d8a53716442515299837607e294bc45b09fd4a562e384caa52744242ff529189521ed2947c5810b2a07ca946c04908914a2e2ca81f4a513114c88f52878bb6166c28d843124154a1607b8026a507190422652818cd2454293fc4ad095647ca93ec3f90e3145ce03e9172a4f743ec2fd527986461b2a93bc57f0b2607da93ac4af001149ce32290b4a4e33e0c79c82931e5149be2ca81f8a4db1f9c406526b8aea13a2934c50d223d499e1f2820723cd499634f84ed09d615d4931c5c90439498624e842f0ab5497e1eb925d8d2e1c6292dc67f0d294966217910aa4af1db410b50dda246437292ac0bf2469494e0d68898a4a30ff411a524f885e131a926c7e710ae1c4a86fc4310bc2437c2ad524b81ce20428c0d1810ab9492634b870ca48f0fa48dc52458092112a921c4e722aa1c32920d0450ab947b68f6855c8e57113c395523f8dda0ff438c523d81c608ea8fec20723f948de36e9236a4771f9c3bc409780ca025a91cc1cf0aee1be291bc69f0e1948d62f2876d0f9e085c2e484c6a467011406c5231a30a1b448c0522f8dd20c64365522d89ce48ae2e3870ca453041c87890e9a1d2406a913c20d21f9489636e870ca42b485441a9150a447083411d5221803a066290fc0ab20c94876382921b8dba1c3a90cc45b0a01485e25984dea42b06b40e951738cc645ca425c1c51095484e0d481ff043948468238558a41f177c2fe81ff241b201c083821ca11f423c10e47f1a1e617f23f0c4310ab613143f087f0a3f3176c36891f8a417156c82288090bf51f562f084310faa156a39bc4e70d721cdc41547d188e61f442625209837a009a903c239240b08cc1068400a407169c21b5201a2ca15628ffc4b109fd47f638283e503f547ee2e484e8a3f317ec823855ca3ef06f40b947978f2e074a8fac56720fe0d42827c5e502f62264218904ea3e71cbc3fb445988b21fda8f8c63d089547be89087dd0b5a2db444c51eda1b207328f5c0a501bd47963318478a39f44cc2178566a2eb013c322827ca297429c21b51498cc61bfa899c7d30fba198c23991258ae61bf288fc4a909cd43762ef91e4a1630c541be50a98fc6139a849d10b2222065c225508b809a112a828c4b10a01413e86c855aa0831a7c27350318c7a111a728c03f00861582428c1c5109b018c2cb484b837e009a424c5b3239d10fe2a6843e908f179c892483f8bce447a41ec6352161097e12f908a906f17d482748298bce4102410c20722e9206e2ed90dc903316948a448158bea4142408c3e9206120162f391329003179c8a547ff84ce42a2338c2670ce11ff614a8e508f3709843cd460184be424a110c5ed044110de2f3860086230984188430f84c20c3a189c26106250c36130830c8503097414042ab84be0aaa153c25f054d0aa612f82a8855b097c1564435884a10d2137c425086d096e12d826e89d317a4274455d8a9215722acc5490ab117fe2f385fe8e1f17ac387421d8bda0872111c5ed04451c462f587108e1b17ac38647158bd61c52277c5e909dd13b62f484ec89cf17a427344eb8bd213aa3ecc8110fb11cce40887328faf20443eb4727906e1c9a3f0c8290fc11d4641487508f1b20a43c64579907e15e23eec83f10791d5642687548f9f21343ee47b590a21f3a0b3c85102cd12be3da84ae8f9b1ed43e64459900a11623a4c8050e911c2641087088eb720843ad47f9908e1fe2391c8470e451d1642387448e13212c38447fb90921c22306c8190c191fe640a860c8fef206c30645cd8ffe17323ecc8010b991f3e3fd85cc8eab1ff42e645798fee15e2399c7f90af112be3ec84ae88b31f3c22c41678eaa059a004c73300111cae39580088e4f1c9c00451e98dba460e3828207230517e62f385f8a3cf06cc10fc5ed043d47962d385fb8bce17ea8f1c3ab056a1884159801d0655443e2d8910ea3c306dc11a47138bd61c4a810c5ed2041449e2f79126a35716e48d550618bea4182883c269220d41ce2fa90728f0f09943c3433f84be0cfa0adc26702b542ae13290aaa0b7099c82d51df8caa414a357c2670d5d09f6131827c84f7098c13d44478852111a226c429089905ce2a9817284ef098c13b428d84ca0a32159c2670565181e2f7860685130994144428784ca0a1a142c2650509159e2a685668ac315342b044bb885a12ea224c4290891112e214844a8a0317c428044658856119215dc26705750ad613382b48573099c15c42b784ce0ada281c5f10a0513fe2f884fe8a0b17c428245078be2141a38cc5f30e31393e0ae8e4e9ce7000c739432b84d20caa196c26906590ca61348328864b09a4192432784d20c9a809c269202508e62fa8238846717d411950258bea409211ac5f50469) (ReplayFast.packedGroup 6 0xfc049538f9e423cd41498f689d5f0b1c1628eae9d773aec1678f9ca71b0d440b6832ca71704ac0a28500a713003400e819aa70f002c00b819a9d2b169428f8e94a70b089405480fe9f4b3f641628fa4a707190c843538185260a5c7d2537f8ea6204a9bec23f04694dee05f8124a6f3177c9b753779d360b1474b5375808e09d293dd27b043948ce05392329c4f389c37e53738d0e0ad29b8c2991f1d4dbe2d28665234a17f29b6c2eb04da3c7a9b5c01d03414da6053931f01b14d9e88581a0a6cb199437d53638da21bea9b0c64304ed4d7e02281a0a6bb192c37852e38e162dd4971492f8a56147c497535b8b4a17f29acc1751d0d4d5e2ee85faa6ab177428f85faa6a703f407d8026a6a3028406d534f8096159a9a6c04b009e15829a5c61d0c461aaa9a4c6110d554d1e14686eb0caa1c624adc1b30dc216941f5895b25bb4b742fe51b1a24246c28a5c5a50a4a452c8a0435d84ba09841ae5345904e1af29a1c211056d170e2e184e6a4af1dd405f85e524ad4d062d681cea59f16b496751b18b5a46c2916c69f08a648b299fc5c709cd46c68d881cea67b215c3f39040a67716bc99ad10b266a444299cc20d04a54cde888910b02da4cd60268198a6671be48ae870ca66338cc146532fa05e4cb411d88370bae118c280532d8b260704280932b896e009a994c5d704753a1e2d88e86a64f148c05f8ec6a64b1a0425d53238b62128a990c6190cd54c7e02280490ac1472e98791cb094b4c3c11c82370382129293ac04724e9437686e8898a63b169c2fe531b8c260c9a98cc70510414c5e7a983a51e814c561068236a627160c2c984a0a5a34b448f35311835219f28c0c46301ee14028a6c6dd23013bee77d833322993bee77d83391e4122be0d991a30f4e22ba987c209037a08d28fbc20923ed4c360de912ea61706a405b5309835a02da983c4f50a894c1601e80daa6071434980c4a909d54bfe1e6809ca463167c91852fda0b64bb69769266a5f71a7c38952f9841e0ca2904c1c12411410628e84a908a641023f0c51d09521f8297bc1ad035228ca97ac6e10dba2a42399c7330df91bee2cf86fb0ab92dbe2f181ad16dd4bce0ff91b8a0b706cc82d52f18c421a52977c4bb0bb14bb63bd87a4a29b0cc4779505b87ca45327ccd06b0e793aae82d82e29d533aa416482c5059e3ad2754cea91d560b1c7cc4ea985820b3475452eb82d2071a7f1cecd058e3f8a974d2e915c20fa45c652e987ce0fac57152e797362eac1f28af09447169451151038352440c8dc52e5809a42d2971c6e514094b868ae86fca5b716fc2fe4a238b3e16b45114481892612042cb50df8c9a192c2cb4cb98a3a437a512ca250b4e32e2962d1650ab9275e3e784ca8eb31d641ea496192c2275a410c8210bf5258619a8960a4eb190c170827ca3db1b74370898ca303176c8c04f6d835a073a4ebc9d71ed943b62cf90478da217848c04f118862156a76dc6dd0dc2312a74ac6f91c4f429c2fd4b758dba1b845034ad58dba1b8462749dd8b5a1f7489086fd0aee073a4edc00d056d276604f82a693af0cc4797496186763c824afc2db03a9256e2e085bf03f52566158862a8f4f1e9c42d48af87ce4532456d15d234522ae7448e2702323b6a454c52b0bfd229e96d849a914b05e40e7486387d62cf2410c84f100d1fde41089d88347411c8c2419d8346003c0ce47718a4202fc414409d96821c7c04e472b835207fc2d0817b0bc647b42ae87ed0fe6041c3b890ed0439027604e8b48834f108478840b782f2211a04ec9d516962d0452289db12b61c744eb8243115e178c0bd901d101241142ae855b0c6a1b3480e8809208a4614212880b22421db440390f10bce05ec2f18b41108e072c8f78577034e06ac038802f0cba198c32f809d073a4b844ac8b59114a02da04ec42f084a43c42f1895f0e560814382809d042e1c3443188a9017e1a7c24f88ab0a5a22b2395c95d114e02de3fb821707a202dc39547f78b96080c386872f0fed257e212896111622d9c1028217017e02dc21a87cd001122be522817b13b6178c80e8809208a156c212855d1682256c38e89d704862774121895f0e3a2ddc457901d10164484404876d100e179c1f9817b108e072c2bb81a7035601d456a8b65041a45f497083b507662d5c0558321033a108419d8f111e12046474a8b73808e03624eec38913ba2dcc5ba8b550cca4b148c286d10df527760bd901d108e202c2bb9121039601e44af90b912b1275e5228b4b02f643a44eb409d884a43c42f18549040a1c1410b87b50e1a00d404e84bf13b943a680e880b0cca47ba4ebcadb0352211a4adca4513ae256c4ea4b5d8156009a4adcb411696090c80e880b2242256c0bd8ad980f2072a56ad0f10bc615241028705042e1ed438680bf016e277634f869924e9256e929895a93af2d0412989d713ba2b645ae92530ebe041c87890e90e3a2dd24ebd01d100e43c40838b4115aa271c4eb90e90e3a278256ac10b16822b5433ec17b108d0ea61d4867d05554b861f992268fef1a643fb52df8c7e421a96ed229100d4b6e02190b4a5b310b42ec52d780fa048a96ac8130ea6048a969c5db0bf54b4687d901ca59f01ec3319214a59b1a2405882b6a1df160c2c083ef21dd4b2e3d287a30ef64b2642a90e8a3130c5487e834d069605ac8c452c7840e)))) (q (q (ReplayFast.packedGroup 6 0xb246a84cc78536331a66acd371ab1332e6658cd4a783186415b44058ba217cc2fa8405076537e641f840c9b3f17749634d859b3e37e41498d84a3831e3c6de82c51b1244ee0239382a10b18448434f99814a0aca706c63f2109380609d82569aa7354c67a440586d210126fec64f050d37c636383129bcb10141d94cf99bc2340c1648cf89bc30b3c1668d7e9bb7081c8dc4daf8c7e36626d1c5ef0b1e17d42be93c09b3301048434cdb9b0a336c14f8df89b1f186434a4d5f806e0bfa6a9c2cf1aa1351620493cc9a5308542ab8a4e99db18dc6944ccb999633b414d8d8e99970a746654d418c9e42ea69bcd51051e0a746a984031ad9348e6e68d850536336a66fc03301323e6412d4cd59afe335414f8dd89987193c1464bd99b9a367c1478d848807193c1eac06105190aaea0493e0806f0aac5ec85f50be610141ea80370806501a5ecc3d5006e0aac20185d11be24f2416c83b48807100c19785d10be617bc2fa857d06820d1c8888bd907664f246d18e0d1a8a379414a82970d8e058466f8e072766380401c85570c6a2bb45d38bdf17b646844194bd98be617d45ec44038be617d414382850c9e01846cc834108062f6620984048807174469142ab806e0b641ea840307122f649de8dfd05ca330c20482bd065e36e433d809f05561e4c22783d107420e946f883731bc12f662018389280e4f1a201c03704e6098c1ea85d10be6163c2fa857d1a6e2f641c58daf08064efc9f68d5f055e0ac416b93eb1a12376c6a0817303ee085443f91629bb70e2c13181e3245e4ffc6cc4bd98bde17d45ec82551abd36bea018d771be12f6669b80370ba20d041b483b3280a2f6269bcd370b1a163c1c2838327da4efa69bc0370b1a163c1a0838705b24efa40ac1a9238100de1ea82e506b200dc1c493cc806f0f541728ddb06b20af42f985f5102a0a3c69b84051b46102c01b4d3787aa376c40a828f05ca0d6415e8409227600de19785d11b464f241ce83b307a20d0c3d68daf1a6e41ac31b803704b520561ea82e506b2205420f93f8902b17cc2fa8405281e205289dc2e527f60d626edcddb050e0a1432780612276363c665c2a1199544ee14e829b27ed376e172835907120da4a018d771b120a7414d8e0727e2337a694c03304b50f561ea93cc97b335dc6b143d58be217cc1ea8bd91a52106c89d4d2997b2376a68dc655050d2f661ea838917b2107c6ac4bd98be217d417d841b020a346c2f885ef0bea2f6434f8aeb17aa2e544ad8bd687ab0f546e647b18e821ec21ead40b065e0b542f885f30d5a0bec20482bd1a5237f42f885ef0bea36e419f8bd90f261a7c2278aeb17aa0f548d083d09bb74ef46ed541194d61a7c531540b8be217d408282fb1b99501e20c8d5ea78f16342c793c69a57019c1424d2387664f24a054cc39986348c033828507123732661d407198634ac3278287071234a2661c2a11a52330c1c493f4a80f17c42fa810500ce42ac142864f071236640978d5e9b333664a038ceca817337c1508e069b330a846fc4d77a812502a667cccf1b3233541488d7e999f333c14782951995333e667829b1aed503e205940b8be617d45dd93e12806502aa06c4211ac5502ea058ae507c22b82a05c3e307d62e3aa04c5f30bea50245d683e315c550262f985f507b60f7457953cf87d228ba9e4c5f30bea4f2457993cf1739501e1508cdaa80b17bc2fa8254a807174487e5401807e02429f2c031042a4f929ffc64f27cd0d661ac8d851b9a0a3c14d8d9f27e2336a9fec06105114fee20893f99ab23544147829d0536354c9fbc287050a193c0308ceca7eb018414253f3876e101a9f8c0610c9e0a226d5d3f127e635dc14e8daaa7e70a5c1478d8ea7e335fc6ec82931b3147f637291fca7df119c2a053ed8be617d41d584029f333e6406253eb8bde17d412b53e98bbe168c96e53e78512006c31553e58e8203129f1c28307054f862f985f527bf2e7c57283e917754f7603093db8caa0a229ecc6c7061d4f5e02e8108a7ab19ec15553d38216036a9e8c4090e414efe2f985f5277e10129e7c3e517594f362f985ef0e414f2e1c581f8a77f4efc2014bd98be217cc2fa8af317b2039c4bb53c98bea4ba29e3c38907094f1605586aea78707fc2ef8216a78307dc12a53bf8ba24efa969c59b25a54efe18a83b6a77b17c42f986aca777195485543599bf2373414e8d8486af0d642bb8356a7730a7414f8e66a24f16dc1259126a76f14542755351807a049c9a84ca18a3e3282652c50f0a263292650c5150a4a32829dac4ff0a0e04cc2a353b3892218f4021844ca76305ac0548026a75f168c21b53ad80ce4d1a936c5690aea17ec87d821e8e1b070c1f982430471139e28a869f27561c342b585730bf649b427353ab90ae21643f3910909ce15a42fd50418d3e4104372924ca75316cc043819303e54e9e2d1852510414e96021863d0922112a9d1c6830c860b6434a53a185ae011c06f539f8cc6222a9cec2d926c14cce36e9332a73705ec3d053999f6e4e5e73d82911fa14d162d29345086d4e56413880ca68b4d14406537188ce19aa729c1e70331007e008801f01b1391e729829d052e0a847234e53a6e20a7c1498e52a6e34dc47245393a7260b041648f9ea7273ea41628fde9d634e4c76482c91d614e4e16782cd1f51417e332905ea723) (ReplayFast.packedGroup 6 0x48528f8c48923e152664138764a8ff199437e947f1085525e0b68343065152560b683b2a92713c42ec54918c8609eaa47c5810b060e02274c0e709d1523602e808ea15b42b41e7548b86e60cb2a44c2f712f90dde1be8385037e0caa1bac37706ea165aa43c57d0bb152163208566a7574eac38951ada35a210a22cc6cf08b14a160799284a9070abc1da548197c60fa45d4547f8f5e463a964c777259151f637087a306b60c1c1a6547b8eee4484a0b547988c6141aa2cc6dd28b151de2f8845b217951d633485e108624802a39c5a50bba1b44908506f8b0241baa38c3e9243951be2d285fd10161f748909238a8db18b424f4d2388b6348aa35c03d08460e1409e946980c20242908c51b086248442fd54678a06141c22d8546a8cb17cc82e83b4a3eb44442d891f4a8c7098c1a454618da2157221fc5b1087d517e2ee931ca8bb448c98e545b9ca207caa2cc1a9230545b633192a6a08f411c2bb916ca8af002c00680fea1c716d429990e2909f0f8c427856d20b146be10383db235e51528cdd19b0df93fce7f98f54a8a3041c8789450a8ab081c1ed9074a52b16fc94a516d8bc245b2427c6dd07c6103483a87b70b96213aa29c5c913ad51461f1944fa436172c8dc4ff38c0a3fca819c3db0352376c8198e82a89b16b437e48158b5a2052955c6630b52178421886d12555512e37086dd18715126215854f0b2d511e2ee85f8a88b17cc2a680a6a887033c0698026a3b716cc0c691daa883142c28d8ac2a403167c900543fa17618ec6c7543d80de118c2a0543b863650e2766c57b0b1207ca749cecd0aae3a4aa1cc1b502e54a2e2c0928aa86f06e4037543584d209941c14ff18afe3fc2a19c45f00dd3aee04693eb1d7550c6251849d285f18f485a51618b3e45824d0c5230a3e143c4d0542d8a9217843aa48839106220401350a98d3e2d1435f85692152208a5a2c6dd168950ae36786cd06261cb430653cb83764f2a37bc6f70ad61bfaa14c6dd284f1a7c38991552601480690086fea84b06e404281f2a84714d490c52438dba1c1434f9242a84316d42998606a08f16b40be9046a83f14dc303857f0b0614042eb8232a83b178478853e784ca4f9aa0dc5df25b95066370936ea29b16948a648a5835a2292a0bc5ad230d32e62ce8cb8a58316b496051418b46450290ac5ad242947e62d291f88fab16743ea51498b4645226a8c6831aa1329628a8ca4944b288c512454b87f243f2257c5ad22a1059e2a58166884f109c25754158c9242ea9bec1b726f94e8605293a0a827010413a540f81560aca877c38921dd49460e19250a44f0fdc913520b8b36176c9055405836e5012a06c5af0ac139a62d88e68a3bb0c748ee540b8d3e4cfc388532b8a0a140c231932aa81317e4292880d280f209c3605405847e44ba85ec54d217945a63769168a7ff018c23f8464a7f708342fa85d8a7f3083411953f7847a06dc0fc90f722c5139e38284e6a7db3dbc2058f54a7d7187430a866ca7931b949d353bf871e108a9dec5af2215420e21686230856187429b9082a38310a4215861d0c2a16d429f866d0935423629d8da2a1071aa427f4fcb8b1e07e27d4c6a90a0d3e5e038814e9d2b1a7c4744e5b8bba3a526bdc5db10411ff67238d7b0ffa3e5c14d8e5a9d7710a42158eaf8b721282705d313209137967578eba8e1f0fa43878dbd8aee087a6dcc5f30a9e10ac6bbc6ed1aed368e214842b1b2702346bfc5b9093935ee7238e6f1f520a447e54d778376165a6b8c1c30709354616a86949a4703cc25b85008fc317942d5817b0fc134362f78b4a9a130f948944cf58ece43cc8d14cd58bde17d41294cc78b7e172c84648ad8b5a22b48a84c9d993a0b041648d7a993b35fc1628db298bf163462f8aab1a46107c6a88cc71ab1317e5558c5f0712163420f8cd498bf16341ac462d809219043164aab8b1a00dc6a28b41155633e462f8d7f058a257c6d94c5f8b1a00dc6a28b41155633e462f82c112be35ea62fc0371a8a0b245a04aab806e4e0c2be803720da33d41a38561068235145a0858d0bde17d4023804110c609541c58c9d0bde17d412a838b006e35145a085d10be634346848aab078a379462f4d098bb6166c2fa8d09163e4b7461b4d0d8bde17d412a838b006e35145a085d10be62aa41e28de518b534262cf86dd0b1617d42be901d10161f7437e865d094234244ad8669185934263348b14993b17cc2f785f5193e326c58d8c3312b6327267ac0371a8a2d042c68643210e011c02580411b46218e6ac82cd19e916362c685d11a1a0f5c1da8d7727920e244318d091b7217441eb83b5277a0b142f885f31b260e845d6869f174934262c685d11a1a0f5c1da80371aee4f241c488632706011c6dc82c71a11357e0058d53801a04222c6d3bd1abe35c434f8d531a1a351401b85d10b1616342f9858f0afa2eec20b83b51b7a0b1c8e08d0a9ae335142f88bb3082e50326afcd0d1c164efc20a8d709aa7351401b8b41082e00dc6af4d0d806e420c34182b7001a02949c18d531b1234341678d5fa77a382c2f885f3168e1a7c5a74d159a2a0b3c6c94d539abe420c43180370d060adc0069383014a10846a95085a10a0ada431c0370be617d45688b4f10c60fa4a018b3ea7c30acc15a800d2109420e01b9082a78f09a413383b692bf02944af4d379ab2)) (q (ReplayFast.packedGroup 6 0x4386a6e81a905ea4382a2ac6b51ee14386a2a907503fe2a72177d0e105de278c1e489ae85df54d487082ef0e4254fc4068827100e041cac0958713ca40a44d75587862a0fe487e86ed076207f42eb8719043e08840d280e3070e508c8ef558187ae560437695858e321a5cac1c66505ea1aeaac0c3df13c954d68709580aa6716941ef9535066a54caac0c9e7077e26ba7bcc7171ef154fe2d28801203a17f44df85dd221e26ea9a1c66505ea1afa870c2ef21c24d0c0d485a5101644848c7953f2b0202dc33e8b84ab03295c0be8a64aa7f16944059121231e54760ba84c2a23709a413383b0a1c30bbc870953f0352169488d951d14d619f45ef553b90024074564551d8352130c8878175231e211c8908ac128bf202ca2f511ba2364d0ea2f8801203a29948878a60a23706a42d288071016041c890918f03a605d403884c32a3a446c5cb867d14b1446e0d483150dda0fe487e83b10e3207f42eb821104ce0874071942323be414c9a583870c92212c989804f2afd4086810951d0eed43860d4934307b640cc1de83bf21c2515488d8071020e0b940ba88070986517c80e8abb1bf2293a9a1d34328be200480e8a97221e2a6a9a1c1a90b4a202c890918f02ea130c52d867d174d37e629d953a85df2f0c4f582ef0352297c05b8b7e85df56044f581a905de19f452f42efab0654fc0d482ef03fe20048948847100e202c1ef8175020e448410e81d301c601c45e085671bf2135c26e81509bf341fcabf8b9085df06a45588ab72b0a1a4c3458a4b05de4d0c54283df1bf14d0e18a854b07f24d0c1d85585955a517c2ee851f100e202440581070f9e44848c781750ace10bc83f84c52afe17248108a84ab0706a45d083bd21c20efc5258107100e517c3498aacab0316942d68a1aaaff0c541a7557d80e205d40f85573811a16e49e59573180d55ee8938bb6aaf3460484a55778c7a19b2abac6ed07f21c641c391df077155ce8c291652a0d55c68ed8026aadf147c54185fb2adb199437091a4aad719048854be997fe4a045f45569808a066a3f5c7eb0efa08728c9c3f90a960c548c98718aacf16b43708732a0a314c4828524f8952493aab2c6e12295558e3708b8eaac3149428a8c62aabf21543ee86f4a06b06a481a821ca9eb0bec211542b8a3a53d2788c5e10b3e15240d986e10bda19a4a3a9281299a1ccc41c883b08aa457c878904506b6486c788870328554a062d49280aabb198c4dc52dba5b6486aa1dc20f28754a0e94184de9eff19cc7c58f01042a155c7528f7f09b24a32aadc3df036641d2aacc2f520ea15b48da55578a7a418a3fcc7f91059421602380a505ae4212aaac0d102a11d2e3a58220aaa71854013551d83525472aa8c63304b5553e0ba89dca1830e2c860554d855e0eda37fc07f0cd21bfaaa5c223081a038c1728156aa9318e412d55478db24972aa2c69724f9550e1ef8a58a69b0e64a5c5289a63e036a220c4411ca24c7c9a680508a17142c9445541862a152c1d88267212954fe2d283e30dba06a4a288cc72a7b201ca9881faa3e71a748f9553b81ae0562a9cc52f0c0d54de2db8606aa671b840d9835b0f4a44243bd9532aa6b471441c8843020e4424a99d0212a6317042fe552f8be61bb40dd871909e6165aa96c2f9125154ae179893caa53426c2cb55278cc616a43ee92590ae6450aa92c33b1e55548e33986651f15548652b817b13c5547e1f18b8aaa3b1b841ef94e8aa370bcc206551987ae1032a8bd2b3192942a625482f5215150ae0b0942aaa2b12a417a86652151544e2298732aa2306e4a52550faa0217628ecc6ef23b149f6376927ca0af199482b9150888f190422354fb81c653ea8b0d15f22c1543622d85352861458641c9160aa1702d417154f388b614cc2da94f3114d542628e918aa06340c450a55078cca1bdaa82d0570df1540e1f189f6aa0351941da94ff8d1212eaa7ec7d308e540c62189030a9f70b940a754f98c1e1aaaa7bc5af2221435621590d488d311a42bc54f58bc2198c78887d5208a15cc41d9142a1c71b7464f48a78a66116c2da88a721c553ce320863b093549663e9925908e553c63398f82a9df53a441ac7bb08191bfe37f88351d0547361f18bac8e971d2c09050319efa40c47c14815902a47343b2456f8ade1d52a76c63b0cd553ae17a8665235d53a63ee91210f4612bc741829906bd537e1ed94dea9cf0714a5254e587be2e62a27c10721e2513aa71c5350919538625487e30f6a15bc88f54df87be309aa6ecbb729b70f6c5d454d986723eea313c61d0c4e1bc4a2454d78c2a18743354fa98c3a10ac311842d1f51535630b861f0cd9534e02e80fea9a30e141be86e9065524c603e8930a4e7013c93954cf8cca533636e870507d2469aa65d49d184d41ee308907aa9930d1ca63c04b04f54b2e96583eb06b55316366860ca98701e440a54c1892e19caa5fc17528f952f60258274a71b4e341a554bb85ee3fd2a5cc6651ee552de0b6832aa96b51644fd54b38dde1ba481352e18dba4b8490d54b18c2e189434a54afa1be42ea970c66525c152b6142828700d638caa55d35d090152a620983b2a94f02c415d54a588be42f2978c61325e1528e131826705c5133e1348321212d132626485bd099d5286878921aa93f527c1f483e5189d527e63e83eb184d527603c949b8cca) (q (ReplayFast.packedGroup 6 0x6a402d846720ca19cc17785a90cd21c0403f91c30dfe3dcc81981d3242a1b642b986df0db60e6c1cc875f0eca041c3c6903908ee11d428486070b060b9c0ff91b907ae473418a8387081609fc15142e78c6a0cbc7218467175a0c547b4830f0f3e057c39687350f561e2c36a83d30aae0b9c78082a32722014c1404469835216a42f686dd28a20f8c0fd88390ebe46e42e286fd1d0611a43bb50658e420bbe38d805b08ce0bbc414c39b0ce6455a177c82900b6119c33982ef0cc63dcc1cc83f92a7e3dea177c2ef10022034413880b0fba201c08385df00b607fc2d486690ec61bf42bb9581043d20a6177805b10524384a758a0890530efc2ef876313cd0bbe177839b2152016a2f0d22f16c50bbe177805b08ce19cc332934d07f21bb418a854b0e323dec1d8821108163d7416a906485df016c17785e1105146be17a91ae8bc317842af9240a87715046508f82a4831d8c03f85db20662e9a177c05b05de0e6c854c46720af19cca5c42ef80b6119c2c1858105de4774339934d07f2464c18a87190d221a3441ec3870caa4f9a177c05b08ce16ec19785550ce61994a91882905de20f42988ac78a4a3e0a41ec5e10ec601fc2ee9033152d1786a7589b485df0bbc25e85e09053270454e807f206517862d48525275e202c3ee87d30dfa15cc36d847308ee00bc41e42ef88ce15047c1944119422af202dc05b05de449c38d86750b6e181c2848537105217842db86070cea1c6c28485b7158e4f2c1c5814b05ea3fca563d58f03fe30f417a955a909f0bd44274829956e199455690a9155d016e02d87208957062ca1d405b905212ac177805b158e561a084c14f02b214d40844ac783fe419ca72955881e75434079903c905312ac53347cb85ea415a255c7cb05de12ac5638801100e041c92094fb1002201c08381ff0b4a16e40468b430442087c17280e3034a055c0a781f30a1202d40ba8828a9f740a41f18b9ca4832004404876d100e041c0ff85b9011a06ec9e581f302ea0f249e180b52a3e53ea563c5a5011a550c920953b2a661b744ad8ac714da103417283c7149237e454385dd0bfa201c40590f10fba55d638986b30df954ce53f9533152154ee1ef83e315214906aa185b9011a06ec0f981752aea490436e953a958f1694563553b94ae42e453252418b4a54ec53f8ac91012176c3689240aaeb55d48cb85a50f6e1efc87891090bfa16fc2ee910f24362b02abac3e314d5550e04685b92796207452c895b15924b6e2ed941889570bbc3e5805b09564b6caa18801100e041c81483c916f1550e2558801100e041c406882710121db40ff808d2a86459c0f881a50b2a05d410f821d27860f5c07180b50e32054434b85092685550e4008807020e203441381ff0be616e4046954303224a3c0f981a5043e0f5cac255439d7620044038107205220243b685df03fe16e4046954302ea062c0ed8343278602d4aba94fb968653ec110557587ae0ecc45f85d504224dbc86a86d90b2d550e81481ff0b7250eca1281f3034a087c1eb88bf212a009c1e583b5055e058a96dc2ef00b61f2c25592db2a85552e0d983df0445550e2d2952faa860bd420687bf107e44240d9954aa5b70bbc3e5805b0956207496d54df8b72064c22052db94ae54cc52c44ab8b7202349e583f90dda1c6434b8c250956200440688272b05458633286ba8957295c255901d14c912ae40587dd0956299282dc6ed0aa605ac0b691d12ae930960dd83f90dda116438c85b91b7217cc2a68e69217a52949d491d108ba42548269575064618aa3e5c7cb17852b1e3db87bf112743c488492da911f06ec37683f908b21c642f9854d0b6636e42cb90950ca6119427b85d88f971c843e58a5f1002201c083902917211f2e177805b20ce178652f83c916fd12ae368950688b309a41328386874f0fe437687190a9a06ec2f985b30b2e426c9d483a702a2055ca2287ca874f16cc2a683f92a5e150202dc2ef2b1a3094a6f83bf0b72023402d93cb077629ea185c6e122c2416a02dc3db040e02342f6888f11262a340d986e124ce4bf4aad87750eee29ec1728a510fba1e8c40e8df906b60d7c5638abd074e0c2c2a4859f0bc21d542bc91c5095612a4323805b08b1537e2dc808d153a564454e81ff184e537c0d986e12052556c1e4877717f21f743d1881d06be31e42cf959aab234f2c1e48bf8984b5634a758c24aa9740745454c2585de56446129533171930961779591011a565440e959d2b3e201c40981070f82309429d95992b2606ccaa5559f9002407454d559395022d0c1728df907962d6a612ca972b263092acec2ef0b4a17742fe88130f825644acc9196ab370a5c37e559987be2e32acbc6650d7d56565f38a6f2b2740a487d8800ab2356441e48a5aab2302342dc93cb16f5563e17a8665109d54d6a9a880cab1b2e841df8a5eab1356241df83bb14e556265f983c915294e569ca86beaa6b209c9a142ef85de19d44f585ad05de19d438d953514be07fc881817502f653dc5e0553587c62f1a8e6c3db0e364732177c2ef13e60bbca9a9588ab1707fc0bc9102ab13299cac3c3c9170d54d617795350e022f8aa9ad53505de06a4a9f82f520ea07fc533553f87ae539447088dd062a43f437683b104221c6434382b70816477434986911aa2409c32486651eb954d617789f305de) (ReplayFast.packedGroup 6 0x437c33643a7874e1c823c5c04d09390e9e508805b0abe0e9c0468bae874f0e9c3c54c858b4a176c36892c52a0d1e2e02d8bb0874f23fc2ee85a50abe016c1d3839303e2438482d8c8522ce06940da878b03fe06842fe8045009a201c40693130a3e041c413865d043e08741eb80e30e32053c34b82e50d7d416e2af88ff074e0e4c0f8817521c217742d2805b0b6607e40d2878b03fe17f44038809101a041c3b68827043e08749e183d701c602d438c814f02a21a5c17285090d791e2e2ee85a52add0e9e47f85dd0b4a157c02d821903760e9c64285b9228a1e2c82d927d03421a5c005800d008a17f4406882702120b9428f95968f17157c47f85b9228a05d42ee85a500b617b428f85fb100e20243b6904524be07fc9e1926f0a9247e42ad8bf1097e19943da83a30f1549be60283c318b1497e28f855f0b7245140ba805b24be47e4538525f80b62a9a642c5a517fe321464086d10bf630968539506874f157c92f8c25074d497e47f805b14ba46be5be912587862e7a788c3eb1e2143862c0926e91ff284447f85a921c2177c2fe880b0fba4a0487085df11fe16a42fe880b0fa61f74233855f103a016c8548c2f0a3619a489291aea15342a447f51c78aae3c02854c55f071642a28e1c3a51e99438647f85a90abe016c8708aa30a364d5c8dfc80b23271f7494050e1a326207487081f100e216a42338c810cc62a8c9ab880b0fa611e42188aa6a3270e2c54150e182ea2a8c9438aa691ff419402d8913176e177ca0c855f011a16e49e588fea0630f145a04c358cca4542508c05b176d283e0da818b03e523fe02d8b8e90532074553455f91fe419402d88290abe14f48318675175e2ed40bd86730cc601fc7808e43270e4e422aec17b0ab920a639090650abe283c233882908ce19cc3318c350dda28443499192986b0e647b94a118b5a06a40ff90e100fe074c3af810729ba46e2507c05b20ca283c0d48c35142206741cd903102f63bf261ac1a9237e4c4461a86e118b546fe64d8c33229f177ca0c4a1180b64194507925f07ae28442af8baf0a7643f493e820f282a453c0bd86651e02066c04491c6a29f284493e805b20ca283c92f83d7062a0ec4343855f282a43f410881a91936199442382b7042a035c7525031993602dc6024a1180b64194507925f03522ed433e94dc941f157c36fc05b221e2eba2afc05b0dbe19d42af8a11141e1474331871b142e438c509853720c640c2871c6630a3a12a4229869f0e6d157e02d8bb100b6419436f86750e36157c5d781a90b5a470c82790e298b716b433291bf1131157e62d86df0b5e157a62dc6df0cea244e02d8bae921f46c496448ff80b627a236fc05b0dbe27a23cbc0a701bd1dbe0ba91f48dbf1c840d4906500b61b7c87086630b5a1e5a36fcc5b073a16b40d4906503fe016c2f688ff24be0f5c950890f1226323c64d86650bca411c0bd914f23de226436686cf0ede20943b08739042e411442280c307a2156c37e87ad097e130436f8817285a19dc35c52a1835202dc3b3880d104e177c33e8847191a30140ba851f0cca50648ab8c3316820c54abf82d9076123fe2d681a903fe23fc64386651cd24a841cd8c071ee605e433691030dd619241eb8718a54324542f985ad03fe130c0cb8175231e440c39c83d7108a454437e8c350db2539caa048ff8bbe4a8405b84c3120223fc5ff86730cca5064a1d8c2d23ba49f4a4286a298b7419402d8c5b0b5a06a433190e10f2f323c8e1807f0a3a15cc3cb50e18bbe1d8a62dc05b20ca16b40d481ff0bda438492f934d191e316c64d86650bca05ec8f788990ede1d8410b90450746156ca20c4bf28594d360d4867d176943862d681ff269a321c87084c2a69b06a45d784c3254305d4423525f835207fc8dc91290eee326c8908898a48344442b385b120fd48562ed817d0da251ba8e6c6d924bd3206292851f190146de32090b4a35f30b48c58c32a34f0cec7db515785d61b02870c17529ba440a832c05b14b940ce0b68b6d80960682449c0d7029d213e29285a9239d1efe3df9109275d1f2e29284368f3f15fc28046ff9072224c42146db92b626ca23ad103231e1704a2e42e78bee1c82151c663236d016e02d85a90cd21bfc0ff847505ce016c33486ff08ce19cc39082a30b6e181c29b8509224e3dcc2d486db07c61e7c40e838b1896311c62184530faa05d47bf479f87c60b9c37f878d87922e2a3c5c8071016041c3ee8b6d043d1cd61df8bac8dff016c1738669109e29aa2e2d2a10f7d0bbe36e91a685cf016c33485a905ce07fc23a805b05de1c6c1eb85c529c91b6e81492a322a10bbe173805b0cd2119c15186731ee61c6c376838b0db60fe438c869705de561a36dc2e700b619a40ff871b0b521b6ca6e84748db719a437681ff0b522004403880b020e1f7437e8577043e0f5c38c869705dd0b9e151871b00b619a423382e70ce63dcc36d839307f21bb438c869705de299a36dc71b0b52207483386db2a5e1f2c54646dba0ce0f5c1ef8a8d0b8b452caa382ee85cf0a8c38d805b0cd2119c3398f7305ce0e4c37691af153a0bd429282ef275e1a5c40987190f825462177c5252a6a4eba173c66908ce19cc7b9871b071653ac54e956515010a8e151805b05de16a433482e703fe540c23ac2f50ee50b9e02d866905460bbc42789c48547))))) (q (q (q (ReplayFast.packedGroup 6 0x14842ff52918bd2177494852c582d60662902c241036e4814a12522b8812016a8aac6ed0e3113b627684eb0ae648aa541c0f925b116f61c6916689df145c5418807258a16f2111c223044215d42bb85c90b9613bc8aa8714a85b12a428880e70bca02fc0ff821d13ae1dd2a12c1b7048208e2a0fc46f08693c5e16c82749e133c5c19d8f08968f2d1c5a7428b851608249fb4b47968e1ab434f8f5ea83b1a0c0ad540b92b61c745a7540982f6440a9b4c51f09894d5e2ef934d8dba4dba996c5df10314b5e9fe81f8a3f7177c2fe4a838fc6041c54147eb85e64b5a2dec5ff086e16f43f544e9a3f6201c27452d9848a507a832c20f20c915662cd8558a4f31ba493c52c98b3a5072864c5b928491a2634494a6a18f0dcc1d590c721920aea953c5a9254d4aae2a69368a2e716a48b952398b5a48e292fc1bd2659413e2d0904ea4930bdc333812308ee038c22885732492141a387c20721e2041c382870ea4770f8c34f8dbc8b83195471645698366497a274c0e70a2e4aac21b85c10b7a15a4110923b09d132de65b922918891fae2b687eaa58b17042ff47eb81ce1fac27552b987be2e6a949d22925254ace29393aea557145c2ff91fb100d36f608390f10e221c4c2e58dbca553199ca0452a1a9220b8a949c8070bfd43ee87d85fe9ddb448c0e644cf8646133a746ce8d02323bb2940c5530aa20ca23fcc7f90da549be3898573281549863af9121020e202c930526b88c21402483c525120d499629592b8a4c744243bd9261a63a17048dc4cc78b4e06a41f586e525ba331c2e081faa4bf1b940fd5259a526216280bc07f202d47ee3f1810701ce088c110857523f532562d28c948dff169437f522d998e06a42d286dd289e54f28f2c1a503ed348e29a8d22a39f147c47f51c7886247928bbc5b9262607da8b6c5a5231d45961ef840ca2af14ac4b851138a9e4b62854c52b086d2656292852b1329423633186b8a0cb0c84a1c503f84d2518a788c085209532e62988c9f8962140a64dc6d1238920fe2d281b307be20fc8cb4c958bb65182641c1a9268115662ed855887b70f6cacc4c338be245da603c7e3020e172c2e3926a888b11142b04be9a97e202a563c0e724c92aa604a8aa58ce61ff2551c5a50cc61f2c292880b2a9e473a541c0e724c615d42764a1185e21b02489c4b10a5a4a5a485c4a901ce49aa47fc66522ad1b7e2d2947e874f1b448c291650ded03ce190817280b7157c1d3912714221b7c07984670ce6198c02d83931ee5016e02d80f30cc6119c33986df0b520e9c2af9127037623fc28490650bbe17ec3908d6d1ad6202c376890b176a068c5be490b8b5216cc889925891ff03cc33184670ce62b1a414ce851f7e0a447ea46df8abe0e9c8938a111052157c40e80f30b520e9c02d88ff0bbe17f4404880b0eda1f743e9890b02ea4f0c2ef86930dbe0b345a0490b8b52119c33986630dfa1bdc2b986e1186614948e3847291ff20a42af881d01e6016c55385db0bf2202c3ee926e9053157c1d3912721511b7e3319408887b177c81f93c281e710f407983a7122614ec2af86df11fd10f607989130dbe157c1d3912700b610f46038c9b0da255cc554443d8abe244c04685b9037607cc0ba80f3074e14ec36f805b0b4a10f40ff85df0bfa201c40481070eda20a221eca71190a2a9a079c0f300b6157cabd83a681e703cc0ff855f122602341d3853b0b4a177c2fe88071012041c3b6843d02ea20a69e180b502a2038c10e87338aee4dba21ec08d0b72283c29d908d284a07cc7f881a50946127410e94d5087a038caaa802681e7157c489808d0b724f2c1d3853b0dbe449c02d85ed10522a0c55485db036603cc0ba86e10b3e15243328c350e6620ec228904524c103ce2cf8887224e2aa404685b927962a0c507853b211a50947f8849d186a10f44218027221203cc96985151549241e28a8c8291ff16e40468393228a459c2c981b5093a10f40d046df8dbe0e9e2af805b15460e9c2d488ff191e16dc38d86071926142429b86dd1916114c34f916d255123fe1d38be90abe016c65c88ff0b6e1c6c303944b0a1214dc48392ab2459241e2af88ff0b6e0e9c38d86070a1214dc02d8cb917d2198c64f92b3192a241c618890b1e21327ea2585a90bda327c61c8c990a9206cca894cb9874e2fa42af805b11fe16dc38d86070a1214dc65c9133245b545c64f4cb9a45a198c9598c03192a4f2c860807102ea32e2916cc0b193e3264860866908a644f60ba87d491ff0e9c5f48aa300b623fc6038c9b22671b44a3a4c8d8b1206e489e4be980b6157c55185b3074e2fa4647871b20c6324c28485370dba549c64587e510aa48b25f4c3a700b62fa439090630a1214dc5dd92b317653006230859697d3016c551871b176d0e9e02d83a70cea2eba551cbe90bee0e9c47f805b180244cc6468aa30347068c80e513380b617dc47f83a717d23004a398bb4980316946008c050a36177421885fb2266202a5f4c5f7074e016c92f8be92aca30ba5f4d25f0abe17dc1d388ff0b4a016c28d85dd0bf6202c3ee85b308ce2fa4885911121460134225861320262582937d2811505497e02d855f0bee0e9c39085b3037615342d285f30dda165c228866324be2a8c2ef85fd1016149492c525f8b4a146c2ee85fb101649662d99258a49b1a7c926911ea0b7) (ReplayFast.packedGroup 6 0x3d144af8e9e9c4b389477e821522763a7a712c04b270537e61df90309ac752142b3911109ba16c49224a198e2e1ab24cecefd067a3dda498c93100fe01e44ce49319262286234ac2bd0d29333e2c1836f199d35866b18d610b2d05be1b7816e9aa70e7c1d28f46999f3894146806b0b2d332e16c8dae997732ec77c8ef3051e3bd265dccbb042a3a5a65dc2151d3a0a3c74c4cb7996e0ce419d83311e2532de65b8333067a3ec265bcf07066a3c32659c4930ce532c6363831098f303bc3a4879498db16ac8a94c498b7243540138085093930fe0998b5d841208ca485c7e3020e07fc4854b35837208f407a8232887702342dc843b1d0e14eca6f849d031a43540689216966307d494f81f0960f1b94965450d8a1e509a0c1c1610305139e17b82f512d10c2e00b801d0205087600684e6821308740848b071d760e3ca998ccb04920bec20983b1055e0ac4185850d01a64254a54430b8016005c0d090c8843b2c1c75d838d071e54cc6658249011a0bec6fc85b9043a0c2c86481f3036a0ca4309861b0c424c4c85190b505c60034286430b811a092417d8ccb2a662c1c1c78ebb043a056429a814f021250141c68df90b7205b480986130c3619b497284a108be354c0d0421d81a643145984109960e0874a998ccb0212034c1858ebb071e092420991cb0e3e2bec60e8bf918361c74a678c1e9653143c92648af8a1e50a2185c2492a662c1c75d8109166205d417d808d1bf2332c10e80d3071a104c45791cb0e3e32cc61f8b2918da0c2c6584b31811a16e486481f3036a510a457c249071a3aec20991cb0e3e1c745988b3515aa43b46248c79115e32ea59acc7b07862b2a084cb07071e023412482fb029e3aac0844b3196122cd45948b31166e1b94876410984922c1c1c690c9050a02342dc824903e606d47f890c905f62c1c1c7814f2a663aec65b8159199e122408482e300a22d72084c1092921333e25090a30ff932de17d8249011a053c75591aa821300340844b3382d6084a583c2fb0492023482481b52a6606e475d9443029e06eca1d81f11996042400680a90156068421182e3068a1c749f9421daa66332c124808d05f637e475d821d034a06dc0da81b928862aec5838a6915e20564284814f01c62b22583c5a50492023417d8df9199654cc75d821d037206d4a218abb02b214d4284814f01c606ec0db81a50bf6201c40587e30fba2ccc93d80e3186a2c1c58293010d3e1c745864b3394b2169461a4abb8bb617742ef8aba959307fc90685fe843b02342dc824903e60874005804b05f6034c00682e30d061436124808d0212501415d44e781564a8210ec21d2a26092404682fb1bf216e4665950d03e605d48b3838d071e068428682fb1bf22b24599954109ce2aec8fc8a7489cf1c2c2ee84e696672a3c55f8ac514820fac37285dd0952147c34f93aa965b1c745674ac98e3a2b2210ec08d0492332c8b385b903e60e3ca8981a10a1a1c7410e450d82d60bec98682331d5604b4a36421d999e183c1249167071a0e3c04685b903e6332c0d08017051a177ca8982fb02ea08743fe90a3093e1424273c6651db50876667860f0492459c1c6838f011a16e40f98ccb0342005c146816b0bbe544c309901305f637e4a868175043a038c0ab814f0a1202d4a9f87fd09ce4e841db421d8bbe02342dc950d049207cc0ba9167071a143484781ff016a056428485ff100e041c65b8c07043a15c40d99291188114361c785b916562cb459984a90a1a1ff4969953d100e114495855138c76333a76dce271db6544a273cb3916262cac59684a909cd3b6e71391f91db52b265648acf190a29fa847c43d0ada423a667c24922ce0e3c04685b903e6332c17d8df925ca09eca9a845d0942193c0d08553199e437aa9ac24922ce0e3c04685b903e6332c0d0838d002e0a3413d808d05f654ba989c08d0cda4c4a665cccb2a67023417d826304ca187c30b952f8cda1ff2665cebb1995548e36e8e5a9997092404691db2a6a034c067944321aa0bec2dc808d049243240ca80d30372459ca9e8e692a460e342a69533091254bc66594acaa6706e4046854d0b7254cc0ab4e278b4a389aaa0ca630a1a2982847c1ff211e4f0aa9fc5df27861db440485feaa7b428c13d863f094149ee0ff85a50bbe49eaa9dc5a5241d54d6046824905f6053c2dc8e6929be20748ed854d04f60b8c0558027037254ce033952f999e52bea5787fcaa4702342dc849d094204b4336864f286d54661228674a5b34b64a8bd37f02413cbe7978f229837167c2d28c1aaa271b743708beea14f169433185f9214e1bd2a87c1f903ea017401f93b0aa07098caa9827aa9f7010431f827aa9cf154c2a681a0a8b716cc0c9945aa9bb03540ac54bf836e43dc11981570412458aa5cc1eb011d3aae755804b2921529e05582baa8ff0034081547587f608342f9950ea8e715b42ba8476a75b083488b921f07694d1e9a393ad038208ea220c5b108812d1e5a082ff05ea19945a38f5d284219caa05c215030d400e5a58b3d169a502c5684fbba0060cc47dd4d699ace35a42ec4fcd86123f32a37c5a5086d518e3f190f109d951860ba94f6a8bb00c410a80c4818f026406354519f463edc14b8f909e5f3d5414e8f729e4f3cbc77985571e4d513e71992ac86bf1b941af543b836e08fc82452d98bba)) (q (ReplayFast.packedGroup 6 0x2962104c3f107e60fd41eb882110320e3c10488d11f5e2e345ce8b9b11861c1436e859f051616dc6bd8b989f5f20641c78209036e090c8b3882107e20fd41eb8faf0bb6166c7e6914d26fe3ffc5d5514d87ae0fd41f881b7048620641c7916704123ebc41085db0b363f345f28fffa37e4b4a7e6cbc726fe2e827d7c1b7048620641c7916707e20fd438f8be317522f0c38f8faf17c1234640c838f036e090c8b383f107e60fd447388bf118a23444718fafa346464c42a481990420fc41fa8819175a2eac5bd86d114b606048a68c9b8e3e2ea240cc82107e60fd41eb8819173a2e6c5bc870514b252848c24819903222ee5c483c314d1206645d881917831c7c5c34819904222ec52b85e307ea20645c548bb87ea0f0c53588210b3e468c8ae8c9a9043104c9fb8243036e43dc1f883f307ea0f5c1048bc10b4622ec5cb8bdf174e1b9438288210bbe299245dc209048606dc87b83f107e617d42a693a90b6607d40fc94ad032a063488380812a0622ec42488bf118a22dc7ff8fcd0612052c7d748bb918e21fc1e188ba9783459c46888d310922f029fbc243036e43dc1f8871f11ba23845d48bdb1092299c1c78bbf87862e1a104d4bf041206dc1218bbe841314240db824307ea03e411985d704121404281857f085611849fb86250d5152fe28482432b562a0c07c88dd11c2105ca5f55ab836e090c8b3871f1786144c5ea4bbfa2ce14542928bbea6374c6c13d55a9970e0f0c53355a787660adc3108328ab4b1d9c4ea4ef38a2a1a7c77955a387ce1e9e37287a72345568611985d7222953be33182ee91370be41f0856f11354cfe0d686e107c253ba728c8511ca2023a3fcc4530a261a7c99f92248fcf01ec33185292286210442190390f5e1f9a2aec55d2ab218d43fc5499a9321fba811c39b27760e123d3c7a7035a408a96bc6e906460e02937c38d2531490e18a90b107021bbc96b490f8352243a111c519044515be87887e30d3e1464937422387c6088a276d2430ade214a111c69f09da039c11155358d3e518c3db54f987c65022838c38920e144de0ff953522f116ae2d591369d1302fc744544f8cfe53e492d50b38bee09327f7d0b3289d3ebe7d7828f1fdd567e7338e55051e392aacec61b0dde0cac1c05105a20a2262a0fc02f283d566e7e8829d1f893ffe1848ffeab333c6c14e8f3aab2f0a6c78d5595853a3e4aac9c3691a35564626b92b6a81307fc2d09408ab1b169c45255878b4e461e0d69186a5db06cc976835aa6c70a1c69582850c3a002c25251f1830247c264ac17d192947c62f1936298f34d3c13a44e383fe440a26cc4d923e103ae10c80ea855b027c2718c79055943362d9910a807300e48665585857a41b2ac1c01501b137c60b08df0ab03010c95b557b858e0b3c78e5573858e3d32ab7cc6d2ade0b341608e9aaadf31b47a082c71d3931b615e80dc9067155c01c81610d8e0cdc4194815835216b4331852900f62054636485b8496016a3f3d47318d91df612290e68ef306b48d844ed8efa216c3bc87e701ce1a7c27647ed8fda4b229a7c04f269d557e12c8257036e488aaadd2090b2d3bce77992d2a6ff1b9498c47eba6fe1faa3dfc7bf08190bb62ef80bd05da54f2aacc17b0ab5157e12a855e839b0f8c89441ab80aa06ac0e647ed8fda1f8c2855555835207fc1f181faaaa70becaa7c2430845551e10685d88abb178c2ae5543832e1102aa0c2e508454fe600a80da8f67178c0bd821687db1c9c3d983ec96d306dc11e93f885d30ba45b4553f885e05d492a4c3f836e08f487b8c3f22c554f6a8b85feaa6b242c3b5523d834a48f2a99c17d220520d68908834a94352843f655138b22127227ac4f50d593c1e0db8f06aa1b18fc82d54d98b2e12140fc54c384d209941be541f8c62507aa54c20d07f60ed2a49d4931f2a0a64414549384d60a7c414503583fe039c81a4fe98dba1c4a731cfe908de398aa42cea905c62d023e1c7c30bf9520e3689364a0e30c541f790b107620d2c8388422a0d341a434180e105711fbe33287eea8db04340e6543b83fe556aa14c0a301b5509e1348267077150962a8832aa8030184a0053f3836e08ca9d5c2f912e94e0617b89969f8f0bd41758b409aef02b40814c8d9d3a043471d43db87b62b841ec8ae2969717cc6bb499fa7023f1a241c667133d018e241806308c92d1e5cf8ae507ca2e3a127c1b5191908c61189492849b2d2c12789d5168e09340b18a44849f2d2c5a38a45049e2b441238b410e362d3c1e48b3b169a2d1c1278ad1048e2d0412289570dba4eac59e81ad07c253a43dd951aa757093c5688b47048e2d0452283bf244e2cfa127cb4d168e1c6c5a786dd0e022d04127895727431994a61531381c648125a3cb4d0e361c7c5a3530188fa19ca965c0f90e194ac6a2c8ba8a53f082c11952918dba557ca38527b875619c2784cf09067a5362926c33b1f5d491619a8fbaa42f2ea41e28a66a02705b480983ef06550216042808b241b009c84a9482a2a7020404681e1255943b611e91c883bf07b40ef859682df05bca5650c9836e09049fc50c58dba429a847c1bb070140c628f85fe9f631604a874f47834207da789c52f193d3c1e12085b71e0e5092786c06d05113c1ea8782349de7518c4034edb837202148244eaba2aa1bb49dd83869c4b389479182c5059e) (q (ReplayFast.packedGroup 6 0x4c3c9be819889d319ec1d282a887bf451c2ca911684370fc407c931482ff068401381b9109102ee2f180bb02fe085a012d0dd004a1c7429c821b2b6e239446b805b07be2454444886b0b4a13bc073920f0d2e06cc93e88f287bf4374012871d0a7256dc10d88e50c46016c46b861d10ca1464355927d11c213a41ef88c2804b235c47295b7043614e4311861d0d4e21fc47488e10d3e004c01285a523f613bc40387e321e21fe443288d31d7656c478145398436188c30e871b0d4e14e4adb821911ca235c010801b0e3e246434f805b020221ac0738ee08a7356dc47288d70a72102444b805b0446218229cd5b70812188c30e86a70bee086447288d70026008400d805b020215e429c80db102e21bc74495ac902f088c43245798812016ca6b8edf0cc62474111886c843715e410d871b11c1086e311861d0d4e222c2bc821b2b6e239446b88170d3e248c30288d711ca56dc10d85791116188c30e86a7102e1a7c49188970432004c012888329ae2474289866310e6216cab68875033624840bd8f1890e756dc10c88d70042006c08095a910dd205e10c88731246181440b8883123921ce36e83e304464bec42c877b0dba086439086052226205c0fe821f237215d4594888310e621b4893891a911715e410d95b70432239446b86230c3a245438d89190d4e1a7c30288171202220e8e095b504a1205e23385130cc6535c806457984364374adb821911ca235c2fb85a525b61c8428a8437101241142bc88890bbe220ca0c88f28ff7205c3fd4883a0ce52fc4759185121915e647295b721ba086c2fb872100260094010801b107e15e47ff88828af356dc10d85f711ae1c842ef90fb1ffe4372090c0bd0241086e38f88e10c46187486e871d0d4e56dc47288d70b4a086c43882490a2a10dc40381070fc615e44378e9509dd15e628a8ac710c9086e2d2871d0352086c7f095b10af247ec05b880710161f8c87887dd111623bc48e866321de12bc47b488b92b61fe447a90ef11d915e6a6b85e9273e225c445869f0dba114c3f28e150af1086e43f81c90b4a47ec40388e91d2a145410d47e58fca21543fc55b9868a159aadbc89f21e64372ad9d55f2629496640385faa22717bc88951b182ea1e82781c19b1e0543768d888c6843736f4a31821b11b243744384f038d3e3c0c92c8870a33b199c8ce50fb919e21fc46190290a2a43ea7c4c69f0cce3e228d8c8e510fe56cc8d885df11ae169428a85fb100e43c491b871d11d156d62dc842908564fac24d52378e0a48daad9c8e10e3e46c2ad8c5b11fc310a48854fa19fc20b247d04f9d9fba0b247ce55af847a06dc8b355ad924614e45e855a981ce3bc2ab3c1ad2acd55b621493bc9dbf3e2476f869f01ce21baaabc8e500b6227a8d8d1b1119d52fe2a7842b0b662d2a9a5c2452aad4b6e2fb82548a7310a4009842d004214e426f869301b149660bd88d8a423166c908524d9aa63d927ddd24d1f75495e92c91a29d13039c74447118e0a1a7c38851b1877e21fa879c5f5041a444a7ffd34b24f9326e30e801b05112fa62fa81c3289122ee0ff9257255d208606a808902b11e9e376872087eb177c9b78577108d082696d871f117608241f883f307ea0f5c3d3881d10422346ad48ba8904320845c68bad14b61b949bc48219042326c2ef85a50a5617ec40390f1243a3ffa410c5a510411e9e1eb94bf0f4e23444f347a787ae43cc3d38be8a1e7259c80c880b171a06b496791b117411e9e90e90f30f4d52fe5cc8ba917c625cc4f98705035a4b3c90d8bc310aa46c62d891b091774b6c38f820907e20fcc1fa8bab17c225d45cd8be523462164884901913ea207445d52db8e3e08241f983f525b62e744bb8be317be14ac2cd8be52ada4b4a96dd2db297e08241f883f32b5e56b45cd55af8a5625d2ad6d5ad23462eaaad6c85922124b4c5ee55ab878a2cf2a5fd2db29431c7c5f050f3a1e6406296dc71f297e0fc41f994a1171a2ea496d8ba6a97f16942cf8bdaa9430f5c90e885922121c7c10494a117b642a44b854a187ae487442a87dd04120fcca508c3512c952861eb921d10b2442442a87dd0e3e0fcca5092d3297e178c53354a18a565282a5fc3d7243a216488488550fba1c7c1f985fb294330d45cc547f8b3e30d29fbc3c317114dfe1a3901105c54cb60878e1ca37f297c530843114c9464e71c83a51c7945be0d0800b28fd45760d6934122464d6a8a6c19522dd3f363828fcc9fff35ec5354fcda43643cc9ad4c9b8786258a468c9e511a227da5f4c3d7173a29ac5f28faf08262fa2468c9af265a27d23d3c965127a4cb44ba42098f4e0fd410488198e3e2f8a104c7a707e2326c38282090f4e0f5c38f8be10b5a4b82104c7a704121c7c4f947a791a208241f887a713ce278c1e18209135e1e9e468881907e20fd47e68a5707ea0fc440c88d11f9a29ac1fa83f1103223447e683d70f4e296a7e6c7671f5e202c67a91212b1a2dea7d7cbad1af70f0c5c548d1882623425f4c1ad0ece2fa442348d187e2206410483f507ae23444fa8bab17ca33d453448d18dc223449bc8a6a91a316946bd88d102ea06b4a3e88551016468c3b38a5a9af7169446887a114b620864108a6a91a3279c4fb88218e0a4b8213cd19504f120661f98b9b04120fcc4f283f5173a0fc45c6870507ae486c42c91090ece) (ReplayFast.packedGroup 6 0x23646bc8183001609c40208b4119a20a8414a840b1b86365c6db8dbb06d2330a0c1c54d0aa6060c0cd8db719fa34e410a8305018636c446c8d790a9a0d046da8dc7106636fc3ae826105a74ecc24588e11b8509862a688d91af234e42ea8cfd042a0c141a08db5076e371c4198dbf24e612f43ae86c702c2098401880c31b620b341978cd10232033439e873b0f320c4c658839f06a636ec39182d31aa91c8e0618db119fa334408c8d2100aa0264391885f0a76054a0c1c0c31b6233f41668305065e23646bc85d50b1215ec0e489311a7200c410a8db706820e2c6da83b71b8e05840c186c70eae1d6c0af873f0626430c1cf8d211b76368c16981f2926323646bc8305068e36da182c5530aa2175418283b706520ed41b08db6911715342a985890af63d1a182c88b0aa623646bc854d16da33f42a88553065636d41828dbb073e34e410a833314dd0c160618db111b235e41828db706d2365c4988041052a3342498c8d9292235e2182c30519fa222e46c92751af10c1646c8d79060a334420dc04129210c1605a85510aa60cac6da80c311b235e420d8d97060a36dc498804b2542222a498c0c31b620b3405a8d39042a291c95082a10016330c6e148e58a9a154c5b6441b81860a546d840c391b235e416e80c2860b0cd46e340c39b8e030c46c8d79111636da061c8d91af234e46db906d1b7e030c6e18e0d226a33f41a08db5042a20ca061cd3911b235e46db906d1b7e155c4728cd10b0a16242bd865d08de128449881f30836030c48e8cfc818715345b585d3016a030c65184df029a0c12061c0c3156124c62c2857b11ca19742508cd11b7e11bc2e9854d126235540a0814d19fa370426f84c11945239646c8d7911ca190c6cc48e591b20b746bc419f808215342a9834703ce067a46ccd5511ca36dc46c814708360c0a46cc8d91b860a746d84ccf808646da470c6b71b81236646c88e11a712366472803f11b1238647088e51b6e333c6e084971b460252667cccf1b6250546e24ccf8a12333c15e88e50a9a4ecc6df803b0c720ce412d87850e5223842e982df19fa137c10a84c1128a14a421a48e191c235541358ccf11ca051c17148e191c2239674a8ebb1b6236dc72a8ebb1b620c0c75d88e51b61371635a8dc49d770a6c6684ac98c922b2274accd10b0a15ec14f82911b86365c339864f2aee1272749c63d09393a261b493f4999f3a2417f8cce9d13333c6db8e55883635526d1c1eb1aa9333e6d88ccf053a370a667cccf051e365a667c2c91b6e175414d8cd108060da41b18dbb076a36d42058331073e2d041c48b50959315442a7863b258523a633f86aa91cb05346aa48e18276355246ccd550a9a154c0f1819a91ab15342a9956891a715eca4342fd857a0bf2467c2730695231e30786110d51230e00d802101fd13e62f8858509f2176244fc5d309fd21fe9228fba90e305b40cd486585e625ca3f5ce931d89185610683b28a5b185438d852c8c2b14b430a871f119d185629689210036008449180ff10fe43cc3f5452d91c214b4012887101c603e444f8865004a14b443880f9113e038c470861510fe2394aab88012a7604dc40585772b6a1f748a188d290e314b430a88cf11c210b4012842b0a02142428386972846234c3e5880d104e39523f5c3bf118d185629688e1004a10b430a889f0fd614d4a118da301c6219643885a70352483c43f47eb8c2a227c296861d0c462384012842d0856234c29285a30e3a1aa449188e909fe038c09c81370a6223542ee92dd258e230c46383ef10fe108c564838d035221c230ac52d004a03e4432452d8a5a2364104861d0c2a188c47087eb11a61f2c40591210fba0084472866b0cc6333c11f94051ef60aec46383a11e99333e46991a910e10486178812091b314b4010801b01fe219638e89228fd7219417b88e50a5a2384432852b28de204c3a9887f0e3a0094311861d0d52248c48980e320562352296c8e111ca21fc2ef87eb11a614b443895b121d223623f5c8e110ca14ac46788e528de20344138ccf004a10b421586630d7e1a5c28380e30fd514b643f88e5199e21940128013004256d429688d501b64fac18180bf0cca3b2272ad34311c9333e46782f910c909be237826e8eb31d6412d4b478b2a333a1edc3db168d38561fd93ac843b00c4a0540a181420872564c5df1591245628e891489d30b042744df18b5a3db2410c53b104120ce31a883296531684aac4b07828e52e2563c5dd242124be19b8df0807318d401c49239f520092490d08300492476170913a816302c4a7f415ba15618640ad491b835a51f248cd4c3212d24562cf91c6921b146456348f78b3e50aa47ac5e929c111d62d3847491df06cc58348ed842251923e5c5a30f9523ae2d3918e91af148496c47eb8fd6201244bc9ff02f629fa445c04b068e09d2444c4010412101a441c0490c5a137499192b689eb1c5c27a4875852a567a439c87310ea3e9c14b8fbe90eb0a4c1478ffc90e73f547e4829d1f2921be4378e551f8a0a847e8486f90de0a5414b8e7a90df399c14c8ff490db21bc436945090df566c7c8486d851e0a4c7fa42358bea17642c4823490c324bc4998523143d205e133800d004202ac2524745a81e08dc10582b28d4f1d1439d45798386534229cd30f009614e496281a103d2428c88545398096)))) (q (q (ReplayFast.packedGroup 6 0x14061810f033e183c3278d490542331412fc04105b2421a0cfc0050186043c13385510a9e4ff466282a11a9218fc341862a821f099c2a8854f1a620a746a4864f0d06464202cc059021e34c4147829b1a6a4f74662410f800a030c1338059021e2b240cf80eb851e03aa0cfd3bb04bd043e02c82cd042a043c0cf8d1d1a3e0a6c32a93fd1981067e02c8305000a030c861873d20d6099c564819e84bf35d414e8da8833f0cbc1a78351082235d41b18d1a821f016400280c304ce0a3c56480ea80b3067c00280c3059a097c02c82d9243d0166133868700b2352468c810f05b2255c35b93a31a8e14c450c425f859a085416c8a44833f067c1a080050186099c3438059065e17542c3858907664f1412f8387059a09ac6d08d351b36347c2058031042a0e7c14090c284d70b342ea83b3054e09ac69e82d9073e0d545ad42a7852e3812135c21504d634941cf8355150109ae205821500620b34861873f089e0f3c1cf82971bd5097e34382670aa2153c32a862b04e64dca0cfc0050186099c34380591bee34fc2a8854f059a0854522827304be18aa02cc5510a9e192431f862a800b00141348059054a0b9405a85510a9e067c1718273068219fc564862b1bee097e32a82971b39067e1618005033e09ac12f8059065e15341538d8319c608546f78a4f09ea0c3c69392730eba043c29d893a854f0b0c04d832f0aa2154c1a082f728ba338c39d8d8720f20d8427a832d1a3a0e744ec426b9a620d0469f419f84be001402c82c301360cbc0198357033e0bdc6a6863704b61dfc3c290790e820a9c062419f84d2067c56482c3006609ac19784110f0a1d0414e82c301360a9417280b51ad6517420f82f929091046aa8825b0c6e385a0cfc2c300660cbc67182151bde13d469390c30e7a41acaa8819e86af09ac15282e52a150a9e00282c3013615442a982a7073a0cb410a8df9071234fa182c033006234c215fc54d0b0a15ec15f425f800a09a402c825f1a8e2b2435b8d48857f46dc22380430945097e002826900b20b0c04d82a5065e2b2412f8e1119c6380c15f83411be90afe01882e5016a362caa887850e82517417c8d670832521212fc00500b20cbc67186b7033f09a45648e05033e363414787931b51067e1a08df6800b016400282c3054a0b9405a8d3d042a067c6f482bf05c6098c12f42bf90f2097e56486b71bd5067e002832f1a7a01646718de3042a00c4161809b016a067ca2e873d0e4a0a9415f825f0a7612f426b8de7060a37aca0f8cd70292356a182c64929d9097e15282e504be37ac564826305c652c212fd06b065e097caa88d8084bf19fc2a8854f04c6190c12f862a857f19fc17285510a9e24ec42e82e304e62b243158deb04bf195414b8d9a833f042c0878d251ab608b48b54059857e016400282c30136097c6f68d3d1b364f5401882150f2a1d0414a945d2186335c6ad810b1a4a01740cf8dde84bf0afc161809b0a9a0d0412f8dfb1bfe00c410a93d50f2a1d0406584bd060a49cc6f9430f9bfe155c6f942bf85860a9417280b505c60afc4018d30857f0b9405a82a500b20b8c161854d04be0a3c14e829b1b5a36a466682152766293c2ab8da480b30014161809b00b21024205825f0062085415f8ded1bc6377c6ad93d50f2a1d04a2e90c30232349466b81eb061d0afe10a8031081609fc16182a505ca02d4197860b1c1210446fd8d6f06e60e741a082e31b223864524863706ae0afc3d28d2d0ef608b4aa58a2c8c17085401882c301360a9417280b50a9a4f543ca8741019612f4305834124e637fc1828df28c170b8c522425f800a0b0c04d832f1a7a352c69f93d506821e446988d4d20d633b204ec63704b5016600280590c9e02743058d4a813b0cbc671825f073a104404e86b31bd51d261b48d2a882315442a9874884bf0cbc12f4059800a0cbc02c8411073a097a3a4cded29163822208c2c3013602746f693d50f2a1d04a2e811927fa335a04ec32f19c615442a9832d06c60dcc6f7405980b2001469e8315050d01660028d3d0aa2154c19683631a7d00161d280591a7e0e9405a82a500b20b0c17285510a9e15340028d3504ca34bc20886550e921e641c7809d0f120b8a3ccc5510a9e2d04a42878984e64b0a3a4c411074a01640028d350816564c6a14411874a016400284111a69182e3598d488823352c3598d411a910166197805885031ec41e740598586026c153825f0f2a0bcc9f24005874a0b0c04d832f054e1e543a0800504be0bcca2e4005865e0b0c1d2809b054e1e443cc8789000a0d541a987950e9217541528307076e350c14a8cc5050234bc0f5830f00b23462187c22d0f350a062088d2e800b0c3418780050c160a023cdc12f04a11e4e32a829b2b264ff466c43ff845a0952075c2971b1901661ff810f00b203aa3abd079054d1c8e497872d0f260a9a182c5570a9a085453242d3886a09862338672833f0104a5c4183a15a1e6a061c0c311b224746bc40c3860a030c6d888d91af217542a68cfd030609846db819f068234e46da83b71b8e08543918dbf05a61d72391c54d0aae2a6c1cf84131b75098666888d91af20c140618db10306098413987231b86424414a8d968e47030c1508db084c3030c6d888d91af20a8414a8dc31b2e36dc31f864f07122dc48434183818636c467e82cd060a) (ReplayFast.packedGroup 6 0x328a6dfc3f30712108a6dbc71f1b6d36ee1048422915b19944564db7897a36ce5ed82ed85da29926d2c5a51b4936c6942903c8ad71c3c40390a90ada15ac8c148a98bbe22a25b8c625004d26762959256823304647aa489380e2224a176c2ed133a1c742ef8bdf269a2f724cec3bf17690bb61768a648a9708f487342ed974e152c5e5899d16e20bb25a4c2f12a790bb62fb8bb505ce2bb48e490ed07f6557c4b8915701c60bb43498b489b530f2c0b14b8587c22e5a5b8c99d0a962dc45da85f71b6a419c3904b71976a2e5c8148107100e20045ee43ed87da486a4cec54b280a2bb46d4838d07de06ec4ce9067062a43bc858917b19b22dc4a018e33049225c41f78315076243f471685d7170a141c5ef8bdd1002201c08387e3121a2f4a5c2c067270926766d4899d0e3a2f7a4cec5df133a25c429585ff10161f745ee85a50dba39d24cecb85071a0fbc124842305f62674a5e8a22933b09244ce4da9972e453c5ee454b94ca152c5d34da7862a3aaa2f0cdb117bd152e6d48da71b6636a44f88da70bee2f2c12a8db70ece201c083872124fa0fe42a5911b03fa2bb40d48bdd0a5a016c2f089710d4a4af45e94db79b5227c46da8c0526162c6a6dac3c9170936ce9138b8507922ed26d8cbb5039a2bb2399c733282d36b628a94629b5327c46d38bcb1b522e9c20490e7244e2e1434992fe9b532e9c1f78da9071246226d4caed26162e12330c0d10cc1369e5cb8a6513e21d9c40587dd0b4e30d45ee421b8486086a2e2c3e10b4e17126d0c69f276d0ba6409875305d117166d0840d0b7e17126d2d0a91b4743d4a8d4da1a13e43aa625c2092395255e873895689db48dc25484ec988f2a4461e8c4718861f846254d778b6e09040db81f2936f01a42c285d909f235da165c5f5064a4a04aa3428185960a044db4d9da30212c46c547c38b4e1f0a6cdc6e11c4d365e782833d1f5935e67ce82c51af136460f791529b1f34ac9fa814e851b0a346c5c00b002a037a6c3c2c51cb9360e16282c906723c3a6c0cec5058e3f6a6bccf9d05823e9a6b7cd6f1aeb0b141648f409adf3c7c1608f1c9ad710ac21684ff0049359e18d87c69aab276c8434d538b5a562a6a5cd4b1fae0b247cd4d4b858a0b047d14d499f1a0b047c74d4785920b147e142ad8cf60ab2161c2c3003a003499a85670b624ada69cd1191ac534d60ff81a9220a1eca698d48115dd340e7f182cd05823afa67fccff1a060b1c6d94cff85820b3467f4d2d803a003c06f4b558a9a17625a8ce4d052a3e4a569cb5516b2291c5a891a115a534a6a6192cb1a4f00948e542eb84da0bac7d14d1d8b663472692d5211709348605782329a3f16942fd4d1da2ea442a68cd30b13cd33f64008c2699df05c4109440f8cfe103a1c8c00f02e20e42676ce3319d7437c4364ce3803a003c06c4ce1801a4daa66ec03f033133662c485870701335e38e8a6a99a30b9408f81131d19333616192c525dd332614e8f5696db193c9fe8b6c998b3cdc7b982931e45330e038937a9167199c4594cc18a564b5480c4cb18a56545c80c4ca3a1de2dc60dd924296db06ec824867296d71bb40e1838516b748fc9dd823896a706540f84b43841a0ed2558c6ad118e229a527c99d1492404c30994c7144528665118a1914933d8c19a8f76944b3c8c19c8efc94473ddc19d8f229433267402594b70c2609ea4ecd24d1aa60e847a14957a61e070c11c85792b3a42aa498c5b123b1246e124808703e124560dc8f1091c33fd414d8fb686170c2c8b748d9a1c62baa43cc3c9171121c61e18b8290bf05ec821889885d302f4174485d9002203441385df05ea4dbc9a191cd168520ce2df93329007155c2e482168f4b0f245bd479b83ee07c40db82568f3305d48f24793aafa24523c4d121123605d46f8477b8cc614a435f473f8e7e0f241dd8a9e8e7f29f41df8bfa8e770674438834a856b0adc96682b50422176232dc0a716a518560b18a468c170fec30a45bd8156040a2a7cf5b1c82046475144f5801642d2223c60f1b1d10461b5859681e7425442580f286af18fc336430f861e14945de430f8a3614844b54305944a288c2cd85a1144d0b4e7498672859706040bc8a148587003491042a78a4a405a140c17d154d05be0b7838684d718f4885425f849206ec2de419f85e6258a0c1c5532849043e1c581f681d7186485540598aae2992002c059000a030c2c28587021e060c14a82cd01d609ac16c865b1b5e331410a825f19dd03ae0c180eb051e0a5466480591b22530435a8d8a83070b340c1810f1a6a0014061854d05b241b46d28d291b59060e087854d1aea0b2c14e829b1b5233349d98da503061304a608da683070cbc6ba8d35006218e412d87850e520b4a087c19f021e0cbc16682810c9e085415393f506a60b0c6c1836306d236040c18d8685870d4c14e8df706c60da46f58e0503070e7c2058182854f0a9c14e829b19d50a9e66482a11b190a060cf810f000a030c9fe8287042a0a9c1408369218e0d22153c40b054e29741c48d82854f0a6c66c838914b90a066c3829b19b9067e00280c3033e09ae13385510a9e1a0c321862a833f043c00280c30a9a193c0cf82a11c2e0b3410a82d920da293c2ab8e0e833f043c00280c3033e0b3410a8cef05b2097e2a6906d149e155c670419f8c1e001412f80c2821f)) (q (ReplayFast.packedGroup 6 0xf842f4875f0ec244843fa84250c6a457c878904506be0d740b2835a9bef307c1e18c7c9b7303e45b44da7877e2dea693d2dd171934861e48ade97cf15741c147a5877e1e92416c3c913c51d3e8ec90268c8f1a4c96693fa82cb191c0b24715a8362f9a33cc1b9010207e223cc5230b3a01f4333843126f61d3c23c45cd8a5e47fa2aec5971c663c320b2c6c70b4217ac2f185490aba1b4c381882d0e2a057c33c831302ca173241ac3e1106a494a65cc181112d2fa61f089e4838b071442590952a992dae0d6904e80270f240098b88863716dc6dc81bb0dda50d41fe8f068027004c18d83bf16d52d6e0dd838b07fa35c411e8b5a96d7419c5d5431b8e360c6a474c5570999226612091c88f0f0f2c859431b86361e1a410c3cb16991e1e2f18be10b3617f4343c807020e2e6c8148af0863736d418d8be1002606dc87683fb2446038c2cd85e30bfa204c3a98975205a16463498bce8637004c69081b707f6488ca548e15259a161c9fd420b9bee2eaa036c1c307fa1bb46b88343070d004e38d801313ea2bc49888be080271024343806d0026208418181c307fa1bb422c82ff041609c409a814d81f2349a009c06d08120c0c410806d0d0e48fc18d859100264eec09a80f902720efc63d8c750a2a49c2009c68707fa1bb42aa814d0036004c3c3414d88121a1c37683fd038601b417f923f063608e40a08691245e051c0a684590aaa1a8c81386550ca60e1c03783430f0e014421783bf141631ec6fd8c74829b48fc0e183fd0dda11646b88b6b0caa42ac0a682890016006c99788e880db1a1c91f81c307fa1bb4036882104164eec1c383411ae1082e91f81c307fa1bb4817823b041648bc44c8341070e195433f864327cd226691783fd1ae21954144800b003619fc321891890430c6c39f47878386116411d88370bae1abe0128be9222a16ea036c4090d0e48fc0e183fd0dda0c6c2c885f30aaa01b412c9251047232e42ea88990d5e0b8c349862d285200f4983849e8d5f10246d4406d88121a1c91f81c307fa1bb422c831b0b2217cc2aa806d01e24f1407c80f5277600941c38d7107360c5c01386af24a217543c388991042513a357c12f0ff901b62048687247e070c1fe831b0b2208e411d820b0d5e01b41e5816305c604ec3fe406d8d0e1bb491f85d70baa070c2aa85f30caa0a2403685970b76445447448998b7654a23c3d44305c51a1e18d87868bd3178c44c90d916510c6e18d94a908120b5417f431b87f6102418d81c322fa369c1cd820d07f6102418d90e704b245f407c927d1ae2477c1da431b86361644a5483fb08120e541069347273a21b218dc20d07f61644204934707320c6c1ef859504b204bc437431b88120fec18d825927d90c6ea5486870bd208341fd94270c160c6c702860f0c3a355413882af004e482407a92229c0b414c07c92230b262e149d145e987f608342048591268e0e6443645918bd2164439f4e0382f627f22c8c409282a0f7c2ca859104b137ee28a817b241517a620485e9282a48fc3c383df0b2a04d412c4df787b22e6a2f4c4090bd20964a0a923f07be1e1a6b8c6ed07fa35c22f4c5e90c7e4284336923f0dd6445c3c3c3bf1852282c9cd8c7a8bd319cc2f480f9282a538a2f4c4091bf637dc91f8787073242ec3758719045a3c8c8c68f368b23445c1ef85810b221bac09781370bd137ee86884091bee48fc1cc938d0b2b165488b4df78c924d248504db5877e2eaa2cac3fb0b2a488a1dcc3fb041a0ee2690c3bf07962d9214ccf331eba0a6471d4cb98d5e4f146904c73802e06d49564bcb8c362f2a5efce3321552f6e2ea823297a7558463295610a2631ca5e5c6210d552e9e1df89e6972f03e465c4b8581f24142576c3bf175122be1df8ae281fb4ad407e80268bc31b9428642ed97ba17846db8bb505da16dc5d38bdb115e25c46da8aed048248140718bdf172e2e14a8d889b0f7a2f4c3a89539205a2f2a6dac71b05d922be2db824b115e14dc30348af97b61c6c8938bcb17be2f4c5768b85262622ba5edc85b12e20be4a1d8b96974f17841768bb517b62e9c8de8aec97b71c6cac78bde85db0bb45ed85df28322e5a176cbb51b6a37dc4b882f917b60bb405f88d701c62e9c8be8aec9bef36d45da85e1174e152c5764de781ea01ba6dacbb50bc207fc5d38bdb0bbe200440381071b6a06ec18a838b217e4dba4f8c2f7264d1c061fd95b28bc327c45ee8701176a17846fb871b0dc206b45ef83e1267e53a417c885512e23fa45418de69bef2bb46d9c1ff20411c064f88bdd176a37dc3808b97244e36d2380cbb50bc21c6c5ef870115d917865ee85e11b661794a0c8bda8bc327c45ee8bb51bee36dc6d98bdb0bc21c845cb89710ece2034413851f05f249f434b86bc8bc32f6c6d98df70bc22e5c8be80e301f237ec34b927d1bcd37ee3b388070fc64c0c5e945e19b6e2f6c6d9851f0bc221745da4df7974e2ed2276c7050bd613b22f4c2d30cd9170e2f486e10cc6144c8a184531072559c3f185c2974f0efc5d34df58cca505c2bb944c976b36dc5da4df3867a541a6f7c52d239537b60c8891a9bd7002c9fc4de98dba4e826f3cbdf0d3e2f4a6dbc71f1b6d378e05f88d69b8f519c2a24dc5a242461a6e1c5d7076536de5ed871d17ba36dc5e585dd269a2f7a6e0c24305f636fa651c38f07de) (q (ReplayFast.packedGroup 6 0x65c2a685ef0da608349138bd1256e1764a8c84a7173a179400987790fbe13344bb472b974e36e4009958f139236d46dc85af221610bca7b819702ea489c36992b72a3254b45f4840d13da24a439587b88da708343694db5879238941e48db52ada20b46d380132a3239a42d7854d0bde0834704896305f24cfc3c393c716f2070c1fb927923b225641da4db59b6a0f24712c82d1ca2178456f4db580260f2441686871c4a394436e83bf1b6a1f9c8a1897b0fba2a0c3f28bf49ca30f247044e258026382436e8e2515061df45c18b7f170217145bc4e2596fe004c70bc7e712c5382638d8b8a9c07259c3f38ba09bdb1f944f74db98e3627da6dac3bf17e53686288913699cf4eac5dc4bdd8bae2f72318cd6b265509be318826e968f16245a3490b8a22242a646c38f1bd92ca62f18b28954f36dc55344458b66111226cc04909b131d64008012988b15547bf4c19835a53a229cc3470a71021688d8084982f16e4a6c45a18b4254ca127c58f049d08c62f8823098030af47124bdd8ba654025e2c26526c52dc6038949282fb05f4a414b6980160a12455c8ab191a044c99644cd817e1332471c0a725111b8e2d780130ef21ddc81445e1802616b40ff83e328c2440a27dd51f15bd043e0dd810e839b1a8c88b401389f62da42f08013021607349d588e30dc653dc9de8175085e2f3c05f8523246a1ee42064b698d0e0732369c54d0bde10e49de45e18e360732009c97516d207342d7854d002610249a58a83048a009436981b7103a516c80f818d0bc22dc2369c1cd16d21c6c9a58a832a321b4c47186e30bde153410685d901620edc1838be513ea1b940d6835b0f46215497d8bd68dc70f845f246d380261b8c00986d3077e31bc63a8c67208231fa369c3d90da631fa371cc41188a30ec62886e318512da60098af111c640a408387b72572465a471c013173519ae135866a90f319840a94647831a4192009c01317ba0734323868787961a4c8594647839a16bc7f0854d0bde238c1e590b3077e0f245d58647171107160e2874e8c8f49e4a7b8197062a4ef40e2874f256d16562f886ef180113ee0098bdc87bf0f0c610416f82de0e02105c1b7047a407a0e6c87900260bb440e820b039a2f844fa8767100e041c57891011755073610583df17c227d457881cd17c90f7e1058be107be27d4578930b17110f7e4fa8be10812082c12a801305da15343b3880b22420f7c1fc927d11da43fc33f82b705aa0b64348957f05ea42840ba8f1f1eba0a7c0e543df8d0e1d9a105c4090e4227d45f0840900260bb42ca825907be4eac3b388130f82082c5cd81c307fa08e4071876710261d4c1df8991079640b45b2869318dd082e1a9820b08190f7e2fa854d041a1c041ef91470382176405684fb020516562ca89f516e208345f08b690bea004c176854d0ece191c403917d0fc6038c07c85d9094e36845f24b698b2a2da45b8d3f717552da6204859500260bb45b489f50c8f16545f0864717352da610685f50a9a45f491f80f9209a1aac32a839b1ae1191e3b3880b224256345c4459588121c8400982ed1b6a17d42a6820d07f6509c87991dd0bb252a432392cd28ea1a4407c86a30b292cd617c897693fb4ef429f853d256d22ee3498b80904302d47cb4445832611123f6c3b125f20ed23bad09520991d2e2a68e508e57148c92a4711877e259a2decce7209913f603484fd0b791b8e1ee933d0e2117161f0904086bf1d9c4059121100e457c2d383e1035a17141af829503a517860db823d21ee17d41068db9166a17645b884ba8b57013c24f42238a0200920fdc3c317dd05962c18232802721e46da816503f60e2c18a85e11c2e004c7048787119e16ac1f181ff0aaa088c3498bd70dc602fc291874b08f2038c5e2903b214253ca371ce170b221e1a0fdcb9b0bc2385c0098e090f0e0f8c0ff86e5245206cc3ed81fb0d262f3c05f8523252917862f08db48da70f841ee8c288bc320845788e17002616ac0b285b7021617bc20481b7048241cc864820d0c0e0c0c6ab85d9046202b4081805d1aee07e41a183b70d2602c22d5c10b27550596197816513ea38241f181ff0026178c0bd872b03524bcc45d87750eee1db4822912101762ca42d58635086a1f2485786d30d8a1b8caaa41659b6a178419781648bc32e6c9138af0802725d40098e091c2e178c4fe85b7224e092c2f083c9182e46643038c110a1214dc2188c1924761a7c3ed87ed042a1fa22f0ce170496449c70483c90e7e305c57e8a830a962da48398c1917da038c1eb85e093fb004c7048e170aaa10240ce8e0307921cfc4fe8e4d29f22bf2701c1811c05004e4ba8e171c12004c72a824b0b6e466430386730a6e1ab45e28f8917ad395672a89f529f2382272ace17077e39545d58af11c5b12ac5b4820d01ea4f1c7164e55877e39545d541659c1205944fa4e559c2e0cbc7048e5513e938b612581b721ee2a0c0128e2c9cab05945cd877d15e13936122877d072a3bf2716d163004e06446bb4e198c4e009a70bc01327a1384618a90ff06fa523c66c82b11c664f9a707c2b1055e18ac01386ef27c538360ff8205162536866d08bd682cb0efc0b24e0980262f921a4c19104e20d22702c51b231537ee2ae838499870f844b24b6f8a42330a1aec52d004d05962f585a10a922dbc0d692530dca) (ReplayFast.packedGroup 6 0x82e27385b70026131410583e12332449c12586070a6e2b9c46c8ae887c31e1c27384cb098a018c176820b0812253417c869315d2148c1f08ae107160c0c7f944e7898a082c4578787098a082c27384cb0a1a1c2c4908ae71392018c1768013098a16d42cf820b0dba17bc44e889915c248bc8138c5b233e06941eb91d90baa43f2286c7870d26004c03182ed098a082c4e4817b11ee2ba2273c4c504162534262820b00c60bb400989c902f61d32265c4c51a42082e38580630026132c2db82410c0e0bb410584e72a322a0c49091270a1a0efc2848c632a2a3182286c59f0cc6143438283dd05dd14368938a830dba450c3ee87e511f631ac61f88f702ea35da273c20b0e220efc10584cb0482004c27385b70c0e14245d09421101e2e94a8a8ba289cf0be41df820b00c6132c17682410b6e181c28480130c4a2e94a9c84791745082e03184cb05da16dc00986dd079210248dd91bd21920f5c07184e72a322a0c8938e2d041605d45c088f70a1a3032273c4e70ade132c86480e323760f5c12085b70c0e14244b59421232e54d44b744e7899646ec1eb801300c60bb42cf84090cc6139c82c456f8996432407191bb07ae018c17680130b3e0be43c3868705f2004c031951b20b21edc3de865d0ade1d44349902d0d222f244538bbc899717841df84cb2a322e8426595190e26178403182ed0efa22645c8474d8dba2b643328739108a5132265c4cb00c60bb40098713077e05ec2f0859f0dba2e844b382f90f0e1d343498ba329e6148c32e919a8e9b2e9434f85190e99132e10690f300c60bb4389817b0bc20f242f784cb244e0fdc0e1917d033a067c45b8b7f136e16d43c383b529660b5469d85968997132c44c89648997004c0bd85e30b3e1b74385806305f220d45c887870d261a445c980bf0a46132c8cd951b0cba0f5c4538ab1076a2e5416a82db0d3e3b2a389c5e10e2654644f54713974e54b42f0801300c60bb42cf83c913d6278c494922713ca2fa43c3889b20b227bc32e869329e5178603182ed00261c4c0bd85e11506198c47b83cb23de42cc3f2869317911c4e2f08a8300261b748a187dd1bd9178638985e100c60bb43c3801302f61a4c47b896c8e27004c2f086e38dba1f9a312c6630c4917865d385e1244e018c17680130b3e54b45f486878cc641622f0c82d00261b741e48e16898b0f240318013098a0bb42cf85e10b6e4664893824b0c0e1c6c284853717a21a1c57f8b27165e198c21884530faa11cc0ba90392182210461a8b0c8d0f1c6c8cc83c90d0e304c71686e28d0f018c893801307920bb4125871b17a224842db86070cc62e2c71683bf0a6e142447e8c77187e114c89e8d768bc31c6c57983bf0e3613141228a832a32018c17680130bc21a1c5068c6918ee198c3f0851318e214f4a784687a44e1314541951900c60bb43438bd113ee311c5b58bc68bc30f24031840917fa067444b8e4c898b1c6c26287348997148c05f87b90eda1f3c8bc85c90995171e2f1871300251316262871b16691326868935c898b0f2400984c90e3613148de8aff0f0e0e2c18a81bb0b6e17bc20488cf060619946e5905b1fe913163c384c90e36102426283d70b8e489c87f825112aa1a4c18182db1dd22f422e3c71b07922bfc4c0820d21ce0ed434982d505b62f443029326898b132438d84c50792018c00985c7244e274c4aa840d0f761f748908df48b8f17bc0ce8aff112e0834873917d07ee070c78a8d430766180c4db83670b2d13263c385c709920f5c8dd85e08993134438d84c5173a178c009859f0dc2541420687b90d261db43e78bd1017e148c26588030991171e3c384c51b721c6c4bb86930e362f445ce80bf0bc6494c0d6876110be148ca2943e1817e0f842f180130b3e1b74a82840d0f6e1ee4878876d0f9e43ac2e585c711d245e244cc0130b3e1b741f0883524a6306439c8855108a55d23efc0130b3e05ec8c7474da9322b62395c60509391c4e0bd871286370e2c18d4713a1b615dc9b244c585da018e1e48063098a20746d344d18e3625da031c01309a2563c03146d38c0a3b3a312c69f0d7e208c3f190f10ff1178638d8af289a3131440e8e5080c7131440e80631a411336927940c80c713142d7854d0bde43cc0db820d048246f48dd90c91132516c2ec9063046202b403184d10975018e2a686190c4a1884378859700d2018cab844c58e5613341df85e1098a2b8c26280130b5e36d4a7b81750e56133438983bf2ada15342f786d3171a070c8ec8787245e231481346d39b6a53dc0cb86d3048a27f483146d3898a004c39584cd077e1b7470144c58e5613342f08db529ee065cab685af0a9a17bc26286d30fbe1d343c347df898a004c2d794f702ea1cac26687130bc22b82389c6dd0b5a4cfc1f087791eda215439c8713108a1acca26474d862a48bc44e81c48da716bc6da910b0c821a1c84944c59b6a1cac00984cd0dba16bc885842f29ee065c0ba854d0bde1b4c1069227256e1764a8c84a70e9a25b44b28cc30bca4cfc3bc88550fbe1c4c35a84c48e9b004c17c933f1726148c92a87b90ec21d34a8d9341205a0f5c91e46e3877e31a2266c71b0e6a1e1c2668db529ee065c2d7910b0d0e4adc38d956d0a9a17bc5ce922f062a239c0e244cd899a1c6c39586e315e513366da871b0e5616bc885842f29ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212608580fe908f079c9c84489891241fa420c3710b2d20f632182dd1b3120d604c810d018920b617a8bb6903f00f4a4643d994ba296c1ec8a58902b2974407ca5b07ba29aa353cca51952147465740ed8d4e03b23dcc7b917c5200e03f896a81cf24f40738a6288d3172c23447f5aaba270a344ca410cc628e215dd1fd151d0386341868901c20aea3f3c71f14cd1f9617287e18cca1b023efd08127a91f567478ea10aae3a9a3ddc199258a52523dcc69f17a91edea098275009607c23d2c3f32a9d1e4e1ac855c8eeb0af43ba478d8486439a3c3c531096255e4619477d82da4d7a3bacea92ad641da0dac0d1109206d40dc86608ee7543c11c475f8f264b223a8d4d12b3a0a223a7c38d04920bec3884337866e0d6a2b4c3eb0ad11d362a688e28e6b004c5d9471187de108a384c193212913b62f2850f09d91bee34f8bb28dd31b4c74f46a180262e7a343c2092aa5197e1f895528bd30f0c4c845c782d24cd227dc6e9064644b2272c6dd0cc64a9c3f243c983021b4433186fa877f004c5be435f80262ee20e6c9e30786279a03dc9e9002710240098da880c705d42618b26803716c43a7401380c631d440591210026006c0e683bf262223ac17681750986171c03d8aa3174107362e3807b06be22ba03dc1cd0dda01ec031922f00360c5493e83f907620ac434882d92afe05d442381a51079018e00d83c9035207fc03d8d4500c60724204835f04aa0734009805b09ca0f5ca6d90fd223614b44b985d5102a2f0c0e282ed10be17a20e2c315245e550c2d881c489cb0f24009840900c6006c0e4835f04aa016c0d481ff10ca41d21e4c35f0e2101ee031801b039210241af825500260f2403d805b15bd01ee1e4865f18ea202c8908807020e073427286ed0036004c27d81ff077e06a4988912911d62dec74182ed07ae05d42968963116e01ec2a692bd16fe23b42208b830c2b212ca3b44fb87920d7c56f44e580261024031801b03920d7c12a84e500b63482272c3c90cbe0d7c27d86a086bf0bd40e685c7247e004c1af8c75101a209c34b916086bf07341af81cd0b8e102491f801b03921e940e183fd0dda082a1afd2270d0d082e811917c839b0efc00d80130416171c1af8c75101644842728b8d039a43a417641cd917e07345518ae11722547464144e598ea202c890801b039210243d0925302ea0bb434983cb873247d21afc20b0b8e006c009806317522e6446e86e1035a36cc57781cd18b60bb20e6d0f323ba153481386930d221bac0e694748417006c0e4806300260f2410585f3170e2de45bd85df18ea1e846d9880902ea349456f87cf0ace1534349820d085e17645c084a726d1082e1e4801b0cbe2e2c1af8b78803710246d485c7003613941df801310ba147c3498ba28037082c30a801b071606ec031840922d21c8200dc4e518ea201c083801b2052004c1e5958f173a1cd43844163896214c48c0887880370efc00d8ae309ca004c2ef934d0c2a006c105874d09ca004c2ef801b08122bcc1e581632832139400d801310ba147c3498b048e9b419c57946158f4a0f243a6875109ca31d4406882700261024ac78b8b24fa1a5c9a183cb0a3e22ec30a47518792139463a8807020e1d348148b788e9b0f2400d8ade8e6b147c42e44e58812139438580630e41178659985d889cb17841df820b00c6139432f90671751139627283c90416018c5c3881d00c6004ca7281ff05da167c17a91b48e271dd4355471180c62bba272c06315de006e272801a8e131c2459e46a18792258c6d18c748c4b009407c8922898b062c18b91f6833f19941d3401b8796082c312819f098a0efc3d281b708121a841fe86ed0716427422c8385063248fc32a81630512006c81346a18d422e32262c735033f189410587110e26067c833854b0989067e0cf84fda4fa4eec8be419f881249f4833917d01c6152c8738c751012411400985df1ae207940f68303295213f45a5854d05da46140cf8d3b042a14aca9e4713a2fa0fdc0db85f50f1a0c541c5948f19b22f7c85847118c4a082c2e390ed0e221a844b24711881243b40318701295202ac0718c7510261d4c350902d03aa1c263498b928d43453c00946258c4a1a8434346f3a1be09ae135866c8d4308341fb90fd0cbd1896312868780c62bb2312c20b00c618948768be28c4b018c5cc83c90c4a178232fc3c900c62e1a312c40900c61c04071820b00262e1c1268973103a0bb42cf8c3510821d4481685e98d262f322f0c06317c5171e03193d08adf48c45c3450d93d6139e2d893368417082c272c0630e164f42268c69f1b59082e5d389f70026018c204820b04aa134491589f3125214ac42e44d19392082e20483fb0416489c0e1917d0dda408c93e420b8026082c2ef84cba83227921f0cf3705223c8a105c9f300c7004c031820b0bda07fc17685490b3e178c1f081a9077e1f7ca0485c71a6a53e42f4875f0eca102c3668787020e209c38d869324262f4425f84c10f6a1af436086770e12197c379881f0fea139435043e18026082cac7871b0812082c00983e110b627da1f0c3e10026563c10544c58792258a1f0c71b0e6a134426287871ca248bc18a871b05f2004c03182ed0b3e082c0ff85ef07c227dc0dd838b119e384433283d70ee5131638d820b05f250ec5ce43e1841634d405f869317a1) (ReplayFast.packedGroup 6 0x8349e385f521e60d3218bcca9003632bc10693c719860fec349922723ba31842fa801311e60c5c176834d96aa409c5ee86eb0d4a445a18bc17b196101461cc834c803732bc3b3880b2242006c6548c6100a232fc1768693062e37c40ba83ca862f32a4630801b195e32fc176869307321dbc6584051995e006c6548c6100a21a4c0098c37073246c48fa4051802630dc9cd82ec803731843508cc307fa070c37684590e3208149178ca918c217d42fb8caf0ece202440686930eda4114413801b05da01440bd8b2904b210bc928823920c217549838691062e409c35186490ca6040c2cb805d114d0c5e009890522f221aa00dcca90d260ff437687190d2e070c22c922f18c217d4009854d01c21a445dc83170036409c35189070caa35c403683870682358c17182e50d790c5e00995b1190242344804051995e1d9c40490450eda330c1fe81c30dda116438c8205245e32a463085df0bee0bb40bd87b3165202d4217842d204e0ff40e186ed08b217dc32a86531ae201b41c38341062e1f0c03880511bce2f7a216c42d0d5d11562ef92870862146c563845508ae05dc26386cd0d9e49fa616d2871859330e63082e6995332a46308caf244e08342fa82e729524b345aa82ed197f05ec3d08cb180260fd461b4caf98c201ea654c01318c22d041e28b9e990714b48bf4c75a0da56e2290c52126f531ce0cb835098e3202c890873298df2804a0c8a0a98c31c7403a459d8b3a542260cc22324bd2db6111932e947b090c60c4835805620d244ecd9d1139132e12184ca84ff0b9413f481f9b6e28f2093c127103d2d1e40e8d1c8b1f163c5a34a4f84ce383a50cd4e7199905fe0bf8198936f0cbc5274391803a0e4229cc4130a7111e617b847890eb154c63945bd96da37f20c1c1830b79172e2c589b68b23351c6a444cb87e634a21f6c32f143109fe13f88748403080463f407580ea132a00dc54d245e006a101c175098630f2100d4191855049620e8f5c80eb1d9c40591210bbe01d4092820112ee1ccc5f24201a6ae25d4295876710261d4c17b807926f61642092c5df1b8231c203ac2090ece202c89085f518ea01d45a78c61175a489c1068b9d076a494c9668b551b6d01d6104876710261d4c405912110121db440390f10b4e17d410c8013190632a46578c6f041a0ed49668b551b6e494c0bd8b3d12ca230445e80bd05e214ac3d98cb1024a172c1008203035601d41f64c6f8ece202c89085a70bbe31bc5c692cf1be2494c5d08175098636da657ccf52b5532a62ef897524ca2e6a641c5df244e4d345d583c5169931d62ef8c8318e331c45ce941917c931c63b388070bbe31c467a8c7528322eaa63ac2430412086c98a80e318e9320e3b388070bbe489c38692cb01c631d45d68c77878a2d3a63ac4d1269a2f5a4eac5090a3e055406b8a20899727d46418c7713aa132c63a4c7785e231dc4944c83990627d42658929115232964068827194314ac3f044cb8bbe37042654c8393ea177c4ea83c513ce489c2654c7793ee1b742d285df0cca31dc4f28c351072389c8788515234627bc10d89e698ef489c1e289e698eb0bdc4944c71a69a2e6a637c9670fe225920e0cd2b050a07049114b6b8b722daa151c80d104e0a8a635c6630b36177c957926d0aee11cc2ab90a698d331a42928c5298d3145428f8c57227e31523f8c7f12345318e1f383e916111dce0db877323c130368d1921d1819311e012810300ce311a630c3c514d52c7658e8013147d311ea618fb1070930fe9658a6298330fcc1c58c8d1a51303658591a1151d2fa656d91a114a523e62ab8f58877309a413383b911f12f7e41b802701e209648304bbd8a4a2eba2afc2190abd2e9e07c8b850b2608e25b9c6e124612dae1c581bb0322022c0fb4b5d997e00146694b2b996a2884595924718dd2cd6009896890671a7c2d686dd02fa1b444194b1b8026296a481c01314ad22364818013111928f658d801314792c5658a801314712cbe2db92988d771a7c35d4b05959e2a7c1f48a4095db184499046fb8df62eea541ce3b1eba0a7c78f41199c7e046474f4a6187d20fac54049fd8e0a276e1f392e092df4a8c61a496d8b5253ba30acd230c2925ae29e94dc901f004c407492180262982208c36d082124467c38f61023e391208ec117023a386a47ec11b1d1523ee0098a6887c70f8c51748f7a2ca4294aa548ed80262962475cab500fe270a474c01314bd239e28f899691c706a42d3920e8f0319fc3c0484186de2102448c68305b2190c6aa418f831e130a137c22704a900be017826e885710ac44848d98d96409a353cca10d4d10ae0098910837b06f45ae4223885610b411148c78d060ad2192c013192d003e0078324917f13c405848bb8d06355206ec5950161007e00f8b6301b922be03081e1071a07bc99842d785ae3e62453c49f0b75227600595829137029416b8b72909b25a4009893c80bf017c42640d9857a036244cd43922c509de13b82750c22276a342cbb70026299a337c6490d5a1aa44638685243219ba2b2c0e70ac90c9e9c6832688030d842004897850e0a14307800b210d21e62c0951290cb0a1414380152781145e5e4896d0a2e2f3242ed52b14b9039e2fa955a819b482411d40c981ce28ba000c0c900020332080c101216e0194080454388ce150a42dc4670895)) (q (ReplayFast.packedGroup 6 0x54320e6d37d0baa06dc2fa87fd0ce616e4a574123803608fc0e68bc4812308240e6801b047e06dc2fa937d261e08e483085d50122048c02e81fd178a3314105c0412a0507f621686728247024400d823f036e4c3c0e681f903e241242d986730342012c5e28cc48123006c11f81b70472038c045914d084636dc172901d10261d4c04880710a56048a048c01b047e06dc11c8423011645346db901d101a209c40490450eda166c071937d03fa177c0f8904902ea085c2ad80bd05ca378c29580910d82417c23786930fca329a048c8a90a56204c3a995410245022e00d9405039a0a2c0f4820b036e17d4185808b03de189c10481e7047e06dc2fa937d261e08e483085d500ba009c457803d0082107465d408b89d6105c185801b280a073414581e9041608fc0db85f5261e08e4830805d0122022c2dc8e1881230c2c00d823f036e08e40e681e9178a0174339809100823312216d0d126ba305a185c30b083a0c2c00d81cd051607a411f81b703f241240f885b30ce610b420b930f178a06849cb804b1e5510b6332848286170824275801b039a0a2c0f4937d0baa08fc0db830b047e2f140db94050ce61ff429c81f30b6636dc216896316e617a2216c98b033e25e2185c5b9061607ca0bfc00b002e05fa0f4c01b039a07a4343842d03d2006c0e685f70412042433982fb0c4a120611f81b7261e08e45e280f501f21ff4131944302b21a4c2a041e980360734278842d09e2107410484f1003608fc0db828b039a17d49be930f178a17549b0857903d21ff433990d121be09ac378935f090205622bcc01b23562a92278c01b047e06dc27584f10262105c11c44f18516006c278823f03e205d40db81f90b6636dc5c58c8517c913c600d823f036e07e42d98db7051607c40ba82090472038c07c8ef3170632145eb428b8516006c0e6823f036e0e3c8a68db712ee50142cd896712ca27f44ba44eb803608fc6dd428b80363234312823f039a0a2c2758263189513ae1c795af0ce60204142862509d6105c436428b871e08fcad78c8d0c4a19cc278826323960a2c20b891d1b1d13c61c7823f03e2062c312940509d6105c3fe82870c360cb41a544eb871e323411f91cb04d20d2a273c5f51a562f6ca56430ba61e12bc11c85f5178a1ff433990d121be09ac37891d1061512be851804b26cd10b6104830f810e189411f81b70bea4df411c91cb0baa03e430f86290de23642145c28b0afe06dc87b81f11bce44aa105c867078621a20fac52d2761073600d81cd07e650141c6823f261e15e40db959d215608e20e6c5f7003601ec0e680b7847e06dc1f99061047243e46df8191016d073603d823f21f206dc1f9906104724c3c1c694c3188e14b407e40b78bae0e340fa928b03e215fc2dc838527ba311c1808693276901ee11f83f3071a28f44ab401b8026006c0e6807b0ece02dc2d386a4816f17dc05b801b04b2439c0e68013224901ee00d807a839b13ac00dc71d039a1d9c40591210b4e0c3c45281790f420fc410683b3041602dc00d842d15b2262c4ee866309ce261a216c767101644842d388a51b6e48545cd430f839a1d9c40587dd00360c3c5c48665095d0c3e105801b16f1082e21681cd0ece05e4105880b22422b62105c1cd0f4210b40bc80b710d6229c1f9820d039a1d9c40383b3064645f488d81c3016e17d42ef88f31b6e2d543b785cb0dde42f404a80e310e2082c278830f1006000a479c7671012411464a897490d71e841f9820d076a439c216801b0bea21aa453c3f5135121c6268934d134521ae966827716aa067420f8f088f4302dc0e6842d0bbe0f0c3d088178ece202c890817915b11e864c8934d13251dbe87990268d7b0f145bd442d885a073400d86bc8e6b1ccc61046bd8bbe1d9c40591210e662e22286c07905ee3302216c0b70036258a1e5c3c31301082e2a68c32839b1c740e683f1041a006c1d983cb041627fc5038a2b16e62dd46db93370b62452c50e420b84160f2c0e683f1041a0ecc00d92e31152202482289f513c646146db914b0a190f2e4fb820b039a08348be80e313ea10b44008809208a46146db854d0bbe0f2c61989ed07f70bdc6f1434d8dba4502105c929016f1cd435e801b069a177c009820b072a1dbc0bc8767078602dc3d087c3101606946118c3700e2451c10683fb13ba4d1c911865d026a21ba105c6bd00360d340e183fd0dda48fc105834d247e1a5c37681c30e6a1af4009876f0ece0f0c403880918ba1f8c82280b7192a15d462c854d18d22a8c629910f0b62474462a911f18ad1dbe35e807a8e6b006c1df86bd8e3a0d32357cc2d185d1a9640591210d4913ae00d83be885b006c4f1434d89d610b43b3880b2242169c1a6801b00262df4352c8a5171d13ae1a6842d0ece201c3f180130d4a45f487380e3026e03e435686fb0e6a14542758e13094e4fea352c01b069a1a8600991ae885b004c4f4834d8d42006c21683171f5e1d9c40591210b4e0d341e188a517191a8600d842d039a0c5e121820d07e24c341da8817062e0e5caa944578a4a198c713442d8486006c873870d2596038c2168faf0ece201c2688871174910b638680e32596177c4fb83cb93de27d428a84d10b4a49621a6cb7919ea2dea0e6c01b03990c5ead383b48037006c6618ca9195e1a4c1a682ed27360c5a1a6d1dd07f6) (q (ReplayFast.packedGroup 6 0x36dc0128027034625d2013c025004e258a012c5311b6e166c2ef8025089a068c1e693110e3a15642bc92dd16ee1a4c0848cb508aa32b22bccb5f0d26042462084551875156650292dd145511362ac8027004a36dc80e880b0fba166c61a8b78804b36dc2988025089a068c1e6931113ea1d3c5a6444d804a36dc29880270b3615e4124874f04be0e343db844d087a19cc5c486651e560b3c59d444d87de0e34124825f037636dc0ba81f112364a2ca35838527fa183c22682150fa915e601389e30a624c446db4559804e2e22079c0d3019e03cca2145399716506c5bc4531804e031c6db81810036206c3688af089e32f940b3d41b1735009e298914f004a009c0b38db709e22592298c02712e913c62788531203a202c89085390e3a263229cd253125114c62fb801b04a641c2186d07109e2094a0b3c027004a36dc2cd816728360c344b284f1871e0c541f783b9a1fe22441a5430d8b36506c00d85f704a625d483890e91255009e01380250442177ca0c83b90e3a2e72110c71d17c9009e012839d1b6e0ee4278853909564074403859b283614b45cd8809208a0e3c1748249191a2034413880b0fa643c43f1866504420b941868edb004e348c35d8b94861b2e6c3328b910ce614943fc875f1f062e542988b9284434074403859b28362e6c36e880b0fba199437a86cf0d9a230445e85df071e0ba41248c8d020e07fc197842307ae433c6de821f04421c0c34b869b0d3e06940d780e30c1a2e548b3872d0c6219cc1868c451e5e0d147b44539877236dc2cd941b173643a44f244f1804a0ee400d85df09e212ac5708c8d15e20e3c372870b0cca115c71385090a2a147c174843b15d62ba46d88ae689e336dc01283b9003627249cd812087730fbc1c49189039b0924651412180362b82012c71d0049031e00d8ade804b00945d6802526ae2eaa012cdb7018e00948d08d7a804b009400d81ab02422bfc4aa818116e647e4586852504be2c9a090c1ab004a048400d894d0036097c9748c0d10a641148c28ade824306ac00d85df15ce43143688ade804b00948d083c3197227fc1fa8c20818f031c09081cd234225da0e6cdb7203a201c083926710161f4c404904523420e3c1028249039a31441e28b6105f604242118c3d07ae198c292875f04424abca398c4301c6224a0e6cdb7039a092480e880b0fa6201c08391a1071e08142cd83b905f6108c1eb8221255e038c27886630a4a31aca398821087913c612f8bc68773468463b41cda3422f92090c12100362bca090c0c71b6e04840b3c01b129904861c7859b003609240b3840729ea04820d5c01b15e1059e1248705071e006c2ef825f02420bec21183d715e21b7498c93a70a3e1a4c590412180360f1456840c7824236dc0e6901d1016448440490450eda201c08391a1040a166c2a485df0bce05ec89481a924261ecc59483a3073e059c1e281ab006a026421287b5097e031c39e8727123e1a4c45842e788661b3c2ac41cda34227da090cdb70036048459c90e913a5048600d85df269a2bc207dc3c315fd009600d83c315bd006e00d80fb0b66073404582e70bee0d7c876870101c606dc01280130772177c0908b41017a0fee2958b48824308342fa854d0b96165c37586e70edd03ee09080130116073429582ed0b36177c2fd8809208a03ec5dc41218026022c17385f700360d7c876870101c6073429582ed0b36177c2fd88130ea604845a090670d2613c41fd85e889e3073404582e70bee006c1af90ed0e02038c0098ce71bc632420e6c01b05ce0d7c87681cc88ab0604943443b8c3a188c3548d6a86bf004c0458025173d0c2e28f8515121210ec64540fb802603ea0cac4550b390096009808b004a0c2a07dd18516f9009607d817506be009404581950b4a081400983c5115214ac3b88b41101a209c34993810fc1065601281cc81f70d7c012808b0bbe004c07d81950cca22a440587dd0b4a022c00995630df90656a0c898481f70d7c33280130036022c1af8195004a13145b5838b122a40fc07d8801101a209c2fb85390e410a2e17b8520839b022c59a40fb8a1214ac28a81cd2b6a266401380fb2079073629588e6804b006c0ca808b002646acad7819103160e2c0db823d039a009404690f70b72139c465828a832b13c41af801b0bbe004c04581950cca19cc2d289950bf6203441385f70af2151c7c181e5200d17a6a0c8c2e832b006c00985df01160d7c2788175032a0bb42f48df90cca1a4c6408e270dc21aba2f4c01b011617dc5ad872089e3177c1af85a50026022c27889950bf62034413801b0bee19cc332881d05da15e42a38f19201e155c10a900b251a3b522bcc6931f8e1b0229cd23f0d2e1ae2278c2e706be022c00d81b7002608f43398665103a0bb42788c451f0513c6284890701f208e4119871709d7175c2814483a0fa2e9a173c08b05cd0d7e045835e885b01f4952430b87862df2174c26923290a2e01390d51bcd082e2fc85250cce4e520e6c0f92b4105363328e2681171c740454123847e06dc11c8c8d029902462ef852705d22012045c2090122107400d8091071e048c11f930f036e418411c805d041617d49be85d5115e079c045810b0472418465d910d0d264d42091c20901221074045812300364df42ea823f036e17d40e681fd05ee0a620fec6730b72) (ReplayFast.packedGroup 6 0x22ac24593a524e2140429185168b8325d44b2897312ee256c4a6449386860d04261856715522da495b40db8c723e02064c0a1071e094c38e86271b6e359c010911b0d260e2401b832f073a0af420486910dea0ec41da937f063a0d042ea85d70b82409c6f5862d260a036c14280ff038e3c9c3fe802910e21e8455483d121be124ca3387ad019241ac012825b12e61b3c48846f58d2202841c782531ace0084349838905b20b6c2e0819b270e00fc410893d004a25ca2e0cdb704a617049fa8dfd050a13d627a87688b8336dc1298cbb0f4224f44d7872d25ee4aea050c41d0141151e77a82971e0115063598f5a819326bc533893d0192143213dc2f712790286050841f21ce09eca2b869307de008406d92a1100a019c38f838d0e3a1dc213dc71d0142107c87386270e3e0e3493c869307de446c2a08dc307620ecc13d82d905b61744a59902706de17046a0865912c2371c2a390bd012a1b9e31187331e55151e373802512fa27c460a45418e3e02841c6841f21ce0fbc1b1827b8d261c743488771076a175c13d86a50afe16c433985470a02150213dcdb70dce0094419887105c209ec02086f49067519c5ea8be1170e2f8c41989f28ee30b6416d8aa90d5e067465d86e79b6e1b9c4e08acb157a411c53d46e79b6e1dc455d86f10dba1b9c52140a1883a028237ac8ab12e502860509405072d028643580a11a56201408294d300d201942f8871d0e3e0e5c37a854d0b661a6c2cb84c989921ff2438c2e31bd6103c8ea87fc90d7104c43883b30baa17441cb886b0b6652b4107871d124616cc34886930ac6442c0ed81e70326422ca1985fa90d300944348be090e3005c1cb886b0d36158ca4b81e721a21ff2435c71f0e3a1bd66db87a110d24bd437a8a6690d300942b7cad50add219e4219109203a299a410c0ff202222aa402c0a101fd200e3649496802f0a1c142861b002e0ca23fcd58d15c11fde4e98b0d26122bfa3f8c9d3161a49944aa46e7938a1b9c4a545fd80e2049c09f85fd0fe214e44ea47f18a4a2c922a0c5410d4e17f23f7c03f0f751e863b88be0804300843d047c7852e38da3d0c015001a00742fd4771804a29a23b4cf270e672a0c14e829b1c851cb654689c1293a251a381ca6723e22e1a37ad0b914ad1bc62ed936e8dd705e41fa46e780f214e2092c41f02491aee4e7937913551abe2d886a48a4f177c40085270bfd1a9699b87c726691a6e85190cc8c4f230c49146238cca199c60845fd9f063ce414b8f5a8bf7446c90645799456506450345398b4e06a43b4931c8a4f147c51044558b4e06a4776931c889b025c8bf437d924604dc21d42af862a0df464d8273862a48bc1a590ff055e500c88d827104e6212c708442d80364ba21fdc01b061b0f0c57e42e78bbe31ba145c17507e906ae2268a0c832b46845d540c78e3a2bca05ec5fd100e02f43879229185102f658987f1161501f63878baa804f30848d08bfa804b1c746db859b0bbe17f4404904500fa06ac8c28b8b004a36dc2cd85df0bfa20243b6807d0356031c0ff80bb208a46144038539004e204c3a9880b0fa61f3c3f18107121a22d44f188b9170606ec1c680bd170202fc3b8819502ea2dfc145904a817b166c2ef85fd101241148c280bd0d262cea05ec52b0bbe17f44068827017a0fec50880e30cc640f45bf40c78b36177c2fe8809208a461406341ab9b6e009403e859b035607fc5c48181079a1dc45e78693169904862bc8ade80fb10b46db859b004a177c2fe81210bee006c085807d0e3a0c3440587dd073a13c422a8c35173a00942958db70b36177c2fe8809101a209c40587dd208a0cbc00986dd118222f45c982e707a2113c3f786650d361a64a6286f488ab36dc2cd85df0e3a0484216852725ba1152293c5f700360094085807d061a10b43498b3c885b00946db81210bee006c085807d0e3a0c342cd85df0bfa14ac406882711fe13c2090c01b00fa36dc2cd85df004a17f42fb810b061a202c3ee8af1186a048203ec0251b6e166c03e81ff085a10f43b880bd0a4e2e8c3498b3e8a4f468438e8bd108ab1a4c5a7442d9b6e009403e86230e3a17ec1c78bad0b36177c2fe88070fc6041c385890d08aa2eac5d281bb0a5605d42cd85df0bfa203441388130ea6202c3e987dd05ee1fbc21686971742244c8258b6f174510b62cd852722e619a4216462380fa468438e8622851701c414546239b6e166c2ef80250bfa20344138be505ee328203ec01b15c61c740d5801b00fa188c57941958cc60652311c025040a36dc2cd85df0bfa201c878810b0a92006c2fb85e70e0a48dc57487b5244a2bac05f84a70d2e519c07182f711ad01f638e81ab004a08146db859b0bbe152400d8af30a5617f4409875310161f4c40390f10bce1c1491b87b5244a2bac2538697122601f457345fb804a36dc2cd85df0e3a17f4403880b020e44842fd817b004e188c00d85df0c4e08143b886930e662caa311cdb70b36177c01285fd0bf6009c31146299f9a2b72313c7331625188e00d8ad1078a2b8a2fdc71d0bf518364ef87f713c117ee00d81a3139117a657b8af50fe22bfa2bccb7b23422e2a19ac33511dd14c634b87ee80fb01f492444559a4e2eb2226c5df23424b7450041a393ee46844f3402790164484404876d100e041c0ff817b0352484ca3687b2804b)))) (q (q (ReplayFast.packedGroup 6 0x443c217817510c2495450f45fd86be468435d89d085cf0b9c50444c9925a24ac49a89330e0a1a9a1c3c0290162124c38e8389071e13241c380790bfa0d7c2ef85390fe117f665e949b189d0e1e4d38387135113265158a29126e13245034493816200a41c4838f0e3a124c32b86cf0bfa1b940a68a8f0c3a2a32372c5a70b5a2b2a367c7051382270c4d986a78b4a276a32bcacd12962b3c30ed2f503a117f64a488ad12810c26372830925d915a60148ba889272a744a189b51502169cac39123215102c620e80b088134d5c2b441c78dba0742058c71f038e02c438e802908120e3424983df078630744bf835f0ad62bf2249ca0b17f6264440b8c7a88130f2c1e18c1d12fe2fb461085df13390f2e63f8c29132231ec295835f0bbe4a4c58941c78e3e071c058871d00520f2c00d8bbf0ad228244c78bf90dba199403c85ad02f246b437e43cb838e02c438e80290bfa0f2c9ab85bb09260f0c20489fa879711342ef8801101644841e583c30e6a27fa2fec5690dba4d5c5048b112742263a2b4cbfd18fa13d63758a0c838f02c438e80290e3e071a226c3c3183d071e1c68413038e17d400d81b726fa175422683c317d6307ca4483e70e0a19941778ff70b321bcc60d444d80362ea20e3c1c7089a1b7427a856903a216ee1e18afa8ad31c1410291a10ad215661e18bea89eb1c1433284930b4a468417783e7129d124e1e1897c889b11342498b0d166e132637081d0892707ec37092fd03a2307a226c9a7070f47b49bc41c782fa071c36e838703a22c421c3c665066b0aec36e86f70dfa1694613833517f10aee41c88432452442467e41c798fa177c100417d931e264c4c1895b12a102c638f817d0e3a071c1cb81c307e6107c11c80e301622524565850d138502c653380b104371b7449e81d18b4a19948d290a8838f1c740be802903a2094c20981c7160a0e1c4a441c784a6071c51f89471382102456641c78162071c2b589ab043601e471d852b0cca02547ad84970249071e4929459127102c64a589c5038e02c20e8c17d072e1c7401489b5153a250c0e883f30386107c11c80e30a1905f620f817c84f70aec567417d8e3a00a41c6841304f605f47ab414d829a468a21dc94f124e22b44a94409a48e06a4a3d438785ee3d5a141c3e907ce28ca10dc2f71271074654f89b512862a846f48a34838f0bdc4a5417d80ba2962096c12d18f505366e28854825b532c50440c998e24062058c6650a5601e40928f5b298238ea02eca5b07ce29aa01bca830e6638d41508f2a8053104c20f803724f20e341c480290f1a0bec38f869300ba0dbc1b1837107620ecc15882db05b217542e8820f0d2235049f3855d0c3a0a0c2fd80b10b7603244b086e681e729cc53d8a7d154626c2064c03f2b02159a058c089029e056429a8d5e80bb00dc1c6838900520bec349805d0d4a16042c185b1070e19cc19080b10332012c3f787fc81634904249856680bb00dc1c6838900521e3417d871f0e3a36dc0ce805d004a02c40bd8ef51df20a5c5f083a7170d02c64fd819f144d0176182869314ce2aec06480b100ba05642848a6925a620248228c9514ad01765338071263a202440590450fba017429c8a4081631a4c5338abb060a0674010911b01a602c4096892302ae0534079884b287904b634980c92236038c096843b01e603dc0be8ac51de62b3a0bec2e11c8e05f436e8a6a82fb1bf40be883914fe134453b414d81a6248c079884b286503264d889c3138a26ec36895228163299c0ce81270162248c04180f2816319cc1828abb135e4c74404880b208a1f742fe805d8cca325437e86dd14fd00de0148693006e083410d83b5016208d201bc0c900520bec0e3805d1b1e00da02ecd6305b60d0c1d840378192071c3488555071e00dc197802905f61c7c010911b0d261c741ce82bd09920ec416d82d9069e05d4226807103a213d43399093108e166402e81550a1205345f08af10bbe17042ac414d881205342e08ad5271e072c1e887390f5a211441786fd0df218bc36386d48b83177c3e1414d93e62dd42ef814c89eb56c4041917e83a329a44d792f525ee16b427a81d0889b15340a781590ffa19cc86893eb26ba32cc22644f58e72211473a44c986820d0c26185670ce6124eac087fc838f03246b3838f006e00a417d871f0d261c7424983b10766175416d82d91b1e0d3c0cd9387007e071c0ac87fd0ce64344a554493871e36dc1a0834309260a1c9fa8dfd050a183c27a4493860a36dc2498025197602d44f98d3515dd124e53492f510ce39d2064c0290e3e1a4c38e8397021203240e0c693219a158c06dc04d256d03266db886914d2295c33292f50da21c0c55d91bf240102860128be08053107438f802880d70d1c920402988261a4c0508389071e01ac10683b309260284035820d07660d041a1838903820e3c20f8028812f0bdc4b940299b6e08341da802122361a4c01b832f057a102498a9131225e160c0d285890b260b6c87982351976159445f893d0052025c667854f10c201e48eb872d1595025e79387590c6e036a035c02122361a4c0508389071e00dc38e82530192189c2498dc307620b6416d834f22fe025c1438d1b27ea37f4695806b0cae519c6e38733294a1a9c79440978a9a2aa42d8845f22161704a6984c9012d170655482530b82) (ReplayFast.packedGroup 6 0x1ddc3ee947e81931f9c063c07d047e031c4a6852b15e228bc4008025101216cc3499111219a54fc57440c78e3a1c7c21d83eb03a21b743708b9c816f16b473a407d80fa031ca50407d80fa031c0648027016e06941f981c304721c7c53389f300f2049a0d2c71f040e02dc03e80c701921b7433289f30b5a1bf442187af034a0d7c5d441a5a25e0694a0b42078e3a031c40c40b780fa009c38f820707e6530c4ab852d016d081e03e871f0e3a031c01383a9280a199446e852d11122e645d48773040e1c142cc82ee87531c7c0e7407d818e01f4188c71f15dd03f636e85a51c4e16fc17740b783860fcc8308239261e02dc87c40c7818e022c5348311038e032205bcc47016e03f2188c0c70347022c66b40c7818e032403e81c715e1031e03e80c681931c7c4b9807d129a0216045893c80fb0324a5080c90e3a068c042831117ca01f440388a886232a7c2b58ace810b068c06480270e3a0864226862707de29a4012854d055e2f945c488a92616292440389f50642041c3f181bb22e216cc486945b253212bc5eb85fb010a018466285950cd5068e4ba80c98902068c064844d0e3a124c38f948117c6009c5d4947110a61ea436e881101ca47a40d881af0ae215b4387876b28b227cc38288db11be07fc1a985ed057a19941f69291170e20746db85e301761b343aa872f0f2a1e7418883a8892703243f34481889a0fbc013871f0346032438e82190c4e19945f18de913e606ec6518b8714923dcc1908673010a41220d1c0c90e3e25ca064c71d089a124c26880c90b4a009c2b590a91016448452d8481004a068c40e83ed16f5032638e84d114d600942ef871d004e03241f689f7103a2e2a268c0270e220b942d28ca52151124e38e849312ee1694264880723f64d54349894489931c3c4b34493889a124c36e93791279124e01383ef0e3a252c01282af12c64c2c5248937064245c42d984af144512060d49416889b1c7c2264475836629a424092ae889b113438e847507d72e6c534849307d62f92249c1ff23ce1206083880711522f8223ac02708ea12042498b990a56200440688270fc9124e10c86e103a2105c0f48f6e89030bdc7aa4475a5ea0744533444d8e3e1c7421dc96512e625d44ad89768813490478443fb8ce6025403c86651cf50fa65b8800287cf21fc8838f08835706ac4a643cb86a205b41a543878ad6296a19ac4fd1ae10c3611f89f28613108473342bb87d2296a153cdd11b9e1572139c02707de09ca093ce3f291a049c01f8e9f042a3bf2103cbe307ce2ea20f4cbe307d62bba0d5c3eb12c904b65888c7b141216b4ac5871d293d02c654789c32b462b3a014c71d00522a1c5488d9f146501d65048a0b139616940d54029a5fa568c52140278e3e009c0148be080bb0f0c60e4029804e1c7403a805d005204b40588bbf071207a44f988ad173107a601381cf8e3a2f8a096c38d0c4a08240964029804e1c7402e802903d2073c1018389040e2cdc58488ad139d081e01481cf04060e24a4f820728b227ca103ca29189e16b44b78dda840711342dd83c32969073e63e8b1114121b7433281a90b5a1bf442182bb0f5e0e240e7817917f107a6013871d00ba01d41c7838d021202c422683c30e0a318c4b68c0e816315a4013c05d004a01d438e810b03d200a401380b104060e2410383fb23420f7a103cbfb16264c2c505420381f6081c1018b3919ea2742101c5df234215e4153911d2a3a32b207dcc7f1626282c6638c28816301d402e871d004e009408581e9005202c41c4840904064d5c07d42038cca16948d091fb10161f74a83820302ea213c88885670b62428c3398f0b1825080e8d083f5078627fa058c5df0162453c0fd934d161907ee2ef91a1140e1d8c10183f48163177c9a68200804f042c0f48029071e0e3408480b1004e07ea103cc5123422c2a013c30d0786009a0fdcc7f1626319c9f48c28816302c42ef914f03f62c3458186dd08ad07ee8d081fa816319948a78c2b066a2c0202eca6700ea1c7402e80b114d629a438680e30b4a1b7433286fd1072134461f40b18e3a01741c68389061200a405883870dca0e5c53e8a41160a081c96381a924c211d42d085dd03a605d46db8abf1d0e23aa1cbc6dd0cca1bf4a66884322124d543498a3a870f26ac4e1830f8b4a533a184ca7f159e271490a8db715462adc2d893372216428c20f8960860b169488487af26aa45b49ac8ac085cf498c23a88431be502c655089b5153e1b9436e86650dfa210c88493550d262a5a02ec71d005201741c780b1153a2a3456689c1115a2b2a058ca590e3a01741c7802914b602c437282e72346216488488ad26aa1a4c55f42e7959e30d4421910926aa05f63498ac0829b053466388ad148105365218acf040e0f944b791b880bb296438e8075005201743128889072e04b6084867305f60c3c240405d80ba296c5358a57061228ba007c00f263502c636789c480eb1c7c24980b107120e3c014871d070e0b9c03a812d02fa0d7c6268079029a468c2cc830510aa44848d9911086bf16b40a68b9882fb0e24014835f0bbe169c0e380bc825b04b44d288ad131104b61af91a1087501d61e586dd00ea07440964075879605f403a898e85cf0e241c792e309920b9c38285fd1406289c1f391a30cca0bbc4298599060a16a450d910b2222)) (q (ReplayFast.packedGroup 6 0x31e38e81ab01ca025c00480270d0e031c0a68a61245a086a0a6c5a5146628d40a689aa818f27145218a91154206c406341ab80120bec01382490846082400480270e3a0bec1248423012e101a0b3c5db0b4a059c4038809101643c482287d328e22a543af8a9682cf17e49aa8aac81cb169404b802901ca059c38e82470036177c2f488010356071c405424780521c740b3809714fe29bc53688ad1361059e04b802900120bec01382490212108c38e83d702ce006c20341aba3421c520b3ca6f14fe29cc38281ab0bba1a4c53a40e5804a070204bc029004e091c04b83ef055e2e2204bc17d01ca025c123871d060a27d42d3816715e10c1659c8a2b0b4e13c2123c027048e0fbc15780290e3a0394012824707de177c04b934d13fe1d8c3578c12848f03949ab871d012e03940128029004e200440581c70d2647d40ba824684e7177ca0c8b0c848f2004405912113ee37c45ce41c793fe2fbc55187790b62304a072c71d00120bec01380e50e2207041be8272838300a452b40e599ae05f404b80e482fb0024013865e812f002408480970382009204bca69001204240e08db70bb60024084874f012d00a6182802902fa006c123417d82fa0c140e3802923423462182c029004a071c00d832f00120bec0138305061a27440bc876710164484ac68b0b0e22170403f830916490c361828029038e4c2c4fa4305805200940e3817d00361b742d2880110161f741828311061a415437e431180520c140be81c7004a0c34985880110161f741a689ea861b002417d80270e220cbc184c5b105cd0c160148801101644840be81c700360c143fc89c8860b256c98589e48507149498c41cf842255320bec1cf02fa00a4197871d05060f7c63f4283878613d20e7c71d17ca00a4012800902fa1c741419279039e0df401384190d26446c197880110161f7435284090b02160c81387bb070a4d3c32795070cca469a141c01b065e1fdc98589f6839f1c74014817d00360cbc00482fb004e108c38883d70fee44a44fb417d8052049e01280b1801204240e0402994d202c42d2817d00120bec01380290f4a071c09381cf072e28d20e7c2bb2459049e2d2800905f6009c3d289ab01fb26d4387880726aa1a4c4dd40b182fa1b740e7914b14bd00a60be870b038e0cbc0048029151e02c44e18cc7153e0c5c52040298012009c343817d038e0c1401480fd0506049a014c1c702fa0c1436e90b9043636dc8878029146a2984916430582fa1b740e381cf0436452c51c8cc7150903f6182922d0d1203f451c43058fea03f44dc42e788321a9210dc6db1355073e2d2817d0dba071c19786650dfa073c6db85b10dfe07461eb86a4839f05f40dfc6dd0de105f60e3800905f6009c0be871d0f4a27145678a43242a36dc5518ab70b620c1442192151b6e0cbc17380b707ae1b6499a9337037e0e020bec71d038e27145678a9102fa48546db910f0b622b043bc945e81fb149407e41c78012092401382fb136e108a0becacf156e4bd422b85dd02f906c61418a9107ca290a0d5d3c914d9069e822876d0f66510459441a380fe11da093ca61146903964d78a2f198e2962063c5a50f121ddc405953123cd025e52c86e108ae297a02ec05d18f501f60d5897680131c7c004807d062102164e08a09078627ea03ec0e5024e031c004808512e6009c0e1807d047e17d40d184210dba025c6e580790cca02dc1848ff51086025424c87af23b22b640ba80ba834702140e740e581ca021446840e5818e00241f9802709f6489c093808512e6530c03e823f012e0fec0728db7033a299c0bd81a681cb070c2fa80e4824f0024042830d00f90216004807d047e02140d9901910161f740d186dd016d03962a689310edd03262f18bf90792319205dc35706a1028633294ba80130284064800917c21c745f2819515e1002606480a100fa094c0e381d112e601f41298aef0dba17ac0ff88df11b62ea4387947123d21c14408924b0ed6208c42c8571035e06c407180e517aa2efc40e8db70bc602ec3ec8009094e049c5e694670a4614c2093cbd5097a40f421381271785074638e80a100fa094c0648be3038f1c740e881c70435091e1e18ae28437200440384c912990746012881d1f5d0326050871d14ce29ac49e8387145d0286063807d04a61c7431380c914d2086c05040c980fa108403e80c704a61c7401383ef0c4e0744123834901921b740dd8b87012e19949188dcb1b9a3fd46db86730b664764135434983a2031c03e82530e3a2f8c38e8627048f009410dc02707de191c0dd92d70042070473494df0d1a24620e8ca670436335a064c1bb25ae0c5487f84ab119e0d2452740c781920744063807d048e2b82063c1d1018e2e640458a58834b250400d8988818f031c0d241d18e3e031c03e825303a20c465f08207811629a20e8c207293a0742103c07d018e094c042897283a301f4063825313e606ce04589ae8193031c06441a584a601f2064c07d0e3e4afa063c0c7019201f411f8310824f1a64294908c8193031c38f8b9900fa03240ff871d047e031c38f81e90366087c3bb87a3004e10644b98475024e20740d286e1170e0d6c183833107620b647d9412780fa1c7c063871d047e07a44b9812708e906965f191fd1751049e064807d03fe1c7411f80c70e3e07a40d9821f1b6e) (q (ReplayFast.packedGroup 6 0x2462fb825307da177c0048ad300eb0f145fe934d17f5007e012871d0052002440e8d1d003e092412f8095082e19cc2fb83ed15a6188c063401f804a16cc40e80091a3a153438e80290bee007c20c841707da2b4c69b80e125563aa200fc0250b662074004871d005217dc03a842101920284569801f0c420f1421f897b01222fca064d0d104d61bbc3278376814301d401483c3014102f667c90688143108400483cd12ba02845b24095837645c42d9818d0cf21d42014c71d07de02540048029017a0e240e690ef0192462205ec02900124d82014c02907120c541a54029801202f407980290bbe291a079c0bd0262107c1c680950f1a0fbc00480f3004a36dc0848a5281e703cc0908a55145a26b452986dd0dbe2a8c72d817514963a1c52640f38d4a16c4339905f2a4902f609880f31b6e176c1c6819d004a107420f80bd1a6e3bec1b2836706c609b40ca8d4f26023c9a079c131083a0e341f780090bee05f409281ab02f203ca0d5c3ef071a10740be841d083e00244b0836302f219cc0cac26d1e3e3cac14b8f1a824b107c00483cd024a05e6341843e824b19cc311812505923caa098c13102f200946db819d0bb63c2405e417982620fbc00481791676288c2108194824356946128120832b00240ca41798a9a04c41f7800902f210840be88c70afa0b9a0bccc0102f106561738f090b621fbc339905f11c239ea0bec3b11d520c844188d62826304c40128095049205e65118a5682630fbc04a82490846097c0dd911b001215342d993a90cf249bc098814b044642541da92cd0bb219cc511814d8c4635b204ac71d012a0fbc1c48315077102560a68095001217dc0bc825322fa038c0be893b0a1a26b20bec095029a17dc0bc825322fa038c0ca800907de4ce41da830102b605f4a099135083e21ba0cac93f0a1a26c20bec179083e0baa0bcc14d012a002487381791276295451689ad1bd2294a0bcc009060202540a690e702f200249b0936c82f329fc49f8a7d146237a44d8414d801205e49b0814c82f30254010414d80120c041c6809505d6295a096c2c71fb1048600d89df26162b6a04ac12107de00241808009004a31e435285b1003617dc1298094824f3a741648e9682430094042838d00120fbc0dd8b470b6615341ac8ced04d621b43c9837b118e0ec200fc009168e0e34a6185b3037615348668429003e111c37784dd070a33e42ae401f803e2d8c3ba4109a42a26b207ec0c918ea523a072c0e514d503ee7aa82a11c7d0326836910a818f3ac47cc9392817b29f49a68a7e81631d9c29340958ce6025401b40978bee094c1bf408580120c0203ac00906fd0176abd937680532d5c9a68b58804f50041c14021948a002638f802917c200a438f871d010a0084004802717c601743438aee80bb4ac44f9402180ba002417d80270e3a01d491783ef0e220c540108d6721fe0df446782b1123209c41a540758e3e00a45f0808500ba025c013817d0e3a01d438f80290d2647d40ba80b113e62bbc2d684e2812f00a438f807502fa02146db809702fa1c7438f8029016307a45cc409795de50244f940858e3e00a45f08009004e0924084905680bb1c7c0148be100ba002417d8027012e1e9438e80750e3e00a410180b1010a2c445fc8d311aa502c638f8029170e02c400482fb004e025c388805d0f4a1c7403a871f005202f40bc80c7166e1b7405b88430f5e072c03f83091645031e04b805d016202f403a81790b5a0fbc00482fb004e1c748c78739108a4b0419d86930d4a10242d8906f0f76012c33987811f723e8c3598fb6817b1c7c01489f28163017438f80291b6e2e1c03a871f005206048c286d10fe6411439c883b247227ca02ec009012e1c7403a871f005204243a780bd1b6e02c402e40bd8012042401382490b6645c434980db221502c66fb86dd177e032204bc0750e3e00a405e805d017a025c03a871f00521c740428df70162031c4568bf8818f01d438f80290012009c1e18687025902f638f802917c200a438f817d15de00a438f8097170e00a438e871f02fa01d45cc81e91aa627ca058c559184d025e38f802917c202c403a8db700521c7438f856e80eb1f9c014c07500120bec01380290f4a2bc404b8075017a065411040bd80ea29a2014c075012e00a406380250036177c07e881d0e3a048405e80fb258e169c4e84121804a1c7440e801b167231445158d0918fd03f600d80fd17f6468457e40fd8e3a3082063c0c700ea002401386871481031e06381c101fa1c2c03a8097043209ec07d40fd80ea025c00482fb004e092440e84231b6e0f5c54f8109151e176c38293c91569031e5968075818e4d5c03a40638bbe0fd43b1806280eb031c00482fb004e01d43d2871d01fa00a404b812113ee009c012871d024e0a2c8fa4127a21e2a8c5e340fd824e031e0a68cd70dba031c00482fb004e01d43d2809701fa28d44d5921d10aa059e3ee80b681fb053466b80c70b4a025c91680fc829b335c00482fb004e01d43d2809701cb0aec9e78a34818f002417d802700ea1e9438e80970492042421183d7038220746db8a6b0dba176c2d280c7146a0a0c51c40c78d26059a03ac027012e03940d5871d018e00940a6842d0bbe006c2fb935b1f9a202c03a878922522c020a6c01b04e6200440587dd0bbe16941008c3503f5) (ReplayFast.packedGroup 6 0x111497841738012022c00582751d5205cc6c54067850a363c0338d8b09b6055a0bcc009011605340b3824902fa05e4070417d811a504c3118673272505e60f8800901161edc64e8ea9008a222c32d817389ba295c866802482cf14b40b7814d01c2092420b911b076a0844107841d22c6295c0b381f10e1200920b3c0190102059c0f8416f94ae002435e808a829b0384004824902de023404080870ce214b400492cd04ce425452b802516aa19cc0a6416f849205bc00492cd03aa02bc20e81f119c216cc7e58b5482df0024070824902de05cca0e814e82e7002400f886504ee029415b86110c3254ba0b7c009011609dc04686730c46257c75840e1970e1c7c2db824b0e36449c30391990a6e03840098a7f14fa29cc53b90e314e9059e296801502fd04c600483c10115049626d805c82130fc45a140ff9f660b147f240bd957617fa050c2db23d5022e522808b148a028485980bc81e7207401240bd8026400c5a040a1948a004c5a0801f0499022e00d824c80f71b848a0407588fe123c2cb40698b9602a403480fe80c71bb40dd871d00c611641fc83fd00ea2254443888529d621da03ac0131195018e38e808b103a15342d98b4b0dda17cc0dd871b00c651dc05083f907fa01ec05e8b330ac23a1c23e93ff08f61a6c2ae914504ae042403a40bd8dda06ec03194770e361c7488780f30a9a16cc5a5806301421c5c866847b0be61bb40dd847d07fa1c6c38e80bd04ae3e147c183030a8102f62a685b31696018c045807b014202a4a2290cd08f61bb40dd947727fe17cc23e856302a207945f3881d06e6049203dc0a107fa1bb40dd806328ee39a42d994bf01161c6c38e807b103a15345a585f316aa02f486a84b3097218ac86686cb08fa4ffc23d836106e64a6412b8109024b1a6c1f441098212048428783251585048664780131579042628a830b0a3e004c55c40f38d0a036e28a851f179102f604581bb0b6606340b9856106c24ffc0fb40a18dda17cc0319511037651dca5f808b00f615348aa87130dda018c0dd947722aa022c40e85f30d56060c07940638b6652fc38d871d00f615345a581bb00c6118c44780a101b61a5c38b84f309ee03cc2b185f30a9a176440e8b33288a02bca5b90cd0c2602f484540f38e3a207437685f3037616cc2a6816e817b207422180bd168e03cc17a873f14a25624292934481e72d046f28bbd176d036e031807b01b6158c0c686312b22433206dc07b0a9a16cc5a58463297e13e49d88562814348fc1fe909b106d018e045854d0b662d2c37685f3037611947f7806900c60ff46b8823903ca158a031c6ed0b6617cc2a68b4b0116119442881bb1fde19ac38e881d01e6036c050869b00c503ce2a685b31696022c23280150be61bb443a821316aa03cc25d8439219903ce2f9854d2131036e37681bb0be616cc2a683f91bf5028640e869b011606ec2d9927901b6042404880f30d221a3413585d1289218ac13280a0821349e4045826701fb14b481340db85aa06ec2d980910ba203cca2480db24f2022c81340f386da0d9c1d840e197fe302c60184e51811036e1c6911b07f2434c30b807b0e42466405e40b184ce2562048c3b506c20eda045c0270122022c12f8084811715342d981bb0116009e01380b08193006c52b402781920244377861b00f606ec2d9881d071a038420a80db24de009c59840e1871a207434d80c90b6615340dd86ef00f60e14719864f28d2336a06dc41520262cc2064c1bb012216cc2a685950dde186c40e869b0162002438e838d0e3e092400f926f22e204f4064838320260e12064c6ad1c6634343dc8d14818f0f341e083c7152502c6307807b016202f6349844b219902c617f8091837616cc2a68091168e02c405e8ceb037615342d98bd9017b1bbc3c940b181222d1c37781bb0b6615341c680b11c66193c1b483630ba20ecc1558d89054e0a7470340b1871a4f3404881bb0b66153486f8b470143158c0f387fc812f006c34240918d2600240dd85b30a9a158c86680db01174f348ec407b8326158a03acb711052435c727406385fe1ff2014c2c11d22155c75c4021859a0b1c78785571fb5007e00f838d071200a400485f70e3a018c010801b0bbe2b4c063930b07862b5a010c02100c700a400f83890e3a01d40318a5a803f1c7403d801f011629aa03dc07b040e007a03dc01f00f6022c0d980910486025c80c893c812f1b740b3880a81230fcc00489571b7e0c0426581bf1b6e03f4639407b87e6002403d823f06024efc4ab40638782295a00fc01f005229a452d801f145e007c38e830f14d5007e00f871d0052002403183d7083230042ef80c7169a025c894862880c7007c01285df0e3a00a400485f700c6031c04b83c301422b4c07e828b06a1018e031801f004a1c74014800918021084048807501fa02c404a40758bbe0f3403a40b18a9a1e3c05e40958a9a3aa464e80d109aa17846b1409181622024406876d104e024463c8d391d520b0c15940918a9a03f48fa8c5f02ea024405a90691d5102462ef93c3042e081470691cf161d018e00f85f7004a177c38e80290012024404a83d7082e03245a680c7012e3f3489480628193094c06493e118ea55bc34782788193153462f835101c248cc75440c78c1a271a050cbe916ed025e5b2934d16cd025600f8009012d))))) (q (q (q (ReplayFast.packedGroup 6 0xa8447043898a3e148c4cd43878382004c1b6438580262a421c1c01313890e060098ab486ff29bc0098bf086fb0f4c00983d086f73344746810d1d8d0dde38d868486bf00a41af80410e4209140b3827712d50db61b28ac30a262aca1b2c5250a2a2aba0fbc1f704650d7e0b382bd8c8609e20f8c2bd03e10d6615e9360839f0af49ba408b839e022a058c0b101150026004808a869b0af488642098412022a1a4c2bd118d0c9615e8b46838b071404541d5857a0752190c2bd1aa90c5e15e879686230af4696430f857a2272186c2bd1b150c2e15e844686130af432d4305857a48ca15ac2bd05690c0615e8ce285ff0af41c842fb857a1d12175c2bd20d1056e15e815a85cf0af47e342e3857a5072170c2bd24b50b7e15e8d9885bb0af48ba42db857a44d216cc2bd1c290b5615e92cc84eb0af413a42d1857a52f215dc2bd0ce10ae615e92f0838f071c045417d82fa022a15bc2bd287d0ace15e8dae85630af494e42af857a504a07ec0fd01150ab6346808a85570b8404542a785ba022a138c271011509f615e827c851b0b7c045428b85b6022a142c2d901150a0e168808a84f70b540454279857a421a13bc2bd05fd037e15e80de84e70af415c426d8d22022a12fc2e30115033e067808a81a7034c045424f8386476206bc0d70115093676082c927463ab20f8c5d50ba2028c919910d03e1092691f83fd036e08f42a5930f047203e45e5832b1d55091e94f835c845f030c16082c51af908a6004808b059e00a41668d7d016a3aa46f088c68447088c16682c11c3d088e71082c71cb900a6014800920da190c843804b0ace003448e808b1b6e07540104029801241b432190870096159c48e808b1b6e088c21080288447002432188ba80531f541638f491dee155c7a840219a06008401487ea844303546f740b18a5a02c210dc52d26a5085e2968772842314b430a42098a5a2362103c52d0ac9080e296878681cf14b407340cd8a5a03320b1c52d02c5071629681c4840314b433041f78a5a48220f4c52d1891073629684ce838f14b4a59417d8a5a510a0b7c52d1095055e2969094824714b425240e58a5a1a8a070c52d22b5019e296891880a714b45b140278a5a18aa012c02700ce092400480e10b1a32341c78b5303e2062c012867329aa16f42dc91671db616242c9812325be03940298e22824714b40a28661286103960298ead05223aca029c00901160b3c16388c71f350096070838f004e0924004808b00a60094072829f1e45039672582c5059e397c4af8e22804b014c124802701c20e3c5a9800920da382c38f802480a703841c78c8d004e002402993832731014e03384170492009c070838f03e243842c680090116042c132812302ae40140be88651a560a1468d80530cf216dc38e80e502de0e747688145038e0b147f341c79f3e3b8c7e082ad1f7d05f601380e1071e019c1248417200a09940918b2f039a1c740724157868a423c44b40e182fa055c01380670492002404581e9083a071c12480e122cd07a6004808b20da52f47f88eaf038d05f63398067049210748b38067083a002489a80e183ee03820abc0670492055c0338009011610740be82c512be3f9a0dac95f1cc905f61248067083a00243db8f2a82af0024045841d0f6e3b441678fb6804f019c20e80670492002441e81b5004e111c0ab40278492019c09e814b011a021c0da8027107a449c0798cc5003e4fd2013c83d004e05f20dac08d0ce5009e41e8ed1198a4fd49fe80272506173c0b7417d8012111c85d93fd1b0a3b440b7c00901160b1c1678f9f1b1a231a012c17d004a03ce33386651955039669880f301c9055e9fe8cc480cf092400480670ce602340da943f0a760562033c06702de0e3c004827702ae019c0b7838f049200240458eb103d21ff40ad814e83d302340e3c623079a05f633286671569055e296806702de0e3c098838d049200243c780a502ae02040439163212a154c0e3817d1b560e420bec1e7071e002404581e901c209b46ca833d1a65055e00487fd02b6055c26d84470519019e0b7800902fa0e34124806683d314b41c78131071a002404088af07aa154c330844682fb0024045816f071e4d8475481b52726164414b817c836b42eca1f867308ba137426d8d9282fb05bc1c7800926c2022c2c893930ffa0a4c0f38d9702f905be004816f04921edc646938282df0924211800902de0384646834b05d249ec2968249084600240458ea9049e459c339886d06e6019e9fa806682df14b412484230012022c197887f1e1205bc8f190131d524bc40da877c838f14b40f38898809b0cbc78481e9009a071c0db819d0b06442a0fdc5930b06474a0e3cf0903d2002c0e392ea83ef3c2419781e90b06013488581c7033907a61978f0910fe05b40cc81c71e11072e58b80131475071e0eb8a228383241c6438513192d02ce296859701ce08a405941bf9ba6439469d41b3a62a08d411790248363268428b41ab9fbe0b3475e4195807e1e2a0c6c01310ed060e0098894826304c40bfc01310f504c609888ca82f3004c440417384ce098ca518ea9011504c609888b702df098c134841310fd04c6098826704d20ec44624131826222da0b3c693011505361df8a5681c303840a6816f02ce05e40b9852d003e00242098a5722360ed43f68025212a) (ReplayFast.packedGroup 6 0x161408e84a106120adc15341bf8af6161408e84a10c7e02f4184831105020c2405e857b0b0a0474250863f055e0b240df4311855e06fc68b82c99aa20a9c16380c2855f0b94157411d817a119c41e811d059206fc157c2af000a345a164c83d0a9a2a9c1888a9b077a0a1406183a5063a0b22188c5d5107a190c02082db000a341c1a08279050a0eda16dc39d1bba34ec6e980390f8a057c49782c99b920d046e5411d817a20f408e82af0a9a0bb2157c1bf000a0a0667885571a1d02f620d80bc823b353410a8d16817b047400488e5017a3b341cd854d0502240c1f18c04817b047400480bc823b15ec2c282db094102f647280bd023a0fa4140cdff067a34fa08ec8e50af6161424e8589017a412c0a688e50b12412c14280c3023a17542a88553076a0edc1fb8328829b095429f8250823b004c2a8854d0aa60cac08e82c9180a0dfc0bd83a51a790476009854d050234fa05ec57b0b0a127428484a10cba239415792750612098c2a68587159218141c987210e3248fc1eb8311105a02f4403810706420c9c009811d255e15dc5dc91f102990c9e17a8a5c86430bb418ec2f5154d0c462a68d3b1a0206fc6ee833d042a29e2157c5850af60abc25082db054d0abe15785850af653ec24d814b00120c0a184c167061214ec18e83110c860c2c061868306410c7626d8308862300a417e430d81860c2e16382c11a010c262e985850af6137c24e849b05660aaa16acdb7142a004c4df42c9920627e20d5c2c703550aee28f852b128904b61668d8080df01bc09642b99b020b0475c428987d63af2095c029025508860378ec282570884095801d074d08a668082c919ed0886110812b003a08a2126c24d059e0b347d1424d9d820b247564229883e0024114824c84a721fc0644237803a08da11cc239001108860048221274604ac00e812684730fc415d4237824e0022110c01d025600a41d3412b923a257c0048c6d004a0c4400e8c9d045e011418b83091ac6090c024809481ff32dc06440b581860b046ea406f859a0b0475b405d8d6e1ac405a4045803a002411783a7193a01bc02e80ff01b2007400483a718da136c26e803d008a49dc1a88f09025635fc339412b803a00249c991770c4503fe00e800900ba0e9c037822f193a04ac18280fe825701bc38f8252821342640c2869481ff0d441f340f386a2032205acfa1058a3eaa02ec41f001200741d3806f045e3274636830109ba01741c783051ac602561d380091b6e55a404a405d8012007402e408586a2101a037c01d074e0024042806f06a2107c6b18db70c5a02566ba8f2680df02140378413069600741d38045001208bc64e8317012a0eb40c24095804a00741d3804500de104c39d8009193a08bc04a831680df00741d38045010a00241178c9d00de108c1a183b1062e0344599818480df009400e83a7008a107c39d808507960ba400481431af204a409d871f045e32740378317221e058c1e2836c80df002400e83a7004a011420f873b010a0f2c1a582e9028635e4094813b02ea1c7c05a822f193a0c74184820309ba443c100805322161664037864f27264154079843d06c902160648025003a0e9c004832f003e017620f83e6803f0cbc43f90cb1e11007600e895f010a007409e8421083a00a4004801f06160c3414483e0803f021400f871d0842107420b8029003a051409583b5076205c41748009084e0804356805d07ea0fb202ec01d09ba0214095813d1a8219cc0fd9432803f107420b8029003e03fc004401f883a108401480850e3e1c7400e813d00ba0024698801f25ce19941f78d4107c10176042801d0256105c21082370bae08e42c9938b0e1a107408481450e3e00a400482e907a2088415c938d064e105200ec421001200a402e8421010a10740048029004a0b540ea801d015e10a49c48351144a0322214c8d3266a16345aa44278962327c33f85010a061184354441587fa27645fc851517e90f161e28bd288133b941628ee6880f3c2406442fb86960322033d22f00cd06ce16a81b305f50f8e6b28d2f0aae35ca1f0c3e107c50ff67a582c51e510fee02f808e80df15fc2c1806e87eb0fd41628f2d0d623ca21facf4f0d623d2a0d8c1b11ad1036605380d887e7190c025827887df55cc7a68ea5058a247479543ed9fce0b1c1628ed1123a3eda1f5c2c11d910fa64818a7087cf0f9c16682c905823c7493a8e9a87cf3d0416382c51d3a49d478f43e583aa003478b43e39c720b1471a435986b20e9a064c14d17820f8c0648ade87c72e2438e8b8b12b6007c5bc43df8bba40c21eac5a31c090f4e1c88a5c87a30cbc1f343cda9220e9a1e4c03b2a910e9e754825e86cf0d9c40142e985d204c20e2c54d03890bfe2a982fe8703361c724419b83360d3a1bdc38119110b461a282d0833b3c2443f819d02da4cea08eca37163e207c1d38af882230dec0ae811d022238a21c8c01307c629aa1bdc37b07210f1e1cd83150731049e1e382cd024d0f1e09382cf1e3d0f0671b8e3b051e38d20abc157076d047608e8cd102b90efe6eb8dd90bb10476668811c818f031c1bf83c5077a29c21dccea3059e3ca2127c2972b29024e2338092822f17d41274111822e0444710437b822a0dea1c8ce8d023e23f200bc363002d0a7e4708391053e3e8a1d4c1e504a90e5e2a9835c8723)) (q (ReplayFast.packedGroup 6 0x202c3ee85a90cc61dec8a88697247e29620b8cb1b02d71c6c04a416380122ee2096c00916362e7a092c009064d048e004884c822b2d6c124410991d200245d740ff8012096206ac0090c160f1c19a40a39ec223e477c40958012072a03ec0091c0101be0048b8e80d30024640851f0a4a0aa202ec0090d09014e00487208053002412b8044803f2974004c029003e002413f40118022014c004806f06950046347805302ce01a404a80a309b6137406a80d100fa0174887849f011a020c008835c80bb059c029868f014601f402e806909b603fc08a83fd02460804187838680fb317c2a9807d0211048e0c1842b00b6149458a41158e42136ca5483fd0246120c5cb40ff8e42034406a84db18be0504094822f1af2042403e80ff047a52a4113811502472f4c1de81c0822b136c0d9801116d903fe10983870406327c83e911a80bb01a405180d101aa137426a84db012a1a3c0298c5f02ce449c38d93bd002203fc0a08129027608bc6bc939300ba042403e81630d5903fe008860711a601f41578351069e0f1c10984010245028e0b38277074d02560b3827700d2014c62f8167074e08bc09680a3030a19cc06a94d500fa080426e910f012a4354ab48083093a0d441a785b50e420f1ca0a8399247e084a03ecc5f02d601f204acc5f03d2062c03ec2ff069d01a60b3823900d2014c0b382fd0e42317c1178171030a0d4414094a91ade089c12c838b05ce025c7d2406982ce04940b382390e36059c03482e700a6317c26a84dd0602083c03e8289030a029c9fd834d05fa35e41c08d6f044a03fc00982ed012a25a207fc227102a3e9203ec305055e090446a40698e36014c62f816700d203fc17e83a7045e04b40b880a3060206141a782fd1af20e9c0828213069a0c541d682e71f4a0e0403e8391022a1bec20440ff80d21c6c35640698e361a2c0298c5f02ce14bc03482fd0d520e9c11780a30c3e194423080ff28ae081c3018d6e81ff12c49354053834203240299127033a03fc0d091270735068606480ff02ce06840e682e71b06365a107d3bd0e4107360b883a6834303fc15a41258c0a0492096c4db074d014e07f80530e4103fe07f80c8812b045404a40ff801201bc43f40538e3a04c40b382b9074e028c117868b0d1e0384163805301fe032406a84dd0be60614098812d042606841018cb7075a0ca45e58718825b0bfc0b58cb681ff0b1c15c80fe80a70b1c15c805301ff059c38d828080a704c415c83a702ce028c06a82c70d161a3c07084dd045e17cc0c284db01fe0fe493e83b1041e0c8c0e680530ca619249c9839b03d2077c09640ff966633bc07f42c782ce52a406342b984ee059a15ac2fd02cd0ac640793de855f418ca9b95688307060c48b4097812e0f6200ec01d0605005e1a080168553004c556429f97aa143c5e640698b9a01a47894171993a08bc18240a3814a028c0b8428985fa08ba140c2571add09fe43f82fa8013107c004424d803a09da091cdef0245090e14d827f1f21087614f821c8343066486681a0847f09541af82588477160494d41f98b6e07e211cc2fd074d08de14d828f1cad08a61148fbc846b0d5472c42219fba0b1c76341ab83560a220d9c5f509ba15346b1910b060a15fc5c241238562048a06cc04701b10026004895f0365002600e8009036607c648e8d6e8367007400481b3008b011416682c71e8106ce004801d0256218c1a48008825733cc1668d5681e70d1481940959dde3bac2ab8ed680df00a400f40459d360b0474e402580de088200fc01d0012007c2a68025008a17d41218095074e0c146b14095804a011420c801f00120a04095910b0b0603ca022c01f008a0254095c009050204ac2a6801d09ba134c67c85d8812b007c885857d00120114341854d05690096095801f0a9a009400e8009012a01140f8910b036615f421183ab05d507c626e81268367159c0b683431062049a04ac009012a08e40d94095874e358c86583431b75007e00e800903e2007c4af8d4a803f04ac0f884dd09aa007c6db8025003a002404a8045050234dc17f85d92ad20f8a04ac413025607c426e84d5003e009400e8009261e0254140823483e308dc00fc41f003e257c00e81f081e70b8c11d401f883e009400e8009008a0e9c121801f060255a407941f1849a0022012c025003a0e9c341800919f200ac15a402592be04ac012801d001205c664e822f03090096012801d0012175c0b88281008a0e9c11f81f1071a0e3c16542818ba217541d782ea84533f4c1478ff6843b39ec9dc8e4a83972edc00d8a5c837f0d9c947419b963a147c0e5412da0aa016c333837a815f14440964023815e4172008c2690022008c0cd418987ae45541ed412d8bca02fc6d0890b02ea1f6c266411d825a0ae205ec0410b5501e67d18fcf1f8900ae11482cd059e35f2003c54d000e49cc0b39585000f00ac05e8007068a0d1c19782850556030c6ef8d07074a026c1be87570f5500ae1f98007923a02f4184846704c615442a985850b0e16242bd811d094206fc1408b5d055e001c6788d0f1a0200e456493a30f8a344c06190790cf60a54274830b055233ec6829015073a0cb41b98d0a800f0abc197854d000a00ac69d8dd3007208543e487cd154e0b6c3ad8743153608740c483bd000e01e4a2e42af9a2e00146ee42818af6) (q (ReplayFast.packedGroup 6 0x2941118029008e012408880b304420284116851902360ed4012816b07423ad2024c02f049a029402c80490089011e014802f049a0294023830d0012048c02c82f11866028429780528143044411280b280530294126802f008e002401480a10a5e12c412c40a1805202840918105022102960548009024600bc12680b50c0a029205ac2e3022102ce71d854f02363a72054c05300b3011c0178009049a1c6c34580590052095c052c2e3029d0166131864301c2016400380a5048609ca052c059000e098c32180e10be652a406380a5036e16e42cb845d004e1b2c16883410645029607f8044808f00bc0048123049a190c9d1869519fe0c3484c80470e360294088834d2add0296023871b005e09349d18cff061a190c34a90990d020b8400485451b8e0294106923f046207f2023c047005e09349d18cff061a190c34a90990d020b8400480a5041a02a42a28dc7242e08c41a340a9805e09349d180a1008d0296017824d2746002401480a18c0a0112023c02f049a4e8c67f830d0c861a5484c868105c200240918111015255bc112802904a2180c192804724e621e494b810080931814029402f801231b40048123049a00bc0e782c909b6036400380b50a520422023c0df057500be004889a804331b4004c24d004200bc1d3958500120acc339907b056e0d3c0fd402f80420934448802a8043247413a82b70013011c00481430276008426e804911060afc2c583168043011c004813b049a050c01082c1093e042401780a1014a11b44af8fec814b257c7f540a182760b040da402f82760b040a1849f021200bc235847112be3982017c13b0286257c7314021893e0424010802f060239b2017c46b08e239aa010c49f014a0422004c24d0056190c16f80a101a2093405e853b2746088c004811d0356340c31782bd0096008401787c9215e19941ac832f0dad0026126853b274633fc00386430d2a42643408173008e013c0ea847b090e0b7440e814d04de02cc1068025059e002205ec0d10c8602f2050c0d10c860282068c109045e034206fc10920fe4e8c0c540a59ffa029473740d1849a06ac1f2824d03560b2406882cd1a220d22068c24d1bae0d22052c46d1ff5028629f80bc80d301a469180da808f04ac052804704f20042023c0a10256093406f80471add0286095824d001a03440508279923a04ae1268279008a04ac1a4434780360bec01242bb8c864e8c34a8aed035509e6126886283ab135c8db40a5814a075205ec0bd04f10966ac284de84731464291834700260962090c1230472148c00982bb024101a608480690a3a0482195c49f06550d5629981088497092c091407581c201d21a8c71900a506260c482b0849f16e408442298452093c4cf43478a46146455c42e78c9a192428242d9802626aa02dc05b0335090e16c82e680f3090c03c43019ff211bc7fe42fd94c6004c0c242eb8cca045214fd41100260c0213ec4a10211036e06d829e8407080c0098ac284eb257c008423f859209d20fec009004907ee1d38cff061a054c0ac81fb03fa0d5c1d341fd8c92192c32681fd068e08fc17e871884e7190c341827305d60034164827c869f18ec29d8694869b0894014414f829e22ac09143478c061caa19ac3270a360172117c6690229028605080df193a08bc0534247837a091a04ec33b01390cae237810880570e9c67c802b06910ca68ac92028617116c08442498b6a042211cc30b049214ac11c43279242073204bc2412a6d0026004809685630024158423f801208fa0cdc00903350c8e004879a84df0024137418980120622190c0090d410536004814c863b00241f440c78012031a188c00907510c3e0048b1c861700241c44309801210aa090c00902410c1600483d280a3002402843038012157a180c0090df50bfe004888c85fb00241ff42fb80122052173c0090e010b6e004907c85ab00241ed42cf80121e9a165c00928950b260048aaa858f00249e642b98012101212bc00904ad0ad600488cc855f002446442a98012232a151c00911410956004825484a30024128428980120e52140c009187109fe00488f084ef002464942598012322a124c009191d08e60048996844f002464c42138012284a107c0091631081e0048c308407002464b42018012285a0f4c009073507360048bb0839700245db41c1801227a20d9c00915c9069600489cc834300241cc419d80122eea0cac26504c61ff20c5c22308de04720c2c0091765060e2a680070eb9049e4af812682e30024903408d811a04220b5c0091532004c62b411591f6058a03dc45b0a6616d481b848d1d02174c25a86a90ca219240738ab1032a110202dc00900b5016638d809500121c6c342807b11f60424292805925a6202c40687dd104e045491f86972685045633185a922a223b202cc05900260b5408a95651515045691f81150d2e25c495982f90545016629286630b52004c8a587cb0ae6202c3ee87d313ba452402c847281ab00241bb407b801223ec38d807b02120eec481881d0d0a004c55189ae80f71c6c004868500f61494084407b82e2060c876816b11f604249d7880b0fba0354009807b14b1060e004816b11f617dc0b881090b52004c0c186630a4a4ebc42e880b101a1f7441391510d7e55140d24183821205ac47d800900262174959880d104e) (ReplayFast.packedGroup 6 0xd0404d8ef91ea64c5c0b08031042a24bc3ce87410e62032c0c384bd0aaa333c051400f868204b400783a106c23d5a0c6cf5d01f6055c7a9818d06a60da40c78f5711223c7c0938331073e0a2c74e80332aa21dfc0af93d91ec106369fa8d2b006e24740a7415781f60d8c00b93f5006d03ee7aa81571ee603ec0308f7327b61acc7ba41579eaa3dcc14b8f3682270994155814f00c201040ab40eb9a5603ac0968113074a3b62089c0eb025a4c5c0d2919302260a8414d83a51e9a3c740c68f44834b04b420191c31a3606943598f4e834b0e94096418f93b20ec4096418d8c9e18fca64858f03424dc40be40eb81263d4c09689d901d60a1c1b48f6281d719543278f6b0d663da2049c09301d6529a049c12d031a063c7b480931eca3a247b1418fa7e206367a98e3d029e0a6c16b8f2081270f5c4ec800704f60e7c7b183d713b20e743ff839f1ea635746ad83d713b20e741b8836f0aba0a8414e8e3d1e4201845fb81ef00824214a538093011e03640a9418b9ef63324792418586e20d8c1b4836f1ac2062c42085d51ab60ecc0c2418b857235740c2c39f0259044608280090211010e021811082f309240bc40a7814e4f4a0c1c30b01fa1412078c2151da5021e0788246810306ec04080870256131412380f106b905fe063859682fb093c04681f282f301243034173821250bc080416ba21600844b0416986161402085c10b0a85023e085808e8207042c08141598216095a00ec10b00390556085825082470564091415182a2048a0a9c155024503fe07f812281fb03f409140898112048a041c08302450236046812281af035c091414d8a7a048a0a5c537024504de09b81228287050c09141418282048a094c129024504e609c8122828b05140914135826a048a0a3c147024504ce099812282930524091413f8296048a09ec13d024504ee09f81228263091409140f581ea048a07bc0f7024503e607c812281e303c409140cf819e048a069c0d3024504be09d812281030204091412b847a048a043c08702450486097812280b7016c090404583e20112033c01b00cd04760df90e0823718fca644119800e0ab208bc00704d9044623384488213128c084410589360422080c49d021103fe29d810881fb14d4084408981120422073c47b02110396242810881c3126408440df8922042206dc4970211036624a81088107020c08440d18b620422063c45f0211030e22e8108817b0b640d240b58426004c4de40ad840e004c54440a984ee004c56040a587060802050c3850501022e0bc827e80f70634151407582fe0aa2036c2b5002621f2033c067002601ae0378069a29e0452033c06500ce17dc0294067800e09b493c85f700260fe493e806322361a5c0728163030a0c0c277812280cb004c0d94059800e17bca7b93bd04da0714845404f821254640914049821214fc091402f88a6198c39b402b822a0094a308df0804b004c9298bb48047001c0b34021a4e6008403590a28043428c939804f24820084244802b20fe16c40c18009000e0aac02482c904c65434032802319050086322907f00560024010823b04c6001c15682ab01c2014c29f86050232048a010d273009e4904131907f00560084004800705560b1c02c847b217a05a40128605005e053a012c00924e641fc0109241058e0164012805280b3001c2d88263063e08241a2933680930444023c15302450096939804f2482098c83f847b217a05a4012802f80ca008c1ae4025a4e641fc23d90bd000e0aac92082630b6200ac0108009029e009412a83450456082438c865510dd00ae00382a680530eec00f402383ea02b41638b54804349cc00cc81d0d3500260048019103a333a00cc009000e04c4156826d199e56042a685630916078c0ec9063058e01d4029400980424e940218ccf2b02122c23f80290046068426183430b620b242a68007245e210408a80190106199400481c701fa320c85e811701160dac0158873045201a438d82b08057020c583802b1f05002608a808305fe00bc58380090cea01b402d9270805f099c439825f0a3e04ec33a83088033001c3a5808f0032071a011cccf2b0216c4014818f059211fc245854d0086001c13682ad00424e94174834b0046071c1ba90bd00ce070c1bc886d005600bc1288f70805f21b40a38cc4805700ac0a3867500d100ae12886070241008e003811505d2063c26182c90a9a00ac041817d190619946918023200e0e9c06d871b001100ae2d882e9031e0b24091874d00560cb401781210e36418c1288239043601ea017c39d065e001c7da90091d9e0df401987ad20d60272015c2c90b62153436483fa8053560423f848b0086333c01081310b6215340039111005e0a240e38029042200ac16192c501b6039c99283111ad100a6098800700520a22017c5b1266e094a015c007055a17bc50c4029838e00a485e82c302dd00a62f785cf0ba217c466a81b0804b171c9204021800e0a1415582a724e6010c9d283cd24820cbc0358345022a19947688fe71fea400417a83a521121802004c1470cea014a003c0070c860b7c0124007849a00ac4af8025007a002412680210022136c26e84d5047e036415980070186042416085d51ba6375423583be804b00a40048c6d0052009413a4029804a09340154025805e0024091824d05e2)))) (q (q (ReplayFast.packedGroup 6 0x1ba01fc01300522ed40f281d7007e01060648c85022900fe0098029176a04542ef85ff101a209c4038107002606cc0ff94190cca01bc35c86970de215dc85f92af062a062201ec01300522ed40ba81810192043c03540398b36177c2ff880b0fa620243e7807700e64a1c218821502ee1fa426384ad0e4e1d1c0778667241e15d42ce401b8026006c0e54031802602540ac802d803a0012001c0130396177c04a85ff10261d4c00181590a420b9400240038026072c04a81b303fe00440e0802d001600a45da80311ce6000c674815d1c9e339419880c906960e2c0f6806f295a08d496840318026072c04a8011038200a45da800b097a023403e8043250e10c4078402d8026072c2ef80950bfe202c3e988090eda00440e081b3005200b45da93c30b3606040ba80c900d201bc01888b3049d00dea0c81148063043c0a490c0805b02e406085df0bfe20344138809208a201c3f1810703fe179c00982af00da085400d814900522ed42a4859b1036156c9438433085e12fc12780fd0f6a0bf43628c0701d200b401886b924d21974228827c806319dc34f869d0ff500b61d18707043e49b40d791f3223d00a6033881d0641006e00282e50bbe17fc406882705d61b02008c0130392017400d85df04aa00140d98007003a00440e6851f001604fc0a2802908aa085470e40298392017400d8255002606cc0038005003a00440e6851f001606a403f80fd05fa00a433e8bb4805301740e4801b04aa1d9c40380130366001c002801d0022073428f912907ae07fc2ef8067025a0ac416a83a30dda497447a40118026006c0d988e301c6035c008807100fe03fc0a840118026006c0d985df0a71003e1e1802880173dc401687850e521e0c2278011007e3ca40058f7d002e0ff408a86651f0609847c3833b00720df477f8061001d00b6008803f1e52002c7be801707fa0f2419783390059004601f8f290016390401e82911a823ce2005c017007e0044005863d007e3ca49d28e41212200da005c005007e3ca47c18633002e0ff47a5822f008a3a8c320809b0066015c020825b0efe1e0c3c29079089e1d041be83a100be42d49728ccf0016003477f8e4128ba00c476e81030616042412480531ef24f547c2405f802e00fc1fe8ea31e523e0c319803304b61e0c227837d001e09a485780d10aaa00fc7948f830c6604640888f8701861b54361802680af00fc00b8010808b005c01f83fd0519010601f8f2906763e1a01fc007054e001201ecf831c820cac7be401792be005c1dc827b000900de1488f388063038c0868150805b0cc477f8f671ee200fc0654017800e0a0c002400f9e960e947b340058062001403880a3001e005c14a8f39023e24740914017801e00140518071123a02ca007c03d001e001400b80a3006e046c77c802d00623ccc02b825d00823d04022891d19663a7404d821500be3d4c1998161063a09c47b09111125e07543ce8f59084a1cba02fc017000a028c01b811b1df20d0418e833d1ec1003e0208f41006e0014051839d001e4c5a01ec017000a028c01b811b00620a5477a891d1d3208540924037800a00c47aa82951e6d001600b8261000a0104022805f05ee033c055803d002e020ca6a839705ee023409d863b282a19b405d8037059207a202fc005015600f400b863b008201146ac8d571eaa53047ad80d901c219b432590df006e017c0f0808e806f023404180e10c3e437c01b81a081b3001402080450a52147406b8326800b005c055800504c201047a08e9d0136005c02280df01b63d647ad84c101b24f54a0a8f5e81b300d43c88725086a18d47b04005802e0bdc0029415002e02aca6080bba8aa3dd2002c017015601041d394fb02360d04002818f29f60b2413080e101ca023420881a0815700c400b80ab1c760bd471f811b1c5e247470e8215003d0106003804100620a1405540b38166048a055c3c10147028c14882951e3d028e01895971e6501060208007002e028c05594c101763c7c7ad80d904c2037c7ac803b0c720f243c28729086a13041458e9c81b30cbc19c81e903ce3be205dc0170082028ca60828f1e521ad4a0a8f2c8157463479140a38062005c05194c11e71028e00b80311e66505435a8f3c8127437c05d40059aae001467940419996005a01bc03d037605bc04780ce8063350400bc031002e024cacc8041002e00dc01880932b3203ec74480170062024cacc8157031d024e14b828f1e5501860b681e706863372020c017006e03ec03080410516055c744818b0146024c9dd80ab1a5642ac6e190e70cb24f5c424813309fd028e0ab8017006e0184038803101f6062c2058093262a370c9fa93fd27b649f432c8305030a141c2cc81ef05fa06cc0e090350352074c0a987650a12036481c919c812704b41cf80928083049c00bc0fb002e010448e8643014601140ad82df029d028e142818f06d21d2408980ea8083005c01880fb0146061c020891d0c865244a6482df065e151c142815f052e3a947a68f6901360e94391415f9e6a3a6479886c702c2026c10a83a506261e740af87410f56517417983ce802f00c407d8341002e106c05141879e7e0a5c7c540cb82da394a051c0a305421f1a051cf3b052a390a018c0fb1eba063414c8f3305263c7c7b08041112201147a0891d0c86524474e94c9065e) (q (ReplayFast.packedGroup 6 0x1cc08a866505f2546ca0387bc805b09241aa807c803b007402181e9034200b40aa80870e3600e40304043810e1c6c01682410085007604382f9003a3fca043c2f900ba14ac08a86651b4a020e1eb8081a8de2034413880b0fba169435f86fd0d2e1b641a8407d861601e2028c30700a20322011c02327dd01e601181108083008c020405b8046016a03bc023033501ce291806a80e31694038808d288e146c40586690fa644e4713406f983201bc11980498bae0122037cc19048d01b6046803080d7008c193406980460cd2033c8a3046e2d42007c00f0191000603c800080cb09240824039873a00e2030d2270259017e8e4812c80b31ec41be405783d60952008c01100b90136127808d0201012e12481008093118c07b85008077043c0644035a1ce04b2019d3af00b900860118020806309540024015802a021a013c6671ff90066127824904a9000e1fc812c8003000c00e80008007399c17b80018002397c0038027050a087400c8e230002397c00382851c96009c73394151cfa1ad473c8e7f0c6e0cec0018e2b026e38fa013c0011cbe001c13d4019800e00041458e5e8003001c0008031282a21bc0188001282a0874321867f1cfe098c32a802700660064718833d01920c6468d401980960d140b680f300320662019c0011ce20e9409692791a3500c614682a71c46392c04d803300621cf4835804c800339f40008e79006a1ac473d82a7007500d60008e7900b239f2000ce7d0092015c73382a51c460e9c04d93d50f2a1d040188001006a12f473b84890d6639ea024c2a50272051471580491c46027c3ca8741006200cc1538e4a807700ec72582c500b20a34711809b0fbe00c201dce4b058a00ec0198e771c46136473c94151cfa0a3402cc6b51ccd015e0a18e3e809b027473f40499c56397c19f8e7c8007000c66f404580060492021c003060900fe00186e4807b000c41a403980060bea018c0030189000600180008053000c52c4025800626ba00fc00314d5006e0018a648027000c5174009803e000e0118013039a006c0648003001200c401481310006009400d81150b5e004c1e1812d038206cc0e88d52805300c4001802520c61c6c0bc8509029600a2018c0430a4602fc004803102aa000c012801b0b5e153400385ef0642083408b8b550dd20a2404892790386037405840318072148c05f80090006009400d906306aa0f0c09686e90512439c01840398012000c08a871b0026067437181c08013009400180090072052c12590628073002405f8523022e0094001803f00720d548314009804a000c01e8009048200c2021c003004a16bc2a685ef263e029a01fc025000653dc0c981e5007e1b4a004c03d000600942d7854d0bde418c08594f7277a002401080e70086165c08e816a808706ec0ed804c807f000c012854d0bde029a01ec003004a092c38d906302f214240144039a9ee4ef40c9885a8063000c00982fd015e06ca012c01b019204540cf82ec8037008c0218003000a18140098031000617bc01f8249008600e417b8005007a006c0f181dd022a19940228dd501263ff200dc03d0072000c01f82490092000c01f824906160424080863d0cda000c01f82490616042401e8031004a17bc325864905ce13fc2e984b700362122024c031004a004c0d981cd05fa36843cc942c8073010c01880250072055400240458a46073201cc1150716000c01f82490bde2074176871b00720d541859537022207ac16990d126ba428444f81de807300c400182390b3e199417b80130e360b2c37e8839020e01145a28039015101160128013041e02b480d8226807300c44858038807f00c401f80250086001440e815480870074018403f804600c4193847905d900c60018031049600f600981c1004a004c01e803f0366004c08a819d000616bc009890f28b204b40378023000601d402c404184920c2c0b9403f807a004c5da8013004a06cc0d4819d022a1b7462d4039804a0192017c69f005d00c60018039009200fc0a58509006100fe0018039029a0c9a01cc013004607340018179006f147400540318e3600a617e84a9053e00bc08a4025804a000c0148049022a16a4331814b029a142400981cd05fa179425484530fa210bc21893bd176900a60128003026200a4009871b012e05e430381150b0605c407c806f053e07042e182fc805704c430340258046004c0e680250006004c0158175006d00ae01480310a46000c015842f277a0094176402b817e48d43b0800300260704015806e804b008c19385e30aaa00a40098523017e00e403781ad10be172401289d70ec100f638d8002807300c400981c08063000c120802c805304540148013038216b403a80030e36489c0ce812d0e0a1b7401c803d176a53dc0cb8665016e0bbc41c884307ae43c43d7923715b20bf401880f916d900f61028013033a1b7438285eb000e02dc41d81a702ce073201cc003002605d40bd8037a9ee2ed2018c2050006004c0a6814b039a13b417e40298386000c00985b704820c6c8de838b03f204b403a819d042e020438283d702c6181c90d850910ae209c17b87e0803706e40bf40038026000c01181cc8023145417e40038026072c28f801b0062000c03880130396177c04a81b300220704157806d00522ed401c824f007a00fc020810f006e) (ReplayFast.packedGroup 5 0x1400c8431022a002c000812b026201740128aa300350066002811500160004098806b0b5219a428e805d0bba511c22b880b0ae653f200bc5b3022a01ac28e9526801701ac01b80058002002c0b4804f096e175c0c180050032011c0448016803300040058169009e12dc2eb8183000e034c00bc2db00ea0332000c0010025002e00080f90025001600280f9026a005c000807700150016003800109c200140a38141004e0c2c0c181150cca505403c802d0042160c00c82db00c1009e03580050282051c003800109c21474117826100433b547428ef100aa00f404c80ec800b01ac00b80730009005e000802b00250016035800502a20004187830900de00dc044400580d6001c172813d01a60014a9b80170bba009c10580210d2e13ac9f9402785ca0c2c0c1824f0d2e01a2010c06b000201ec2ee822f0416511c34b880b0a0a18c43e9845123b60f5440f40178002005c1874005800201f400b830f017a05e41308004802f001c06980cf005606f4184835d009207da002c06b0a3a08bc01c400180d600041728041000a14741178017022a009ca8391430dba0084005871b0496051c052803980fe3a12010c009000e086408a900729d600840a3813502820c447428ef11daa3c6401e833d00b1009e0358843108a44243e0944701aa002410c83910819005e1308005800a0c2c10c81150042006400b80788043016c0054017861600040208147026a0b4c04a40058082000401681790e3604d4337818280030104000800701a6009c0028249005a05e4097812900720b9c1354005804e0c2c0008041043200c4127804d000a01e431e8129012900060358041043200840008017008a009c185806d0096006408486090086147c02e401782a6011c12a805703c60212000c1170082005c01680950012008400b82490e36010410c804b005a04542f880e30242103c1c88091008a42ec6a0958f11ee437c033800106d60282021cfa71cda0a447e4401780d600841d3851d002e01041258009022a0864012871b0722007c234896c8043008403580410432010c01b804b8126048a021c0410136009c185804b012e010a04dc04104320954013830b0099009e130806b0012147417a8026812f048431f8095a142060a049c06d0492181a048c585113d023e07b9478810f0f7c035407d80d601ce28f800a80d301ac28f85dd022a347c4068079104e197435f4065845e068a015c0f900ca175c0a5879f005501960a580f902ca00aa011c023001501862848069002203e49948168802b1c144b6400d801a06dc00a404386160d540324041803a002201cc355008100760358523003a))) (q (ReplayFast.packedGroup 4 0x3c02e81b7008204ac00580f9256a4fcc0de85d7002e001c00e8041022a015c0a780d3003a010413080450416065434b808f06b9005e00e82e52551002e00580410256008a007c00d061e1f2c405800f002e207a007c7cb10161f4c00e822f00aa15cc22b8114801b003c009804100360044046824f025606dc9e58a0f02fa04540c8866509ce00840068309011600746cd400d825600341ae4021811a031c07a9436803703f400040038042006c02e8011022a012c0298029008a199401e80030101006e010802500a6006c2c081150002142402080fd008a009c01b86970e320f5c024805c804f0004284804101fa20ac884803280370454020800101fa017400e8057005e018c00d8027008605d401d402f809600a2010c041005e16dc02c8020805f016c38d8041005e052c08a82fd09ca007a01cc00b00721f8c41180368043016c005871b004100be005871b00820004303824b0043045405280b5004200ba02dc04102f2092c01240598296000202bc07100d50026194800880ab0f54035404d80d61714004404b907e0022024c7bf0011011eac78008808744cc035403da9d6002201cc50b00d500de9a18008805b447c0354027a50e01aa010c4a900d500762ee806a8033102c004400b8a3a01aa002c3dd00110006004801d00d6) (q (ReplayFast.packedGroup 3 0x4c023811480031c6c000400380021c6c00f8041000204c408a802b009e000c01a8029009a0bf2001c00500290006029804100ba000c0008115007e021c40587dd005247140018087100e457c00e8009000204548ae80190006001c0ba81150dc206b41ad833700a100060038003001a000408a803f008a00c4332800b247d00361728009822a000c332800100ba020c00440018a120004008400b8d2e1afc411882b104a1f8c88487d70fba10dc37e857300ca00b400d8202800f0724001c02500060104003824b0e3654dc0a582fd0082092ca9b814b022a05e414f8038800f001c00980410256017c0294007801a) (ReplayFast.packedGroup 0 0x801f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34709 : (runProg 6 (evenMask 217) (s34709,get4 s34709 0) p34709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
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
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h20 h23 h28 h30 h56 h64 h78 h84 h87 h118 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u118 Z3186 118) 126) 128)
  have u122 := (R u128 (R u126 (R u118 Z3195 118) 126) 128)
  have u110 := (R u128 (R u126 (R u118 Z3198 118) 126) 128)
  have good : Claims4 f s34709 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7692 u28 28),(R u1 Z4 1)⟩,⟨(R u45 Z625 45),Z4991,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1620 u87 87),Z5609,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6604,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z172,(R Z4142 u78 78),Z172,Z172⟩,⟨(R Z962 u23 23),(R Z5127 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1869,Z5753,Z1869,Z1869⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6857,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z348,Z4556,Z348,Z348⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z5247,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2044,Z6054,Z2044,Z2044⟩,⟨(R u45 Z3117 45),(R Z7183 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z478,Z4837,Z478,Z478⟩,⟨Z1409,(R (R Z5513 u23 23) u87 87),Z1409,Z1409⟩,⟨(R u107 Z2229 107),Z6306,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3491,(R (R Z7381 u16 16) u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),(R Z5033 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1671 128),(R Z5651 u124 124),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2515 113),Z6719,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4214,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1008 20),(R Z5147 u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1887,Z5789,Z1887,Z1887⟩,⟨(R Z2813 u23 23),(R Z6925 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z377 u16 16),Z4692,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,Z5277,Z1292,Z1292⟩,⟨Z2064,Z6118,Z2064,Z2064⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),(R Z7296 u16 16),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4884,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1468 30),(R (R Z5533 u23 23) u87 87),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2246 43),Z6370,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3572,Z7420,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z810,(R (R Z5070 u78 78) u124 124),Z810,Z810⟩,⟨Z1772,(R Z5684 u124 124),Z1772,Z1772⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6773 u16 16),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z265,(R (R Z4375 u23 23) u87 87),Z265,Z265⟩,⟨(R u30 Z1097 30),(R Z5171 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1956,Z5958,Z1956,Z1956⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R Z6972 u28 28),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z393,(R Z4756 u78 78),Z393,Z393⟩,⟨Z1335,(R (R Z5421 u23 23) u87 87),Z1335,Z1335⟩,⟨(R Z2096 u120 120),(R Z6196 u28 28),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3378,(R Z7320 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u107 Z556 107),(R Z4916 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1524 30),(R (R Z5553 u23 23) u87 87),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2301 45),Z6426,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3619,Z7480,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3980 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),Z5717,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u20 Z2637 20),Z6811,(R u20 Z2637 20),(R u20 Z2637 20)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4404 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u118 Z1140 118),(R (R Z5223 u23 23) u87 87),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1996,Z6002,Z1996,Z1996⟩,⟨(R u43 Z3009 43),(R Z7065 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u1 Z414 1),Z4812,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,Z5453,Z1387,Z1387⟩,⟨(R Z2203 u110 110),(R Z6262 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3433,(R (R Z7341 u16 16) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z599,Z4965,Z599,Z599⟩,⟨Z1579,(R (R (R Z5578 u23 23) u87 87) u124 124),Z1579,Z1579⟩,⟨(R u45 Z2334 45),(R Z6496 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3675,Z7575,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z7757 u28 28) u122 122),(R u1 Z18 1)⟩,⟨(R u109 Z657 109),Z5007,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,(R Z5614 u124 124),Z1625,Z1625⟩,⟨(R u49 Z2495 49),Z6618,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z180,(R Z4152 u78 78),Z180,Z180⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5131 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1875,(R Z5758 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2726 113),(R Z6885 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4562,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1255,Z5253,Z1255,Z1255⟩,⟨Z2049,(R Z6064 u28 28),Z2049,Z2049⟩,⟨(R Z3127 u62 62),(R Z7192 u28 28),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨Z485,Z4844,Z485,Z485⟩,⟨Z1440,(R (R (R Z5518 u23 23) u87 87) u124 124),Z1440,Z1440⟩,⟨(R u107 Z2234 107),Z6320,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3501,(R Z7389 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z755,Z5050,Z755,Z755⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5660 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),Z6736,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4333,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1064 u23 23),(R Z5152 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1892 45),Z5797,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2835 u87 87) u120 120),Z6933,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z381,(R (R Z4737 u23 23) u87 87),Z381,Z381⟩,⟨Z1304,Z5287,Z1304,Z1304⟩,⟨(R u56 Z2068 56),(R Z6132 u28 28),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3322,(R Z7301 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u43 Z519 43),(R Z4902 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1492,(R (R Z5537 u23 23) u87 87),Z1492,Z1492⟩,⟨(R u43 Z2250 43),Z6382,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3591,Z7429,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3869,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z820,(R Z5090 u78 78),Z820,Z820⟩,⟨Z1779,Z5693,Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z6781,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z271,(R (R Z4381 u23 23) u87 87),Z271,Z271⟩,⟨(R u30 Z1106 30),(R Z5182 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z1966 u54 54),Z5970,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u113 Z2934 113),Z6977,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z397,(R (R Z4765 u78 78) u124 124),Z397,Z397⟩,⟨(R Z1354 u94 94),(R (R Z5425 u23 23) u87 87),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6214,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3388,(R Z7325 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z565,(R (R Z4923 u23 23) u87 87),Z565,Z565⟩,⟨(R u30 Z1531 30),(R (R Z5559 u23 23) u87 87),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2310 45),Z6450,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3637,Z7506,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z5724,Z1847,Z1847⟩,⟨(R u20 Z2648 20),Z6821,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z318,(R (R Z4420 u23 23) u87 87),Z318,Z318⟩,⟨(R u20 Z1213 20),(R (R Z5227 u23 23) u87 87),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2018,Z6008,Z2018,Z2018⟩,⟨(R u107 Z3041 107),(R Z7108 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4816 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5474,Z1391,Z1391⟩,⟨(R u43 Z2212 43),(R Z6272 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3439,(R Z7348 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z607,(R (R Z4969 u23 23) u87 87),Z607,Z607⟩,⟨Z1588,Z5588,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6510,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3686,Z7612,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 Z664 109),Z5013,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1657,(R Z5622 u124 124),Z1657,Z1657⟩,⟨(R u113 Z2507 113),Z6654,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4170 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z992 20),(R Z5137 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1879,(R Z5765 u124 124),Z1879,Z1879⟩,⟨(R u126 (R u118 Z2778 118) 126),Z6904,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z357,Z4570,Z357,Z357⟩,⟨Z1278,Z5263,Z1278,Z1278⟩,⟨Z2053,Z6082,Z2053,Z2053⟩,⟨(R Z3235 u64 64),(R Z7228 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z499,(R Z4856 u124 124),Z499,Z499⟩,⟨(R Z1460 u84 84),(R (R Z5523 u23 23) u87 87),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u107 Z2238 107),Z6338,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3521,(R Z7401 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z764,(R Z5060 u78 78),Z764,Z764⟩,⟨Z1742,Z5665,Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z6754 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4365,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1077,(R Z5159 u78 78),Z1077,Z1077⟩,⟨(R u109 Z1918 109),Z5823,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2846 56),Z6941,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z385,Z4745,Z385,Z385⟩,⟨(R u30 Z1312 30),Z5298,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2079,Z6174,Z2079,Z2079⟩,⟨Z3326,(R Z7307 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u43 Z530 43),(R Z4908 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R Z5543 u23 23) u87 87),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u107 Z2270 107),Z6402,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3603,(R Z7442 u122 122),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨(R Z824 u78 78),(R Z5097 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1784,(R Z5706 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z6788,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,(R (R Z4386 u23 23) u87 87),Z277,Z277⟩,⟨Z1122,(R (R Z5208 u23 23) u87 87),Z1122,Z1122⟩,⟨(R u118 Z1972 118),Z5978,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2962,(R Z6996 u28 28),Z2962,Z2962⟩⟩,⟨⟨Z401,Z4773,Z401,Z401⟩,⟨(R (R Z1359 u94 94) u122 122),Z5432,(R (R Z1359 u94 94) u122 122),(R (R Z1359 u94 94) u122 122)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3395,(R (R Z7330 u16 16) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R Z589 u28 28),(R Z4934 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R u30 Z1541 30) u62 62),(R (R Z5565 u23 23) u87 87),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2321 109),Z6464,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3653,(R Z7526 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4068 u23 23) u87 87),Z141,Z141⟩,⟨Z926,(R Z5117 u78 78),Z926,Z926⟩,⟨Z1856,Z5731,Z1856,Z1856⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6829 u28 28),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z328,Z4474,Z328,Z328⟩,⟨(R u56 Z1217 56),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2026,Z6034,Z2026,Z2026⟩,⟨(R Z3047 u124 124),Z7158,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4820 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z5494,Z1395,Z1395⟩,⟨(R u43 Z2218 43),(R Z6284 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3458,(R (R Z7356 u16 16) u28 28),Z3458,Z3458⟩⟩,⟨⟨Z612,(R (R Z4973 u23 23) u87 87),Z612,Z612⟩,⟨Z1601,Z5598,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6540 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3712,(R Z7644 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z724,Z5023,Z724,Z724⟩,⟨(R u128 Z1661 128),(R Z5635 u124 124),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2511 113),(R Z6702 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4193,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z999 20),(R Z5141 u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1883,Z5773,Z1883,Z1883⟩,⟨(R u56 Z2789 56),(R Z6918 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z365,Z4588,Z365,Z365⟩,⟨Z1284,Z5270,Z1284,Z1284⟩,⟨(R u56 Z2059 56),Z6102,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3263 u125 125),Z7278,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z506 u78 78),Z4861,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5527 u23 23) u87 87),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,⟨Z3557,Z7411,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z775,(R Z5064 u78 78),Z775,Z775⟩,⟨Z1756,Z5671,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6766 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z256,(R (R Z4371 u23 23) u87 87),Z256,Z256⟩,⟨Z1093,(R Z5165 u78 78),Z1093,Z1093⟩,⟨(R u109 Z1936 109),(R Z5854 u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),Z6964,(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z389,(R Z4751 u78 78),Z389,Z389⟩,⟨(R u30 Z1324 30),(R Z5311 u124 124),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2086,Z6182,Z2086,Z2086⟩,⟨Z3339,(R Z7314 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u107 Z547 107),(R Z4912 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1518 u125 125),(R (R (R Z5548 u23 23) u87 87) u124 124),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u107 Z2277 107),(R Z6412 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3615,(R Z7450 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z829 u78 78),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1807,Z5711,Z1807,Z1807⟩,⟨(R u113 Z2617 113),Z6800,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4400 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u118 Z1128 118),Z5217,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1982,(R Z5990 u28 28),Z1982,Z1982⟩,⟨Z2999,(R Z7055 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z405,Z4800,Z405,Z405⟩,⟨(R Z1382 u28 28),Z5442,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2176,(R Z6248 u16 16),Z2176,Z2176⟩,⟨Z3415,(R Z7336 u16 16),Z3415,Z3415⟩⟩,⟨⟨Z593,Z4955,Z593,Z593⟩,⟨Z1573,(R (R Z5571 u23 23) u87 87),Z1573,Z1573⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6476,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3670,Z7570,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4130 u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z932 u84 84),(R Z5121 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1863,Z5738,Z1863,Z1863⟩,⟨(R u49 Z2693 49),(R Z6842 u28 28),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z335,Z4514,Z335,Z335⟩,⟨(R u56 Z1221 56),Z5237,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2035,Z6044,Z2035,Z2035⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7176 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z471,Z4826,Z471,Z471⟩,⟨Z1400,(R (R Z5509 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u43 Z2225 43),Z6298,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3464,(R Z7371 u16 16),Z3464,Z3464⟩⟩,⟨⟨Z616,Z4981,Z616,Z616⟩,⟨Z1611,Z5603,Z1611,Z1611⟩,⟨(R Z2456 u64 64),(R Z6552 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3722,Z7667,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R (R Z7695 u28 28) u122 122),(R u1 Z8 1)⟩,⟨(R u45 Z627 45),Z4997,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1622 u87 87),Z5610,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u128 Z2480 128),Z6606,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z174,(R Z4144 u78 78),Z174,Z174⟩,⟨Z982,(R Z5128 u78 78),Z982,Z982⟩,⟨Z1870,Z5754,Z1870,Z1870⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6863,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z349 u87 87),Z4558,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5249,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2046,Z6056,Z2046,Z2046⟩,⟨(R u45 Z3119 45),(R Z7185 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z480,Z4838,Z480,Z480⟩,⟨Z1410,(R (R Z5514 u23 23) u87 87),Z1410,Z1410⟩,⟨(R u107 Z2230 107),(R Z6310 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3493,(R Z7383 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z749 u16 16),Z5042,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1672 u94 94),Z5653,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2516 113),(R Z6721 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4314 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u20 Z1014 20) u28 28),(R Z5149 u78 78),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1888,Z5790,Z1888,Z1888⟩,⟨Z2827,(R Z6926 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z378 u16 16),Z4708,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,Z5280,Z1293,Z1293⟩,⟨(R u56 Z2065 56),Z6124,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3317,(R (R Z7297 u16 16) u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z511 u78 78),(R Z4886 u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1470 30),(R (R Z5534 u23 23) u87 87),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2247 43),Z6372,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3575,(R Z7424 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z811,(R Z5072 u78 78),Z811,Z811⟩,⟨Z1774,Z5686,Z1774,Z1774⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6774 u16 16),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z267,(R (R Z4376 u23 23) u87 87),Z267,Z267⟩,⟨Z1098,(R Z5173 u78 78),Z1098,Z1098⟩,⟨Z1961,Z5960,Z1961,Z1961⟩,⟨Z2893,Z6974,Z2893,Z2893⟩⟩,⟨⟨Z394,(R Z4757 u78 78),Z394,Z394⟩,⟨Z1336,(R (R Z5422 u23 23) u87 87),Z1336,Z1336⟩,⟨(R Z2098 u120 120),Z6202,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3380,(R Z7321 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4918 u78 78) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1525 30),(R (R Z5554 u23 23) u87 87),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2306 45),Z6430,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3620,Z7489,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3989,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),Z5718,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2645 56),Z6812,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z300,(R (R (R Z4410 u23 23) u87 87) u124 124),Z300,Z300⟩,⟨(R Z1142 u94 94),(R (R Z5224 u23 23) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2006,Z6005,Z2006,Z2006⟩,⟨(R u43 Z3011 43),Z7077,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4813 u23 23) u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨(R (R Z2204 u110 110) u122 122),(R Z6264 u16 16),(R (R Z2204 u110 110) u122 122),(R (R Z2204 u110 110) u122 122)⟩,⟨Z3434,(R (R Z7343 u16 16) u28 28),Z3434,Z3434⟩⟩,⟨⟨Z602,(R (R Z4966 u23 23) u87 87),Z602,Z602⟩,⟨Z1582,(R (R Z5580 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2336 45),Z6502,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3680,(R Z7576 u122 122),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7818,(R u65 Z19 65)⟩,⟨(R u109 Z659 109),(R Z5009 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1627 30),Z5616,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2496 49),Z6620,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z182,(R Z4156 u78 78),Z182,Z182⟩,⟨(R Z986 u84 84),(R Z5132 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1876,Z5761,Z1876,Z1876⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6889,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z353,Z4563,Z353,Z353⟩,⟨Z1267,(R Z5255 u124 124),Z1267,Z1267⟩,⟨Z2050,Z6070,Z2050,Z2050⟩,⟨Z3211,Z7197,Z3211,Z3211⟩⟩,⟨⟨Z488,(R Z4846 u124 124),Z488,Z488⟩,⟨Z1442,(R (R Z5520 u23 23) u87 87),Z1442,Z1442⟩,⟨(R u107 Z2235 107),Z6326,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3503,(R (R Z7390 u16 16) u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z756,(R Z5055 u124 124),Z756,Z756⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5662,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6738 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4337,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1065 u23 23),(R Z5156 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z1898 45),(R Z5808 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6934,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z382,Z4739,Z382,Z382⟩,⟨Z1305,(R Z5289 u124 124),Z1305,Z1305⟩,⟨(R u56 Z2069 56),Z6152,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3323,(R Z7302 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u43 Z521 43),(R Z4904 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1503,(R (R (R Z5539 u23 23) u87 87) u124 124),Z1503,Z1503⟩,⟨(R u43 Z2251 43),Z6384,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3598,Z7431,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3870,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z821,(R Z5093 u78 78),Z821,Z821⟩,⟨Z1780,Z5697,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z6783 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,(R (R Z4382 u23 23) u87 87),Z272,Z272⟩,⟨Z1107,(R (R Z5184 u78 78) u124 124),Z1107,Z1107⟩,⟨(R Z1967 u54 54),Z5972,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R (R Z2942 u122 122) u125 125),Z6979,(R (R Z2942 u122 122) u125 125),(R (R Z2942 u122 122) u125 125)⟩⟩,⟨⟨Z398,(R Z4767 u78 78),Z398,Z398⟩,⟨(R (R Z1355 u94 94) u122 122),(R (R Z5426 u23 23) u87 87),(R (R Z1355 u94 94) u122 122),(R (R Z1355 u94 94) u122 122)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6222,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3392,(R Z7326 u16 16),Z3392,Z3392⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4926,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1533 30),(R (R Z5560 u23 23) u87 87),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2311 45),(R Z6454 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3639,Z7507,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z883,(R (R (R Z5114 u23 23) u78 78) u87 87),Z883,Z883⟩,⟨Z1849,Z5725,Z1849,Z1849⟩,⟨(R (R Z2675 u120 120) u124 124),Z6822,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u23 23),Z4432,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R (R Z5228 u23 23) u87 87),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2020,Z6010,Z2020,Z2020⟩,⟨(R u107 Z3042 107),Z7111,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4817 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z5475,Z1392,Z1392⟩,⟨(R u43 Z2213 43),(R Z6274 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3451,(R Z7350 u16 16),Z3451,Z3451⟩⟩,⟨⟨Z608,(R (R Z4970 u23 23) u87 87),Z608,Z608⟩,⟨Z1591,Z5593,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6514,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3688,Z7613,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z665 u78 78),Z5014,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1658 128),Z5624,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2508 113),Z6662,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4171 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z993 20),(R Z5138 u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1880,Z5767,Z1880,Z1880⟩,⟨(R u126 (R u118 Z2780 118) 126),Z6905,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z359,Z4571,Z359,Z359⟩,⟨Z1279,(R Z5265 u124 124),Z1279,Z1279⟩,⟨(R u56 Z2055 56),Z6090,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z3236 u64 64),(R Z7246 u122 122),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z500,Z4858,Z500,Z500⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5524 u23 23) u87 87),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2239 107),Z6340,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3522,Z7403,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z772,(R Z5061 u78 78),Z772,Z772⟩,⟨Z1748,Z5666,Z1748,Z1748⟩,⟨(R u49 Z2526 49),Z6758,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z4366,Z244,Z244⟩,⟨(R Z1089 u87 87),(R Z5160 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1925 109),(R Z5829 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2847 56),(R Z6949 u28 28),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z386,Z4746,Z386,Z386⟩,⟨(R u30 Z1313 30),(R Z5300 u124 124),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2080,Z6176,Z2080,Z2080⟩,⟨Z3327,(R Z7308 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u43 Z531 43),(R Z4909 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1515 u94 94) u125 125),(R (R Z5544 u23 23) u87 87),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R u107 Z2272 107),Z6404,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3609,(R Z7445 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨(R Z825 u78 78),(R (R Z5099 u78 78) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u43 Z1789 43),Z5708,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z6794,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,(R (R Z4388 u23 23) u87 87),Z285,Z285⟩,⟨Z1124,Z5209,Z1124,Z1124⟩,⟨(R u118 Z1975 118),Z5982,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R Z2968 u62 62),Z7016,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z402,(R Z4781 u124 124),Z402,Z402⟩,⟨Z1360,Z5433,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3399,(R Z7332 u16 16),Z3399,Z3399⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4936,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z5566 u23 23) u87 87),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2322 109),Z6466,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3654,Z7541,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4088,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z927,(R Z5118 u78 78),Z927,Z927⟩,⟨Z1858,Z5733,Z1858,Z1858⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6833,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z330,Z4476,Z330,Z330⟩,⟨(R u20 Z1218 20),(R (R Z5234 u23 23) u87 87),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2028,(R Z6038 u16 16),Z2028,Z2028⟩,⟨Z3054,(R Z7173 u16 16),Z3054,Z3054⟩⟩,⟨⟨Z455,(R (R Z4821 u23 23) u87 87),Z455,Z455⟩,⟨Z1397,(R Z5500 u124 124),Z1397,Z1397⟩,⟨(R u43 Z2222 43),(R (R Z6286 u16 16) u122 122),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3460,(R (R Z7357 u16 16) u28 28),Z3460,Z3460⟩⟩,⟨⟨Z613,(R (R Z4974 u23 23) u87 87),Z613,Z613⟩,⟨Z1604,Z5599,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6542 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3715,(R Z7646 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z741,Z5024,Z741,Z741⟩,⟨Z1668,Z5638,Z1668,Z1668⟩,⟨(R u113 Z2512 113),Z6713,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4195,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1001 20),(R Z5142 u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1884,Z5774,Z1884,Z1884⟩,⟨(R u56 Z2792 56),(R Z6919 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z366,Z4592,Z366,Z366⟩,⟨Z1286,Z5271,Z1286,Z1286⟩,⟨Z2060,(R Z6108 u16 16),Z2060,Z2060⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7293 u16 16),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R Z507 u78 78),Z4863,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5529 u23 23) u87 87) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2243 43),Z6358,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3559,(R Z7413 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,(R Z5065 u78 78),Z776,Z776⟩,⟨Z1768,(R Z5677 u124 124),Z1768,Z1768⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6767 u16 16),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z258,(R (R Z4372 u23 23) u87 87),Z258,Z258⟩,⟨(R Z1094 u87 87),(R Z5166 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1939,Z5856,Z1939,Z1939⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),Z6965,(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z390,(R Z4753 u78 78),Z390,Z390⟩,⟨(R u30 Z1325 30),(R (R Z5418 u23 23) u87 87),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2088,Z6186,Z2088,Z2088⟩,⟨Z3372,(R Z7315 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z548 107),(R Z4913 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1520 30),(R (R Z5550 u23 23) u87 87),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2294 u124 124),Z6418,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3616,(R (R Z7451 u28 28) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z5712,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z6801,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4401 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u118 Z1131 118),(R Z5219 u124 124),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1985 118),(R Z5992 u28 28),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u43 Z3002 43),(R Z7056 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z406,Z4801,Z406,Z406⟩,⟨(R Z1383 u28 28),Z5443,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2177,(R Z6250 u16 16),Z2177,Z2177⟩,⟨Z3417,(R Z7337 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z594,Z4960,Z594,Z594⟩,⟨Z1575,(R (R Z5572 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2330 45),Z6484,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3671,Z7571,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4134 u23 23) u78 78) u87 87),Z159,Z159⟩,⟨(R Z933 u84 84),(R Z5122 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1864,(R Z5744 u124 124),Z1864,Z1864⟩,⟨(R u49 Z2694 49),(R Z6843 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,Z4526,Z341,Z341⟩,⟨Z1241,Z5242,Z1241,Z1241⟩,⟨Z2038,Z6046,Z2038,Z2038⟩,⟨(R Z3076 u28 28),(R Z7177 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z472,Z4827,Z472,Z472⟩,⟨Z1401,(R (R Z5510 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u107 Z2226 107),Z6300,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3465,(R Z7372 u16 16),Z3465,Z3465⟩⟩,⟨⟨Z617,Z4986,Z617,Z617⟩,⟨Z1614,(R Z5605 u124 124),Z1614,Z1614⟩,⟨(R Z2457 u16 16),(R Z6558 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3733,Z7668,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7743 u28 28),(R u1 Z9 1)⟩,⟨(R u45 Z628 45),(R Z4999 u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1623 u87 87),Z5611,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u128 Z2481 128),Z6610,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z176,(R Z4146 u78 78),Z176,Z176⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5129 u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1873,Z5755,Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z6869,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4560,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5250,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2047,Z6058,Z2047,Z2047⟩,⟨(R u45 Z3121 45),Z7190,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z483,Z4839,Z483,Z483⟩,⟨Z1411,(R (R Z5515 u23 23) u87 87),Z1411,Z1411⟩,⟨(R u107 Z2232 107),(R Z6312 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3495,(R Z7385 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z752,(R Z5044 u124 124),Z752,Z752⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5655,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),Z6725,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4317,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,(R Z5150 u78 78),Z1042,Z1042⟩,⟨Z1889,Z5791,Z1889,Z1889⟩,⟨Z2830,(R Z6927 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z379 u16 16),(R Z4733 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1301,(R Z5282 u124 124),Z1301,Z1301⟩,⟨(R u56 Z2066 56),Z6126,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3318,(R Z7299 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z512,(R Z4895 u124 124),Z512,Z512⟩,⟨(R u30 Z1471 30),(R (R Z5535 u23 23) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2248 43),Z6374,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3578,Z7426,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z812,(R (R (R Z5088 u23 23) u78 78) u87 87),Z812,Z812⟩,⟨Z1775,(R Z5690 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R (R Z6777 u16 16) u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z268,(R (R Z4378 u23 23) u87 87),Z268,Z268⟩,⟨(R u30 Z1100 30),(R (R Z5175 u78 78) u124 124),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z1964 u54 54),Z5962,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u49 Z2898 49),Z6975,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z395,(R Z4760 u78 78),Z395,Z395⟩,⟨Z1341,(R (R Z5423 u23 23) u87 87),Z1341,Z1341⟩,⟨(R Z2099 u120 120),Z6204,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3382,(R (R Z7322 u16 16) u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z558 107),(R Z4920 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1527 30),(R (R (R Z5556 u23 23) u87 87) u124 124),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2307 45),Z6438,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3632,(R Z7502 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3996 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z5720,Z1833,Z1833⟩,⟨(R u56 (R u20 Z2646 20) 56),Z6813,(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩⟩,⟨⟨Z302,(R (R (R Z4412 u23 23) u87 87) u124 124),Z302,Z302⟩,⟨Z1201,(R (R Z5225 u23 23) u87 87),Z1201,Z1201⟩,⟨Z2015,Z6006,Z2015,Z2015⟩,⟨(R u43 Z3018 43),Z7079,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4814 u23 23) u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,(R Z5461 u124 124),Z1389,Z1389⟩,⟨(R Z2205 u122 122),(R Z6266 u16 16),(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3436,(R Z7345 u16 16),Z3436,Z3436⟩⟩,⟨⟨Z603,(R (R Z4967 u23 23) u87 87),Z603,Z603⟩,⟨Z1584,(R (R (R Z5585 u23 23) u87 87) u124 124),Z1584,Z1584⟩,⟨(R u45 Z2338 45),Z6504,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3683,(R Z7589 u28 28),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7834,(R u65 Z20 65)⟩,⟨(R u109 Z660 109),Z5011,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5618,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6624 u122 122),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,(R Z4158 u78 78),Z185,Z185⟩,⟨(R Z988 u87 87),(R Z5133 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,Z5762,Z1877,Z1877⟩,⟨(R u126 (R u118 Z2769 118) 126),Z6895,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z354,Z4568,Z354,Z354⟩,⟨Z1275,Z5257,Z1275,Z1275⟩,⟨Z2051,Z6072,Z2051,Z2051⟩,⟨(R Z3232 u64 64),(R Z7200 u122 122),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z489,Z4848,Z489,Z489⟩,⟨Z1445,(R (R Z5521 u23 23) u87 87),Z1445,Z1445⟩,⟨(R u107 Z2236 107),Z6330,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3512,Z7398,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R Z5058 u78 78),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5663,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z6742,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z4341,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1068 u23 23),(R Z5157 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1899 45),(R Z5815 u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6936 u28 28),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z383,Z4740,Z383,Z383⟩,⟨Z1306,(R Z5295 u124 124),Z1306,Z1306⟩,⟨Z2076,Z6158,Z2076,Z2076⟩,⟨Z3324,(R Z7304 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R u43 Z522 43),(R Z4906 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1504,(R (R Z5541 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u43 Z2252 43),(R Z6394 u122 122),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3601,(R Z7432 u122 122),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z822,(R Z5094 u78 78),Z822,Z822⟩,⟨Z1781,(R Z5699 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z6785,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z273,(R (R Z4383 u23 23) u87 87),Z273,Z273⟩,⟨(R u30 Z1109 30),(R Z5186 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R Z1968 u54 54),Z5974,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2949,(R Z6980 u122 122),Z2949,Z2949⟩⟩,⟨⟨Z399,(R (R Z4770 u23 23) u87 87),Z399,Z399⟩,⟨(R (R Z1356 u94 94) u122 122),(R (R (R Z5428 u23 23) u87 87) u124 124),(R (R Z1356 u94 94) u122 122),(R (R Z1356 u94 94) u122 122)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6226 u122 122),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3393,(R Z7327 u16 16),Z3393,Z3393⟩⟩,⟨⟨(R Z587 u16 16),Z4927,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1536 30),(R (R Z5561 u23 23) u87 87),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2312 45),(R Z6456 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3641,(R Z7512 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z894 20),(R Z5115 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1850,Z5727,Z1850,Z1850⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6823,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z322,Z4436,Z322,Z322⟩,⟨Z1215,(R (R Z5229 u23 23) u87 87),Z1215,Z1215⟩,⟨Z2021,Z6012,Z2021,Z2021⟩,⟨(R u107 Z3044 107),Z7112,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4818 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5478 u124 124),Z1393,Z1393⟩,⟨(R u43 Z2214 43),(R Z6276 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3452,(R (R Z7351 u16 16) u122 122),Z3452,Z3452⟩⟩,⟨⟨Z610,(R (R Z4971 u23 23) u87 87),Z610,Z610⟩,⟨(R Z1593 u23 23),(R Z5595 u124 124),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6522,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3707,Z7618,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z688 30),Z5015,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1659,Z5627,Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z6677,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4178 u78 78) u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z995 20),(R Z5139 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1881,Z5768,Z1881,Z1881⟩,⟨(R (R u118 Z2783 118) u120 120),(R Z6907 u28 28),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z360,Z4572,Z360,Z360⟩,⟨Z1281,Z5268,Z1281,Z1281⟩,⟨(R u56 Z2057 56),Z6092,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3237,(R Z7249 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z501,Z4859,Z501,Z501⟩,⟨(R Z1462 u124 124),(R (R Z5525 u23 23) u87 87),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2240 107),(R Z6344 u122 122),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3524,Z7405,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3849,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z773,(R Z5062 u78 78),Z773,Z773⟩,⟨Z1754,Z5667,Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z6764 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,(R (R Z4369 u23 23) u87 87),Z247,Z247⟩,⟨(R Z1090 u87 87),(R (R Z5162 u78 78) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1930 109),(R Z5836 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2850 56),Z6959,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z387,(R Z4748 u124 124),Z387,Z387⟩,⟨(R u30 Z1314 30),(R Z5304 u124 124),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2082,Z6178,Z2082,Z2082⟩,⟨Z3328,(R Z7309 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z542 107),(R Z4910 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1516 u94 94) u125 125),(R (R Z5545 u23 23) u87 87),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R u107 Z2273 107),Z6406,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3613,(R Z7447 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z826 u78 78),(R Z5101 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u43 Z1792 43),Z5709,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),(R Z6796 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,(R (R Z4392 u23 23) u87 87),Z286,Z286⟩,⟨(R u118 Z1125 118),Z5210,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1979 118),Z5984,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R Z2971 u62 62),Z7022,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z403,Z4783,Z403,Z403⟩,⟨Z1371,Z5438,Z1371,Z1371⟩,⟨Z2155,(R Z6242 u16 16),Z2155,Z2155⟩,⟨Z3401,(R (R Z7333 u16 16) u28 28),Z3401,Z3401⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4952 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z5567 u23 23) u87 87),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2324 109),Z6470,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3656,Z7552,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z152,Z4120,Z152,Z152⟩,⟨(R Z930 u84 84),(R Z5119 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1861,(R Z5735 u124 124),Z1861,Z1861⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6840 u28 28),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z331,Z4480,Z331,Z331⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5235,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2032,(R Z6040 u16 16),Z2032,Z2032⟩,⟨(R Z3073 u64 64),(R Z7174 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z459,(R (R (R Z4823 u23 23) u87 87) u124 124),Z459,Z459⟩,⟨Z1398,Z5502,Z1398,Z1398⟩,⟨(R u43 Z2223 43),Z6294,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3462,(R (R Z7359 u16 16) u28 28),Z3462,Z3462⟩⟩,⟨⟨Z614,(R (R (R Z4976 u23 23) u87 87) u124 124),Z614,Z614⟩,⟨Z1608,Z5601,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6546 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3716,(R Z7647 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z5028,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1669 128),(R Z5644 u124 124),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2513 113),(R Z6715 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4198 u23 23) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1002 20),(R Z5143 u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1885,(R Z5776 u124 124),Z1885,Z1885⟩,⟨(R u56 Z2793 56),(R Z6920 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z369,Z4620,Z369,Z369⟩,⟨Z1287,Z5272,Z1287,Z1287⟩,⟨(R u56 Z2061 56),Z6110,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u128 (R u126 Z3294 126) 128),(R Z7294 u16 16),(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨(R Z508 u78 78),Z4870,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1466,(R (R Z5531 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R Z6362 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3560,Z7417,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z808,(R Z5067 u78 78),Z808,Z808⟩,⟨Z1770,Z5679,Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z6768 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,(R (R Z4373 u23 23) u87 87),Z261,Z261⟩,⟨Z1095,(R Z5167 u78 78),Z1095,Z1095⟩,⟨Z1943,(R Z5867 u124 124),Z1943,Z1943⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),Z6966,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z391,(R (R (R Z4754 u23 23) u78 78) u87 87),Z391,Z391⟩,⟨(R u30 Z1326 30),(R (R Z5419 u23 23) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2090,Z6190,Z2090,Z2090⟩,⟨Z3375,(R Z7317 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u107 Z551 107),(R Z4914 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1521 30),(R (R Z5551 u23 23) u87 87),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2299 45),Z6420,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3617,Z7463,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5714 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z6806,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4402 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u118 Z1134 118),Z5221,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1988 118),Z5998,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u43 Z3005 43),(R Z7062 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z408 1),Z4802,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1384 u28 28),Z5449,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2178,(R Z6252 u16 16),Z2178,Z2178⟩,⟨Z3418,(R Z7338 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z596,Z4961,Z596,Z596⟩,⟨Z1576,(R (R (R Z5574 u23 23) u87 87) u124 124),Z1576,Z1576⟩,⟨(R u45 Z2331 45),(R Z6486 u122 122),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3672,Z7572,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z934,(R (R Z5124 u78 78) u124 124),Z934,Z934⟩,⟨Z1866,Z5746,Z1866,Z1866⟩,⟨(R u49 Z2700 49),(R Z6845 u28 28),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z344,Z4550,Z344,Z344⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5244 u124 124),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2041,Z6050,Z2041,Z2041⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7178 u16 16) u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z475,Z4833,Z475,Z475⟩,⟨Z1407,(R (R Z5511 u23 23) u87 87),Z1407,Z1407⟩,⟨(R u107 Z2227 107),Z6302,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3467,(R Z7377 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z618,(R Z4988 u124 124),Z618,Z618⟩,⟨Z1617,Z5607,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6560 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3735,Z7673,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R Z7754 u28 28),(R u1 Z12 1)⟩,⟨(R u45 Z634 45),Z5001,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1624 u87 87),Z5612,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2483 u110 110),Z6612,(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z178,(R Z4150 u78 78),Z178,Z178⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5130 u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1874,Z5756,Z1874,Z1874⟩,⟨(R u113 Z2720 113),(R Z6872 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4561,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,Z5251,Z1254,Z1254⟩,⟨Z2048,(R Z6062 u28 28),Z2048,Z2048⟩,⟨(R u45 Z3125 45),Z7191,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z484,Z4840,Z484,Z484⟩,⟨Z1412,(R (R Z5516 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u107 Z2233 107),Z6318,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3498,(R (R Z7386 u16 16) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z753,(R Z5048 u124 124),Z753,Z753⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5658,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6732 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4325,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1063 u23 23),(R Z5151 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1890,(R Z5793 u124 124),Z1890,Z1890⟩,⟨(R Z2834 u120 120),(R (R Z6930 u16 16) u122 122),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z380,Z4734,Z380,Z380⟩,⟨Z1302,Z5284,Z1302,Z1302⟩,⟨Z2067,(R Z6130 u28 28),Z2067,Z2067⟩,⟨Z3321,(R Z7300 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u43 Z516 43),Z4897,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1473 30),(R (R Z5536 u23 23) u87 87),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2249 43),Z6378,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3579,Z7428,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z813,(R Z5089 u78 78),Z813,Z813⟩,⟨Z1778,Z5692,Z1778,Z1778⟩,⟨(R u49 Z2591 49),Z6779,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,(R (R Z4380 u23 23) u87 87),Z270,Z270⟩,⟨(R u30 Z1103 30),(R Z5178 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1965,(R Z5968 u16 16),Z1965,Z1965⟩,⟨(R u49 Z2902 49),Z6976,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z396,(R Z4763 u78 78),Z396,Z396⟩,⟨Z1347,(R (R Z5424 u23 23) u87 87),Z1347,Z1347⟩,⟨(R Z2101 u120 120),Z6210,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3385,(R Z7324 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z559,Z4922,Z559,Z559⟩,⟨(R u30 Z1530 30),(R (R Z5558 u23 23) u87 87),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2309 45),(R Z6442 u122 122),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3635,Z7504,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,(R Z5722 u124 124),Z1837,Z1837⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z6819 u28 28),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z309,(R (R Z4418 u23 23) u87 87),Z309,Z309⟩,⟨(R u20 Z1212 20),(R (R Z5226 u23 23) u87 87),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2017,Z6007,Z2017,Z2017⟩,⟨(R u107 Z3037 107),Z7104,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z429,(R (R Z4815 u23 23) u87 87),Z429,Z429⟩,⟨Z1390,Z5463,Z1390,Z1390⟩,⟨(R (R Z2206 u110 110) u122 122),(R Z6270 u16 16),(R (R Z2206 u110 110) u122 122),(R (R Z2206 u110 110) u122 122)⟩,⟨Z3437,(R Z7347 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z605,(R (R Z4968 u23 23) u87 87),Z605,Z605⟩,⟨Z1585,Z5587,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6506,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3684,(R Z7592 u28 28),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7835 u122 122),(R u65 Z21 65)⟩,⟨(R u109 Z663 109),Z5012,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1656,Z5620,Z1656,Z1656⟩,⟨(R u113 Z2506 113),Z6634,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4169 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z990 20),(R (R Z5135 u78 78) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1878,Z5763,Z1878,Z1878⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z6901 u16 16),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z356,Z4569,Z356,Z356⟩,⟨Z1276,Z5260,Z1276,Z1276⟩,⟨(R u56 Z2052 56),Z6074,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z3234 u64 64),Z7215,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z495,Z4854,Z495,Z495⟩,⟨Z1451,(R (R Z5522 u23 23) u87 87),Z1451,Z1451⟩,⟨(R u107 Z2237 107),Z6332,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3517,Z7399,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z761,(R (R (R Z5059 u23 23) u78 78) u87 87),Z761,Z761⟩,⟨Z1731,Z5664,Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z6748 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4357 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R Z5158 u78 78),Z1076,Z1076⟩,⟨Z1913,Z5818,Z1913,Z1913⟩,⟨(R (R Z2838 u87 87) u120 120),Z6940,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z384,Z4743,Z384,Z384⟩,⟨Z1307,Z5297,Z1307,Z1307⟩,⟨Z2077,(R Z6170 u16 16),Z2077,Z2077⟩,⟨Z3325,(R (R Z7305 u16 16) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1509,(R (R Z5542 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u107 Z2269 107),(R Z6396 u122 122),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3602,(R Z7434 u28 28),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z823,(R Z5096 u78 78),Z823,Z823⟩,⟨Z1782,Z5701,Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z6787,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,(R (R Z4384 u23 23) u87 87),Z276,Z276⟩,⟨(R u30 Z1112 30),(R (R Z5191 u78 78) u124 124),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1969 u54 54),Z5976,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2960,(R Z6995 u28 28),Z2960,Z2960⟩⟩,⟨⟨Z400,Z4772,Z400,Z400⟩,⟨(R (R Z1358 u94 94) u122 122),(R (R Z5430 u23 23) u87 87),(R (R Z1358 u94 94) u122 122),(R (R Z1358 u94 94) u122 122)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3394,(R Z7329 u16 16),Z3394,Z3394⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4932,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1540 30),(R (R (R Z5563 u23 23) u87 87) u124 124),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2319 109),Z6462,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3649,(R Z7523 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,⟨Z908,(R Z5116 u78 78),Z908,Z908⟩,⟨Z1853,(R Z5729 u124 124),Z1853,Z1853⟩,⟨(R (R Z2677 u84 84) u120 120),Z6824,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4468,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u56 Z1216 56),(R (R Z5230 u23 23) u87 87),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2022,(R Z6022 u122 122),Z2022,Z2022⟩,⟨(R u107 Z3045 107),(R Z7116 u122 122),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4819 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5491 u124 124),Z1394,Z1394⟩,⟨(R u43 Z2216 43),(R Z6282 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3454,(R (R Z7354 u16 16) u28 28),Z3454,Z3454⟩⟩,⟨⟨Z611,(R (R Z4972 u23 23) u87 87),Z611,Z611⟩,⟨Z1599,Z5597,Z1599,Z1599⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6538 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3708,(R Z7633 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),Z5020,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 Z1660 128),(R Z5629 u124 124),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2510 113),(R Z6682 u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4188 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z996 20),(R Z5140 u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1882,Z5769,Z1882,Z1882⟩,⟨Z2787,(R Z6917 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z363,(R Z4578 u124 124),Z363,Z363⟩,⟨Z1283,Z5269,Z1283,Z1283⟩,⟨Z2058,(R Z6094 u122 122),Z2058,Z2058⟩,⟨(R u128 Z3246 128),(R (R Z7255 u28 28) u122 122),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z505,Z4860,Z505,Z505⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5526 u23 23) u87 87),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2241 107),Z6350,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3553,Z7406,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z774,(R Z5063 u78 78),Z774,Z774⟩,⟨Z1755,(R Z5669 u124 124),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z6765 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z249,(R (R Z4370 u23 23) u87 87),Z249,Z249⟩,⟨(R Z1091 u87 87),(R Z5164 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),(R Z5851 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2859 56),Z6963,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z388,Z4750,Z388,Z388⟩,⟨Z1317,Z5306,Z1317,Z1317⟩,⟨Z2084,Z6180,Z2084,Z2084⟩,⟨Z3337,(R (R Z7310 u16 16) u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u107 Z545 107),(R Z4911 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1517 u94 94) u125 125),(R (R Z5546 u23 23) u87 87),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨(R u107 Z2275 107),(R Z6410 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3614,(R Z7448 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z827 u78 78),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1793 43),Z5710,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2616 113),Z6798,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,(R (R Z4396 u23 23) u87 87),Z289,Z289⟩,⟨Z1127,Z5211,Z1127,Z1127⟩,⟨(R u118 Z1981 118),Z5986,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z2972 u62 62),Z7041,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z404,(R (R Z4799 u23 23) u87 87),Z404,Z404⟩,⟨(R Z1381 u28 28),(R Z5440 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2175,(R Z6246 u16 16),Z2175,Z2175⟩,⟨Z3412,(R Z7335 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z592,Z4954,Z592,Z592⟩,⟨Z1572,(R (R (R Z5569 u23 23) u87 87) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z6474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3658,(R Z7568 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4122 u78 78),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z931 u84 84),(R Z5120 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1862,Z5737,Z1862,Z1862⟩,⟨(R u49 Z2692 49),(R Z6841 u28 28),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z333,Z4512,Z333,Z333⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5236,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2034,Z6042,Z2034,Z2034⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7175 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4825 u23 23) u87 87),Z466,Z466⟩,⟨Z1399,(R Z5507 u124 124),Z1399,Z1399⟩,⟨(R u43 Z2224 43),Z6296,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3463,(R (R (R Z7360 u16 16) u28 28) u122 122),Z3463,Z3463⟩⟩,⟨⟨Z615,(R (R Z4978 u23 23) u87 87),Z615,Z615⟩,⟨Z1610,Z5602,Z1610,Z1610⟩,⟨Z2435,(R Z6550 u28 28),Z2435,Z2435⟩,⟨Z3719,Z7662,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3822,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),Z5031,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 Z1670 128),Z5646,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2514 113),Z6718,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4200 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1005 20),(R (R Z5145 u78 78) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1886,Z5778,Z1886,Z1886⟩,⟨(R u56 Z2795 56),(R (R Z6922 u16 16) u28 28),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z372,Z4645,Z372,Z372⟩,⟨Z1290,(R Z5274 u124 124),Z1290,Z1290⟩,⟨(R u56 Z2063 56),Z6114,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u128 (R u126 Z3306 126) 128),(R Z7295 u16 16),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z509,(R Z4873 u124 124),Z509,Z509⟩,⟨(R u30 Z1467 30),(R (R Z5532 u23 23) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2245 43),(R Z6364 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3561,Z7418,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z809,(R Z5068 u78 78),Z809,Z809⟩,⟨Z1771,Z5682,Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R (R Z6769 u16 16) u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,(R (R Z4374 u23 23) u87 87),Z262,Z262⟩,⟨Z1096,(R (R Z5169 u78 78) u124 124),Z1096,Z1096⟩,⟨Z1950,Z5954,Z1950,Z1950⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6969 u122 122),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z392,(R Z4755 u78 78),Z392,Z392⟩,⟨Z1327,(R (R Z5420 u23 23) u87 87),Z1327,Z1327⟩,⟨Z2093,(R Z6194 u28 28),Z2093,Z2093⟩,⟨Z3376,(R (R Z7318 u16 16) u122 122),Z3376,Z3376⟩⟩,⟨⟨(R u107 Z554 107),(R Z4915 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1522 30),(R (R Z5552 u23 23) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2300 45),Z6422,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3618,Z7474,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3979 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z5716,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2633 56),(R Z6808 u28 28),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4403 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u118 Z1137 118),(R (R Z5222 u23 23) u87 87),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1991 u110 110),Z6000,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u43 Z3007 43),(R Z7063 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4810 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1385 u28 28),(R Z5451 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2202 u110 110) u122 122),(R (R Z6256 u16 16) u28 28),(R (R Z2202 u110 110) u122 122),(R (R Z2202 u110 110) u122 122)⟩,⟨Z3432,(R Z7340 u16 16),Z3432,Z3432⟩⟩,⟨⟨Z597,(R Z4963 u124 124),Z597,Z597⟩,⟨Z1578,(R (R Z5576 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u45 Z2333 45),(R Z6494 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3674,Z7573,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z936,(R Z5126 u78 78),Z936,Z936⟩,⟨Z1867,(R Z5751 u124 124),Z1867,Z1867⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6846 u28 28) u122 122),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z347 u87 87),Z4554,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5246,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2043,Z6052,Z2043,Z2043⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7182 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z477,(R Z4835 u124 124),Z477,Z477⟩,⟨Z1408,(R (R Z5512 u23 23) u87 87),Z1408,Z1408⟩,⟨(R u107 Z2228 107),Z6304,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3488,(R Z7378 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u45 Z622 45),Z4990,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1619 u87 87),Z5608,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6562 u28 28) u122 122),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3737,(R Z7691 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34709 ok34709)
