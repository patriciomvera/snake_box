import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s30884 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 7674728344649111994430) (lf 57349)) (node (lf 999903581552459926) (lf 8264852997332330070040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 12348809272) (lf 12953575611) (lf 12953575611)) (node (lf 1728715) (lf 114360215797796) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447385737) (lf 13690830876) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 129751499767816) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 127556503011396) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 864783498371137576) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040419495) (lf 7822320299542938452008) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929465358) (lf 6493992581253686394892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 6494019617145101828134) (lf 8523735119) (lf 8523735119))) (node (node (lf 116558434312338) (lf 83572547584016) (lf 116558434312338) (lf 116558434312338)) (node (lf 4362543157) (lf 113262180548666) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206549) (lf 96766553096206) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304358985919) (lf 1044938479454978096) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 1153055658985029712) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 9371810764144247308312) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926222979120) (lf 950367284521107492) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 96768432144426) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 92369580261406) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 846773496096096264) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 17181818990) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 1335348) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 102266124582956) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412365) (lf 846770197829599244) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 1153025969352065062) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 6862900443329807499280) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 8265069192104676802624) (lf 3825541145) (lf 3825541145)) (node (lf 1777863) (lf 134150351650836) (lf 1777863) (lf 1777863)) (node (lf 17248813248) (lf 1153052358302613552) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 10603446300) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620096901296) (lf 122608701374532) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345474257) (lf 127555160834096) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624500363) (lf 878304191582781456) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 8265006123018195828766) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 9003074032256896827400) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542568) (lf 1153014974101405732) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114908697059465) (lf 900827140743299136) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 12482723892) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 6789203536828359393292) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443654372) (lf 8707691958588081111082) (lf 16443654372) (lf 16443654372))) (node (node (lf 828746454143238280) (lf 9664102416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528627387) (lf 113263388508236) (lf 138001528627387) (lf 138001528627387)) (node (lf 5973385241) (lf 6567833605142233874452) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 1153052358436831282) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 139646432870428) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 6272523563778688778248) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 114361557975096) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 102265520603164) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884109) (lf 139648580960286) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 91268860657676) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 9002839860469435924516) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 954876376337989684) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322158224) (lf 1062952875548573708) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523833459) (lf 6789203556619568693296) (lf 8523833459) (lf 8523833459))) (node (node (lf 837756402512576650) (lf 113259361976336) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565801365676) (lf 9395920908) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007709) (lf 140750106034196) (lf 1007709) (lf 1007709)) (node (lf 3473693) (lf 1153051259327840312) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1153055657777070142) (lf 1204357)) (node (lf 303139) (lf 837753097467363352) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1827004) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 134151425392676) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160329) (lf 1008922871206674460) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 6493992579054663139336) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 127557308317776) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956871) (lf 1008898686447255592) (lf 9731956871) (lf 9731956871)) (node (lf 16040583335) (lf 112161460944936) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967751) (lf 7010501415318493364236) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696983758) (lf 6789194543922755797030) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 79168327090192) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 123157785346106) (lf 4362543145) (lf 4362543145)) (node (lf 9003002018649834406036) (lf 6789167509130851991566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204578824383) (lf 7231979457584931782704) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 1153055660864077932) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 113259898847256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691389105) (lf 140752454975524) (lf 106115691389105) (lf 106115691389105)) (node (lf 1040479) (lf 107763548586026) (lf 1040479) (lf 1040479))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 15772115115) (lf 8264916051025648255006) (lf 15772115115) (lf 15772115115)) (node (lf 128107668971721) (lf 846774595607740424) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 6789149506826970382372) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 139648916504628) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132547092496) (lf 112161729380396) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5436465225) (lf 8707628891700623392780) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 6567833617236861780010) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 7600770206279531741200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416516248) (lf 9371954901322555981888) (lf 12416516248) (lf 12416516248)) (node (lf 2023635) (lf 6567779561946705330196) (lf 2023635) (lf 2023635)) (node (lf 3260675) (lf 8707691962986127622194) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 1008898681950502940) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 1044939574134595646) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 17181311024) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42332338626571) (lf 1144021517400522768) (lf 42332338626571) (lf 42332338626571)) (node (lf 95119232770189) (lf 8265042151815214858270) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1153055654153191432) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 7010555471708161441828) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559497) (lf 12886237248) (lf 114910844559497) (lf 114910844559497)) (node (lf 133603213598867) (lf 1008911876090232884) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573325) (lf 1153019370537369612) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443539668) (lf 140750106214442) (lf 16443539668) (lf 16443539668))) (node (node (lf 972878684850651272) (lf 7527136352371890192400) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 103916399583387) (lf 139651667968076) (lf 103916399583387) (lf 103916399583387)) (node (lf 729161) (lf 9002803822876323872788) (lf 729161) (lf 729161)) (node (lf 3408145) (lf 140750106329144) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 918839882200645660) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377182341) (lf 8559919828922833928200) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 17181376568) (lf 1990851) (lf 1990851))) (node (node (lf 774698310208405636) (lf 123158389325852) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 918826688061014056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 101164465455116) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429720636300764741676) (lf 1062952877159186468) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 15944596496403) (lf 1144030866671910996) (lf 15944596496403) (lf 15944596496403)) (node (lf 11363446580124630417428) (lf 14227767348) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 679955) (lf 8707745985290935238668) (lf 679955) (lf 679955)) (node (lf 17114816747) (lf 9002812845468741419056) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072873654468620) (lf 139647641436176) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12886450348) (lf 14161182740) (lf 12886450348) (lf 12886450348)) (node (lf 679963) (lf 1153035863748902932) (lf 679963) (lf 679963)) (node (lf 3408159) (lf 1044939579771912254) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 8707908145663846449220) (lf 1204359)) (node (lf 1351843) (lf 954846689523826712) (lf 1351843) (lf 1351843)) (node (lf 140200551866527) (lf 13959422032) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 97867675353126) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3457393) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123400) (lf 1144037459110920220) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 1153011673687425032) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 17181573200) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892722831) (lf 11543273516) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176731369638) (lf 116559507521576) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405532684431) (lf 6494001588452941152268) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449944145) (lf 1153018272770555942) (lf 7449944145) (lf 7449944145))) (node (node (lf 204823) (lf 918813493921284112) (lf 204823) (lf 204823)) (node (lf 466985) (lf 7600959383852160712768) (lf 466985) (lf 466985)) (node (lf 729159) (lf 90169885884436) (lf 729159) (lf 729159)) (node (lf 9445881518900173848766) (lf 8707800048277673082928) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 2483200005) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 123155503644696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197728441) (lf 140752455024682) (lf 141300197728441) (lf 141300197728441)) (node (lf 2089183) (lf 134151828045866) (lf 2089183) (lf 2089183))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 918821190502875166) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 855787292420718600) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860263) (lf 1153012775078117412) (lf 860263) (lf 860263))) (node (node (lf 10035389073414974177288) (lf 954865386523361338) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953460905) (lf 116559775957036) (lf 12953460905) (lf 12953460905)) (node (lf 5436465169) (lf 6789194529629104635916) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 7231916403891613597738) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 8264898028930557345808) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576115755) (lf 112163608428616) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 9002749779680795328532) (lf 2023623) (lf 2023623)) (node (lf 3547567) (lf 855787295239290930) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 1144008871808172060) (lf 26940786647049) (lf 26940786647049)) (node (lf 55530505183301) (lf 140752455336016) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 114361155321906) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 954870333587488792) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 7822347315643144585246) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 6272559594774731063308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1153018272636338212) (lf 15906726091) (lf 15906726091))) (node (node (lf 936845489248256140) (lf 1008916280780783688) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1089973376418857106) (lf 954873077803057204) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573265) (lf 8560117989505461846028) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852597305) (lf 8707746001783609655338) (lf 7852597305) (lf 7852597305))) (node (node (lf 1946378251) (lf 9371810759746200797200) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109995) (lf 139651802185806) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 8707664924895688933396) (lf 14564368585) (lf 14564368585)) (node (lf 3408153) (lf 1153025970560024632) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335497) (lf 918844280247222300) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 90169080578056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 15570796648) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 1597468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879669903) (lf 1144006672784982056) (lf 11879669903) (lf 11879669903)) (node (lf 8707854109071898132676) (lf 114358605185036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233580) (lf 7674728330355460833316) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004497941) (lf 1144037463741677664) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228325415) (lf 17046683700) (lf 4228325415) (lf 4228325415)) (node (lf 1728659) (lf 8707908114877520871436) (lf 1728659) (lf 1728659)) (node (lf 1144052310303654074) (lf 7674674293757002055728) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10551960965571011592206) (lf 864774695634042904) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 1098959680724262932) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 91270471270436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522847) (lf 936856487249707076) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 8707908152260916215888) (lf 1335435)) (node (lf 29140078370853) (lf 102264782405656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669808) (lf 2097375) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 127554489745446) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 10994736873683535806474) (lf 7379454321087469649950) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485861384) (lf 1153012773199069192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 17181769832) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 116561319460916) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176328683662) (lf 918828887084269612) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125265038) (lf 1153012773467504652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726385) (lf 8707691956389057855526) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671562903) (lf 1143993478645252112) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 9371846814931498893376) (lf 3825639465) (lf 3825639465)) (node (lf 581655) (lf 12617678868) (lf 581655) (lf 581655)) (node (lf 17249059008) (lf 9003056039848619868208) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 86864908501020) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 1098994319367241776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 12617908272) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 59926403964941) (lf 1144001175226843166) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 7231979435594699227144) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 846770199440212004) (lf 7047028777) (lf 7047028777))) (node (node (lf 79724190736521) (lf 13087752250) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318390276241) (lf 864793387331960884) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510223437) (lf 8560081960708442816524) (lf 6510223437) (lf 6510223437)) (node (lf 7852564533) (lf 8707664936990316838954) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094446217) (lf 94567664025616) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909018) (lf 9371900862525073948744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777753) (lf 8560054943508725055508) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 1153035865762168882) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 112155286732828) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 140753864646772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 17181327410) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 13087473688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 116558836432926) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 8707529812508821061644) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 9002812838871671652388) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 1008918479804039244) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 954875276826345524) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085524113) (lf 1153022669072302092) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693417238545760312) (lf 9003056036550084984874) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671579275) (lf 7600977371862391160848) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 139653010145376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 8707691946493453205524) (lf 14564270233) (lf 14564270233)) (node (lf 3522841) (lf 8707800052675719594040) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 13422362652) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 101164197019656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 2097340) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794827) (lf 1008913529518686238) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819243151) (lf 7379562412976084877352) (lf 12819243151) (lf 12819243151)) (node (lf 8707854107422429315212) (lf 134149814779916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307430383788) (lf 9003074047650059616292) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117108257235091) (lf 684626310076760080) (lf 117108257235091) (lf 117108257235091)) (node (lf 1396146674166186006) (lf 109963645616186) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 102762089264516544363790356) (lf 1153055654421626892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1720444884026638398) (lf 1153022671488221232) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86441664369572064459407374) (lf 1008889885857382424) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228341791) (lf 11811840048) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 101166076067876) (lf 1810587) (lf 1810587)) (node (lf 3326245) (lf 140753059151976) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8560226103384309628990) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 86871619387416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405471) (lf 14966784056) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056403) (lf 127554355527716) (lf 2056403) (lf 2056403))) (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716705222793) (lf 954876376337989660) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486430125394151096454) (lf 134149546344456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 129755526299716) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956875) (lf 878307491728326696) (lf 9731956875) (lf 9731956875)) (node (lf 12819193999) (lf 109962437656616) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 6567779557548658819084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 6789167522324991524902) (lf 17114718443) (lf 17114718443))) (node (node (lf 954846693886673028) (lf 711647907975233552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639465) (lf 8265096210403906191418) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 101164599672846) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358953199) (lf 1062952877964492848) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1153051262549065832) (lf 1089541)) (node (lf 125905692565637) (lf 7822320290746845429784) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421881) (lf 1044957720103157796) (lf 106115691421881) (lf 106115691421881)) (node (lf 123160135106764) (lf 97867943788586) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 7379454317793297612932) (lf 3473785) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 7379472335485979164702) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 7010555456314998652936) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 17181868148) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 548916) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477609) (lf 105564659515436) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 7010528436916257636364) (lf 5436465229) (lf 5436465229)) (node (lf 7852679219) (lf 9003056034351061729318) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301641) (lf 7084261372214724771856) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288604825) (lf 113262583201856) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023641) (lf 17181081620) (lf 2023641) (lf 2023641)) (node (lf 3162371) (lf 1153055656837546032) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 92362466721820) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 129757338894444) (lf 565315) (lf 565315)) (node (lf 9445746397716005191888) (lf 129754184122416) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 105563719991326) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980235) (lf 1153051256106614792) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 6567833613938326896676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 97316510998665) (lf 918839888039215168) (lf 97316510998665) (lf 97316510998665)) (node (lf 3959857203) (lf 900825483422728244) (lf 3959857203) (lf 3959857203)) (node (lf 5436416017) (lf 7674647252368028483596) (lf 5436416017) (lf 5436416017)) (node (lf 16443654356) (lf 1153022671085568042) (lf 16443654356) (lf 16443654356))) (node (node (lf 972861642219094152) (lf 8264979093723850162192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399648939) (lf 8265096220299510841420) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288969) (lf 6789194534027151147028) (lf 6510288969) (lf 6510288969)) (node (lf 3211535) (lf 1153055656971763762) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 918836583665713180) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 6493884492663606050824) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 127555697705016) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 107214866432028) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 94569274638376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 93467883945996) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742797) (lf 1153022670682914852) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013756563) (lf 1008922877850550356) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 13825065012) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229187940496) (lf 140750105968652) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523833403) (lf 846774598292095024) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279038238836817932) (lf 116557896908816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12886450362) (lf 14161117196) (lf 12886450362) (lf 12886450362)) (node (lf 761883) (lf 9002866873271107174420) (lf 761883) (lf 761883)) (node (lf 3490077) (lf 1153052358839484472) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 8560226106682844512324) (lf 1335429)) (node (lf 319523) (lf 864774695634239512) (lf 319523) (lf 319523)) (node (lf 140200686117023) (lf 12751364158) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056347) (lf 17181212708) (lf 2056347) (lf 2056347))) (node (node (lf 92918464454789) (lf 3309923) (lf 92918464454789) (lf 92918464454789)) (node (lf 6789194545579406164104) (lf 14227767324) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 846766899026231304) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 129756331606096) (lf 15638241445) (lf 15638241445))) (node (node (lf 113809185431687) (lf 11275624488) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040386703) (lf 7822347321140702724136) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967695) (lf 8707601870102859120652) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976937) (lf 846773498109362214) (lf 7449976937) (lf 7449976937))) (node (node (lf 1677910035) (lf 837748699420655632) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 9371954898024021098554) (lf 4362543129) (lf 4362543129)) (node (lf 9002984002601856041108) (lf 1153018271159943182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445881521099734106334) (lf 1153025970023153712) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 1026913085091496068) (lf 8265096191712208519192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744825) (lf 1004399485067329574) (lf 141300197744825) (lf 141300197744825)) (node (lf 778271) (lf 114360618450986) (lf 778271) (lf 778271))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 94568603549726) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 8560117987306438590472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 846768000416923684) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 139646432993332) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686313) (lf 9371864818334892130348) (lf 11879686313) (lf 11879686313)) (node (lf 44535523123217) (lf 9002776796880513089548) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 6789194546121779052586) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 8264852992934283558928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532782744) (lf 139650862661696) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728663) (lf 6789140490831622602772) (lf 1728663) (lf 1728663)) (node (lf 3285391) (lf 8781478939281100046386) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 11274616860) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 1098994320306765886) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909264) (lf 101167015591986) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 24740957888523) (lf 107212584484888) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125925) (lf 109961766567966) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 78074720927756) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 8560081973902582349860) (lf 7449960491) (lf 7449960491))) (node (node (lf 792713258540826760) (lf 12885450816) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 102266595197074) (lf 12885426228) (lf 102266595197074) (lf 102266595197074)) (node (lf 114912858316945) (lf 846777894411108364) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783987) (lf 1153025969620500522) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 7600923328666862616592) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 116562057658446) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973286937) (lf 1153018271562596372) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 7674701319752812838968) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 954868679756480540) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172896167502018) (lf 8707493781512778776584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 12752224318) (lf 1990819) (lf 1990819))) (node (node (lf 918813498284261508) (lf 286748) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 954855485616848936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 12617613324) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 1098981674178215972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074131) (lf 15033720928) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716797751741530132) (lf 1144030862041055284) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1745107) (lf 1153029266142167052) (lf 1745107) (lf 1745107)) (node (lf 17114816699) (lf 1153019372953288752) (lf 17114816699) (lf 17114816699))) (node (node (lf 10478164980977407000588) (lf 711652306021744664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 950349691261059092) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 9003074038853966594068) (lf 1007691) (lf 1007691)) (node (lf 3440927) (lf 1062953978281427006) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1153049061109858372) (lf 1335431)) (node (lf 1368227) (lf 1008889885857579032) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 15839518828) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 101166210285606) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111941) (lf 3482023) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 17046683676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 6494001586253917896712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 129757942218856) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 13087637548) (lf 10671480971) (lf 10671480971)) (node (lf 1071953479747289230) (lf 9371900844932887904296) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 6789149493632830849036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944113) (lf 846774597621006374) (lf 7449944113) (lf 7449944113))) (node (node (lf 188435) (lf 927820693310242832) (lf 188435) (lf 188435)) (node (lf 466969) (lf 7822320312737077985344) (lf 466969) (lf 466969)) (node (lf 729111) (lf 93468420816916) (lf 729111) (lf 729111)) (node (lf 9408965512754617893054) (lf 9002947953457562779696) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 9371954879332323426328) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728433) (lf 122608164405296) (lf 141300197728433) (lf 141300197728433)) (node (lf 1826975) (lf 17181261866) (lf 1826975) (lf 1826975))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416811) (lf 954849988058710046) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 1044938476770623496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860261) (lf 6494019616045590200356) (lf 860261) (lf 860261))) (node (node (lf 10035389090457605750796) (lf 954870335869190202) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879653521) (lf 9371900847131911159852) (lf 11879653521) (lf 11879653521)) (node (lf 53331750395977) (lf 846773496364531724) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679253) (lf 8707655929791062081578) (lf 7852679253) (lf 7852679253))) (node (node (lf 84122774184073) (lf 92368640737296) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624193450035) (lf 8265069196502723313736) (lf 67624193450035) (lf 67624193450035)) (node (lf 1630359) (lf 1153011674492731412) (lf 1630359) (lf 1630359)) (node (lf 3178761) (lf 1098981675117740082) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 102258474123292) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336097181701) (lf 140753327874156) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925349) (lf 127555295051826) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 1008913529116033048) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 8265069173412979130398) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 6493920523659648335884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 6789203550022498926628) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256136) (lf 13423370312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1089973376418857106) (lf 1008916274136809524) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085556937) (lf 8707691942095406694412) (lf 123709085556937) (lf 123709085556937)) (node (lf 206715971502168) (lf 1153029268155433002) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 3959660571) (lf 7527172381168909221904) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 123159530176596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368537) (lf 9002812830075578630164) (lf 14564368537) (lf 14564368537)) (node (lf 3424537) (lf 8707746009480191049784) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160359) (lf 927851479636181020) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 91268592222216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 15839232108) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891648401540) (lf 139648916504604) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468651) (lf 7822257249148155150376) (lf 16040468651) (lf 16040468651)) (node (lf 8117504253868195217548) (lf 127552744914956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 8560172045895129923620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190542357) (lf 17046683683) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228276263) (lf 8265006138411358617658) (lf 4228276263) (lf 4228276263)) (node (lf 1744981) (lf 1153049057351761932) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 8560118009296671146032) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399830) (lf 900803493189877784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 14966620196) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 93469494558756) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 1098992670905106512) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 1153049061915164752) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 7822284261949826400280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028280) (lf 1004393987374891044) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241755165) (lf 129753513033766) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (node (lf 90068884532266470469812234) (lf 7527028273677414498334) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 110514274869385) (lf 6789167505832317108232) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 130857722298476) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892706439) (lf 123156241842228) (lf 13892706439) (lf 13892706439)) (node (lf 1450033) (lf 11543150636) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 6494019602851450667020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 855787294433984550) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893319) (lf 6198817656675055681552) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 7600977398250670227520) (lf 3825639449) (lf 3825639449)) (node (lf 12617996333166321254422) (lf 104463537258516) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 141304291655872) (lf 1153049059767681072) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 837756396002066460) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 140752455073840) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 104465416306736) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 7822257243650597011486) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 1153025967338799112) (lf 5167996939) (lf 5167996939)) (node (lf 7047028777) (lf 7010528450110397169700) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316511015053) (lf 900825483422728227) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 918836583665713204) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395921) (lf 8707655913298387664908) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 846777896424374314) (lf 7852433461) (lf 7852433461))) (node (node (lf 119307280490633) (lf 9371720687753653223440) (lf 119307280490633) (lf 119307280490633)) (node (lf 105016045559987) (lf 123158724870216) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288981) (lf 8707628896098669903892) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 1153049059901898802) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 113254932578332) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 140753864745076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 12617973816) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 107212987154460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 9371900839435329765406) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 9002677717688710758412) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1153019372147982372) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 1008918473160097844) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 855787292689154060) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206715166064696) (lf 9003074050948594499626) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 12550660251) (lf 8265060158517142978576) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 1004392885984198664) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778333) (lf 9002839851673342902292) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 8707908139066776682552) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 927853678659469340) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 12617580552) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 114361960628286) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789794823) (lf 10940039198) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040468623) (lf 8265006128515753967656) (lf 16040468623) (lf 16040468623)) (node (lf 8707854109071898083468) (lf 17181016076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1153051257985663012) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 6198790635077291409424) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396149973103722518) (lf 8265060181606887161914) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 102762974726248130400632852) (lf 1153002877996924942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544365527102) (lf 855787295105073200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87421577519247) (lf 10200776728) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 14966718512) (lf 8523341883) (lf 8523341883)) (node (lf 1827019) (lf 12617809956) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 1099008064067895404) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1106053) (lf 3195179) (lf 1153049060707205182) (lf 1106053)) (node (lf 999903581552427150) (lf 92369177608216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117051) (lf 1540179) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728667) (lf 129753378816036) (lf 1728667) (lf 1728667))) (node (node (lf 92919001325703) (lf 3490145) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521225897) (lf 1008919572671741980) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646665) (lf 17180983304) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 134153572876356) (lf 15906709733) (lf 15906709733))) (node (node (lf 113809185431691) (lf 954855490918711336) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040419471) (lf 7822338313941447966760) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644899552838074382) (lf 6789140486433576091660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 846770199574429734) (lf 17114718439) (lf 17114718439))) (node (node (lf 116558232961156) (lf 756683904920027152) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825639449) (lf 116560715481146) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 130851414065166) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304358887615) (lf 1098981674983522352) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3440955) (lf 1153055660595642472) (lf 872488965)) (node (lf 774711505958748292) (lf 109961363914776) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691421873) (lf 1098994318561935396) (lf 106115691421873) (lf 106115691421873)) (node (lf 794719) (lf 101166478721066) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399558) (lf 3506553) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102815948431499) (lf 7527046288075924013086) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 8560081958509419560968) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 6272640672762163413028) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 1597492) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 109962706092076) (lf 3288670225) (lf 3288670225)) (node (lf 44535523155985) (lf 7231889365801174908940) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 1153049059096592422) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 7379409277394614468624) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886417576) (lf 116561118134336) (lf 12886417576) (lf 12886417576)) (node (lf 1777815) (lf 6272631656766815633428) (lf 1777815) (lf 1777815)) (node (lf 3195139) (lf 846777896961245234) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 864783491727163420) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 134154580099188) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 130853695766576) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 10939924496) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 7600959365160463040542) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 9003083039456151584776) (lf 13893197963) (lf 13893197963)) (node (lf 128108541313192) (lf 6789194542823244169252) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 114908697043081) (lf 927847087293972544) (lf 114908697043081) (lf 114908697043081)) (node (lf 7718002739) (lf 927847081589604404) (lf 7718002739) (lf 7718002739)) (node (lf 6510223377) (lf 8707664920497642422284) (lf 6510223377) (lf 6510223377)) (node (lf 134706416615636) (lf 1044938479052324906) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972878684850667668) (lf 102264245534736) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399648923) (lf 116561923440716) (lf 103916399648923) (lf 103916399648923)) (node (lf 794713) (lf 8560081965106489327636) (lf 794713) (lf 794713)) (node (lf 3293455) (lf 855787295641944120) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335525) (lf 1008908577555300380) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 6789032397843495747592) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 129754720993336) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 112163272884252) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 864783491727261736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 96766418878476) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 855787294299766820) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1144027563506122804) (lf 64325255864341) (lf 64325255864341)) (node (lf 696403) (lf 7674701295563557027852) (lf 696403) (lf 696403)) (node (lf 8255266875) (lf 7674647272159237783600) (lf 8255266875) (lf 8255266875))) (node (node (lf 10478164980977407000588) (lf 9371900831738748370960) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565801365676) (lf 14966423564) (lf 105565801365676) (lf 105565801365676)) (node (lf 680011) (lf 1153025968144105492) (lf 680011) (lf 680011)) (node (lf 3522845) (lf 1153055657374416952) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 8707800059272789360708) (lf 1597573)) (node (lf 352291) (lf 918817891967991832) (lf 352291) (lf 352291)) (node (lf 12819325087) (lf 14161576004) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 93469628776486) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499205) (lf 3178861) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034123428) (lf 1144030862041055260) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 7010501413119470108680) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 130855843250256) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 11543085091) (lf 10671497359) (lf 10671497359)) (node (lf 16040583311) (lf 113260972589096) (lf 16040583311) (lf 16040583311)) (node (lf 113813078204559) (lf 1153011673955860492) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976913) (lf 8560081975002093977638) (lf 7449976913) (lf 7449976913))) (node (node (lf 2080579607) (lf 864770297587531792) (lf 2080579607) (lf 2080579607)) (node (lf 532537) (lf 139650460008506) (lf 532537) (lf 532537)) (node (lf 9003002017000365523092) (lf 1153022669206519822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445881521099733975230) (lf 8707746005082144538672) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 116558433779736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 1044957720237375526) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843423) (lf 127554758180906) (lf 1843423) (lf 1843423))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 9371720695450234617886) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 8707691939896383438856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 8560036937906308562980) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398541) (lf 139651063988276) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460909) (lf 7822347323339725979692) (lf 12953460909) (lf 12953460909)) (node (lf 6510223439) (lf 1153014972490792972) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 846773498377797674) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 86871082516496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532782744) (lf 7600977402648716738632) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023647) (lf 846766899831537684) (lf 2023647) (lf 2023647)) (node (lf 3293443) (lf 9002839868166017318962) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 954857684640038940) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 1099000917376532542) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 12617924658) (lf 876647) (lf 876647))) (node (node (lf 42333143932939) (lf 107212584681496) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460059277) (lf 8265060166213724373022) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551661581) (lf 6789041407241773760524) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8707655926492527198244) (lf 16040960235) (lf 16040960235))) (node (node (lf 936828446616682632) (lf 13087801408) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133053390676130) (lf 1144019866924613684) (lf 133053390676130) (lf 133053390676130)) (node (lf 123709085573321) (lf 7231952416195958210572) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783975) (lf 7674728333653995716650) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612379) (lf 8265006115321614434320) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276715) (lf 9371900865823608832078) (lf 105015911276715) (lf 105015911276715)) (node (lf 729113) (lf 6789203541226405904404) (lf 729113) (lf 729113)) (node (lf 3522833) (lf 8560145035292481929272) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3539285) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121824393) (lf 1008911876090232860) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 1152998479547695112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 13154877508) (lf 1597603) (lf 1597603))) (node (node (lf 7527046280383705464964) (lf 1335324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 1008898681950601256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 104463000387596) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 140750106165284) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801122323) (lf 15033983072) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228325427) (lf 15033172020) (lf 4228325427) (lf 4228325427)) (node (lf 1728707) (lf 8707800028486463782924) (lf 1728707) (lf 1728707)) (node (lf 16846315707) (lf 846777896827027504) (lf 16846315707) (lf 16846315707))) (node (node (lf 1279072873654419468) (lf 83566373601304) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592315) (lf 950356288330924052) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 1153051256911921172) (lf 614427) (lf 614427)) (node (lf 3473695) (lf 1098982775300456510) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1153051260133146692) (lf 1597575)) (node (lf 1400995) (lf 10200973336) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 16376291444) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 12617826342) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001391241) (lf 3178869) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994520700901422022666) (lf 756691602306826270) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135164195684672269221896) (lf 6789149491433807593480) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 130857453863016) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 102265520603188) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176731369614) (lf 123156577386536) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191291231262545068174) (lf 8560036924712169029644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449747505) (lf 846777896155938854) (lf 7449747505) (lf 7449747505))) (node (node (lf 253975) (lf 1008885487810871312) (lf 253975) (lf 253975)) (node (lf 35737953542169) (lf 8265042170506912530496) (lf 35737953542169) (lf 35737953542169)) (node (lf 680007) (lf 97866467393556) (lf 680007) (lf 680007)) (node (lf 141304358772929) (lf 1153035865627951152) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 139648178307096) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 950367285326413872) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 97868346441776) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 1008893184392462366) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 1098981672299167752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860233) (lf 6567806592340562624548) (lf 860233) (lf 860233))) (node (node (lf 10035389090457605750792) (lf 1008908582051905594) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460881) (lf 123156845821996) (lf 12953460881) (lf 12953460881)) (node (lf 5436448841) (lf 7010555458514021908492) (lf 5436448841) (lf 5436448841)) (node (lf 7852679221) (lf 9002803834970951778346) (lf 7852679221) (lf 7852679221))) (node (node (lf 101715094462613) (lf 7527046280379342618640) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834533905444192282) (lf 113263120072776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2023575) (lf 6494019607249497178132) (lf 2023575) (lf 2023575)) (node (lf 3211529) (lf 140750106279986) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 105557411659804) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943860034904130) (lf 140753461166163) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 129754318340146) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 10200834072) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 113260301500446) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 6567707499954620760076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 846774597486788644) (lf 16846282987) (lf 16846282987))) (node (node (lf 936845489248239752) (lf 1144024269602144328) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638579237) (lf 13422362676) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 8781478918390379118604) (lf 114912724066449) (lf 114912724066449)) (node (lf 206715971502136) (lf 1153035865225297962) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 3959676955) (lf 8265042144118633463824) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029098) (lf 9371954912317672259668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 1153019371074240532) (lf 15101272265) (lf 15101272265)) (node (lf 3473689) (lf 1153029269094957112) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 954873077803057180) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 93467615510536) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 15973449838) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 756694358199435294) (lf 1171471) (lf 1171471)) (node (lf 11879637135) (lf 8264979106917989695528) (lf 11879637135) (lf 11879637135)) (node (lf 8707800064226900869260) (lf 129751768203276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307833036972) (lf 1153035864822644772) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 46732801155093) (lf 17046986878) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396149973103820838) (lf 105565599039546) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 64327135043605) (lf 9003074034455920082956) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884832075870) (lf 8707691961886615994416) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10551960982613777399822) (lf 918817891967795224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 14161362986) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 96768029491236) (lf 1810635) (lf 1810635)) (node (lf 3227941) (lf 1062977068025610344) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1153051260938453072) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 8265006119719660945432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028272) (lf 1004399484933111844) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 134151559610406) (lf 15101305045) (lf 15101305045))) (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380117200906) (lf 7822176178857304195102) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035271) (lf 8707628889501600137224) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 134156257230956) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892837519) (lf 123158389325876) (lf 13892837519) (lf 13892837519)) (node (lf 3288703017) (lf 7527109346167288709164) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 6567806579146423091212) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 1098981674312433702) (lf 7047094321) (lf 7047094321))) (node (node (lf 10671546515) (lf 6346391609265000529936) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 8265060184905422045248) (lf 4362543145) (lf 4362543145)) (node (lf 1777875) (lf 129752305074196) (lf 1777875) (lf 1777875)) (node (lf 141304291655872) (lf 9003074054247129382960) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 918821190502694940) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231151792) (lf 140752455090226) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457348688) (lf 107763951239216) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624270987) (lf 79168327147536) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 8264979101420431556638) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214667) (lf 9003056017858387312648) (lf 5302214667) (lf 5302214667)) (node (lf 128108474212521) (lf 8707628904894762926116) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697059469) (lf 900825489529700416) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751733905) (lf 954865381221548084) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436448785) (lf 9002803818478277361676) (lf 5436448785) (lf 5436448785)) (node (lf 13724904574675183108148) (lf 7231952432688632627242) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 119309428007061) (lf 918813493921480720) (lf 119309428007061) (lf 119309428007061)) (node (lf 105016045559979) (lf 139651399532616) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 9002776801278559600660) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 9003074055346641010738) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 123151745187868) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 76974940848136) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 104465953177656) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 92369915805724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 123155906297886) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 1153002877862707212) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 8560118002699601379364) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 1144026468625399884) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 13690830900) (lf 64324987412517) (lf 64324987412517)) (node (lf 941365585509941392) (lf 936852085981970444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693417238545760312) (lf 1153051258388316202) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12550627475) (lf 112159850332176) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1004393985495842824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761939) (lf 1153022669609173012) (lf 761939) (lf 761939)) (node (lf 3391773) (lf 1153049060304551992) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869320014209030) (lf 3318163) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716168319113) (lf 954875276826345500) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503794375) (lf 114358336749576) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 17181425726) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961376916589078724614) (lf 13087522846) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819194023) (lf 105564391079976) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 6125057699778824273932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960527) (lf 1153052357497307172) (lf 7449960527) (lf 7449960527))) (node (node (lf 83572884127876) (lf 684626311687372816) (lf 83572884127876) (lf 83572884127876)) (node (lf 1396149972701069334) (lf 112162668904506) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 102762974708232082422267924) (lf 90169483231246) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141304358985975) (lf 882808892869345328) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 105014032031887) (lf 711652307498156056) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 14966734898) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 104464611000356) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 140753327587436) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1138821) (lf 3244331) (lf 1153051259730493502) (lf 1138821)) (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1728700) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 130852890460196) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289417) (lf 13825064988) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259987013) (lf 6125057697579801018376) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 17181474884) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365063) (lf 954870334661230632) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819161231) (lf 8265060171711282511912) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967755) (lf 846766899294666764) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718415) (lf 8707628905994274553894) (lf 17114718415) (lf 17114718415))) (node (node (lf 116558434312324) (lf 774698303697944592) (lf 116558434312324) (lf 116558434312324)) (node (lf 466997) (lf 9371900854828492554298) (lf 466997) (lf 466997)) (node (lf 8117540287063797563540) (lf 17181032462) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204578889967) (lf 140750106263600) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1153052362329145452) (lf 1409359877)) (node (lf 1026915284316102818) (lf 112160387203096) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197744829) (lf 140751649669156) (lf 141300197744829) (lf 141300197744829)) (node (lf 778319) (lf 12617859114) (lf 778319) (lf 778319))) (node (node (lf 7379454317793767399556) (lf 3539321) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12550758539) (lf 7600833264370896437278) (lf 12550758539) (lf 12550758539)) (node (lf 128106595131529) (lf 1153018270757289992) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 6494001601647080685604) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 139646432870435) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 7600977387255553949740) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412361) (lf 8560054939110678544396) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 1153051258119880742) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428896601853558792) (lf 7526983229984559317008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12886417560) (lf 123158187999296) (lf 12886417560) (lf 12886417560)) (node (lf 1728711) (lf 6493992585651732906004) (lf 1728711) (lf 1728711)) (node (lf 3252619) (lf 7010591508201761865778) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 900812289282998300) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 134155385405556) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 134152230699056) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 15944059559947) (lf 13087408144) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460059301) (lf 7822320294045380313118) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 1153052355618258952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108407095464) (lf 846773497975144484) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 114910844559501) (lf 12885426211) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031319405306755432466) (lf 954868679756480564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858317001) (lf 9002812825677532119052) (lf 114912858317001) (lf 114912858317001)) (node (lf 134706416615636) (lf 1062952877561839658) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972878684850667656) (lf 7379562399781945344016) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001394393267) (lf 123158993305676) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288921) (lf 8707655917696434176020) (lf 6510288921) (lf 6510288921)) (node (lf 3375377) (lf 1062952878501363768) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 12482723868) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 7010393326728413020168) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 134152767569976) (lf 1925283) (lf 1925283))) (node (node (lf 112711552868493) (lf 116561319460892) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 900812289283096616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 97865930522636) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1044938478649671716) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 1008922871206674484) (lf 64324987297813) (lf 64324987297813)) (node (lf 942163) (lf 1153025967607234572) (lf 942163) (lf 942163)) (node (lf 17114816755) (lf 8707664940288851722288) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279072873654468628) (lf 123154966773776) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12685099180) (lf 140752454778892) (lf 12685099180) (lf 12685099180)) (node (lf 1007699) (lf 8560226080294565445652) (lf 1007699) (lf 1007699)) (node (lf 3359007) (lf 936853188714823742) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 1153035866970128452) (lf 1138823)) (node (lf 417827) (lf 927825091356950552) (lf 417827) (lf 417827)) (node (lf 17114325179) (lf 13959323728) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 96768163708966) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 15033171996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 8560027915313891016712) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 134154378182736) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124972175) (lf 11544059948) (lf 113810124972175) (lf 113810124972175)) (node (lf 855780697633505422) (lf 8265096200508301541416) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405532717199) (lf 6272640659568023879692) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976881) (lf 9002803832771928522790) (lf 7449976881) (lf 7449976881))) (node (node (lf 1677910023) (lf 900799095143366672) (lf 1677910023) (lf 1677910023)) (node (lf 3825541145) (lf 7527172407557188288576) (lf 3825541145) (lf 3825541145)) (node (lf 778329) (lf 1153051256509267982) (lf 778329) (lf 778329)) (node (lf 9445881521099197104318) (lf 1153029268558086192) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 9371900836136794882072) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 122608164356138) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827023) (lf 129753781469226) (lf 1827023) (lf 1827023))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131685) (lf 900806791724957726) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 1153022668803866632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 9002758795676143108132) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 900827140340645946) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686289) (lf 113261241024556) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412305) (lf 6567833600744187363340) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 7010555475006696325162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 756683905725431824) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1531963) (lf 8265060189303468556360) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 8707601874500905631764) (lf 1826967) (lf 1826967)) (node (lf 3326211) (lf 1153022671622438962) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3539273) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 11543085084) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 140752455188542) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 104465550524466) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559941) (lf 878304192119652376) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812884139) (lf 112160789856286) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947140) (lf 81373255860236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 9002803831672416895012) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638247921714299016) (lf 918844288233209928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133052920774802) (lf 918844280247222324) (lf 133052920774802) (lf 133052920774802)) (node (lf 114912858284177) (lf 7674674273965792755724) (lf 114912858284177) (lf 114912858284177)) (node (lf 139654554599654) (lf 8560172049193664806954) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1946378259) (lf 105562780467216) (lf 1946378259) (lf 1946378259)) (node (lf 102816351084699) (lf 123159127523406) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 846774596413046804) (lf 15101272277) (lf 15101272277)) (node (lf 3375385) (lf 9002866893062316474424) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104984289447) (lf 12885426204) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 78074452492296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 13960183888) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891648401546) (lf 548892) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879669927) (lf 11274715176) (lf 11879669927) (lf 11879669927)) (node (lf 130306960629901) (lf 107761535320076) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233612) (lf 1153025969217847332) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 15944596496389) (lf 1144037461594194016) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825623079) (lf 1144037459110920244) (lf 3825623079) (lf 3825623079)) (node (lf 1990867) (lf 1153035863212032012) (lf 1990867) (lf 1990867)) (node (lf 16846250171) (lf 7010591507102250238000) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 837753097467166744) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 122608164175892) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 1153055654958497812) (lf 1007643) (lf 1007643)) (node (lf 3490079) (lf 140750240579646) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1153055658179723332) (lf 1204363)) (node (lf 1466531) (lf 8264979098121896673304) (lf 1466531) (lf 1466531)) (node (lf 35738356228145) (lf 2097235) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 114360350015526) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187435657) (lf 3195253) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994736881380184383522) (lf 7084306415907579953182) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527527676485877768) (lf 8560036922513145774088) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 134155988795496) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 116559171977268) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731336846) (lf 139649252048936) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297806) (lf 8707610877302113878028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726417) (lf 8560118003799113007142) (lf 7315726417) (lf 7315726417))) (node (node (lf 10268893331) (lf 9663905808) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 109964048269376) (lf 4362543157) (lf 4362543157)) (node (lf 679959) (lf 101165002326036) (lf 679959) (lf 679959)) (node (lf 17249059040) (lf 8707908134668730171440) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 1035920284480454790) (lf 774706000279355420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 869299194305118384) (lf 1044957720908464176) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517712) (lf 101166881374256) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 10603626526) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 140750105935880) (lf 1663051) (lf 1663051)) (node (lf 860201) (lf 6789167521225479897124) (lf 860201) (lf 860201))) (node (node (lf 10035389090457605734408) (lf 12483584058) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766697) (lf 139649520484396) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388905489) (lf 7231916387398939181068) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564565) (lf 1153018273038991402) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094462601) (lf 7600833256674315042832) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957909034) (lf 116561655005256) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076798002143725928598) (lf 6789167512429386874900) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227913) (lf 1153025970157371442) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 109955995041820) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 140753462091886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 134152364916786) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 8265096195010743402526) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 6789068428839538032652) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 8707664933691781955620) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 954875284275494988) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 1144024264971190324) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556881) (lf 9002839847275296391180) (lf 123709085556881) (lf 123709085556881)) (node (lf 206715971371064) (lf 8707908131370195288106) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 10671579283) (lf 109960827043856) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 139652204838996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 846777894947979284) (lf 15101272217) (lf 15101272217)) (node (lf 3490073) (lf 8560226100085774745656) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222821) (lf 1008916274136809500) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302198343) (lf 96766150443016) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 16376103028) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789811215) (lf 878304192522305566) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468647) (lf 102265856147496) (lf 16040468647) (lf 16040468647)) (node (lf 8707854109071898132620) (lf 130851279847436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1153049058962374692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396149973103820822) (lf 7822320309438543102010) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 102762974726248130400632900) (lf 1153051256375050252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1720444884831944766) (lf 9002839867066505691184) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 10551960982613777367054) (lf 954846689523630104) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 14966669354) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 97867541135396) (lf 2056413) (lf 2056413)) (node (lf 3309861) (lf 1099005865044639848) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1153052360450097232) (lf 1597587)) (node (lf 95119098552453) (lf 105563317338136) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047669808) (lf 122608164306980) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 17181229094) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550774955) (lf 8264898036627138740254) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147913) (lf 6789194527430081380360) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 17181802604) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 426019) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477613) (lf 7822257251347178405932) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 6789167508031340363788) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385142991847472) (lf 140750106181670) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10671546503) (lf 711647909451644944) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 112163071557696) (lf 4362543129) (lf 4362543129)) (node (lf 1827033) (lf 130851816718356) (lf 1827033) (lf 1827033)) (node (lf 141304291655872) (lf 1153051258790969392) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1008893184392282140) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119024) (lf 140752455139384) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457315920) (lf 114361021104176) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476885643) (lf 79169333919760) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416781) (lf 102265185058846) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 1153049057083326472) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542600) (lf 9002776810074652622884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316511015049) (lf 900825483422752832) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 1008908577555300404) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510223433) (lf 1153018271025725452) (lf 6510223433) (lf 6510223433)) (node (lf 134706416615636) (lf 8560118005998136262698) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 119309428007049) (lf 1008885487811067920) (lf 119309428007049) (lf 119309428007049)) (node (lf 105016045559963) (lf 8265069198701746569292) (lf 105016045559963) (lf 105016045559963)) (node (lf 729173) (lf 1153014973027663892) (lf 729173) (lf 729173)) (node (lf 3244301) (lf 1153051258925187122) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 426012) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713432342661) (lf 6124949611188743929864) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 107764488110136) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 13086654492) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 9371954882630858309662) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 90169349013516) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 8707691955289546227748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 1008919579315667022) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 1144026463994478644) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322190992) (lf 1044938477039058956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 1153055656434892842) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 8265069165716397735952) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187757) (lf 1004399483054063624) (lf 106115557187757) (lf 106115557187757)) (node (lf 761931) (lf 1098981673104474132) (lf 761931) (lf 761931)) (node (lf 3440925) (lf 9003074058645175894072) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605869320014209028) (lf 3375457) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160357) (lf 1008918473160097820) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512007) (lf 127552476479496) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 114362363281476) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961593097067773902854) (lf 92369915904040) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11476983951) (lf 7527172394363048755240) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 6272631652368769122316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927759) (lf 1153055656032239652) (lf 7449927759) (lf 7449927759))) (node (node (lf 954846693886673028) (lf 7526956208386795044880) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1515577) (lf 7822347331036307374138) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 93468018163726) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304358985967) (lf 936852088397889584) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 999886538786652302) (lf 7526983234382605828120) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 12348710968) (lf 8523341855) (lf 8523341855)) (node (lf 1826971) (lf 107763145932836) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 140753864458356) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p30884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41161c39044a3630e3488451af8b8a185431d51958c52465289fc6250ec60fec89f51ad87da104c73551ab864e38da8d4c3ed0835469e319876b0822468c2da87a10f1945661c683f50c52171430a9158a34b18cc0ed8403021a080a8d1c6330822411a8d0c5c9233f1ad43ad46378b8614fc31b519d8ade18328cdd033004146660b881e6a32f101c21d519587f61dda8c9c68b044d463e319918ea323170c2a08638a31f100c823518d822241a2894c6152251436e2b590daa31744a40c6888903e61fc641b87f0a313187c2ab86449037228440d51878c2a171c89491858356460e44187d391421f4a89dc8b1227546063b191268fcf20ac41988b1110e1f9c44281f30bc618ea883d10703e5449e1fa91272259440e88188aea2ff20ac20c517d8c661034823517b8c6645e620690fca2ef18c420582010c161e328a0d1410fcd45d63b487670cdd45ce01f817d22e3005c078516f8ade1d9c397516d91621f9c824516b8c621dac2088792a2d3043c28a45898ad618842c451678ad616222c2c45d0b09459634286f0a2c703140f45161818a052a8afc56b0b0945764438884a1cf1b34873515b82be0d2a8acd1370c75455e0c881aaa2ab074c0f3515383ce454688787d0a20307340c6910103e5029e82b81aa814b029400280a6a29f1f9c458882b0839453634f86850d85452e38187050cdd45260b988678aca219a8a3c3811cb545161a18fb0a2870d0c7265141916221fa89dc629227544fe31d913d90fe22c489dc8af0eed44e60ec810103fd07261a181c8a23317042b29118903f20dc40f5137883644d64428887106544ce43f9131916222ba897c8b1115e44aa896c62907ea1dda88ec177223944ae31483ff0eed44a62e3863aa24f22bc458882b08354496315819506860fe41dc8823115a1fa40f951238c560fbc0ea81f2a243220481e486590ca447e4568848a23b186488dc5650b7615ec83c903ca23315ec0d5911790ca22b43e85115881e1e32433c57b10ce2284889c7df03cd1fbe44387eea2230d0c725510f915a1f72886c7572217221444388a4a2130fcc8249107883644163f39103916220aa880c1e721ff1f9c45887daa1fb0664823509d8c5a427287dc1d90401086e01a821aa1f3188422e8586a1ef0e7c2e681ae898b131483150f580a2424c09387fb80f21fec45487b28d5b1ab435585b680cf084c356806686a3198c333816306a143ce27780f0a1e300fc07850ef914a43b644387d6a1d70a7c1f450e98d26160c3a450e78d0a1bca872c13b01d103ce36980b505a20aaa05fc0bf0c1903be077800701e5438e34286a504de1b02870c6930e81437e36590dd815e0a6286dc61d0b11436622184cd08b5435e40787f2a1ab085c394834e907f21f441f50d3a1661fca868c0f1219f1374277860ca19b057c865c03f02f91ba636486e8a19311fc01050c7888615d422c502f842e40ba862c15f0309430e2e885b6a18308e485fc6850d81019e0338236a17b077c0ee8020a17722c444d4511900e144484d47a38f46000a85cc1dd07ad1e963d28002a0631a44378468188861a042ba845a8fb3084481844e989d2136c30647b18f621f62239c44708e542de03385b6a16b084402082db0449200e40188a91071202e455880aa16722a43fd47ff8422012434b822a8f4f1a7c36045118f4e1ffa031c44900c614443538482a1631b2414b50af8dde42b636786d10c1942ae3948740a15302b41588294a14f08443948695045a00241a74811915620123d5c7ab10211ef640787bca14b111c024869708dd20f63c2879e901f22a440144fb8ffa22ac40744f589f617d427a47c190fa1f023dfc7bf113220f2851c72906a1428610880490d2e08a23fac8990fe9427e36e80c10555223640188a91119427630e85cf0c891be617086f58dea194c37c509b841a0154118509991621f9a84bc6890d7d42562cd87eb114221ca80cc5350d6a4062849c0510d3a08c2848c29105161a2c35f508f8d0e1cfa846c75b083e422e44f88a1105d2a6635a86b715314226451884d91262132843c62d0baa156432246c78d6a2aba362c6c70ca21b12842c62d0ad6173c2db4c8f848e08ec64750838c5a152425f8514a10318bc83242c5816a0b14074471ba1021c7438d8fdaa1033dcc38b8f74a0ff0f6c83ec76f0eda19ba36bd051040e12d60ec8020895f12d42d084ae8dab1b5c36a860ca0f717640e35079910241de4568864a0eb079443388a10fbd41ce30a81e50c7241c63ee88ad110141be25c84d0a0db37fc13b8e3ca0d7337c13b8ce4a0d318bc23d84bf0a8e1452195c29f06560c52833c62d0a9a419623d8518a0c711ec316854d0a2941863b5878ea0bf187456c505d8c5a154c30f8642a0b70c141ec50599926327c1258ca4a0af1f9c45887cea0ab1ddc829c7ef110e22e20e4c1d3077107060e485a503810f561e480bf05550f4e1ea860b07a541460ce81d7040d413e34386bea09b0e5c20d504b864e14f40698132a09318ac0e6903ea08f076c100504586860dda821c34306d541062e683930ead40fe1f9903a8bb7070c0e280950749163e2b2858f0bb615ea81ec6250b76184431d503b832a07ca81cc6130a76134281bc6130c4a14ec81ac5c70c6d40ce05980b70c1940c6022822ca05f057c1a7502d8412086a815c03f01d5) (ReplayFast.packedGroup 6 0x1622858c039007a161a854c61d0c85424e3139258a0e7174c9284c8f872a48b2433c61910cd22c631291868fcf18943f348ad8c564402455c61922911b5e31986d69153189483948a18c22446a44fc38d24012266312919084371a0c10d48978c4a46ba449c20b21b9222e33e90d8910f0b84879487d848a323a43dc24d212521e610690a890ef083485841f58c5607d231fc6250c7d0d1e10783468463082c1184299841a0a6214ac20d05290a6e106829a852f083414b429d841a0a7222bc44308ad1166221845888ab110c22a445b8886116a2bec5650af913fe31384fe8af715942bd45778aca15da31ec6250c791dde314877683f318ac0fc41f18c5607c20fbc62b03ed1dd631487748ef718a43bd45058c4e1412281c6270a0513f631384fc8a03189c280421d84120872422c88710891f8e44387e28f6f22643db47a591561e9243ac8ab112d20ee455883a90af224c42b47cb91261f2a438c8a110e121ce450889e90a722b44394829915a214a409c8ad102517c645885f0904322c441047af90521eba420c82910811f1643e87c48f7321f43dc4479915211e23d1c8a90f45193e445864e8be321e42f8487390f617c22cdc8750b3521c6439859a908b21dc2cd484390e2166a23cc84308f11ebe422847880071ebc00147a98f52000a8f8c76303aa47c231bc6250c6d49a63438740a4cf06540f9c62b03e549962e386398c4a18e2931c01706a549863948161069d16162e886210b09497e0cc82008ef318a43bc503f8c5640fa8c4c62d231148ee2ec923aa1f718cc87d515b842e456a340c0330d01437e10690dea147085c85150618c624182116c211045908ae108822a88d7111c2354471888e11c2397c56f0e5d0f5610a83d482cb15c40b242278422089a114c211045108961088224846f084c11b46498c5a1922323c62d0c8d191631686448c8718b4321458d8ad616322c3c56b0b0d162e2b5858a898f112c263446d888e11b2237c44708dd145631785148c9718b432544838892120a155c2150555145e31785168a2718bc28945198c5e146228dc62f0a351e4e31887928f1718c43c5478f8c621e3a1a9c21706a50d3e10b834e8697085c1a5434d842e0d32102c633040907fe31981fe840318cc10042038c66080a3c6c6310f191e463188790a4971754925516f8e9645ba079c21501e5427e10a909ea0bb175482e50518c66414292ec1970385496e0889082840f18cc103525983e217b427f525788f6153c25950358b8e18940d79183206949562aa84aca4a719743605251838a071c0bc91d4a27318cc89c4c398aea30e2925c62d249521664438858a23f447c429524f839a079a88ac6310ed64452926c865092544a63129128820304040838020a497187c2a98644a493171435b92330c77189431d52478b9a0e8403a86bb0faf1f5c0d752458c3e15242785243913a1d4a920c5cd0eb548fe315818d03e548f630c817322a9464e1089192a207059c8b350bba206106242dd0bb10b5212e2a584f0906f228442547e59112455441b87e4a477066404b81c2a473073481d52378eb644ec44d48af8f9e22c445791958ec6465289ec629227a18da91ac76307f607228fdc0d319e122168fd8884a2d318cc23d854f22d148ce4428887114a486a832c63320c948c60728020a45f171430a913ea0cb047483245798aca15e2916c171240f481c210511982e2186439d9118a2db0fcc8b6917ea3c318ac8f0508d87e64232915d10f10591f5e8fd87d6a45311dc24b51eb8c3647aa913c17703cd219e0bb88668f5b000c43e87aca44b18540e6918b8c56462a911c18d0355488631591af22da21fa90fc071035d40ee31583ff20751f7644088ad0fba07a290ec6bb24370e443ad52198bb2025c0aa8153016203c4021803f095a485e2d981c2a42b21343ea51fd8eb6227c45091fca427044483151ff8eb61c048ff88a290d7221c43552118c5a175c32347cd906e1f32907c7cf241b22c442d41b1806e03a20d3c1b10b26069a8bcc62d22f1482e2f785e103cd48261af81e6a40f06ac3e9882ea40b15942df81770e7618642bd45858ad61612901c0d30a4a04ca87cc56b21f148061fa841aa26b18948d79135209947fe38f8891912622428e1c625238547f64178420a1fb104431890fca3f7221c452875aa3730e2420d50478c66411a82cc5c123710986786826120b147e64428887106610828e1d1c3235d47de1c886b70eb547d60b981e6a20f18ac883510587de063420d9105224547ce8a881aaa3e30ff4405c6291015479e2e691e6a3df475c3ab51ed8d6a125a8ccc1d3233147ae06981e4a3d312fc306510d8b8a40f439d910ca3cf06ac8778756a0ab05dc30c873b10cd202e82a81f2900b20144058328a3cb174c0e251e38bee17e41eb51e183e6477e882841ea3bb440c20e51db82ce079a8ecc09720f5475e83b889ca3ab02240408020a3a71cec3ab51d1881210da40cc37707722064411c8ad1045205e45888169f4f0d0c7d347038e0647128e7c3f9081239f28e6c757239742ec40b51c9a262226a8e3c47710df22c4437859aa38b1d2c3a6866ea38744d420f512b8bde44aa41ac8371069470645b885f9126217a81cd0390bda07a28dfc073035d46f641791bb864e10828dcc173035546de07791b581a633ea8d9c0d319e9)) (q (ReplayFast.packedGroup 6 0x2da2243c11d0405044e3ca842b074622bc1bf83a316e218a42df856516822854492892114be064430c817324de366c3e787d10f620ffc4379077114e2adc23a85790eb6076c8c7844d090e1abc10185a5033e06745aa811326ca0082457c8af14bd15de8f78576a77306549dc53c3898e18329e0c34307f23ec29dfc7ef10394ef640e87ef24cd4eee1d18180a7730fe482253b7881210f29dac7690f25410e8108fb906ba3bd240ac81520854d3e9a793b7276a3cb29dbc2af057634829dac2b51a654d3e763934f1d714ece15782bd1e8d4ec615b8f82a69f0ac46834a2b855e0aec695486d808a1d6634a822c8913171451541ad8aca1224431886d20ee21bc3d8889d035a122c3ac40a7831a029c91f458f808e11ca2bec073206912262b2858f0afa12240d687cf0f6221bc453934e89131224248886f11361d629d7c5e10c7528ae2df85cd145512a6254849d0b6d1a8e35186a10b6d4eb610682af04354e4e9c98e76a6eb4dd431c42df8d220b7a40fc81f10d90b7e16f822ca757184493c53a9832241128c2d185206d4e9e56c83ff17ad4e962158e78a74716fc9d0c617273f1cec93c539d889e15e29cdc73b13814e663ab9397a21618e29cac72b205d4e4e726835d1bf54e462f185e110154e3e200938d853e0f629c5c29f05c54e2619b82eca70f10c43235385903e22ea435c19123cd20564358814a7070fec82253818e7628b2457ca1516e222bc9374ccb999631bc0958d80a6ff151431e537d8c2a1714987524f8c2a493a3f3c3f3032a1f9c20d5337a66e18ea9bdc7d3251d4de60b888b0a6ef074c0f4535782e24d5a0d4d15303514dd689d887ea6e7074c82a5121a0f248120c3d10f224106060c3800903014dc60b988b0a6df0474834536d832222c29afc61926be40f282bd05725c54dae0e681730c32454c9375369a0ae48e29b3c17126cd4d1e9a387daa6cf0e144585365812612c2063c0d3018e115c001c84100054d8e02080e8a6c302ec01052d3a5a640f2818c6d320614d7e440910f249d4d762fa8642a6b70e6c8865359845e0a429abc3850355487e1d0921ea6731cc499c5355a25621fa9a9c8170f9d4d46225860ca69f121c3ac534da68618ea9a5c6110c71414e8298778a69310243838790a68f426497153458b6a081a9a1c3f903aa21fc84c9266a683207440d87ef207722d481d533f8d224cf6020822c8f5f1ebc001533ba66e40f299cc87320814cde8859040a66b10243c6464f8c9e20fc22b533386622b8a970c0f725c21402998c0f703e14cbe0028236a65b09447bc532b83224a9a3fcc8410ff13e3e7c785751b954ca635a85c90c5212e423b870109fa217442f9307116e179c3ba45978b9211dc31381cd01ee140c42e8861260e1fc42cb81f0a64f07340f95325890616da991c19523e1490e9218576a60f21cc41b88710eb6125c0c4837f260d4c862bd9243a0ee490a422c84511494c7e3ed931da1324834973d2e703e1046e240811b2105480e901870f09a54c6e343904f263319743a05317832a07c298ac4c309f14c4e3f888a6a623493c987d0710c754c363938740a61702c407453098ed61e4a983c06b038d144e23d8512a60b0e1c3ab53038b4616d40e15301808611b297fc5b503894bf623b919090d321a42bd52fb8226045c01052f98ea2399297bc88310e61d4a97ac23300d145068a08638a5e702540e052f1812a071a977c503024e1c7a976c69708e54bae2da81c6a5d306640e352e78b3213fa972c52123214b8e1fc81d524cd4b862f681f0a5bf11ec2af52dd895a11342bc52db8df61e4a96cc05b05194b5e039928ea5ab16c428d52d391061f4c937c19124dd4b4622684d0a59f217c45b877888df010c23752cd8e5a40ba965c4fd23821dd2964d0b105254b1e2da8200a58b11dc07b9093106e125a961c44d02ce161a960c0f5040d213e03985cb08ee1ad424b884f0f624a3a95fc057013d4af604f92bb802205f295cc413256f1dac3c652b590be1fb2959c7010ee94a8603992a0a563186c2e681910726479c0d587310fa2457c8878829089a0794957c5ed09a14ab601f80e8a55713f4954c5eb0ee944ae84c9131207744ac81d52a787361cec0ba91e6a153173c85452a58aca12cc2578475089a210c83b8576a54701cc2e592a18d6a43be94790ef25294a7e0ed8206a53b005c0be529b806e13ca432c8650aed424e3f5885d21254a66007809ea52f1d8c3bb51038e62440a287c6d50a1e131a94ac3930eb54a4e23a8502a523130c279528f83220e4c0d7528d807a11b2945c68d0de1131605880f0820b041426252898222054a943c18d039a07c2942c6150c76073443f909903e143fe87f81f090d341dc440863a90af113c2bc84cf10ae21a2939c6110e7649ca926c617089e49342bc511f8926447c2675283872606aa8f6c47723d94a060ce8020a4ff182428d527d8666052a93dc69308dd1d2625f85128e871d2432a8742a4f347bc2bd52778bda13fa93ac679205949ce31c90790af543ce30d817320b2113c87952718f5a193a937c39320b149b6344846ea4d71c2c27e5259872649064399240a4a31b64155522d8092480634b822ca35f442c31f5191897213f28c3c61524c9452690684fca237011c2375101897e1452879d1170af1437638084fc88d71a2423550d982ce) (ReplayFast.packedGroup 6 0x22c40b388750b4a459c2fc85890b8e44a444187d3035e014c493842b0406010c2188cea8087010c3b0492799f603bc021833701d6392405881271b0d21d61bf811310aa2db42e3912911061f4c0c881af00e6120439888b102ce1a6c8b385f927fa08023b0c0b101d51a6e2e88b54897b034c30a87310b16113481c44798b8e1504039863f23064a3a222c21304220a3a066c0450b19014e26a8ab700a621545b681130746102c9f893d30b4a11e410784450199122e02280490b0d11e6029840b0bf24f5a222c00d2819083e32c800b0cd605f43a09166819b4fc4080817d088e237c2c687310901014e19e885516da171c26a811306fe08e4066844500a64a3c3e988832252083a222c191256222c43e9820f841e28e2029c1210ae6014c52f420f916a46548d28a5280a7009c0c885c70c4a0dfc30a8481225205a443f88811106205c8988873041e1d6c33a892710e2111434d8053091601e43d987b508f21e8c43a81d1097a214c3b0873c924f179c3ba871317f103360c8885516da171c26a862502260dfc11c8ab9125a24a45308615090222c489481690e62059c0b78881110620a443987d30eb606bc0668871182e10aca0b40cd80d61abc493892b024211d4029848b16ae01e42e890f924ae1ecc2c584b316be2d943d1844d0a3a0334837470387d61bec83044d590aa2db41d18a1509aa044c1bf90f516e2248449281950b8a46bc5aa85d121f250d431d887f1106426443987d322064b8c82092b10bee2d043988167080a41842c5878d08c21c0a87ac1950b8a0ffc9c88b3ba6aa18ea26ac435086210ac42a8b6d0b8a044c1bf8239032a50148d78e39285a50cc2e890f9286a18ec43f88811106205c41488730fa6440c8209295256206bc398871d0e32059c013806b0b16113459d84d5099e031409585ed03e203d40a589c09677065410792e3167629648f181cd068207c487a8378a86b184c5ae5433a35e2d52881c8730fa6440a8d7c5c50a7e46bc8cf50f98ba2161487c873102ce21aa107c20b041e0de2a18c80f052d50be5ae86e7163550b62e287eb213221cc43f875b0e3a18faa15c5e509f9245610b821507a62452a14c7ed10be1fac3159428a42b173435a8073035e485424c542981ee11dc43885e509fd509e3839060a56317340d5485590aa297a881c5cd22064102950c8732341215608985cf0c3a191c3ca909d06fe21545b889c1210e46242a88b5516ba2d8c86e885b90b64682881d1030355215608985cf0c3a427428e83a3142a17349508b55249615345ae8b6301a6186c25c92b102ce161c8b3844d0e621344820887310a91a4e2e7861d283e1ca48178692a84b1ca4a10c68d0e814e3e08985cf0c3a191c2159387074650840ee829f271e0f4c25a876d0d26507aa10d42127c550768af941d22cd50862e7861d2841508e1a6872d0e561e32a10d0d5283d1a4e3a086930b0d507e8b3915f02be5076023817ca83717dc2fc83d8a8330a7c172505387fe414c91c51c98eae47243ba5417a81a040259fd323167d50562b094110abd504e28c85170b66182410354118ba243e2a06c33d080e04349e98203281a16942fc940f807e010c2c34101a7e20402966c85f0b3512d61ec92cd07a50406080819fa7e20814101819f096950369f893d3021a067c101814b03b2022c0105407a38a1e4240fc10302120082041c08b0106008216fc04105bd044e40f8113280e2db2a05d17528131e34381878e8afb15042be5407903e0dfca039409103e2da2a04c19126e2297aa03c81f280b0e8c50a5403880610f2a00c1db04054ffe2d285b309611206820910b2251042e240810b0a2949e6004834e903f207c93c837f22191ebe34d87aea7fb108c9d253fb9c9a36641ad8dfaa7f306549c1d195270a4e0a9fbc34d068639629fad19515b549e693c8a8aa7e739342188e58a7e3075c0ce820090d3184443453db8ff2115a40ec3f9032a4ee40ea881d0fde07e29ddc40304052a260ce918e903f49e408983a313f249e4089932b1511033e902881f2771031e06780c6a4f34eec1d1927908624f6c3a193811ced4fbe0c891f2902b48140bb8814a78f0d0c50c527987464eec93c93c714594fb60c89378a3e705c430a91f323314fae25c8500a7d31cec6ef51e78e62479a9f3c5bf20a94f969dc93bfa77e4b8a9f1c29f07a54f86303878ea7bf1c043bc53dd83ba0d3a9edc1711b314f660b98d98a5031cb41a7526b833e4a0286ec535097211dc86e48578a6a12e49358856a7af043410151ef8c3e47ba9eac1730b824e7e0e680a6a46b05dc30c873b17e106b691a882311664652089c1ad0746044c516527982ee18642df837f273d2fc62df927882272fc408981770c3216fc1d181ad27020dfc93c4a238b7e172451153cd880210f29e4c79527992fc61d189fb035b4f249dd811306fe1d0c545873b02ea2fc42e692790c2e2a040c8924b035a29e29e4c113279210c40b893bb1b314f4e20393d1821a08129e6d3cd0c8e45de2d185a522ed2116422875aa7934f2408953cf8baa156425953cd8bf217dc20592c72797102c3c653c9a7764f1e0b88da2a6f717349bd5365880e0812089cb6902264eec1d18a5f26ca28529e2c5d50ab2192a9b2c1731b454b5e1ef938ea3df155c3244d9b81a6186c0f448af8b9a4b5a089d3bb0226))) (q (q (ReplayFast.packedGroup 6 0x47349dc549d91f623f4010549b8336021c0e145778b92185c227873b0aed52662069400a92f1d8c38092caa92b0c7c20c54938baa153432253a18b9a05d49d052db88ee12e42b28617089e124c423920d0be213f43af92daa923081410185a50bf21912a47c5a10c89146608887070a311d768b393170e6211343ae9089092552362a886450b42169428a860903fd522e30b939ca89f198410982150cce1c241884c938c2a2cea38dc71b19254eae2e293aaa24b0754892535783224d5a90fc5cd243d467e2e1919ea1df173487752738b8a49caa1fc149289d505e296943e833b06740ff53b1855e4ec294ac5cd25294a3e2e6928e9b53187ca0b42c9816a0b22511c03b1b51086e2e68a228413082410d488b805e222aa44c199231d4c5e2e79316a90f1d8c1f88776a18705dc9af450f8ad6430a05ec60d017a143a24dc05d0936120aa42c1db03fd520e0cc81c722724752a40c54f28bd51fe0aa814b0222156aa36c4470892197c32b85d128d951f619a8440a8f7244c373895aa8ef51dc49254798cbe195c36054778e76259aa3ac0950d854916223844b248951ce2e7861d22bd51c622584490aa2044428a546f888e112432f86570baa1564a36c4ab095a0264360546b881210faa34c55528bd516622386690cae174c6d8c74122bd321e5578ddb06aa36c243ecc8728b221f47568251192d519e22384490bb212c2a32d3ff20f5518ea308f41057a3caaa30c2af056e3dd2a2fc4470892517604b85d90959516e6988d530566347aa2ccc87194a3b2c11f8f0ca8ab09eca2a5355a30e41c48cc4dcd82ea37328e5cd9506ba36424b4d1cb277125764ae8955089e25a2926c39f2561215e23b861b0b96113c0b98579249a218c9068856a62f18742c343b781a2034c55243b5876e17bc1da48ab8b8222aa912c3f92449462e07b9316988f21fc84c931698674d5431e4c2f8bc217bc8c54c1f9866307c6174c41880203ca5f7c005001e03b243dcbef188e15d4620420b841621eaa2bc215055619940104c1f855e307a621cc4318660af460f4bf797e62fec1578bf6a8ab1a2c020822898272fcc60982bd17f530c661882b517cd514e391834697bf1a2c140803b045109d613a8bdea8a31ee43fb46f38cb61bcaa27c287067d51362ff85fd271930de5208a8f21ea2a4a615d44d061d3076354823698371a9411b4bdf8d4a2f7602d82368faf06343eb4bdb97b630ac5ef823f18392f6e5ee823b048a2f6a5eecbdd04a2306a616c0390141308e61b8c231836094c6164c23848e08ec6114c37983a30dc1208c2a9727170c5c94299815e0a62a26c6a90e1150c636494310fe5512e375866ea893073430a81e4a69716ec9a5502d8f6e20323dfc057023d0df60ca83ff26820df206dc02f08ae1efc06d4029805240b2a23c02d20594f5e20393d6a88b175c8c45443866a10daa20c36106ae3b0a76bd44106c20d5c76b54419dbe0d6c7d44bad8a722eb2a1fc5230a522eba5d6c52d0a7e2eb2967c6cd0ddd3f666d18e0b06c239a20d9c059036650ea253c4a70d1200f423840b982ba02e40104fd78b8618fa769c52d0e021dd445b88b910be457427e85910c713a6e38092cf21b93a562e9808902f6070a722cd331d8e0b047c14c939fb23dc438c8fd699133a6c72287191d290b26164804101e12c0635b8b00948f1adc5234ae78d6a2b9a643cc8904a6091c12f8c869913322412c8241192532267698c889e8b3d1477382af1f0150f67738d5f05763e02a1dc0390145394e6fb8e110482394aa02d43b280a348415b8d06a80b0ae4a02543b9ac23ba415a8f46a8730014008817e92bf09041238ec692a3006c00680f0929f254429f8539129d25464a8852912bd50de3e68888a86b034c09b542d866a10f2a0bc5490c85503634a8226a80b0b0475c53fd808208929f7c11307514e5e02183a8a72345040f85257a0664ab28f9cf6b1ef20d641ab83551f46372c4368ed09df3074c4334ebf9d7e3be41598ecea34b0d746f751839da2343415f8efaa0730d547054f4b9e963e2c15782b305623bbc80382df1acd3eb69cb875a9db3023c04280209da7093475348858b8a1adc442863a9d6b39741aa8dfc9b5309e41124d039ed63b6c15e8fbe982f305c68182b7056a3512681ced70572340a60bcf391d6a0b0468e4bf98b8e47ca5afcb5f17f23d9c1578ed697f30acc15b8ec296cb005c0c24b5f9e723ca415e8eb496af17149f74b19a066503c0744ab9a2be0612557caaf15723b641b28da895730d8c1b08dd2955f3eb46e683671da5294e5298d03055e34ba530d4231cb1294e15a82b11d8524b668e8f2905763ad2495c691044d24a601f8184924f186c06b81ea83db18742e7864683c7078c2f181ec8d431a843a7487583b60f4c178820290ab011c01040438746010c50a47618b8a18ea021c04314bd1a6e309863889ab102c08040538c2614e431c404380a6010c4e044bd81de33ea021c85516da171c1bf912911061f4c0c881af00e622c40b384d50226120439884bd00861a6c2c544bd8902171c89488830fa606440d780731162059c4408829221e2abc2e890f9097a2ac2021c85516da1204398837f032222c40b385c72252220c3e981af022621d42d2858900860344069812b16320cdc72484311c71010e42a8b6d09021cc4089837f0322) (ReplayFast.packedGroup 6 0x427428e85570a92550c4c08a252aee28a2abac39708d655d2abccbc510ce2a02abbc0f70b920fcc0ca942903ed55d6aa18a26aadf0a9c1ee51bda54246f2870c58721c2459aab5c38d08414c7e7248c8504a2382a98ec0f709724c7c0f452ed853e0b9a235c7e708d64bb45b6909d14be187498e8b552a930e3482492a10fd54c7628e81cd210e15344e08b6301a60c9c25c80f702664c743e352eda5da46c4235861d213a06541f98397083620ac417909910e607dc8d08a79210e15344cb80f7150d4bb68d88a8ea49b148c543481ba362297a235c7e725da206c264924d039a219c5b68b55089e14d435a914908d655bc1c683f3032a5522433c5bf0e76219a926ca7914be15de1cb85769037206cab58a2d16d22a2c0c68171039a186c8a9924caad7206c0c08617082a55ac52f8b6d142a05cc0e6839f031a49346cb87cf0fa20eb484c910f03e247ac0f280f5138203142ac8099029955ae2df93a10e76219c4fd481b90364bb68d88a8a903716fc2b285d9099218acab5873b14be07341c683f3032a41248f087eb063621cc40d88710eb60dec23a86af045e091c577809b051e4bb42584867839a219aab9c73b16c51f9e2e2838d0fcd42362e486b52119477e1f9819501ee477a580c6b516012be635b86b515f155c61c88af8aadf1cec2df85650c5627041c681950ab215445aa8b630d6a11dc42251498c2e113c35a9148aadb0e1c5a5556b87e60e342df8757114e20d420d5569aad22db289dc1952275490e439903aa29317249214fb7902e452223dc47b0a9e47fa6f2cfb71bca0d6c77755698e762f4a8a4c89b229154a62df9242904707541fe87632a521ddc45988b5104621cc3a983590771559e1cb9180aacb1b9c67a55638baa153432146dd8dba131aab0c52520dd557e35a9294aabb1b9c4dc555b8e86399a86dc5cf21b5432622490c8a73b185c9ce9077113a4682aacc167262d555e2e7940f2a21555606a8d76aaa70e9c7344e7f864e275a269c53d01aa1b9c269446b9cfe11ac74452b58c564ad22cac59510a54ad625c80f70a4a4ad40f8859510a61fa2aa8c5512139553e1578eecaa9b1e640f6554b871a1d5aaa4c32723c1441e34286bea1ef0e340ca91068ff712e44324723905e0d1e1cf88730fa6206c94a9041249a43dc1bb837b0e4605641a344fb841601443fd4347868e13ec105554787d64f8aaa2c7a10f19550e1f9818d0356106a1edd02f07b506ae2e6882b105e205c43987d306ee41041af81aaa103153c84045f1897248342f885952321550632c866b0e8154fe020921ea633194498c553d8cae19a43a0553b8d5a08daa7bc65129ed52ae32f86690e9e52aaa9cc6570cbe1afaa9bd42f1d2554d632c86610d8154ce328858eaa631964330821304221afc146552f8946128414992ed80924bb2a96c6b72a5154ae18e8f9aaa531d8c1fe9236aa4f0c7472155258ca6196c3605341808a08aa91fd34107fe0dda3ebd099226248fa038c0710fad548e2a79288aa430114a6d551f88121e5aa8ec15f06a5546e3628fccaa3321b4a8bd0a528e5545639287410ca21d3aa89d26d263651caa88c5cf21b649ec98b550f8dce0c8406a8d3a8a1f11fc287550da13e1832a85c6d305555426108821505c5541e1fc83ff1715530e3ca84052986191a877c0710d6e43baa82c441086e10143cb4ae78d6e2b9a936c4a124d92796589832513c9540e0af83d6aa031a14a7b90be8da31a3c36886eea9ff1a4411554fd8dea3a7aa7dc6d30ddd53e634393190d8153de32d86eea9eb194c3318740a9e7537ca1054f18e4e1dc4329930ca98f1e54a6354ef9cca53b66ce81a5190153ae4df832515d93e5e18e8f96a9d30d546e854e79d4239243898e989fc73de47f187131fb953962cf860ca9c718c484f80b50c1a1da415554e18d1a1a3c2c654df8caa198c37754dd865a10daa6dc691045944be1ff912ea9b3044484054d78222054290fc695045540ee3f5903aa0af415c90f54d5853e0c52a69c29f0621534634b933ca99f101483052d9a5b20a4aa66d3811429532e1578e0aa5b34b6404f54c987fa4a5aa63c4090875531620292b68873101421c518583224612435c39310d54b7e25892df095d530e2d192b6a9831a543a054bf8a2e146c23d8562a76b4b3c9da86eea97b0cb421c53a187364e828e6c387239952ee85881c2a97306348f851dfa3be07da95ac4b901ee07c495a84fea96f0c8c18f8ae2a25f06440d580a70f9e17bc897513b87ee107c8f0882b0bde44ea91fc7770bde48fa85dc3f12176521aa5ac5cd073e1d6a3ebc5cd0fad52ce1c38576a96312e423b9496a95f2d2c39d8ba4a95b0aac329822ca95711242b685b681bf037c0718020a4bb174c0bc925ca95342fc34286f2a94f168c2da85daa94b16742d581c29d7f3afca5282bd055e3d6aa52cf9d056e3cd27c6cd3d0aea334a798cf31057e0ac47a84f319f1a0ae479854a3832e059297fc5a325fd52860cd8068a5eb042423f92f4a42f168490b5467812e51e4a3351ff896612b43448472a22b1e8488a51d38bb2070c0e2809b074945262df91d293bf14f429c852313bd291e4598823077121962b2861710a5164635a8a4680ff1c048ff871f0b224524447407d90ca124a000c07d000201fa228c5350dca1144267549f8e021de48e093eaa39b)) (q (ReplayFast.packedGroup 6 0x483484c92e0a5eb4fbc1d346d181324bd226dc4db0da1522e2de948aa9371764a4d419d83ae06722cbc52b0b2d4c1e2e49306a2070e4c88153298a464ca2977c53125dd2c662b58b18a42b150c90a50f9872643e2a14c52b285143ce2e090f290af148c42b55fba5aa1e42afcc1951015218607b88610a013f5e38395f68a8315047eb55f7881e4c22a7fc2e929fe0b8a683c2bf1a0d060e00f800d030557d634587d88e8f1a343a3558d8eb2563411655f3853e0cbc17455f18896111c27c55ef8ae215bc1a755e38e0e578a061c2a7018557b683482fb2bb12e4629f8b90985f171c0c683ff167630bc2f1880aa4ef483484c80f703ee07d42cc9276a3bf0e4c1c38a0a8faf30bc0c685c50fae477a9a8c38d07e6107a2b6c56d26a155ceab98bcaabd7151431f55e98a7e15144e344f589f213d425f8560abcf3b0477d82b91a1957962b78744abc704442a595e1897e145aaefc73b2609042e0858020a94308cca5051e98c5e47a2233c4670b0d479ea08858502ce479aaeec58514494b8607b92e10b32140aaedc7072bb312fc2a38512a33b103ca04507d8cde41f48ce53cf89724b9e07b92e6a3af1cec90291d70ea9211630a93cf0c7117762ee8844ab031cec9a5910b2b014b7630a930f289122762df85650d6e0e448fb8845113a11d483b92dc972314b45c8519b8b56066c8cd5419865e5062493c9271645575e1c392a0a243448481e46bb8d760e643ad55d58e624c12ae9c6a30d8157462d991ff008e12b2975c5a325d5573e2e28c928ea71d6c3a9836503cd5736a1c943aab8b1ad4ae25119831a4462ae5d1c50f25251e0628946a2330e6c88c55c98c2a4922ae3c00b003a05f2ae2d25920754f561ff93d4ab870e4c881903a893314fc24c55c181320ce407d55bf8a6a437438084b908ee217496585e710e156f68b3858d0ba242925c7c53f0a722e3aaddc2b71c4d56e6705823b1c3d56de8598230ab6b037c0a55243a4864682ad9c2c11c8556c629f863e88e31a5c238557797164f945b754a782ce455293dc58724f6459a972c4771fae21fc90692e4a54b011411251cd990a382c11f8e1ea29f17640bd914ea26f0cbc9c54fb7a3b6459a57ec1cd03d1252e7db93b8928f052c0aa80f50a3a13fa37ec5bf0e7647322b4d1370c7d159e30d81e688a70e9c72d44518f3e39e20d7c217042a0f4a07dc5552aed03e623581af143e03e45d280fb172e2bf4a228b9f295e452207dc46b01f22e940d78a1f15fa421c30794af254903e60d7846b143e251c4a5862b15fa511484e8b9f0a3a15642a88b97174629bc2e486b508ee12e430d8195294e1cc43a9889b113a228c906886f1052213440d84ff0ace15a422884930dfe1bf407c80fb08a5529e35a85c928e61134ab68493211342248d04afd835e11ac50f8ba70b8a29bc0e686150c7621fc4409099221e1e840ca8c9325c6499c92481f117562dd41f58afd01ea4adc1998095294e052c0b380c5289154a608590bca79f2204887924ea54b025c2ac85bf0aca175c3158195254a4f3c3579528ab5f040c0a953cf812e1d5c3a9837f0d5e47642d993ce892b11dc28f8494aa5354a444d844d10de11d425655ad862a56ae0308236ab53497401052338d6e48ca889c68f0d1a457a572cb43243a2b923aec79b1cd106be23581af174e1d749258b970d6a46242e78a6f07262e940b98619039a4904889475d87261d729cec03f02fd1d7623581af174e2e7c537875d174a05cc30d81cd0b9a063482c939d0f9e1f445cb9099221e15640f881e501ea031406b8151065e2c8a3aec3930eb9218643087f103e11d7623581af174e42742ac8b970aa22e8c23b86b50a3a18742e78b9f14de186c0e685cd031a4a843ae87df2126059c0f280f52446031406b87d516460cbc426814b00d648a2ad3c32f029549f68a8922288a7114c93851018b9a0e4c42241afab4e07340c6912910fe42640f88881221e185431a85cd22c61e841c981ae8757152c88041af81ea44a444187d3034206bc734806b24fa0eaaad3c46b14dd569610c8df8a5a312e496855a38cb61bc2ac0c3992b01568636983d4ab3f1b84a2d82b9057e3caaacec55508ba13ca90ec5c92439107620e922ba45607a289dc38d2275566e0698ce8a3bb4774a435599812e29e28f0c38d03aa4782acbc7310d5e1d528f0c3f3032a4782acac5572139564630d9590ab2717d4831559181ae07a2ac7c65700415636232858cab1712fc2a584f6ab130c9c20e52138bea484aac3c0d103d10c7e18f8420ab0b0fccac1c3470fd54bf6a0780eaa29f118c858940f0916012a0f9d14f03e5206e28f92fc88d711ac40d51df90fe477c40555818d761d52abfc799242155f622e84aeaaf3172435a84770aca211257fc6b70d6a2bfa053c39f014d55de0738154a91f187c2a4948f0e9155d62a48644aa87156484e539984fa42d2107c01d041d1b7e26082a90dbd11ae3f3846b072e442454751df8bc618ea73fc0990759302e2e2939888d7550c2eb846b2496511430f86450a920e5c73f92a1105e302c1f5904c98171ad41cb91bb0b9218ac4f083f3032a11dc60588449cff39fc4eb91df176911ae1cb846b2af24274aba85590a9a27745e0832723bd55d65d895491501550e1cb84152aea55dc3a183a71cce550c9c0557b850a1b12abbd24b072e) (q (ReplayFast.packedGroup 6 0x211431c888310e623d68fb8aa091bb019c11b86a50961135626a8097067603ec2ec832908f60cec07d963d2465236e0ca92848f6f3c947cd8245197d163e30a81cd0b1d13569e984d48a1f10c474f44d58a1e19448ec80970bb2070c1948185002208dc30a84d5067603ec0b3837f0b8a4c44330887d0ffe12bc28e86b71f59198654e8a9b27462a522c7cc470c7913568ec80970bb2070c28786550ca6194419d80fb065211ec0b394670c6a11cc34586850d12061400b857102ba163c3db849d1152055406284c706fe18d4311860d0ee21354330963d0b8a4b74b1d48a987be5062330c4d50cc11ede2ec86af095a14743db480d8c263eb23dbc7b72465163e31887090f2e30ec62b870f18a5143e8ec837f012e17640e18329067603ec2c7822b0a1e11f425884ad0d5e1a9428e880d0d462f6c7d686110c262c12406c57103091ede1bf86151f59143e8ec822b012e17640e18329030a0044287842327e2025c19d80fb065208dc2ec81c30b1e059c360887d095e1474919884515411a6e9da87968a1f025c2ec81c3065206140ae850f018a025c19d80fb0bb2070c194858f02ce47641bf86c1095e147409e81ff0cc348cca24869a8a1f08ac04b833b01f60bb4a7d94fe88e70ca404b833b01f6176432c8661001600743c2847308c606140e14463812e1b049ff4329812e0cec19487852a86118c28747858422084c1d1828a8a1f084410986610cb22424360887c88c758a419482110426198432c80970676118c1d186c110fa242a231c2110426198432c85d920f6070414585b302ce1b04259887d0a3a23d442288dc8653550c04b833b01f6121423186570cca517ca33948104720e8c83d95e50312516437785f70c1e25b419d851d065203140a580f511fa4e44478432986764bdc0e081670a3a111c0d0850f06521edcb1b87848f6f238c1fc88da8f0b493c0f581d311ed143e332865f0676105415681210f2e1c242878d3f027a22a2194d2eb0676105415681a1024251ac20487930f0a34d46338329205a00023c2c33b082a0ab40d081210f0a510c16d8ca3065220343fa87b7000232341048cb89947328c7c48ec90002514410448a98cca197c20a82ad0f2e1c2422082cd0a1e329c79b8fa100021ed440890df1b15143e194880d0f6e0004663870f1985118e04b833b24ba118c06f819b23b20e8ca4d8167018a550c07d96392c7e22a4547833b012e03ec92e8463018a037ca4d8167033647641d196392c7e22a4aa1850f2773186c5e3450f812e0cec07d954308c6031492e80df2936059c0cd91d92c7e0e8cb1c88a9039a07ac3ed881716da025c19d80fb2a86118c062925d01be526c0b3819b23b258fc1d1963911524ee45c483df012e497423180df0336038caa1833b103e0a7c200944d062a10f428787830f2d22a62e29233039a22a27d6c5c51f5958fe04b833b24ba118c071851d103e054ab1eca810a422a1ab1cc0970676497423180df01c6066c07d9638ac772b542908aceac7347641d1837f012e4f4c40f81530a3a156456e869b959e171455086b70eb6442c34d54498c2a5124b1bd10f110218f2231c09724ba0cec0a596370746118c40f54f98ffe08ac34584b0a46717145408a4b24661a6a231c0970bb2118c74a817b0b1653e49ff5391839a171430a9390ac6f025c19d814b24ba07040bd881e908b1714422558f8b8a4a12a1bca5d103a299297bc3df2a094246a468fefa86e04ca65dccbb085e3fba442c37f00862214577408f811e297a802c5c50d6a4bdc31b408f8816066410093c90c122db430a85c5200a220c43991f7011e2bba802c6390c6e15142968b55138245a45b1408f80860664100860b27e2249449080b925f60cc42d185d9011e1e4c1858705212102e60e381c500ae00e405c4f218422563c1154cbb9f163c8412382450476401465d8eef2c6b00ecb19c68b045558c697980950fb20a2ab17c5710ad60612b16d62d1f361c447ca562d8e2a1c4c80d536583324d92a5dc5d302f652eab15c729069958a60cc93d2ac4f03940aa5625833244e40ff815303ae4752722c6770416115c41d87fc9a0f391468344978b26166424b505b83b61dac82d916a8347068c24b46db8db60aaab11c2191bf558862e2863eac3f1e540f654ad858e0f0cb068353002e52b2b0ec253288d3b767628edd048e3aa26d5cdab06be3b82722d61d1c8a0aec6b0561d85820af46994d079dd2341c722561b9c1236442ba8dfeac331ab4992561788020e9a456c1711159585619683df086d57960cc907aa5cf483484c92e6a91b184c29d863ca72f37bc7f283611dfd4aa60ae817ca40715acaf25095882a03e2282d397074d1406954850083f3043ca4685f50bf214542d981fe83ef07dc3bb88b5117221c43f785e903f107de2f785e7212a07e20fac1f703ea16642f685ef0a0a47043bd41f18972149407b861b01a607340f888610fd21fb441487cb2405584e0cc82048f171dac3c55611801200141a7865d046d583e22187fd100220ec3d287b908ae032403c560d8012001c1e182c70556198c1a9560b804a19cc266849108ad582616594daac0f39a471b84331cb5581609095e90a862e520f9c3f3032a07340f951f9864e47e49bf5603831a4d9ab00c6150c7557fe96595fd8bca4c1a9f7c0ef236536163808d84a5c3) (ReplayFast.packedGroup 6 0x444552904b13393e8605980ea9f131d0c73b4f859daa2ada7b7c2f307b93c8e10b821507b93bae2b783529dd3133c38584929dab1cec56c4eb999ca048c63b4eb390821eec03b40db8922036a6e7cdcf1be93a6e15c8eb29cfb1944ad14dcf9c420ad46724dada736278a37cc4e70df1141e0cb919a898f1b5428384c69b170f9471c40718d6e0e840384cc7998e4ecc9d88f2c998f3b1c77482b31d71331613d919299830e048844cbf8c32489a65ec53125c1306e1398c1a94470b4c5114cb98cfe0b04a234cb583325212651c1811b45323630f957498cf17140e686150c762204441910f10e61d4a62bc5390c79291e3b183fb0686291c8ca4c538c2a4d32626cc4d18a610942118f7898a731347e8842f1f153136218842708663dba625c38d224d311e2a495e0988b02f43c94c3b8bae2dee5bd961297b7229c5e1c83516b52dee05c820096b70e348d440878336021c83d456983224a0a1cac3950b8e15a25acd3450f252cf62e39356961f187485895108c9f110c3274b0788020aaa288c51111252c16a70858d22ce13b42e8846e85331b2414c44cb8996123c22b4af5901e21da54fc5d70c952a6e0a380ee94fb0d6c1af8e08876339ac1d88e26853702b4364829a80cb019c11b80650b6d252e2188e4891bb003c00380a0913b37ec71c823b1c2921164228dad1dd60d7c76a4845908a373c1ae8dde908b0d9c1ad8fb2813b003c003809c8f6f19e410e46e99cf239f42128e488d57104c383811d282519861c591a88c470e2c8ab454f8ab21754321449d8b9646fa243c5d92192008404384ac88ff101c243447b87fe3a6a239c199038e520c0a0c14103ae07fa231d20d213207349e741f98aa207e2194c0970bb2188422e94110aaa453c2568179219203849484303856e1ba2151c2a306c20d6c7d742a39bba0d546ea423f847e094478842239b460d6c72c41f788fa12c2076c01b001a03b2067c6e708ad012e19d804b07be4f34067804b07be0c0c21593e281f7001400881852935033e02583df06060e8ca3384730652025c2ec80cf01f6070c0cb834f0caa197423187ff226d03ee194847306060e8ca3380cf00960f7c0af8185008a44da067c0e3218a11fa025c303019e135419d809701f60ca4239804b01c6031411183a328ce11fc0b381f7278a2db20fbc3a328ce10ac08082a316da025c2ec847b0ab21e540a991ff01ea11d40fb8ab3167a2dac5b083f9060f148ca4f41f78b7e2d0455b819516e218ac1fc81f68547025c2ec8a5916b62ac45ac86190ab218ac0ca889c819f11cc18183a328ce012c23f81670676025c07d832909aa0314071822306fe033c21582a302020c1c2ac815301ea2df440e8ace860f2b345bd894b1785033e18183a308e6519c025847f036a4f4c9e284d50652025c19d80fb060e29fc5668b7b019e2f0a183c04b06060ca423983a328ce11fc0b384d5060d11fe04b85d92936070c0cb80de860f0dfc9e2830685470e8ca33837f085610c408082a3060f4e8c5e942a3812e17643168559210e1d0c0a991ff01ea16cc23f82a320be20745c242a38e760c1a111c5d9012e0e8c1bf82230ab2421c325815323fe17e421580f5242e497c0b38b0915de0a8c9d18af2854720743304223961e2c1c5248aed15ea185c0bb920503a641d2084c34b22b605840e1404b812e0cec0aa854f0ab2052c07a83030746519c26a8473065203ec2ec8743021248eca4d92170386529498186230b5e065c151804b0ffe53e411188dd27fe001c23181e12a02196c32e869f098e18343b884090f2210c4ab48f85093a091478e449d998a1c3c660404b809621f411b82ff29ee0b9a025c4a12a02012c9b082e68547211454f4109860606d49e982a3012e0cec0aa855909aa2b741948097067605542ac830309aa55a40a583a30e8603d407d85d9108a04243558a7d0f6e127435b8cbd1f3209147914a7d90fa540417647b7808a53e2355c2372a662372183cc45196a3e1412f82451fee3c7435182368547135418183a30676025c0a580f502aa15640b380fb15ba211419495690862108c0da87430a9e1764084810311ee0c1c151804529f2127435b87b6860f019c11b86ab0d520c1a151c0f5108a0a8c43e48f782ba0782422caed103a2bd2151d5690c461d0c07a86af093a540417382a3060a131c18385a90b5a18343af8844860f1e44a838c4b189a16da181c4d508e60ca404b833b01f641ec0e095e525d6065c0cd8167060e519c06f814b02aa156440f8045008e4ffc47b83032a020b9a47bc6bd0d5e03d419d843f2a021e5c17383050f261d7c56e8845aad250dc9dc869b170644945b346bd8802585234dc5bf26410c1e04b833b01f60ca483d819b032e4bac26a84730d36052c0aa81030ab254bc9ff86bd060e087c4b680208d37025c0e0832920f6065c42244d58652025c26a811320f607040cb869b108b038c0c2469b89aa025c19d80fb0652044c0e0907b032e4bac31a814b02aa54bc9ff86bd108a0c1e145830705fe10fc34d82e6908b087c0c244d5812e0cec07d832908e6519c26a819b032e037c47b81990312211247bc6110c26185453e48458b8a0cec0aa851d0c72220c43988f50b8a0cec0a580f52b1e220c43991f71495135604b833b01f6135407181550a3a025c2ec81c302ce4f4c2e292330c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c27580231bea42d4672402389d609ec01190b5000209ec27580230cfa0ae437082ad0f660894511822719f200140228c5d0ca2333c33d88392166082c11b8ce080473a0c0118df105ee1c2c703409d8866382a011ce8300462ba4638402380461a7474180010572337c27586af0cfa1b241568143006e033c6fc8b4f1afa03bc07484c9013a05640dc8d9082b30154057822f0886083432784570e4220e485987a32136055c0ac834f1ca5033e15c8cdf006e1a74156824b019e426c9858d7c80471a7474180010572337c275867d055a008c015803318e236440a180ef01d24c2c2648017013a35f40dc87b504961152275c67d00020ae474182ad047213ac011802b00661a64136869d15d6337c6388d91028603bc074930b0992005c6be8455a1361ff441d84550ae60612575c699055a09dc13c875918f21d44641469985660ab46fa8c770eb209f463a44eb80020ae41598e83055a13ac34e8c7b09d61a7400082b9055a2bac74184eb0d3a1a6463744eb80020ae41598e83055a31cc2758c7b18e613ac00082b9055a2bac7418c7309d635f417a8df098e708e4067800105720acc741909b055a1c2c6398c7b9bea3394707804104ca1d6463ace370ea2391a639caeb18df37c417b8e0695d709dc1318e1319c21d4402087591c3909b61368c7304c631c2136c26d04f237c2067c67d019e1ff2275cae900020ae41598e83055a13ac575827919be35f45a7c03702864c2a575c2ad1bea33946c0803b2a0113ae1568c7118ee3174637804100f509ee00082b31d0637ec71c84eb04f209ec1318c7b1ce23854574c49100561b9c72244eb8dc23a0c6fd949b008211c615682248003389c5a78e2508e238a40008e831be61b8415687b309d609dcaba8e2089d738c411290b5044e001400480450076338c32886550d16364c63a84cd1c5a15d42758ae9049a08dc7064ae995d216145754b4f9d0637cc37082ad169e1ecc66294671c612d3e7418df30dc20ab4a0993ff00821d64718933d0d16519a33dc033218d11c67418df3009301241569200800300047418df308e209ec71682770dc238943d987511c6111c60008e831be60ab42388cc51c5911c67418df3055a4a94ab58c751d0637cc15690a11c5212446c993fd19c613341128009281a089c71886550aea11c4275c35f069e388a238cb51169e033631080cc80033a0c6f986e1055a504c9ff8041044a0ab47418df30dc2504c9ff80411c421d6471880010fb21a2c7169575293d00061568e831be61b84a0993ff008255ac63a8d93000238a4852847109d65632000c02704720ab47418df30dc2504c9ff80411c4219ec42087bb2aea38940d28001092238b4ad1c68b267955d613f87191c5919ee01382ad1d0637cc370941327fe01043ac8e310cf6431c2488e2d0d1608b2ab5ce831be60ab401d8bdf1c5a1d64718945304fa527aa80c1392615514e15690e580760892853c8dd01d13a0e15e82b71c421b84a9782ad07d210cc7194d7f82b2514a058c42f07d101ee05890e4800301ec000804f02424c2c6bf4a9b89922a6a70dc1c114291ed66fc82b71c491ece156940d10da1a543ac933d0472008c024803b0f6a504ca808cc504c609dcab58e2f1b3a3a0ca5294ef1c360834056844300a201ec3d987a302b2429c72a556b8572364c7148e2d1c4a3834248960b034a0144a99c8410f7601ea3dac239055a333c9ff8cf519de3174662826304ee19f46798ce119d2124402881a500f61ed4067c83b019d526ea4d8ceaaa5f56ec7395507850606e41d6550199020ae463a54fb9c4e0ad46fd497fa166082a4bcc97f01aa035c4bc497f92fe03444fa54f988660fa2a52ce9309223a0aa4fc7511c494be674e92f91d25526e73982b91c4d522e75194859d321d447345483a906338c1578cdea9070aec1588df2a90333ac1588e26a8cf1d44716545f8ea238daa28c6630ded50de15680eea827504c15f82b91c41504e71782b11c854ffe6728cf50566338a391c1ab0e454f860d58346a6bb20bc3e98622892f125c24e41ab832206aa45dc897111220d4193956a8daf4bec36b47f1a142162a3f6c191220514063f888bb0fda217c07b87010a01144e2ea854d26ba144a9cdc68308b21fe63fc8208a0df4e6ca4540cd8092033271dce3b086639aa4a3c4770972251c83753cf867a02540a5450388ee14ac28153cd8c222da29d9c11d16c51dde90587768af305cc2bc53b18c2a45529cdc863241a206a9c8c10d0202503c858814a988b468c208876b0b6a3114101534d81ea080a9a2c1db0c194d069f095faa6431e8473c531d839a366a0f2c61902e60792988c61b01a65582941c335087d48ce0b380c525b9489e8ed9410a3ff00ec0e04141833244e40a091d49fdf3fbc31e51c3839a034c292931ca37f118c3ed519b8e0e1e3a8b6c10d293130ee0cc8c3aa2af1a2cae9514f8d2a4d0289bc5b7093e071a449c1db0ed610441ec464da166203c84d864d1125449e34286eea213117486f84f30d9a0b8437850df8c42117427850c5882604743c986070c16146c2d98206a0cf57bc817872d0c19412e04d907aa05b1cec1cd8bf0817f427c36980bf05552aa62e3912911062a9e3e9935695470fd420f882b226245b43bc88310f9620bc43991c315521bec8d0870115462a9c83395d901ea) (ReplayFast.packedGroup 6 0xc1e89893de85f34de4527405580aa2c9417c8a4f24962f8c0778307076e2ca40698cfb0f2a2cda1dbc6f5136a26ec3ca8870860f2f8c4dc924b17c603bc1838aab29120edc594861b01a614945f08b210ec6101c45543b7955606641db80d319f62cbca4985f90402109c67543b7a49611fc5934307a4962f8c077924b165221540ca88dc85f32c9402a8b23154a0be452783070bae492c07789b9102a0edca498645165e14741fb43b7a496190442a430781f20be65278aad13720be45568b2324960c1c0cc838d13390c1e591832701de2c8c183864b067e0edc0ed8d8a860f03bc591904b06fe26740ed83f101a60c1a1f8c3f1163926761938aa2860f2bac67242f9a4962ab454f854d060e03bc5918aab16520c9c0cc81ff0402034c17c4307936a26744db819903fe080407a83eb060d2a7e3b98799153d21564dc885516510be617c8ce4954b2c9402a8aa50dcb1b94556d0870bf22d5a552cb2500aa26e492586e5154a03bc63a8a51155a034c675917b07c931d65278b2b81a62aac67590fd07c92a965918b2b154a43f41f291ad163931ce75a8e4e87ef0fdc0fa4c6f8e0216543ba447fa92617e423f8aaa97c7550c92585d70ab24f1490c8097086a071cae881c096af2aac5a7c199021a07fa2cad4970b2a22ca280c76318950fc61f891dc83eb1c0428080f703e91c8e391841e8dcb11ac591405580aa2c9205ec11d29310156503924b017a015484386e495d741ac1428aeb0cf233ca372c0ef16461bd45948a4f1372034c19391b30c961b94575838b19d12bae11c8ce520d60a14135828319e6338462e820b21a600a202ac0bd0c3a01545984a9b807e45c40bf4a4d965203bc4dc88558a7a47ea40ad24b16524f1407791b51371192e19f94b719c902f65928a4f0c96215440a93c9166e186c925862d01de26e4069853d23f633ec5f18be10a9a1904597870119ee101c455875f0ec62c840ed80bd277522ae38084b90c521dd445988b710a6217c0e5934d27d5205640a908690ab492c594464b949e281c42a8aab031a17549258b3716521e5432588ab11bb15340f88b2e9157492c9e286f5136a21c6aae8e9e90ab215455589b92256550c3e7926f16612156925812101de2aaca5c8b211652034c1ff840119d920562fc93d6892b125403589468bd350a443885e9266120460e691bf23d5050e0a1928d03811ed629592c48f67154454f47a389161d623a8d0b72c3101f62de844f0a3e11dc03e472182424fba38bc1cd11551b268388d9a8d3307340abd23902ae1fa2327c401087d132e394902e891f386412b8df088db0e145ab445580724af213dc73b070e2052137c09723b2021c0e0819710a909b659183e9228d08c61c28e4a83c30e2c0c881bba47a06968a8905882b33c5c1298f0882af443c6cd4143808e11b209dc7ef25c504a610282030b6a182c9e540cf8ba618cc0cc9365297652ac97d40b18036007c0f0856c8153186c8e1409d87da451202acb1b0e860fa40c093e902ea05c4526402383da044a001c3bb069900061568e8300020acc0018dfb1bea02741f440038046000c00082b90566012471e8cef1cbe0ab402087591d0a51543a88e808047000c00082b905663a0c15680231bf639b471c82772141008e011805519de41ac8504055a67a42d434b906c8047008c6fa8cdf1bfe015438b8e0109c203ba03dc1bf2a7501560a387171c01008e01180b11be9008e03d8e3d29a23392001c00105720acc74182ad04f6008c054800300aa01ec67295a31c8101ee13b8cc5216a33ca02ac02b0cfa1b246fa8cdf1c0610bc14280551c02132c41c880f067e04ec6be80af053a0ebc1f04055828e0cfa001c0a900d6008c13d800105720acc74182ad019e37d466f87b51c06000c6c881c1034a01ec6f8826f05ea35f40948e01028e0152094c04f005619f424784cb02523aca03dcd91034a0ae466f82b31bea00ac33e844d00a2092403d8e01091e54cc265407b9b220694156814706de37dc03d8e092c3611541b28a1080f71a1c85540039d06033c00082b919be0acc6fa80a904f60ab401f807b00061b240c28573028620e44078d7d015e193a0a1c02b0cfa132c22d8a9b1c01000e015867d0886083400b815701d204ec0a38d7d1c0202bc02780030995033e011827b00020ae415980cf1c8233cc15680410eb253e4a4540cf80020ae437082ad019e33149ff40cf855a568a054c02304f6000415c82b3055a02a40678c7718ba515463f40cf855a2f7c5118e4081533a0c6388e830046380c156800104f60acc6fa82b919be0a1c0a18055813a0cfa011c27b089a000415c86c905663a0c1568023090a1244246805502b202a406790b5044a00ec62e40cf84ee09f463b40a99bea337c63880cf050600dc8534055837637d466f8c71019e00fc074930b015223746be823904da015434e82310ffa2044327c29d075e0f9a0ddc04510da193c6728c771c7e051407780e909ca003c00b809f030a06ec8af464f90da01145118c5d18fa033c07780e909ca005c0c2817d09d7174c8af41599d0605643da84eb1d0600041598df504f611343a18e0b262e10cc3d044eb8ea238220acc023092209ec00082b30dc21ecc0ac945f02b2288c3a88c7888ab163431080ee82b3391c5118c82819f050c0a38c7c804709ec00082b90566)) (q (ReplayFast.packedGroup 6 0x51dc812490f92ba2cc448788d892bb54e42ad894f1786406a487c39f12da46bc4a948c9929a111c006801f1192243c4ae817d262d257647888d912ba2f0e35a895292bb0e7c4b3923d24821f7a4aac1912201243e4a986b50b92003400f801b002a23c41c695490eb652744538835082646ecb09810d118d23264a686650cbe1c24a9c83af12c2111c3cc890f12aa14a435a901b20263fe41f2895d11921574193861f1f360b6416b95f092bb47bc0f6895c893b0e2c24e4b579df635dc15a8f5c966f0ac467d426d84da225a59ad37b105d2cc63109458965f4c5c4369472922314c42e486b508ee24423eec1d30c2a461c06887dc955f1f4c59e4a9f953e2abc1ac835d1b552cae20494bc96530cb421f4a4d949a3b2475d82b11a112c9e11b830e964b45049934b2386c2392a590c33528d52c76203925e9637063495a4aeb8ec625da3bdc7630e021dea556c5cd26ba2d6a555c1cd22a6488a552c1730c4515b631981db0ad92a8e30e9458953f2abc643835706b63b82140c2812c69293ea978dfa8bfb180c2fe85b6949b293415d82b51e5d293669a82af1a45281e6828d1f056e354a4ddc1cb258126e630a9354936f503c98549b5a4fa078a4cec2d32819244e1ef86f48cf742b48b246758cea124433d4911a5de48a2092c12518b9210e6988d05055e347a2cdd1330ec11256313851f08ee159430b844f108621bc2cd8829108e217c24a490f8e023a82486c38502e2365a438c1b922b632a47b182451e25215676b8dd8902b16ec9ba41d9880e18cc086916d27ae4f4c19a88150c0a07642d285b500ca196c35482ab06292056086916d27ae0cd4187831703b24942391c6b70e451ebe19a821504260434203830e8e4714b47d646e59f763f741b78f2488ff0fec23f91948d9307fc30491688d4720bc1c693e0860f0c9c1fa830722fd192e1c9819107ea42ec3914613871a0c9c84644d188ee14a438092aa876f01cc35a85432342228c452884d21da125a17cc1710c3240b2142c23d1ee507ce0b8924e80df050403781f30c9501be0f98aab0282281c0c8806f00aa03e41c9924715c60a140898e690f2a490c59b428583e62aac03780f90282281c2e7861d2c3e1b9459b41f382820be459a83b7074e281c2e68b1b070a064402a828518022ffc0f981f91136471c59743b78282281c17c8b3503222c6c9538b310b9e1874881885d2792015459b83b7254626e217cc141140e2c6c1c2819105f112ee881888288ff4e149d4406f8282281c1428b350b8e18944dc8191122224341c98479164a11fc59890f90ba22ca430990370a76461443f88811f5a40d46058167105201bc03687310b16113452780d3262205a426885e509761ebc437447f8282281c1428b35072606449b88a4e850b050435141f38282557c503414182822cd40f985bb207a220c43995df163509b65e1888883e7050459a81f3137209b4594948d1102443c1428d9b149d0a1623f8aab039a293a136c47f15562cc41368b25149e07340a08b350c2a50440bc817b02ce188422e81f31372244c48786c90c7a512443f80c521320a142a3918b165d1b260f989b90282151459a447f966209b45928a4f08fe522459086c9165250448ad8b1b07ce450a364c1d302822cd40f989b9090f1b24a46447f9646050459a81f31372293c30a8b1b070247e2142d291090d09b60f989b902822cd42a08889106a22048878a4f050a2aac23f8ae3102a2c8c136837f235245ec590426d9102443c5278285155611fc571881504da2c6a40ac19902822cd430a85d329120e8c59094a703890a16527814103e626e443f909920924b8c5918815164107ce52781f3155606540a08b35050a2c942e1887116465804942888301ea21cc90e8ae307464bcc91993ce850b2c6c0f98aab10e22c8c0ca8141166a0a140b38a4f0b8a319cac792dd0d6e03d406293cf15c50fc639d838727550a1604b8871164607041d18ae3149e0504ae48b3483e721c4b148b22828305044dc885516460a145948a4f01de0c9c1f8879903e62caa142ca4f10aa2c8c4dc82851556237619381f291570e343ad428593722154591861f0bae066402a83f10c8a1e6435a832721fa0f946c58e71287e0cfc14281c68283293c0a08b2310ab215458d48718282293a1f8c5d707e1215642a85d707e21e5459b88550bae293c4388b2f1156191430f8a4c9157293c02a86b5137212143208549165203bc06994b319e62cc498d915f21b6011c9364871949e18a442a89b900aa150c35a85d70e0211dc2cb8aab29122c841f387630eea301498388b490ab511459485d700aa52cc598909d2c3e154459b9329165d205659a881521ea2cda40aca4f163610142e29601110621cc440910f10fe205c84c81cd0c2a06541c39305250a4cc490480f5165e0de4383822f24924ccc18b464b8c962aaa351c6a313711b960c695c28c972cd43258b1a8d47281c95180548c97281c0c69367149d05060a0841501f245b45554141964205042808b36828310541f28913121e18c43258b350bae511402a86e501f2301c5948aab0a6a066435a8e6f1ce211cc0a086a3209e1b1413f810927262c6a325c41501f22aac8b68897111220d45ad8b2088ff220c439921c87ef14c41fb43f1949e26e4323861f236e2ca21dbc1f92312015459790dd1651) (ReplayFast.packedGroup 6 0x1884ace491d8c3a555a48cc04502f9116e01a845a8eeb1dd48e0850291f3185459248e78a764242471c1991d2a040246fc03726151fc6a0687f0900b1a0c9ed8208852f1b2c402829691b30f140b190a288cf0af415f8cde850b0d6c1af8efe84c31884233425d9f1e3e8a124cedf057e3412121c2430492098412e825b192d09261218c951e12097c78b4243848609241228247195509261218c9f049a3dca121c24304960924652415982b20a1476e824304963b2a0acc8d902b2093c12b8f0c91b33aa4753825d1d590a1611d82410509234e10a93f11196515c00a8117033d2346319860d0b560802467d1a51b65232e10a8007003602ec0cf48c1844e08943298007055522b666b8cdb06b23352014c67f00511c2e644870b0e1e1c4c749470b9c861c2c720486f8bb202440e1486b86b62c8a386cea11d221c3474f48698caa494a40cc7072189197e2098707023a4d04862877d16b1183e38381990826047486282070b6249fa046c08d0201166e2ab94908adb0614010819b20e512ee1a183f903aa06541c288ad0bc220620a0c14111e212ec8d8894c8a4f1e5c21d44bb8a4e23c425d8897110621cc440910f10fe426430a85c5028207342238669003e54f41a792670ada51dc2e991db0b1515b672b836d0ead12ee25d896c8a4f12ec0a088f10a4e1224a3b856d12ce21a488c891c8adb234c46891211199149e2cd8527080a1dac25d8447001a007c32b953d02fa30142c685a30ba217e431093b50ab6253c96b947b1d15149e25d8665088e003400f865f0cae1e5c384953d02fa30142c685d10c4254e42ad894f0dde406c80e870b203d1356200942c897719a432b874111e205040f789610cca006c32f8015097651bc08f88c701ee13544bb87091b0913563ca905d0152256a25dc44728e6259c47889610282189c2b285bf12a611dc0ca886f10c64814492417f873e43ca099c0d1026505062cd817f028225b20bfc8fd0976149c2d284d527923014006801f02fe2364478896702e6232a26ac94d11fa13544b084bb22da15b226ac41511fa149c2da81db0822080c26a83e920b515b6463896312ed149e8be88fc897723f48bd859a8307217445a84d0828323f42b681412912166a0a0c14112c2183c0c188cf125e149c435819108f223049eb93d311c617e42d284bb230d21ae0a0818311f2233a39fc19110dd060e8c785a5180a19a432b873f0b8a003400f834f25ea51dc0c186bd045a2a7c48c88cd10d2237a307c60f28ee1744602460f91ce23642e885c5088e21ac307858690d7059c435460f8c1e4cda602c447001a007c0be953d0b15239e46c933b0902239a434c17310d123e649988f9028224cc81e88830fa6233c2e285688adb15b447e4939871a0c7a3bcc19927a115b62b6859b828224e22b6c7790b3615b43af8c4b12991de660289768b37166c60289610e0225da2cdcc050c1e25dc2cd877907ea2532602c635234d30068b585b523452f861d192f095d70d3c8f14aad8a6207d23f4d2390fd2443c65f497181aa35b24b1c8d907160c1a4acc5f712af17e496b48f982e6238a42bc6b92451135614f840f0ed619a400f84d48c23076c9dd44d5869e0f720a0c14111e10e5630a91f48283258442b81410c2a171429686391102443c46c91991249050642b861512c20e542e2852d0c72220488781d3088e19a432b88f912ae079c0b381410ba61d042c541418c2a171429686391102443c0e9895b12ce1844ac8895309aa05024abcb3128d254e433486570e7e18542e2852d0c72220c41b8881221e074c0f3895312ce11dc35a84930aea3a5a47cc85712c214b431a88f90abe2cc44b3827b124923e630a85c50c72220488788f9166219a432b873f28ee3a3a47cc1d3118e366c4ad48e98bb2111c22484ab095a026ca3c48e58ec64aca464c5c518a5215e4b6885712ce23944b08857119223642e6844728e61cc44bb8aeb0e020e4c8e448e5872a215cb0f896691932a8c4b34857801a15cc00f88c902fe0e544b088f111b205cc472946f2a72254c35a852910ae379c2ab895a91cb258400d8015118e232c9e4879511fa047c07b8d7a91972584332865f0e1225dc3808d9e9193232430c88f091930e542b289610c4e23c40e988c912ee2bac38092b3116622d445b8853106e217c44884b912b6492ca2289531222231a464d3c90f2a473c47e480d8c4e1d8c637479f8816497a1cac8c9129a25844ab879f04da14b41f6880d11960e5446f480d871a111c22485d9012e51a425888e50d5e20323cfc94d1192255ca378961088e23a40e98be112c61744a36855512b212e430d879f11f2234c5568b5b02ce20bc99c858a91f346c447c890f8332243a3cfc94d12c2189c332865f0e1225c43cf8763290e1c044598c5510a52f86474827b123925760cc91d892af23244a6896112ba255c463896d11e2074c30c83270a623004602895a92af23c44ae88c9129a25840e98be113c6258c19385311802255c30d8c0581a610761f6841c98031754223800d0896112400d861f0aa613cc25584ad09e203a4a3c828705c23dfa5f0c95d12da111c33486570e8251ca5e1c82d16b525764a6826d11e1243e20993d08c2314b49a58883106e220441486110b8611dc25c844f1dd24b92464c6690cae23244a687a1121e1cfca9c89530d6a))) (q (q (ReplayFast.packedGroup 6 0x280a094c76b0ece0d3410d8207072a1dac9e3821b040e1dac50c839508761dfc3c487670bee09ec516917702524fc48708305283a17f40be94c10d1a503c60b806f05f60b9a10dc75f0ed60e5410d87890876182c92f877f09ee185427e8387249239a41d18af689fb1dac1ca877f0ece4fda27bcb89224a2b7221dc2070f12029c3058a1f0876497c561443b872a029c3b583e30f121d9c21d421b840e1dfc05385f70436484450f443b96ea0d349e0421b8bee1d9c1ca82070efe484427b876b1432074c10d843b130113de0b381771a4628b210dd21103da153c516821b20a910ee3bf85f72422081c3c3934914521dac50c81d3072a4f2450186fb197a14c43ed8811197e078c5138a2d018a173c28142078efe0e54053876b0876081c5ba8b8927922afc88c81ed1709081e21d80a709ee2e9c2be81d3072a05c43c3877f0df6181c2e6839b20aa2f4c10389e708ca2b7491187cf0fa24d24906910f179e46640f185df180e031427e892f08ee2eea281c7870ece181c2fb863121c217f4889894f21d213e2232c9e70c164f5a103c4f70876221427b843b03a617341ca905517a60e6c2be817103421e2437d860b0ebe17c44308bc715ba11942d285d1040e2eec07a80730a06483c0d344658f0e1e2437d87670c0e180c2fb863121c217f4889846509f20314a0781e302fa1f6c0ad9051241a16dc07a929289ef13dc3bf81ec8be3074c30d85f10fb64662430c18d03a64b8443087db0bbe46624a7c6510c0617dca0e915f0022056c23093248bfb17dc1078c050f0e1d9c3a09175283a1a9c0ad85fc89ef1dac1ca81a1030205c405384f703a64f2449284bb15b124962e08cbf11f32a9c3ef44f78e8613da457c4bb15b915f62be851d072a10ec3bf87690c0e17dc32485290a62148c5dd89e7178e22bc3218bd2915f24bc86f858501ce4a2a2bec43b0efe15f4442c707179d1f761cd92b08c8717049b9457d8a3a17dc32444f787c652bc6ef443b872a13dc38387890ed615f43218b810a5a10ea321c39b17f115f63b5860b031206341038abf0afa26e227bc4f7087615f62e386150ed614b43218b8089ef13dc2e386150ed615f4321d30f233115f607a85c7138a043c55f818d250913de2a2843ba30e2abc4414395814e297c5a58d8508762adc32189c10c16497c50a93c916da18543b385f703220e541c984f70afa1f4c5aa8883206e49945ae852f2bb22d8a27bc8af0ad249bc6c58b54872b2704305925f142a4f245b686150ed62d040e98921124a1d9c303875f0bee1bec32f914b16c614bc8c387dd10fe220403785f1221e2d7437681e703d20e540b380c516d2505427b4643814e2d2c305843b27ae2ada21dcd85014e2d2c52f876b1682190c5aa894f110a28540c685cb16360fe421d8b6d0a7e23e221dc1ed25ea10ea58dc76b16821e549128b6c910b190c5aa80a71696297c3b58b41110a1e545b68615268618da442c94f014e2d2c6c2876b14be17dc9088b6d0c2a221421dc43b087e0cec1f3494f8c862d540538b4b14be1dac5a085f713822c6c4a7921116da4d0c6c0494f96aa1dac5a0879516da4d0c4a74b1b9382190c5aa92a31429190e3b58b4114be074c0538b4b0ebe17dc6c9879520ba17542a7921116ba190c4e08a150c362c6c2a68b629b271dac5a08a5f11922db26c5cb6902ce17448704d85814e10245a54d818c2a2262053c0a714be360420991b1156d3606053876b168235fe20a83e307da39aa6bec39f142935ee20a83e31a6f0e342294d35a3aa070a691c5cf21c1341628484829963174c87048278ffe457a3c0c485161d029e658876b014e0fcc1f68abe814f209c3b5841507c632c468281cd0ebe029c3c0912514311e0689a876b0ebe1e048928b889a1344945c247818bee39ac3c092109a0b1d9c3b58abf069a450a679c3a719e5029e0b880a699631dac20a83e30c160e0420982010332114a413c76b082a0f8c3b38a67069a0fb41a18fb1104e104c52048278ed6299c1a183ed0ebe07541dc813b8276209a3fbcf1b1ef608ec12382451dca3fa4658803b0fed33fe2b88eea99ef0254199829299e70d0c7d24ced965a1c045994a51a4961e5a51bca5107fe28da671c6cd251520fe3f9880f05291fde13f96328d031fdc41f8680829305240a282e6895b1a242564c75892231d2670c56f0ad6423a66dc03f2c5d16762ce94e499ab3e0c69982b91e5932aeacf945b05623d02654d59f1ee9327e64f82bb057e0ac475e4c9f993e342c1578d28993f0acc15e8cfe992f42948a7915e975f1a3490145a78b4e14f429c89d48b4f274c2a28bae8a1b18bc2d3850d0c1932565b4844f16a932267c68d369087210c6448ec505623ada644c2bb056a3caa643d4831b9d04ce190813288b3124422c4c7b8ed6467263ac02b1c89201601a88048ad317342b4407d8c2e01f2094c40b0251021604294a0961f00d49cd45798b8215e233fc5cf161d0c0e33f830298df0aecb0e445b8d06116a14cc2b305310b2e1659030804710ac0114c6786be35fa62ec6cd22c931563929268980f18549dc4b59a8e2050236ec2cf2b41030606086dc964b49140a0451f8a3e4b6a221c6292b7d031e22180c6814f173405345f18c4e17c20d5c38703552c8e29194b092c71884ac646bb8b921aea4b0c195247d253e2e195b0925f) (ReplayFast.packedGroup 6 0x35d41af8d449a7308dc27dc005001e03c212dc49109f5095612a8ee31da2096c648425584aa32bc1278ca684ab09549964d219c4e0abc71c4d1b9e92553c7c34231868608c268ad0f513d5344605a8d1a98d302d415541e59e0a0abc78541a5839a06340d281e48ff7189c3fd4c5f98be091c1228c6898bf317c12f8d1498c7318c688824d1a71335666a8d211d660ac46b04eb39e8e348615f82b31a41369e00b800901e1215642a8da69d5b038c0a54ea9ab72392274dd0b5044a00ec0a54e4f9d82393c7684daf801600740c24cf59b5e33d2749c011000a0612747cce5016a119a742c1770c3241d49024e2f808a327a702c3212c0d367e0008e64833f4bec0cf4cf59b3e3b122bdc225254a15ea672c00119ea33947214d1b806e03c267ac0011c5d33961578e0488cf33942338e05057633d2672cdf52b66339264fcc9f1a353a0e08e81408eff1dfc0f14e8182ee05c451742678076099c1124e63857e3ca272fc35919b134ae6da82bf19a1336679a8d2b057e3d6a669ccd305620ae46e34cd399a60acc66c4dcda9b632a2655cdcd2c1a08b2654ccab1951394e3d1915e9c9f0abc1598efa9c8b0abc15d8d2c9c0f381c7684d1b90b2346c1608e9a9a37340415b8d1a9b5f518c6d74e2d8012058c8684daf9d6e0acc76f48559b260acc6d74603857a3b5ca74885485470a8c3018db29c530af46a283551aa504a61a181289c470af46f64e199c32388c6e1835b1ec1388e1b083551b81386676294411b4d383600b800901d1381e79b82b51a7d37fe7cf82c11a7d2d960038b649bfb02d48784d0d9a1a3b441588ec09be700e40be424984923b126f3c3671b860abc6db4dcfa72e373c1b183651b65373e6ee83671dc53736329865524c60aaa34ac695267909a613491929b570d341a58663002e0aaa6d2c2b71b8d367ea308f2a9b2736ec6da82bd1b49362e6e18dd9056636da4dac39b02e217344da405980b242126c2c31b23060af415d8d7685430a841734d818be24aa49e14d0980de33ce19089c08f4f3a7c2198e428e0b101436087a70e9a4c22247c7050e9a57da125c5450b8a47dc8859620847b08f42478e12847b092c731823d1c05092e120824b1bf119262a486488ecf1d9c392879299e31ad45814cbf9876175c00a800d02824ba4322854d0141319e1e9928107b11eb632a822a8f570e1c7d347a98bf248422bdc089038112060bb857a82d312041c9929502d24a3c02787a90f5a1eac4008c6704160de2425c62126291f0e04a833d2c620a2c34582908f4b12fc42540ff81fe1e943e14c1787463b640e04bf99102523258dc76b07b9216664f8ecd1e660ad469d47e381a61f8c42c92af1b351f9630a87e520792c3e1c691fc955f0d541ac8efe87ab0f54a864aa7a8264ffa535cdf11bfa0dcc6fb4a1b940e0ae41608eb6929f253c50d8f6906aa3b3a50dc36306b23b0a4dccd2f06b234f24a7cf771d8a0d747b0492f9eca3dc41ac8f9291fb1e84830467da8e6446c86d44578cfa00bc22b48b19c7e31f40958cf08de7194437944fb849a009427d48858c4247a2438c14128161c22430c69105ba1f623b4c7670ed2452ca03479189222c3a3c4c5cf283912b625686c487630ec4726478784260854188477f8fbe1df63e985688ec350a49984643800a4aea31fd10f23b5180e77183571db517f60bb8171143517c6003929c8afb02541478293036a1d42281d4c12a2d13f6a578f8889ef40247e784311fd90e563838512827705d453540a7873605d439d8dda80cf0e543b5806714ce0d0c09d89fb070a1d9c1a680a714de182c2fb84f7151e140c2be93e514824f5c27e8545132d15f62e8854fa35e29e2281c9fb070a060497a8dcd151513f62e6935b0c7e2a2c3f6888289ef019c3b58a67014e29bc1ca93c908cb4f94520413b80ce029c537860b0f3e29043b58a6709ee0e52033c0670826019c09d81990437182c100406780ce029c1ca813b043611943b58b7509ef1d7c89244658ed61d7c232879509ed11963b5875f0bee484427b421b8bee2b0c56e82078f2a4842033c0a7040e2b0c204806682530e1c7d74067872a1dac1038abf11fa029c56188fb0c2a04ec09487670ed217dc1a6827b06860e1c56c85d31962019ca039113043510ee344868722bd086e7d78fb51f823efc217870f1ed5019e3b58767069a180c318877d04360e8c2188435036a2a842db806710e1086e7d58fa508663d8438987151f59081e09d839526fa1d9c3b5875f0bee07349278cbf02ce32c4684413b8436081c09d8395070a1dac30a8171225222c4440818d221e466455f421b840e0e5409d876b043610ec4578b88887704a43ca820702760e542fb961f0c8e06043a192f50b4616e43c883eb070a05c49cf8ed51bb5086e10383950276029c3b58b7509762b0a103c13b072a029c3b5820707c61dac5ba8767069a0e146794207872a04ec55493c9040e04842324207a7920e54554876b1712190c5e981d302e2279c2b492a30fa22eec88790f91b362f1a09dc395014e287c09d8a03279228c430a820711024f243b08a30840f1dac50c813b140609ec5168387279228c42e2861503a6182c88793d70cbe26045148d9b0a5e079c513863902ce504444192a1144904ee3b58a190ebe0fe409d81c882530e543b5875f040e086c50c8129224a)) (q (ReplayFast.packedGroup 6 0x1d3e4f185eb945a4a8c5db45e98fde18fc30f85eb288a175c10389e30c8a1d3c925851d0a9221242f48bd706421dd407a936512ca0cc471c4775976e1dd45e545e98bae01545998ced165a1ad431484770bd1217e45a8873145a557c5db47758e021dd242cce5b085639aa3f7c5eb0c7e187ca2285d72422081c322924b0a3a152442487ef022610d421586c516023fa47c083fb13c91fbe1038bd713c6216419b843707d64a5c45a88b7117220dc42f88910fde101c91c8ac715a21c04488485990b225961fd9297116a22e443987ef24722b1c90e8a9c90b3175c0cc92e9038a30b40098407197d21265468a75150618a435a818308ee57f4a4b45eba5ea17aca63863f899216662cc8bd28bd706042f592f50c7e2a345178e81109118fe0d6847f13ed17ae264859916ce2dac5089195116a21cc925955f16a114462e285108b33040c5454511a68657aa27fd3f125f60812081c1030c7e09b45d241c9870e0d0c0e49045076a0dd42f587650b32144427f47538c2a4dfa31fc85902061d4c56d8199081643ec9f881d30c2a25944b39249112e2c44440863f182d2b6e56d8102976b21fc84c8b2295b7232456c47538206216456d8199245e225c44188731102443c2e2861524922c4c089904b17721ad45b581d30ea52b6e91788c915b52cf604b9474966b04ac71b4859820621645164b23a5c62b6242cc46d16d11d3e3b18bd682072a2c3a78b848187038426181df0206030a3a7c74f10b2251e8bd8ad8923b0e5c210485990b248845d248598e9e21645e248a98df6534a28dc51b02812166a44885915b2065445489e32b1e03d407b8b6917960e1c83491af176d239625f870725aa57da454c61517ae2da4af19249070e2f2c58891af0a5a044c5db85551cc12166a4495cf15b1215e88788812c0121261cd8dd6908f0384918477b95b241245d247718b664a7a3a8c6350f2d1d3e5458a2d0e1f44a444187d3167a2da2356c327166a108233ed1a30b6a4ae22f4d5ff0305179e07b818d0c56172c29584770bcb17a4849457da6d24a3a281c5e70bc9129e0b8819107da41149a987dc89174414ac143a18c3e152432285a1210603d49258bb9097e1ad41d081f915b64a1c92c87ea874306844f180730a8631f474492bf094e4a6a0d1c529074242240d1405daa86173c30e95950916212419a805c83671b9c58440c19fea3b9c1608d5e80bb18742e7805d2162030202ed5432b2a5444281848b0afa587c06081b301460174a8a90848183550c281848b0182587c36285cf0ad618b498c951500ca21f457745038b9e1874aca95430cfa444c32a865322be436c023857d213a1544b0f856b0c5a36043b888a900de45cc68383cb193d122eaa195950b9e18740608043067a11cc24595110afa587c84e85510ad618b4281828d0e1e1ab40ad817c8d5b1d44356874e8e1f173c30e848b2a2215ac31686550cc619f49868d808a074274aa195950b9e18740608043067a11cc24595110afa15442b5862d214a1c3c281457dab2a03042be8b5c8bcb1794965457daa86587c84e855101822dc45b185cf26522d52245c48b259111ce30e85cf263610ec33e446987fa1dea0d1c5cb00ea215a060d09d0aa2587caca954301822f245d88bc12bae060a060c61d2a86173caca961f213a14742a8847303463b0c2be88471152550c2e795952c3e427428e855108e6068c2be806f0dce5654423861d2a863b0c5ac909d0aa20cd430e856b0c5a11a48b98d0710b20f2c1e480c10c1911a6762861d0c5a4c5c48e90db2a2211a4683885929ea4c641e480c120f9211e84e85510c3a173caa1856b0c5a42942458503262e1c3ea3986630e4e36022bec61d2a86173caca961f213a14742a8847303463b145ac856b0c5a211c5f08eb5067a1c3c2da817b03be544c2be90a50a06546427586550cba1ca41ef82a520fd211e84e85512c3e173caa18847162e2c349948b02908f550c2e7861d2b2a587c84e851d0aa211cc0d18ec30d6e211a424c48b192e487cade4847aa86187436295950b9e0cd4411806f07be57cca0c8c971239208e3738f968e1f2f841d18eb5032e16560bd856c88e7587c84e85510a3a5654aa183af08e6239475e4473ab2a18741d7909d0aa2587caa18ebd210e173caca961f213a14742a881a303a6165484385cf213a587c0f68b592b2a14742a881a31d8a172435a882317a22f2451a861b08e62b843878731070e25a43aa470f897211dc84e851d2b2a173c84390db22be19f422690a50caa447c249951d0dce211c424806f241a20a419d9191128e1c3c0dc894e90471ad42e48823176a11cc5138b2314513b1632c95410cf911ce471842b08e52ed65678b2315a923960e98ec50b2b2ef45d88bb50c521d8c30d88e509721652762c1710736074c95087df035a159c5e441a3971a2de45c08b7d0b921ad40c1932908ee110c41b92a103462862761c5cf29e6444c33e4ebd952629e45338a8116462a1a75dc5d70332070a3fcc61f23d1116e3fc845a89c34c5c27090a8908b18cc1a7834b2bde1cb49a245fd869e211209dc5fd027627c2656c153006e054250dc2b91959281e50d8f41140e0ad476f4eb79b4e24a2664cfa31dfe09446644a5394a63ebc76d83631f853ad61d192f2955f3a8c1b38da294a72abc771835d1fc924b6529892c9d67) (q (ReplayFast.packedGroup 6 0x1bb4a25477bab5a534a257c68f095d1de630c9059222e15e20cfc4130eea4fc40a0819e8eeb104c40c811d0b6a081210dc5a30b4a086a3b0cd991cda15d473b46d18822076c1ee46999c1e39041268c7689cb1364272860c8bd30b94a9f82e88437086c3c641ab8356280a2ccc7070282452a20ccfa51e2a0dcc7e243ab83c227121c4cb8116f241bc5be4323821e0eaa0d5c1e1157d04d69bb910f17850426351841a81bf484c843407f8356037c03f8699021245e456c410980aa166203fc0df0d3206ac03f89e3170a0c9c02a859903a62b64084838d16b60fb420c882d2496443c3b0410988262d6c2eb925f0bf2191428e961301ea015441887cb026a01ac08483e3013a2da203fc0550b3251145e286d10bd22aec579890f03f20e2419186b7170e2dfc25c852300fd17a6a228bc50c36074c2f48ad90332243c086877903fe0fac2fc9087071a106620c882b105e44c4439948723422ee22f4d445178a0c6c1918a9d120e241448781f9021a58945898b0b0a3a17a2368c0550b321dec55d80550b321dec1c686d10ee91dee04a83330332043475d81ff0296075c4944775a7ea22d4439905f2342421c56346d1921e2b622ccc0f90ef51076083806881bf1a640d585990eea037c4f1832701a61074368889711ce222407a8835196a278c193891d15651b468bd8ad6883b278c06983270c360e3420e91f9170510760e9841c81bf186c4a387ef112e222441a888310e60e34924826d233e0c7c579893112662aec5bb8b1f012a0ccc0cc810d0da2052c06f81fe8fdf2b5c1c6890f22f62f548c08b828ef723744f14775a3621a6206fc1d701bd1d866cd8bc48e9f1784ac3448b839a0e2c0c88cc1207e0fcc245473d9126300418294988e1f1f3c3e89131221e482c9594345a34616948c441ab945a1a6402a81ab068a1c3c4f183270b9a06446478b688e1f06ac8b68b84868b064456c877b198256120d5c191073e17341f68b5b035620ac417881710e61f4c1bd837723ee552c94a928f00a20d1435886b30e7a56dc44a4519881e154438385190b624c2234cc055174918fe31383930d6a14a48d0847711362554906942a8c7b116c80745eb8a86060c41b85cb8b9a01cc8f6405580aa2a2a0fac4331a7507c60e58d9a820b186cac385ed09a5015602a810503e252240fa8bc50c36172c4f180d3291a22048878afd15b1172e0f8810529122b640fa81f100aa17ac31a85cb09ab1e5c26a45eb880a1dac2e58597022617ac14f92d707a607741a7865529be57cca0c80e3045517ae5e286f500de1b9c73945cb839a2f1430d83df00de5644887888118ad165e200944280ab04140f8948903ea2f1402a859702262f4c2e589e315b21a645eb45cb820a07c4a4481f5178a0e843628ad917ae4e9c5db8b010a6a11ec5e585510802400a2cbc10503e2522402a8b69274e0e1c2008e5c872b1b9c0374055872a2f4c3ca81f129861014a6785cb00aa10f4179941a80ab07d45e289e303e20f7c48980550b2d172e08281f1074213542cbc11303e207d45e283df122610bc362806f16222c044114395820a07c43b5840517a6530c3ca85f90f1a10fca67874b25fe40bc1798b1a80ab121402a86e70e41081e8878bf883e32e140fa8bc5040e278c0f88597072a4f245eb439583a6121c5e9420783e258a408241f1970a2b64991810503ea2f141ca85d715b22f5c5c2862b040e1e5420485f70f1e1e3422186fb0b6a2f2c0ca83f903e2278c1d08be1176e1b14580881b0b9211dc62492cc888710248cd43a180962f8a1cac39513c62f4c56c851117090e560fa8bc50c36041419a83a108862edc5e98b850a660e52221c0972a450e865e58bc50c36148c5e98b85072b2ed431e4105951607d41d08105072a110c2bec3df08064fc40ed829f18cd110e4f18bc501a615f21d0c39522da04165168443020a278c0fa8bc501a60e541d0840115b22edc2be818d07be0a7c0f8941b29262f2a221c10513c612142f54105874207d41ca8443066a172c5e5855102224a2465681510c7e03c40828bb68c7f0cd420083df053e1af4187941b0226016c84380a28b972f142918bb70ab2421c2fb85f925ae1bd402a86e71d15110e1d0863f0f2a0e540fa8bc517ae110c5e5855108022f1429a93a71cf5110e56c85cb031a110a31fc39508020cd421e843f07be044c0378e49063a2c422f4c4b910190e561d0839527922e145eb8597835a2da22bec6f501de55940374395945a15f41d081f5178a2f5c3ca859713c62b642f5818d03e20e545e5459787424f145c28bb716464c4caaf457d970a52e456c43a1951628b43878bd283eb165c0fa83a129122b621d0c1f50c7e492c2cb8ad9231e16948c4874e83eb18fc92585970c3e530c1d094450bae191428e85491516278c5db81cd03de15f49d381f5179515f62e48bcd032a1d821d0ca8b145a18fc2cb861f2986492c5db83a113c601cc2be85e88743492c5db862b0aae57141d08bcd0eea1ad423b8c0f12a91dd61d085291799181e303860925ad17a69518bb88b2f2e143f7863f0c3e17a43ba94450bae48444f193870c8a109c925851d0a9221245eb81ad0282175c5a8891716c21ad461d87010b2e2aca3f7c63f0f2a187c32385a300ce4cd23bac63f0eea492c42f919517ad166e086859a8eeb18fc3ca905d23de) (ReplayFast.packedGroup 6 0x19c88a85a30e961d6c3ab87311f0a22dc4f28f23069e40bc00f858b0b121e8483087690e0e118434b86c7175a156c6f483671de916568d880c7013a2b722bcc09524ba165497941bb9ed60d6c768409d813a456404e81bb071a45ec0639181171102760dd809d22f615e4487826d117627122bcd17b04da2e3204ec1bb22f615e42098067018e1054aa2841507c6031c3a5834d013915e60638bd88a333a54ad44507855a0abc1588dfb267e33aa268c0ef0c422c62255c43b0d810eae44b8889106a24e21c4c4a90d7d06ee0dd838904da28621c4c0c7146106ee23581ba83c31e847e441bb8376072620a838d2aa506ee06384150f3610548d38a028357186430d8bc4831f14a435a84d08317584c7418c3a818f46c438f8ab7071a072406381ab22f210543b981bb0c32062c0f081c9018e06ac8bc84150ee6063c0dd85bf031618a41fa89c513ba074c3b19487246e22cc43287fb096e278408e90630d6a275a0f0d18116fa227c2f78c4a837714045c241ab839201fc063871f03c228541fa81910d462a32063d1b1018e1c7c20a8737156e243c0c7417fa3ee422c8dc40c7a36212ac3f881ab018e05fc25587f103f2104c086859b04060814a4881cb0c1606242da85590f261bec1d58173073e06ec1c443ab9452289451386270d6a141a063c4ab018e0eac3f844aba36212ac8bc8578895746c40bf87f10aca1cdc8b6851914060e3456a81910b82189c3bc87cf0f6211340f888a708ea11dca5a8acb0d5e17542ac84aa8e6f031c38f89c082ff10543cc80c70fe227a49e291ef02fd063e5a787990f51031e8d887f1018e063c39b857883c3078450a47378e3e2d042098d7e831f063c2bcc71f156d063e19390fd0e3e0e34210882f0fa649bc50a41358e860f8c7ff40c7882a031c570813501a62f240c5c61f2afd04d63f8861922f204d45c640c78fe225cc51a8327073e05cc30c85bf240e10840c5818f105a20bc5f8910f20ee1f4c920873703c615e40d38491018d1fc60e4807e8e3f0e5c0e4923500fd0c1e1c6830689a31c0438f888f241a44c426847e3a5a24c5a3b7c0d311f2078a33fc4550cfd180629288108467180411946df8ede1b7a39fc42f1295116633b84588e434a943f844638a4a118a368c76b0da10b361668dfc88af133422b41398272237a2bcc6190af11bfe33c8c6e8cc3174c482434783220d1a2fac6212211159e012960e8a3f08e465d45078b7a147a263c4c90e410ec62ec913684df111c13743038b5e141a119c5f5098d07c62e6873e839308cc84e851d082a07c418195952a86154407c838d159e2b2c56a8abf2542206c1f691a1105e209442e86ff113652548dc881703922ada181c56703e307b420a8303142607c430e8303033252ec0f684150f3223140cf43039af608ce1c681ed213a147430e85cf082a0c0c1d88aa30ace5654aa1955101f21e645658ad511f62b3c2e486b51036468437d88a3081e57dc42685b50e9648a4a5d806b24f64bac81783a513ca0ccc119456783e229d21d8c30303da10543cc83b12b2a03e42b38a02876307c44d6881f13010c0e20a81ed145a1e62161c6b719e107c61c68303058619840f8841503da1e6430e819907c62452181c3b124960c0a1d8c5cf03e22414330841503da1e641f183b08cc30e3454e924b082a07b43cc81f121fa0c0e8d8830283e30e344fb888d03e218742e787e30cc22df24fbc88d0c3a173c3f18a26911b492c4fb888c953b10540f68799145a0b0e8d882c2911b46f45124303a37a2b2a0f8c1f106050b0e30e85cf0fc62b3a0f8ca9d03da0c6c210882d221e0ebc20a87990d260b0c0f889e4824b332c75c812702490c0e54e8415074e46aa161ca9d082a0e9c55d83e905a60b6416182ad1bf239947128303111a21da2f7c0d30bdd2456a5d83b18826067c10b8211042a55041d8939312292aee20a8d3695671ca46584aa5a0664bf240fc61d0b9e1fb43f590488467077485e881f04660c5a54ec3971af92a3620d904d1af92a0e2e48a2494eb26b466089c08cc318742e7866093ef0c9c30e85cf14e919864fb866094eb10844fbc7ed105d216e9168b2e8acf18742e784150fda1fac3ef904913ee2adc56781cb02e2159a40dc85b103528be2098768945b45e40ed89f69427243c3cc4a1183b631124fbc69313c917b608685ed272127963b5840f163643ac1eb47e381a614f430d91bb105a20cc88787e32586078a4f1c199227234d22f7c5ef24552596224844b0a35176e0cc85da928f137c7fe47698ed2502217dc2fb1f291fe619c95b48237046c85e87f892670d6471a49319c6a391c1ae8df4923b0eec8ad49179d0e382c11c845a920f241c4f149118e624362483c48702051dee14f877a920b05ec130477187a64f741ec4515881a04743b885148f8b1f145c448e7a2de166246ec17902f64bea45cca17035a284a45bc5f903963eda44ac56b222642ba04ecb89013a2db2449c515028117b61098215061d0f7685686f083a3050440f41cf87ae43ac1ee40ff8bda17bc0e881cf1da603fa448c19b0102071a42fcb81191a2df21d5c3ab13012126ac995628e9315243a44831823a578240cc1db081a4e32406c76303a646540d688b316ba1fec5b147c5835a2db207ec7c501f905fe5e48a3502fe2ef22e0c5c1154905fe0c8817e8fdf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129e156812101a212f21becb71091601744f4909d0a3a0ab40fa8bd10a922f2437a86e7098d07d60e680f702661f1c3e492e7221e177cac340cf96e207d404e8ba915be28cca4480ce83eb03ac24580eb0c3a28d45518ae112ea0664a5d84fe82af07d46b040a180de02840ab859b0d82129c3518b3f0142166c1be86c08d471a8ca5c8b408d4706841ef86c70d4606046cc46c787be059c0b980550c3a436c200829f07a61ca469144a78142055c25386c08d47068435146c196e202840ab859b17b20734360892500a91b060d086a309762e32351c3df053e100434983d28b3702840ab80eb013a2d2c253c1710bc10df61ef832d08020a7c1e9834120a6129c1be415780de166c351805502ae02844338b6c8d47055c05086a30f8a55da351c59b0142055c3518bd907be100414f941b07a61b040b385e08d83174c55991668d47055c51845e1839a11ec89587db2415166e0ab857d813a2e9a23dc3ff2bf10be62b58aa482af028417c859b0bc202842be806f00aa175c0ab847b07be07244e08b41288a0e841ff880d16ba32545aa87b30aa214d421384310286400223dc05509162704a2283a107fe2d7464a8b5508f614d48a495730f6615447f38ff10856050a0abc05502ae0f7c35193231681055e3a18055039a39dc35183ff02ae2ab45ae8c8d2ae51a8e0e687e88afb0284037805d03da15f44e086e307be1a8a2bec5d70afa07341ff932302ae2ab442f46a387fe0e1c42c45e1942a0be403785e10d4601543a1818102ee4e049028ddf10c60f7c89894c914311a8e02e89808bc307349f38055039a06541ff838702ae40ec89589611016289c43987db0bc2079c9048167260a5044541459b96e2028417c8a35014207342cd85c1a7ce01522cdc0a100de15f49f28b8c8afb0f7c30e909d0ad6175c3168401065a1af414f83a307a617042cd42f985f2143604e8b4a85f30be43cc80eb070e14347e442f985f203ac286c799074e175c28681cd013a0ffc0ab8aad173e36a45d142f98f3203ac1f182f90a1b03e406342f985f20ffc1c38fd085f3073404e83eb077e0f040ab9053155a2e7c37d8ba30c3e311c2868748828b068435140a1814205142be82f916d90ede21a8e7885f302840a2857d15ba0be44f38bd922da1f1217cc17107360edc3608bbb05f243e402a46c1978e034c3bf46a380aa0604303c1731bc115f62be8ab70afa01bc57082f900aa173c82f817103421a4c0d687ed157e181c1ef95468c5306043a192f5014d15f62be806f16e206842828393080e18a472e83fb16811a5e30e8789080e4fc2314c3df080653722bec06f0c52492c34b86c70c3a524c2be847f0b9a05c45c0870f26ad1a5e0b88697179217343b746978d2e27a2314c1a10d461b1c02e86290d821b8e0d689c48d8f06840c092f512191b060d0862907360edc23f8b788d4705c45de85690d371ec4453955e8d2f017424546298d260f7c20193e2828b028404e8629028a2e9a314c09d158505160d0809d074e051403f8181295e1d0c0e7c1730726376a0a2c0eb028a18740d0869303b610340e7876d1a4603ac0b3916d0f3242a404e8569139e1c3c9518ba30a9a2e5a303c7df116a1dda27fc40709fd140e29e80d31ab9060e380818308ee140a0c1c6290d6a060c23b93068bdf1cec27bc6b50d350c7e0ee90d4826b101c21e40a180de028409a84f7019e2ad456f81ad1579033e18f8b1d0bf2075c2f780cf00aa1f145c5827b16dd17be49a896f035a246a27bc09d16922ea40c5c1ad16e504d6050813503162b72253c22f1151062ea448a30826b0274560917b143902860508135065a129c27b818b156e06b455f418b8bae18b40cc8b1d26ca101c2fc860503ae047408b944f0316033c1bf83a3270e54ec2f78b4115de0fec3fb45efa46a015227bcae10bae18b40cc8b1d26ca101c2fc860503ae047408b834b289e062c067837f07464e1c02a87432a762dc439d84f71f660dcc78e44a7946a0eae50c81ad142904d60508134828b02745ba81ad169504d604e954d295e1e6409a40eb813a2eaa050c62d053e0eac2eb84a7065a10041ef843d28360f4c21b86452bde0e8c2e0902f069e004400b8009032e53fc0e1814501d6294405045c1853e1974331872b0ef60194384850b061d166e8178d22894f02748bc8ac287570a7c1a3860708020f7ca0d83d3075627f4349848b839201521d5ca8910890d1e04e8a1e8173174ca2c80b8863f22e451941e1885610b47b641c9870e48d2063c9cf013b46c404e83ab039102760638add03c202741cf8347112e222441a831f03910d1e20a80c7013a45f42da9115075e042406383f517b107260e4806e84db1abca5a41c9839209b40e4809d094e031c5b641c98b3602741cf81910916225c9b3937110fe220c444807f102e0d1c41a83eb0392078604e839f0342031c20a83a707c607820e4c09d03220e7c0d080c7082a44542d187ed0bf227940e4834108421e0c1bc831b045e534a245c09d0916031c2e08b88821306441cf81088b83031c20a91a715b9166e04e80c7082a1e6c0d081c88b2b1b8c9384461a84a0a8a04ec595112e21fc84c904908c2165404e826d157d11862ca889710fe42648248595112e222441a889f0b2a225c4448835013a0e3420d83eb110621cc440910f0c2a1714063841515c2) (ReplayFast.packedGroup 6 0x3a226ac2ad2152216c77684e10be24ab46b182c1056a13547fe8f4928e61b4c94544e1855a216c77690a9262e13546b184e101dd135606880d70582251c4de44a786fa10641e080cf034202745a481ed0302181c5a3437d894e033c0d083c1083205c46f0837d09aa13dc2be94030f89135626a8335094d15f62f08adc89ef033c0d083c1083205c46f0837d17b1135605080cf03420f0420c81711bc20df42f882ad255a358c06889e6894f033c0d083c1083205c46f0837d0af9106605080cf07821e5c0d087990832017425344198f32068420c84a783024f6402a4419855a06843cc84190be24ab442d85cf0c3a0ab46fd8ceb058253ec73986d322261bc220cc2ad10b6173c30e862d21b64384a7a87270e524a2c58c8d07280a10d421682ef072610621e0c0a10782033c25382ad07d201540b981a11945129e06780a107820ab41f4843100aa05cc0d081810726365a1e0c4a7078207b45b644a7878202845b682ad07d210cc1f3862d0c3a173c02e885b213a129c26886f907963392253c56b055a321c23383c907bb444c1ee447b857e33a21edc2451d610f0605080cf07820f6c0b8838508f62f642e6912f15b911ee06780a107820f6c15683e703b611ec9eb80a1055a0f9c1e080cf02e206844f380d11512368c8658cfa891717c4956447b81420ab41f383c1019e0e140b881a108622a24b038d97123205f46fc803f057633a21edc3db085301540d0862887b70e1415683e70c3a173c9c3885b0ad618b415696071bf20abc15e82bb1c4a399467483cb0792433c37a43c1858a02821bec1ed03010b1615683e882af0ab41f340cf819e055c5b6418ba1ca089402281c0819f062c0ab87c5019d062e0c58157019e02841568a31291211ec0e48055094e0b141e083db0a4e0e8c1ff8d5b27fa0df21edc5d3055a10a424585f70bf20f6c6b1842b09a90f6e916933d0d2a0b2432a83db0b1513561c38d4a8853135421584291dda358c7c38d1b057a31047fe44d5855a1e5c7e48eed1ac60d8c1aa8da71ffe43547da43c1858a033c0ab818b1462522423d81c900aa028415686210916100429383a307fe0df6772821916290b160ab818b058a28c44b581c900aa174c05082ad08020f0424587210bee17e475a87d90caa195c817956f06f90f06050818b019e055c518948908f6072402a83c10802129c27b8431085e13541ff8f4b059a0f0c6f244f783160b140ab840109ed13fe32a94508783033c0ab818b058a28c4a44847b03920154253856b01420ab4310848b078213dc218842f09aa0ffc7778f8b189e3d2c15e83cb0792433c80344d587fe359a1e0cb310cc218842b58423084e0eec1df83c10546294c0bc95410ada12f42618be70c19129e0ab818b058a028406b8bc709aa033c0ab818b058a28c4a44847b01420ab4310848b094e0dfc218842307fe3bbc15d8c4c894f129c27bc7972505131e0cb9072894f03141568427077a0eec21291f30576343223dc15715b90b160ab89e7058a062c0ab80cf0142129c23d8adc894f52243e2448b8ba648b43d184ea875705f415142c582ae28c20c5c157013a062c56080f902ae02740c58ac1019e028423d89cc83eb152c25f952923d1062e0ab809d143a033c8bd809d03162d220abc0cf0142131c16281f50bae0ab41d584f70916055c1d086f5285e2d745aa80d7192a14d49948b630aa235b4980900c82af0ab4077942f0dea13fc0ab84a689ff0ab40778743137a36b406b8d7489170ab402e81ed10b603bc37a848b138113de1d585d70c3e492c64686450a3a2d540c18b6287570eac433805487570eac156805d03da216c07786f50916277406b86e71ac2342c1f384310866354c64f835507863512245c0d109fd0eae2eb861f0c8a1474646924b288a11ec4f0818313ad07d650a81f5075601540c087430c210eae0fa82ad00ba03bc0f686f50bbe055c4c041f5839a17042e7805d0c3e1914646851d130207d451442c5858a0eac2458ab7055a1bd4a17948907ce2d041fd84071fd5122e34b848a87571a5c2eb82ad288a492c64686a32496015430c817707563e1427b8aca875705dc9258619291217bc1d546978c3a07b4156885b00ba1a5c07786f50d8226b456786e702af034419081568d830ab40cc948929760f9c6839405085a234a34bc05d0bae0ab49258c8d0d2e1a8e6848b55031e2d8a34bc5d7191a492c84e851d0d2e2b2c0c18ad48d2f175c646924b213a1474a4483ab030606b45c043ab835a2de2162c2c500aa06043a183ab142a184615686f502ee4e046f585df8dce289a2cdc177270237ba1d5ca1500aa1d0c0c082ad02ee4e046f78ddf07ce10cc6e48321130246242d2918f14050b1602e82ad058a03bc4bc81ed0dea166c1d5942f02ad166e19089808757017416281ed055a25e40778a03055a0eac42d85cf0c3a4e1c2198d311a021a4c2bcc3551a5d13fe675843308cd0b1602e82c513010eae34983ab00ba173c30e840310ea18444db8d32858b0344156885b0b9e017430e8a03249632343238697263253d498d928b0e121c2c2198ceb149e503c162447b839a44ac23d87db0e9d13f63738b9e898f131c05040eb813a03aa263d54d055a02741f484fc81d7034406b89c8819f028406780eb17b112f60709073032e066c423437d874615e2075c37d01d5)) (q (ReplayFast.packedGroup 6 0x654646924b17462e5c2e486b50f690a86043879884c313c417084f28307268c04e8982814b271c04e898e813f0e4c39940878f2a10c40368635010e017402a83c1013e297c54093a1296656644fd409f8e8651142ca40878f2a18d41e086410f2a10c40368635010e0f0405283df013e060c0eac0550e8616520c1c62d0ad619fc2e7861d213a42c4a4984a328e64c5ca7a94f11b01027e925845503aa0166925861f0b9e098486d93171a46323404f931909361c9402c40a58f2a18d41e08087086210cc036874f2496029422a818303ab01543a184748307173c130885b21b64c6c96c40878f2a10c4219842700da18d40c183c10e9e0f7c04381d524be10640cc961327e217e401c818529263b1405c41d595262904540899714ce532429e83fd116a3f2c439854d234229e2043c141010e075420c8daf187507560ea8a92810f05042eb861d213a42c42ae84a30136021c15041d580aa2a1c5208a8114ce075423442a18bae18b4a3993172a8253c4a79921f02f2008417c82a08e9f1bd42f78e648307175c3ca86350c3e492c64686450a3a0f045498a7903062a1a399c38714291c5e03f94af0e2d1b7e31a80a08d6718d4358c795014112560ca849483370e4c4f8406d8d62066c036956c8d631e540cd8635014219061c38a5e8c4729f472b83671bed185e17f887c84b331dc72082591be90ffe63c8ce90246360a1eecc79166a33a21cbc56b07b9066e1cb806d14de0e5c036863507820f8c0cd83ff0c2e18742b5862d2b2a284426a46179696287c0b883a70ba90ffe1f1863507820d0687e84d483370e5c0cd83a7072e18d41e083e300da175c87e8b4b139e2b0c0e693e700fe18740e68341173e02a46cd8ba30fbe524c9508b9686830734646834117461fac8c5419b872e18d41e0806700da066c1ff8a1e8bab52bc3a181811bb50ffe4e7862d18f20ffc03985cf0c3a2e5c92582f92b362e7a1ffd4af2ab5066e1cb863507820f8c033806d0c5a175c87e8b4b129a25244e78ac3039a4f9c03f861d03350d0643992a106822e5a0cdc56b0382071c92e816702f606240cd8303217a00841ff860d098613821a0c5852b2e0d021ffc1cd18f2079c674812321fd0e5e31a84310f2a02841cb805d00aa1d0c1ff8595830211d652f80a713f50ffe02e8055288a0e840e0816714be2a04a598474872f1e5421884270c6a028454986350142265c1ff83df072d0ffe31a80a107fe297c53384cf88fe27ea1ffc6350142175c97481c703120ffc1ef89971cba381451b43ff9526133c51d83ff1cb9133e26793831471133e1fe8e5c8837189cabc43e58aae589a1cbce0500dd0d16247840f0f0e57dc3bd874b0fde1b7c3f7866f04424bb21a0c5532af909b6349829f0da107c608695a680db0274036841501931e6406490fd148203e44cb8327013a10541f48a5f072e1084415881707e6065487b837703960d0414f816b881e2c6a064c41507c501b61a287610ede027420a862d0f322a0403691a30b56284430e8a8b2742297a036c09d082a1e641f28a67013a23b41cf806d14f21ad40648997033e0cbc0868eac81930c9c0398c7918fe55ec63b406d873e02742ea806d0ab207e4aa18a871516189c2b283ed0e9e106a036c5d5073e02744cb83270a7a1084415882f10e601b4320826d1822303c0f8406d813a265c2ea9493150e12e41cf8327084220bc3e98873105a20a429e809d11de23ac2e686230fda2c3c820928f004e2a2c35886b30e6615d4036861702d6558426780c90b291dbe04e89fa8ec302744fd8a4102130e7c88281088e9f20bc439882b013a07c4aaf826d14f1125e29e86e712e111d65d88b5527462eda1a2c09d082a1e6423a8557212a29041a283e501ce04340a64475813a27ec1cf8997064e108441788370fa611d49258a7888eb0e7c35a80730a86125a136c47504da12ca3a4c74918c911ae04e846b13d51d2650d8c9a8e6f000464047218a72272230cc18d0b8e4a122fec009007e17f222cc02b08b116f635482130e0e16f2225cbad0c311126224844b11251c7e81791e2836f53ec675407b80b606dc03d46a38d463b1c65082591f011c3e002800f01d1117622e90968e030104706817d12c51be601d921e8ddf528c8ea46698ec2015209dc13b1415146e334844b0b32146a2d3c5430b4d036e81781c2815702ac09180da8d7f151c35f46e392c6044a363c7490b4236a202fc05f023d04be0978e6e8d830af47fa46a38d46322c12f8ee68d47094c1288cb28ce737ec15e8e728a37112428d45bd861221c2266c5450a7216f206dc673099a036a2dec53f13a511be347846e895f1bbc89384ae81b31ef406c44958b7a1252115c22b05c90cfe156833e8d2f0dcc7da46298bf217dc20992c70f191866a0b8bb30a6a2efa308c53513b504261f9810886a30d4430645938b2648da303c32d276d17be03785e18dce2a021cac395178d17066678cef0aea33e22bec6550cc61bc227bce311c8e0ac467c44e1813a186c5cf44d581f22b0a253c8551b260abc6d2448b80023672234c7630ff622cc23444198bae06640e2437d82fa4aa4a814145800239ca067ce3919d60aec6fd40a186fa129c067841907820514050848b00ba2db2245c1a1055a13544df80d11ac603bc270848b282113864df81a116a601cc65b80372532) (ReplayFast.packedGroup 6 0xdfc28e9187206a2204035910f22c607c22d3c335146a18542d381ad1431169e3d78407021a03fc28e88cd1412069c1fd8763102a01522cdc055034f101c9e981a727ad0ede1db8e388aef101ca16407b874601ea2b6c573270115a61c691de8acb04842d341e1884e078209ac0590269157602c87a0846717ec119446f89da11ba0b4c1690ad1144e2b6817c8a03187476144e1802e38b2251c3631bcd126e02c8e38892b150c2e5449398be318a0f2c1e51d5511ae1d187c2889304740a092fa81ff11246568100804f013c30a81e303d2009c07f446986760cf40ec44558f2e10f2221ce5b1c760dc470a44218a72588220dc52d0b761ad423b84930aea401220cc19916f501b6109806c882b0ab4643950b08cd0ff62198c86873f36146ff918285f7381c7228d0c854334b41608ec084db2b0404e8a3e826304c45d541cf823a27820d5c5751f3906a62dd8b92834f17e42d285ec82ff0aec704413b9c6610cc710410988663a8a054c10f064616cc10240a780023a7a03ed55f159501ce1b6960680db0564484405980b202a409d93c500da029c0d386c50f6601cc03e81a900ba1d0c02a93c90586042419d90251f0a1cecab9849516a9042602c80730dea01bc3739022814f01b403e80a9027601743a180552792060497a817f014e04220d4c05d00aa4f149e481a9034e2bfc5848b5d0732475a0d3c3a3164104ee0e780a900b207b43a1807d00aa01cc0d5813b034e36b4136421b938209ec4e241a781520f7c03693c900fa034c0d38ab705422afa0d3c1cd1d0a07a49a38b408277073c03e8059027607b403983e70dea03bc0d3806f0e86035ca878dad0dce35d20e7c06d0152016403e81ed00aa4f240398acf10ce2d720d3c06d00b202a4a62874b299e101490885f90bee10bc97f902f1edd04ee02c81ed00da02a49e4807d00e6016402a80670352069c221813a834f4bd40c087431f0a073c501413b83021d0c10d859b082902a6036805907c602a433e82fa815301f41f1806d00e601641cf813b034202a404e81a6873f02745cf413b813a477c1d3839f013a15cc09d85d48153073404e89cf0152366c06487db21320ff49718b74882b25f40548a0e8437446408441a9843606a4513421b95624cac4ff41a9a2322d720d3c08d21fa287a0c6c73b1fc901f60c681a700da01cc02c805d00aa4f149e481a90f66297c10d8a790e761ad403e8a86843728f45388a7b070e065420d41a980ba1d0c02a93c503024bd452f80a713ea4e040d441a7843606364cb806d00ce06349e48059034e297c5338a41103a03dc2218a86834f06340d383df00dd06361f1899700b201b40398a810cfa29bc1fe853d071a290419384210192063441541a7882a01cc15680ef132e016403982ad034d1056156807313220c840398a5900da105453493c9147a10649f28a62883301cc52c838700b2244c2f78fe1085e3e7a20ac41507d1086e07c821a87fb103ca13421b9482016403684130c52086c32343f78ec6299a09dc573013a05cc09d406d8c6a0284036439f83da01fa0d4d14913e501b602c81ed073e01b40398059132e4f1402a81a915010e7e036807300b2265c9e281ed14be29bc53c8a810aee2a2a17dc0f9011901b602c81ed00d90a860e98e8480db1b7c03680550e86297c39d826d80b23a8a036c26d00b207b40364131813a2a4a036c073054201b404e8131035329e4a598a5e82630274545406d813a2a4c098809d00d904c603981a900b20a8409083270a7a45e409888490a9a0bec2894131813a04c404641a78bde069a1a0c73b14bd0a8604e8a80835306a4136c635078229ba0d4c327013a27ec3258a92834f1bd4aaa41a388ee172431581950bc9063693b8703197901ce30f8059242201ca098c131132d01ce02c91ef00e50326543809d17450236561809d148101ce039861f00b21922039c05903da0324046807300aa06040bfd2f50e862854a66809f02ee376a064c05903da01cc04680c900aa05cc9e481810e86368439d8109a6d62ada064c08d0c6a0f02046c9fb00e6016408492a313261ad423b80c90c4e0232084c05920ba29e2064c1ed00a902362b2895480e7016404680c900e6287c02c807320ba273c5d18b970a86213a064c7070d8d01ce02c905d013a29e44fd899700e60422046c61f00b21924046805920ba03244e88a2125462e62064c08d00b2417450f89cf174617ac5cb408d8c3e0164324805920ba02745498a7913f6265c2f58a86811730ac18a40879b9a210a036ca67013a1404549405980da0164043809d054206340648a4103f22a1c04e88f111da17340458a4b02fe068c1f5808d14f1022e476808a831b0324043806d00d604261cf809d0d5a265a064c08701921dba045c08b033d021e0438a6f00b20324043806d0c6a0f0456183e907c6287c5a5839b02e201ac0d387d120ee09b49028ba480b3016408480c900b207bc235413187ee2a1a02cc08714de01b404380c9039a287c2e68717031a03e4035909d00b2138433f81a90946556202cd24b08aa0162064c131013a021c06441318262021c1f18a6f0c6a0d040504131810e01b403583e907c61e6487e83fd14de273c5618b9f039a02a4069853d1b362e8c3f087cb286a04c418d80f5081e1c1ca6a43fd810e0f8c3cc806d139e43f456185d700d6))) (q (q (ReplayFast.packedGroup 6 0x254031807f0ba63a5492e85db25d2059c1bf810b0c7221fc4408883102e2084887881310e64a8449d893f128224f45a1802111c64c1439a8739068601341f581eb06d20ddc1dc8375076a1d6c01681930eca1a740569270821714745c88b8f0a7e12fc4a0893d0215018e013803d0b8a185404e857300c618e443f8881226241dc902810fa32a243c5a64063807a009c04e851d17222e3c29f810f097e145c1918941127a16840314119804e066489c85c5007a18cc30a809d074a1b1457c811900fe15ac2e985db1122456ca9d81e70c72220c43981ff20e6240490e893c83cf079c3724119813a00f457c86c5074a185408c934b0c6e079cab88fdc82330274440888320ee21cc9028ae4822b230c296823d022a272c08c9068822b14742a2852d047a23a44e58021022a41a211ec5450e4107fe90d890283cf18d428e8b91171e043c25f8517107a02a20d4c1d30c2a02740d481e701fe241a0f3d13f1699061e30a81e7030e241a0a6c02121921072031c19922721a9c03181ff03ae47544f189291d2634140a641f7821e1b2201ec1f7007a009ca44823d0392015449b81990f3e17e40cfd4bb033d08f60fb802729122d020fbc027033200f4205820503ee023c3cf860903ae17e4422823c868f0c94130c73f076d08f61a193f283ef009c0cc803d081608143cf85f90c2a023c07f80550ba602e4aa0937d116d04be81c8e58807b101c01e40919cd239641b78e1e807b00f41988027007a0e8c31a8346807b101c11e803d063610bc1db403d804e08f409793f103320814319925f0c0a01eca44834b007a048431a811d289e151422480910ac2394470b83731cf504be2038027047a0664319925f040a1814097843505ea0ec470f91cd190a09342268e98825f009ca44823d27e20d2c92f860b0c1218142fc819921f6081401e81210c6618d408e81170282513c01094bb00aa09842a28469025e010402288b110de1582097c5450282048431a812f0ac2157c2ec886f08be12c40fb8167007e16c4450841509f21cc4571872f0fdd04be7488e3f18fa10c409744698d8a21a435084a910de00fc4584261804e066492f8205023a513c0a093f121f6045c010803d047a098430286330c6a11a4090844d0082011434c849310de04ac096856118f911a63cb931e889b1b142ec915684c3009c92f86050332081409086330c6a0c2c030811d183654ec2ec85450ac23a2474687131c7d08f62038027033218cc31a925f27e2081487d8605089a015c130834705ea0ec411e803b1e410ec618d80f5007a18541d8426184c21b12226c0270332081407a93f1007a185431a81c7038241ec2e986c5030a01141a3831b05ea08f41d8c32d15c603442a28fee868f1e5c21f426190d21a841d8421b85ea4732008c0050022144a01ec027033218cc10d8347037e52aca44809f074626cc31a8797080e2c749f88605069601ec28f803d0d2e3c7a01ecb1d0c1217e420393f126ca045c08e86350f2e52240cc83e7085e513c36b94bb012200f46d687430ac209842669020868f009c31a8797232e52241f384071651086e0138635013e1e5c0cc821b1cf20e8c1a389b3033218cc0de94ab0746108c217925f27e208142fc844d023a513c46e8dad0e863322226d14f0ffe011455c43478386174c2ec80551b5a1d0c3628def204a05dc573421b804e52240cc81c70ba6086c02a41058ac63a4204fd629004f027c0828171004e15a49b64105804e0d1a04fc50d004f041455484b9004e041489488830fa621cc440882908d2076c04f86350902064494a926f251e0e4c357805500d6479c2e892df16ba1134988865f16c512e604f89c088d304145548468890311e45aa4469813e041401389c10a8a102c894846902ce4b4c02a85050c6a4fc43ba834b282a15da234c77d11050a962d1874b21c1009e08285c72252220c3e99357054a041404f89c122522dc4491891f11121f34440910f10fe44c40f7802703b6101c1ef8819053e1d7c63392b3276641421d9d22d05250a96082912911061f4c2e393570b8e18545a0913f16e104ce1528c66820b04cc033846903b64b5c201809f0c2a26043a985451102220c44485c5221e20a443987cd142a120403780d1020a0ecc98281e3144e169448841378ad62212099c09f1302235c46a8a3508d207bc3a9887f11022224898910f0f9a04cc013c02700dd04ce20181db07be12e2013c54501a20c840998027026d12e614f92d718ce1d7c82892b3023a28a2234ca1903a6285404f8981090e11a430a8a27070e151460591af0e625772234c05502ee15b445043b3ab0e26ec09940ff82ee1f9204fc0ff013e15a49f6809f068d03fe286809f88d22aa48b680ff0eea169c07f840b27e20d2c234912911022d8c28286150c4a2d045ae809f03a612e47258e5d17fe0ecc42945a781fe102c05484692252220c439850516c6027caaf852d1cc215545aa45779cf639441b68e6088d345b407f8775028203fc2058a1527e20d2c234805503021d0c97a81770ada376c6f1836d1ba5120602a848120f24d2a234c469034d1226086840d0629120630a863500aa12242b6848081ff15dc2e380ff2252220c3e993570a1915de07f834683e314fc35a8fac81ff45b43a886150b4e101c08687af27a64f5c19a8577087e03fc0c481cb07ce) (ReplayFast.packedGroup 6 0xfdc35b938307f6164a0a6c325131104f6196813d068e279a09ec017047204f421884230396108c03183a9029a2a4c52f90f5148e061c52041cba846018c4cb8a6714be0d0c1928f6a83272a4c2678a5e830f072c92f414d80c6299a09ec063132e0c9471c4115942e43bc4e1406984b2064c638825f1c0501960f581df047e0f6a02fc9b112f626bcb01899a802f005c0c3840107be0a7ca0d805d07a60cb43168069075257bc2eb944500ca191409e95f329fe537c93c4017822a52241ef8401053e0f4ca0d832d030e18b403485d7002e57bc322814d00ca017c646850b0ef6534c32894f72c2208aa02fc11f00be1efc74981c280cb0c5418786a900f630740328e93260507ae0ef8c91047632620efcca7047e3b42099cc2117d615d4612401783be005c09941e78caa0d3a0c3c18707be1004196845483c32a4c5208c2f13f506be0d7805483a700e41be419384b2094c1288c7e830f10143b592d703ba0f7c14f83d3030e123c196806906fe1d0c02a834f10d2064c0d7c1d3035d064e0c995691c8e3a5c12f824719062f7470e41938d6e064a0e9c06b149506be57681c9149106b629685451325064e02a806b207a220c43983410ea9061e3b5840500d20f7c08a829f065a05340d6941b0096061c27582e308de0b9208ac3a900d34e3c0348a8f022a100c0ed80690746044c1ef89fb053e20649eb941b096a1db487085d114f211e44cb411580d20e8c08a8a41151e27ec6178a92822b0f7c202876b00d20e8c089837f053e06b4a0d83d30ee2064c39585d126121bec383854f13f229dc31f8a8480d3045403481af0806008c56e41af87be0e8c08981af00d202843b5811500d20f7c40c8adc822b01a408a8405014104560348115014106be34993e2822b1dac4ab876b00d20f7c0d6876b0746010c089837f032616e42e785d1146205c4911869b177501a61d1804306fe01a42028115035101a64ac8068822b0e8c08a804280d30e8c021837f035201a41d18043022a1dac0d6c3df053e4b5c18f83d280d30e8c021837f00d206a601393ed140501a60e683df035e185419b83a30086044c08a876b032616842d285b92c02220488781a904ca09f410f837d0b1a111c14f83d9217a01a407a88da835307a4062938a822b1714b008881221e07cc08a4193a83e42e4a0e41878ba61ffc275858b23c605ec3d6902e829b174ca26829f28360f4c0a684cb0e524354a6085e90b0e077417184ed11290536a0d85d309d6459c3ff8047096a0b8c17284ed1f41046686484ab096103fe1c78e5a80ff073430a8e7903d210d48b0406381fe074c03180270c2a046456785c500a6220c43988f500fe0e8c55b8387090e1d6c0f889ad0d5e2b2c19e809500960ecca32407f823201fc07f4119919203fe5a085c5004e2afc0e68615112e580c43f88811106286440b910f10e60e1c0ca9249260a46bc3ad8af724122de435783a306620de404d935880c704640a68063039a03fc44b887f110642645a08195070e4cc49508b812bb62de20a6c119171a018c07f8615192630cc82985c30a5e1bec5bc95d917010466031851101fd042e6fb83571bf1018e0138abf004e2adc035861500fe174c2e288971102220c887887300c6455207fc06b0b8a03fc08596011106271449b832916f2575c5a0410b8b8a314c03580ff004e18544d688fb06522b2c085888325420e1c55b40ff80d603fc44b888310e6286487c955f16f103fe464806b004e280c44b888310e643e403e406b80aa009c035817721863e14450406b81fe01ac09080550b76009c30a86350c7621fc440909910522adc0e6840102320654924928526622bbc07a8b6311ca1c1c5ae94bf065612dc269806e8233009c55b80550b76185459d8b7081ff01542dd80270c2a18ec43f909916824b8c55b406b80d601546d6911d138201ae07f80552186015407f903d1102443c927811900aa40f4441883710e616ec0b38eb500d60dfc3ad86b715dd01ae0b381c1012e01aa08cc05501fe4d7c02a8173142901ae3a185bb02ce3ad40e0806b023215d45aa82c3093104663628ae71d2d04566498a3481ff009c07f8054821718dc56541078cae146a07fc1c9156d031e8a786f9038100f601e8ae080ff009c501846d156d01360f08fc8807b06b455b4027804e45ec01e809d009a2dd2031c1672baa1622026c5c503a600f40138615013a0134031807f020e18e4440910f01fe031c2438b9e818f00f403180c681ff1854913407f80fe00f404e80ff1695041e2a2823d282219840bc811480c701342e281d3007a009c0cc8615013a48ec4ae809703ee059c1bf83a500c601fc08586391102220c887887318161d6c39886af0b0a07ac0628107088a250c19c8926820f48ec0bc81991d2a07dc0a0809712ba44e428c814d020e09ac0a5410f87c64c82085c5390a5a25141948b9a80c70134013923b02ce06640fb85c5007a185404e80630a5a18e4939887f2262043a031c09d03922d12026c5c5007a185404e804d2bd218e4440910f00c6059c9d84063804e042c03f804d00c618542e2809d007a57a431c888303324a841bf91e4821701340318615007a02742e295e90c72220483b92050ae606a4441883703a6009c0c3841b0c1e2d12031c09d007a2e5a026c5c503a60ebc01e80270332185404e91390232)) (q (ReplayFast.packedGroup 6 0x13601e833b002e110402687950c6a04540508a5e822b01343ca8635014200f402e8055002e1d0c2ca803d00ba015439d804b288a29e48a48a80818f018c52f404d809a1e5a05cc39b2c0606a2054c565099a18444ea40719322009c4ed404d802e0cb48e8403d809a01c401e8337002e18d402c86b10881013601e8071041e299c0548a6700b201340c940a980b20cdc00b843708820fac3ca8a93252e22d44398a5f0c824e0c8d08189209629e2038c03d066e02e403880a903ee005c1ef844080e301c405480b9002e07fc52f8641022a01543a1818c815300f419b80b9022e005c06380a9081610fa08bc01707be10e208ac5d311da23c40e58c368173087c01e8239002e0ab406380b9022e0f7c21380a927e20d2c08a806314ce08c44fd41178f2e031c01e8337002e01c408b80a8822b2a3c518838703c502e63cb80c7043e00f419b8017022a0f7c21380a903321e7c102904b0bf254c405c40a9844202a456e422180c60882063ca5f018e2db2110c0b114bd087e02a814d03922a3c320910c83ef061c03181f38326299a0c3c0a1151d053652f806b16d904d64c48a3913da295c2f38a5a822f102c21b4115881200f419b8017086d01c601e833700e103fe0e489be818f00f419b807100c5023e51f8a9114ca4fe452e404d802e023a01ec03d009a031c502820f00b2005c196843708821e542038b1715ee52e455040c7809a016400b832d007a03fc4c083250935023e3ca8b2a809b013419681df00e3005c97b406d878210da026c04d002e1e5c0f9404d841e00f4026840b27e201b4031811500c64fc400b8391065a38dc1a5911129d501b6533801707220cb471b834b22220532026c03d041e08ac0c38070807b01b400b8059007a0cb421b80c703ed00f6036803d080e023a01ec20f018e01b408b808f009a00f409a806c809b0e4400b805913420c9402641cb880e106208bc06d002e083c08b81990bae18b49e494ab080e0e4461d88e111e654d41fd86b71f99045e00b806d00b2031c0e58391009a023e02c801729b901b610781df0722083c10f8063018e01b42038adc80db0cb4031801701422b740cc925f27e24d9487d85f9022e023c91a8055297602e4790953500d9087e063801711da290454788f1132e4d94203811d08322a1c52f85d30bb214bc02a958114f1031e00b80c7065a083c0ef8059086e1024107819515ee47c458b41df962a018c52540c78466073400b821f00b20cb421b840907d6083c0ca8391044201540ef80c7045e4ef41bd4221872216fc11d82212a5a27a211dc221138908ce10f8059002e0cb421b840907d606541c882330476077c063822f277e0dea11dc0550b7e54b45494233841e299a10fc20f043e08ae031832d002e279c1c88221864a38da10fca8f0496265a107c0170d79031e30e85d302b2031c41341f3872239a20efc61d213a174c43486c5094210ec6d840e795ba01ac52040a9a7ca2e22011c6170295005e1bf801703be010c011811300ba02a411c81f301ce018c10781df0046044c02e833b12da069a107c171180e17345558adc81cf005c0ef80230226010c19d80b111e2069a058c46514cd02a600b81df0472008c089805d03e6010c0588063043e02a4050840b044102a600b802303be0e8c089805d047207ccae080b10152018c31080e70142019c3c6878f0b461d343a586fb180a083c3f7958b177618fc5e7421f80c62e22054c0170162018c01181df0472044c02e81f3008610ac5c482210152050410f422180c622ba10fc33b034d02c601181df2b82005c11c811300ba07cc073833b0162087c2a594d6843f299c1d1819300ce087c211878f0df629e431f8a86843f4e9421e40b183be044c310802300ba005c21584310f2e18c403382210152152c058821e8443008c0ef811300ba1e5c218842b002e08e40f985cd2b820dfc0a0821f0a3a2a3c53c8a870c4a1ad40c884770bba3eb210fc1df00ce008c19d80e72a1205440aa827d27120b8c37586ed060a572a0fbc407154107ae17f889c83bf0ea401181eb00ba015431a833b00961d0c0fb81df014107de3628a5f00b2164439d8ff683d707dc0f5801703ff018c05041f7802e07ac0318b15002e07ac031802303fe07dc56e41ff802e018c5c48b6d097628c402581ff177507de48783a883d70ea4011962903ee07ac011804b14be29e452081ff92d21aea0fbc01714cd008e01181f70dbe07dc09ac79500b2181a011c1f7026a044c84e80230746010c00b8a6713f607fc23f8a9283ff173c30e820f180a15ac02c862d27921e54033878d0f1e0a942f888f70c1a1b5411984d7238a13641109388826b04d452541ed80c607b20fbc135002e0ab40fb806303e60dfc0ff81130086078e0c881710ae6279c3ee87d1221e204c0f180d317120d0c1b58369178e1cc422d8585242a2eea0ffc063162907de00b813503e6292c533804308ca07dc0c8938306862a4c2058a6083ef0d0c00b842b08624fc41a58e4c83e707b40f98063146107ce03183a3162907b64fd81eb8746292a09ec027014104d6196813d026a1b7c09e81df80b21e549db4135865a04d20c3c99713f629040ca9056826b005c09e81870269072e192898280e327bc4c58071147504d609a81ed00aa297c53386fd1481061e09e8795002e0dfc5338a9314be) (q (ReplayFast.packedGroup 6 0x50bc11881f104d257d48c9846b29de283406b89ec850b09242188017285e35c414095f504d753bc70d425f802e01bc19089bd01ae262212cc6af002e07c41248431285e4be2124c017285e3a7a11fc1f1002e50bc11890b50d2a4cf4345804325f108c60f8804b03e208c411f824904be005c0378291002e01bca179173142a53b46888ce484a30c6c3d34249846207c411f8017285e399211fc231002e50bc0f8850e846307c400b806f0422097c1188259047e09ac67a8251049109ae00b806f084610c41d1839f1dde393c27d83c3059a340c6d9828506e64c6411b8eb0847f0b0c00b806f056e0af41358431073e08fc79b42c3802e01bc16182e3086209aa171c39f1f3e0abc7ae823f87860b3411f8d0285873b7c2188efa84b308c412f81f1002e01bc1bf825905233394128c2cd1a220702118c25f03e2005c0378467002e01bc0f8821104be0944161823107860a448b98d9106ae37da161c1f104be0b0600b8ce500dd09460f8801700de10c40538017042201bc0f8825f08620e7c8b983c304a10a4612f821103e2005c0378cf5046237e2135d46304630f0c118425f866a07c400b80ef009509660f8804a84a3340c705823f86b6388c6e5423184620b3411f8251058215e469842519ece0d547ba423f857638a2118c6031c31085e3738ace842710bc2198a528423005c1f341f1802e1bd20f1c86123fe536a0dbc9df036e14b429889da836f277c4ec8545177d065e78082bf1a1d051e7988d248283029c03741079c66382c15a8cfa81ab382c72c835d1d450246048809d11d902460058948810f0a14467401d85ca331c037400b81aa002c219801700de08541088ce50cce196400cc0170de1002e06a80910016084410980191d5223fa00cc00b0086005c21f83eb042201bc10a81e28017005c037866b042a08441098659042e041c00e800b149a24b40cb837306ba1d045158f0e8017051c08380d50cd6002c00c8659010e0e8c08987410282221cae38b04810f0074083843e803b051c08380d5002e084400e800b0032084c10b8423010e03a423583aa810f0844109801700de19ac10a800b0cb2085c496808706aa0dbc1ac87411d5d051e06a80170456051c4854197842a08441098217149a24b41b98ea71d4a0ac467e41478426005c0378219042e08445354141802e01bc10a8211003a002c10b8b5f1d7e0d7c0be84a6820f0354048c42f0426085c04840ed802e01bc3338215042219643788cc681ab005c0378667042a084432c86f1149d0306006821526c1014e4958225008208fa009c0130102003c0e0401f838607040cb842b15d500460088b4b0037027452f40118022006c5b685c507462bbc1bf89210d6e486c452915d00a62d7400f83292865007e008801b16da17141d18aef0d6e486c452915d00a62d741bf93cd03e21c8c5aa918d16c5006e00883a315de005c0378059288a01741d08b5d0dea2da457386c516aa1b9c2278823203240440a3922d0181004652f801115de572452f8b6d00b2007ca214011802e0cf475a8095002a01bc00d922d2a4209a4a328b5500220004a528736809b3ad419e801700b2511402e8eb7047d006e04a833d05263ad44908a5f001e004400d8597086e018c00fc4090141006e0068eb5067a005c037892100b20f9c0a6840102f205ec0db8c8719ca211c8734011801a005c19e8eb5012a005449082fd05fe510c9e78059059a12f40a6400f801a003c0084015852257d4145400d84b225340068015002e199432b86f712a225b406a844700b22cbc026400d802e03540a08447001a199400d86570c4203b411880e8802b003400f866d003600544788027293a43d40ca8977020e563a076c0d50cca195c07642318de21e92076c6210461012e00b806f048e10cc02540d584b209440a084470cca195c4a68967002e01bc12f86f712b651ec5ac88c701da035424b8d690a9a113c4a9425f84a2199432b86f11649096604e88f084a323c4128809d12990946478806b12d9041e07a810684970cbc0374247802e119c03742318de257c2026c06f04620134683423f99aa0ba4037423b9c2638441aa8df0846700047398e270a0e38e2118c2eb280a01ba117c4c1215a13c2111c2231c1508ae20083e684431e74760421f973a027453f420f813a29ea102cc31185107fe59b8e3283ef0d746fc41e39c161ba41578e3283ab01ac0ea41d1930e26244c283992b49072e1b18ea2836f063418a41a98e0203ba063c67304c102e615c8f36816348b4729409f87fa06da047c6212225013617982f112c9012e7058e9f058233ea01ec0b91405005e025804d00b200f419d8017011e027c547840700d9027e047804b009a0f7c01e8017013e2a4c5338a5f03e60fdc1fd8a4712ba178c89e8a78811f02c4025804d07be01641e0808e809701341ef8059007a0cec02580c700c625b45b68b8904f6166a063c03d067623c452f9629034e10a44fd404b809a0f7c02c803d002e012c0588add151e2db45c484bb07f20d0c5188eb522b61eac1c384271f5d012e02683df00b200f400b81df01622b745478b6d171212ec1c183f91462102402586b72a3502c602683df00c602c402683df018d064e31084ea831b04440e841178d8a51142eb8cf116062c249948535089e2c342a8900a822b28c451a95cf1405) (ReplayFast.packedGroup 6 0xd8c402901680e71e741108eef00e63bf209ac76d0e9604d48b741398cba42fa09ac3bb0f2503fe04e810321862a5a078d02f006a0fa416e83e300b203fc47e80f082671e74529412589d615a207fd02f006a0f8c1f482dd081e00d402c80f18f3a50845294093987e30a41aa8c3c811f023c3068c5906c6309a047cc2906c6316a041ced11ef20d8c7d14073882e0a5a02dce690396382a01ac017048600d402d91650da6109c037809f18ba03c2030c0592ad1016e02d803501d2005c2be800500de0164a108061245a21840f1823f03aa55a427b40618486005c02d803507fa01ba02fc2392b5a056202dc01707ce090c02c8797002e1b4c378868f25161b741658035084e03a473e857d000a0f0c02f8c012612168c2da808f00c22a7c0b281c502720bfc02d8bdd0296049403489ae80b700341e18a9f00aa005c037809100b20a4c02d82a711ca00840418093026a170403580fe80c3001400b86d30de2090c21380590f2e017c98485a3011e16d41e1928b059603a473e81670302071c0398bdd19ee0164030814c81ff034407f406180aa005c0378059129e01840e48321132901861f8805480bf0f2c1218059002e1b4c378868f25161b741658035084e03a42be8005060a080c030830102b20a3409c81330c4216140c9859d0c86135ca1d8151024a017c0e84139847e01ca030c0170da61bc416580e9000a023c09940358486109c0748005002e016427784dd05be00d436986dd01e60f2c8b286f10b3a444c0308797261204ce180807382b20a3402c81ae80c316a42d690ce806b0b7c00284ed09ce03a400b806125164594378867100e60014264801700de00d471e8df51c7e38dc0998dc91f320d841024133894608147204035800a132400b806f026604e41578e2b006a1c7479f4035855e093c01a8db91b7a128c1024035806a0d84102821d0d023d6209cce010e3a380a099c1331de61c747784133855e3d3c38e8f4c80e7090c02c807300ce1e5a039c00d002e0f9c66d803f05be001427780e90122099c0994061802e15f4a10800d0d9e00142778243002e15f407482df00c20f9c048826700e600fc66d8133a4ae433c00790bc80e713b411f80550266433c1e284271c7601cc71a4133986a30e45f64061802e0f9c16f800509da090c21380e9002e01bc12f826700c215ac5fa8cdb00aa0abc0994061801a1b3c00284dd09de07ec36684ed09ce005c048822f20660f140ee8061007e144c92b4061801a0b7c002801700de024402c8a9f06420c5418880f5027201840e0884712fa26244df8619133d099e00b8bf700dd097e00b857d2841095e30691e90c621c22124cc271da23bdc306871d09ae3bd2121c01701d2193c1f341ff9ebe36fc2ba8f52827707fc72440e9802e03a4198892a81d3005c2be80e90e8e10cc09d8a53205e373a102c683006a095c24693db0f6d04ee074810980b20532074c0170afa001431080e90212538411f86f1245a1b4c09d410981d20014310856b0866005c0378861048608142cf857f0cf610cca428108840b444c1cb86f10da60812121c86101d21b7409dc4330636005c0378cfb1c160ad409d423f8c4250842c640e9800a13b431080170afa50842c68193007e17c419a80e883f7500446881fb208d03c66628269062103be67f8350800f32a416182b3057226e2002c2e3000e097c11f8017046248b402c806f000a03bc3ec95f50caa090c2ef83a3205e092421380f10002099c142809b28c90a160548563125e0afc6b28d4f06da350a124c3a3002e0f9c037843f077a0002121c23f070a03bc11881a1002e45ccafa800505c6097c916806f02ea10c413e82651d3232147438ae91c3d05d623d8e3681df092402a800502260b8c003825f047e005c118922d03e2016403783e702ea177c0e0809b1d6a03bc054856304860f0c1de857682eb05d41c28d8b05920a42124c2e3000e097c11f8017046248b403782e507ce0e1400082c907860a141248e4b05d30d7c733400584be08c485a800506fe0a16218828485cb162c2e985de8487090c66c81470aea34aa121c2b305723222002c0170462089400282270ca243948c982e304be01bc11b824303650b8e1188007085e10cc00b8cc529150b0e7318d1c8523370c15f8cd6800f0034118801710da1d64003940d0122002460b803b0d2a097c11f81f100b201bc1ca85df03220e149bc8285086610c42138ca907ba0a44a608767060a052c4cb4291801a097c11880170d2a21b43ac8007281a02440048c1700de177c11f8059070a1e5c142c01700de39a42178e49057e33ea135c26b1951094612882851f520d7c7ef428584a20d941ab8fbc84d709ac1ac8f9d1aea0ac47ad426b9ece35141588f3884bf07c474f843104be3992133c017279e0bfc235425f802e01bc1f38433047e08c40f8825f0d2a21b45538d9d07860d5c72a425f802e01bc1f38433047e07c474e836506b2367472a80f107862a9a12cc26705fe052a078c231008a005cafa92a5084e10c4219922d00b203bc16484c501e245cc04a94652b5e156c18a87070f2d09466f58dd106b23762124c8ad057e370a11fc017285e08c40f8823f281a21b43ac8043007609aa11fc1f1002e50bc1288e4303e208c411f824908620964142825f05860a0414842c3802e54da148c01700de))))) (q (q (q (ReplayFast.packedGroup 6 0x4bac3c2806f00220164002803507ce1004061843f003e0f2c18087930f2d007e00f815d02be2c6c3cb401f801a00844238e2e8023002c1d18095067a3ad400b8015088210dc20482fd0f2e511437a804c801700442e281a1003e002c525806b03da5224048837f15420654ac79601235e03d44408b03221e025c194800500fd0046011805d0e86015400b94450dea016400f806f00221cec0d98ffa8047007c58a400b803e292c029802300f6017400583c10a4d002e029802301020034031800b00ca005c03784bd066a165c01a846680a7008c03d805300d60cd403640238802005c1f38023003e077a011d47d085a008a03dc40900f60206002944280f70cd4a22801f03be5114318801f002e01bca82876b0af600d40488013035e00342b586610c4212f485e8c9f0c1a01ec2618125029501ee00680bb098e0302032c0170315014e00f8a4a8047110400f83a1288a01743ca814300aa045c58b401f866a005c07f8239004624ac00f8431000a15f4a10806509da064c00b805300dd019607f801f000a008c00b857d284210c4037823912560bec36986f10d1e064c029c1090432047c77f402381fe007c218801700de014c1cf80ff003e005c0028431004608e40378e9b21ca089c32895ab063a329c788824d1f35014e006823900ca025c040801f000a038407290b5002e03fc2188023012201bc1f38053217a086408583c31c9d019607f801f000a08e485a80170862008c03440538472005c0378ae72a55008e048823923261b1404b832901f6306c032401f8472005c01186c5012e007c09a94a90aaa055200fc01700a608e4011919300de341c05a95250556014c0118239002e464c36283a1012e01ec2ec8869080a10f4044871f003d022600680230472014c00b91930d8a0e8404b807b0e0a1a1c344876b080a01bc68385d910d2024421d805501f6022485e830301b60f5a044c01700de341c2fe80e5007e0c74a178f7d0356371a03dc797087a0bf4032402380a608e400b806f00464a9487288c1044a24ac981804104b210040a58493087a0c149848797074201ec7c082bf1fe901ee35981328047003402980ff012208e400b806f004602d40448c4300d2025c8ea857100f604e4573821912be3aaa09ccee70d823e02011c053002e01bca1e80230472025cb118ae6826708e42c84089801a014c07f8091002e03cc05a8133010202248ea90bd0ae2042c1e883490272308c2704139812e11bc0df81b9047204e45ee85f30ca2161c3a2887b00a904ce11c801710fa0bfc0a984e70de634e2029c0ff0472005c0378053183e4d3c00e813502661a8c09cc00d012208e400b808100f62f742b888470de504ce00b806f0472014c9a7801d026604d685f94a90d8a11f427684e728b904ce11c801700a601bc0f2895f1e8903fe11c8017031604cc21b801700de04d400e8d07016a2c1c329865b016a085411c82fd02b21b0c59e91d904de070407f90f0826b005c37a9445026610dca8f8440826704cc00b822a826708e400b857b0266056421f8013002e0f9c02c8797091e08da099c43f0472005c2bd823100b20f9c3cb86c50e0a17648ec8555012e16cc2564125898e475208fc0550e760422085c00d03721bba07fc5b30b4a4952047c29f00dd01ce5c88b950a522e8202fc07300be00d41f482dd0aba1182041c08310d6042a041cd951b2e0d546c8407380be00d41f482dd0aba373a02fc05f006a0fa416e805900e6020c3ce8743272a294a041c0350e961574047407380be00d41f482dd07c6016403987a1256e1d0c1dd8a5280e7016401a83e905ba1e7416c805f00e61d0c529815f030a00e412a829307c6020c1d782cf05c20ab409294df0992047c1c6813515f604f407f412585ba023e3a1808e80bf00d41f482dd0aba017ca6f94f3011d047e7ee8ee31e86356437f80ad107d017e01a855d07d20b7402f9421011f40bc529405f801a00d41f486ed0aba0f8c0488c7b006a0fa417082dd0aba1bac1f1876d02721974310807305b21c2402f808f0e52160c04984f30c123f8cb16824906aa3f02047c65d006a0fa437582dd0aba1bb41f1876d02721c24310807305b2024452983c5011e136c0928fe2811f00343b6865d20fa023c61f405f8cba00d41f486eb05c20b7402c855d07c61db409c87090c4201cc16782d909ae137c02f81250eb9017e1f1876d0cba15ac39480930c1a04cc1f183af07d20ab402c83bf00be047a09cc3e3026e0f14097c12f1cd101ce01a83e905c21a14039869f0d9a4b3c09c8709097e0594310845d09e6151c8834165801a01cc34f86cd02721c2402c80350f3a0244342866f259e0fa416e82d90e86294c0af8185007221a4883828b061641a209cc00d00e61a7c04886850d9a19bc01a83e300b21d2c88a413587020e0c52240f1abd258144e64073806a0f8c02c807318aa03c43d0878a81e300d41f482dd01e2537c03980590f3a04d439484c90cba0ab482790e9090a04bc0a641358cba4302099ced11ef20d547b5411f8f3a047c7718f431ab23f54056829521ae4eb208fc79d025d01ce07894df0992197401a83e3075e0fa416e82cf05b20ab402c8139047204d43ce813301060eec0af9107090a57642c28e9316ca0614023832b029a01cc090811f027a19020a6cee3100a3f52039c79d00e6) (ReplayFast.packedGroup 6 0x12fc07a851504d901ce030806d0a3a14e429e811b02660f04a6b816880c301b4030801700e601fe29c852d041e025a039c059043e0f042918a8480c3005c28e811b026601ac030830d0116053c03f805900e5022e0a6840d07c5018603686cd00b2005c080813301160264102809d04921b343848017029a0164102809d0f3a046c09993190b0a05540308d791f4604b44ca41558a8a14b40e7414d80b2081407a81e90a8a14b44d44099820201b4366813301161c2435486a70d3e016400b879d0992147409c811b021a095410881550bb2121400b8099094a0eb42b4815902990846035807f096501b600b855d00d908161028ba10a622732102c5450a5a272a0f4c2110a6207a2081c06b2186040a039c073013a09220dbc2050a46084204bc5390a5a2e6a036c7070d9a14740358059002e01b4071824d089606dc03fc099012e0eb402f406d8e0e005c0368059174e14b45d1406d802e1c1c048807f04aa01b4186851d023604cc07a8259042214c40f4824f029e025c73f42598a5a2b5212ac05900e603d402c8255042214a456442558a7e14b4562424f80be01aa126c0e3095e112a108c05915a603d45d0420580b22b3407a8b9c83d301644d580f51399078e03580590f3a088a0d7c3c303c5068679f8fdb057235420cacbf317f60aec5f2416f86ca122a0b4c059132903d604e80590fce2a3a065c313077a0c5a035c06b00b22db2035c01b1696297c065806b00162852035c005002e08441268ab7049e18c43b5806b01ea05a401a8cf304c105a6310801700b2012c02480b10ba213d207ac1cd0c2a031410281e90b72215a065c24d156e073430a806b032a08441278017075e068430c91290a0a03d443f88811106205c88788730fa6493c0f4816702de031406880cb000a06bc45f88bd02d106be20280170c420a9495b8433029600d4123803b035d093e5b8824d156e093c0058c2f1429093e52f89c1049a2adc0e68615002e03440f487db213248e45b8424d804e297a108c211049a006c59c88c914a9093600d8ab7004e29520cecb73013a29920cdc38d0335014e0ce805284930924542852914ed092629f852d14e5090e66c8f9d057234f211fc09d004e2e9a118cd4919ba0d7c6bc40db855a036a117c2ad18d108b61568caa84570ab427f40b1855a02c2037d3e300dd005e00b806e84530ab473e41b1855a06c2006c00d00dd06a615681a8844f0ab43874225855a2fba110c2ad21cd087615687d884330ab43714217855a4ab2102c2ad09a101f603e806e80eb01d40374203855a369a0fdc2ad0de507d615695f483e70ab434a41ed855a4d8a0f5c2ad1c19079615684e083c70ab46d541e1855a0f5205fc2ad017d077e1568ce28293052403741d9855a542a0eac2ad25490746156919283970ab4a0641c5855a4cf20dfc2ad160d06ce15686da835f0ab44b141ab855a4a2a0d3c2ad29b506961569520831f0ab4a71418b855a2f7a0c3c2ad26150616156892a82e70ab44364165855a45ca0a8c2ad21e1050e156909e82831bac037413985ba01ba09ac2ad045904ce16c806e824b0b4c037411b85c201ba08bc2db00dd045616a806e82170b5c037410985a201ba080c2cf00dd03fe163806e81f70ab411340ed855a08a2074c2ed00dd0396173806e81c71bb403740e1855a0f8206fc0e300dd036e9568cdb16ca188481940d788b225fc41c40c3802e01bc18e8a9515da290cae78af081830f3421b40bb802e0502051c01700de02267398dfb057a38e200fc6432875005619a80148027004c00f400d801a0d12040c00d03e901fe0068a2e80fb00343fc407b801a046a03ac00d0fdd01b6006876880d300342894065801a49aa031c00d18f5015e006810080a700348ea404d801a471200fc011030d004e009800b004e45b40f940138022002c00981150016007c0098d14804710bc074402196ae579c15b82a08027004c005801f03c20e4c44b888310e601ac2e287570e621614617807c803f00445ec8a93004e2b840058a352c062dc200ac00d034d004e008800b002e01bc3cb80050dea004c2ef8ffc80272f240088797002e01bc0098395002a085c0138a80802b00143eb83eb2859004e00b94fc80230cd4009805d0022044c5258013002e01bc00a85592496037c2f786f5063a3e449268a80802b004c099805d0022044c362801f1c81004e02e801100aa004c02e81130016281458b837f002e4f540ec8aa08027002c00b806f002a004c37a85df2a4d004e02e805502e60054009801102260dfc005801700de1bd400f802127aa0764567402181ae1b9c6e38a9b1a75007e00b831d00dd0056009801100ba015400f81730029007e8c485a12496002c00b806f144a0c740c7925b1451005600691ef08560174089924b0d8a155c02c80ed06fe0154005801700de005401080230146040402b801f02a1008e2ab8059002e01bc0728cad007607ac9a74021801a492c362855707ca0554080801f818a069454c831d1b89005602e811324961b140058017254a50e4a1d806880270174008811300aa002c00b806f146a05cc009924b177a1b1435c8075063a3714ae68ca48027017402a800b146a0044089837f002e01bc5e480d7034a0764570401180ba015431a800b03021d0c05084748017002c1d18013012a0cf475a8017002a)) (q (ReplayFast.packedGroup 6 0x3cea06bcca9140e353468f8127032d01466548a071e82354c1068fc700d6288c09387491fa6124433b80d71fbe26740b9823904c6376478c805104161ff42b3883b02da116206bcfc7024e3f4c035873101ae07540b5825081af3f1c03582631e321cec06b41e591da02744a441cf839e265c01390f51359073e02c87730782265208ac1f30229049e024812481fb0a64093804f01fa20220dfc12b04b506f667c8cdf06ba339a0ddc0cf002d06de3469421261a433c11541b58992004a0d6c09f034608cc00b41a3834606ae21880348347027c16041979f8e0ae46a540118f2a0042032d04711960192076cc0d17d215d460a409f886a027c21684330636110a04fc09f05de10cc0a28016813f005c114819705de0cc400b809f0d224cbc076419785ee10cc73a819709ce39bc38890e31ce1065e1988335002e07ec11282368037006c52a416b88e203ec00481e682d3005c05a81b082c70fd420f882b106644c48ae93af225905863a5902f0549003e048800e81cf039c04641598432005a0aac2612c0d017602e80f8829f002c07c414d858a00320a3c22d01fd050664f80e4827306ac0064133837e005a034c09100d104b62b881e481d3341c074411d813a0e74525411b81ee14ac0d141118d9602bc14e4105820a0e1c035410581c60b1203cc20b10021ee4028849118ea543c03c410395d23462080cd2d056635da071c10103e610c40718cfb1d3e0afc724410183e6038c0ba8e6481e30acc0cb81471a4e2ba463040e3a9ea06aa06ec27d28a5036e06d9436814b0f2c0d9409981320d8c1aa8e56813338241ac8df6812f1c1c47e409597e6300c1aa8bfc811704bc035407f8fe6511a031c57f0e85000e930872911b2000c10040619da2372c1b38fa280bf01cc03540398c46472c6d0402d9cce07dc725400d849e018403181b9007200b402f800d09be132408081390266005c1f1818102fa4aa42b9815f02d61e6474c8e491c163a1c129845a80c700b402f814101c604cc048801700c60f8c036809680c7018c1278075802e0e92031c02d001a093c030805f0282038c09c81330122016400b828f06121aa403a856f00c606f40da87a10b7a21c431785090b6e1cac392809480c7093c026c017074d00b602f801701c60504030824f0aba00b400681010266018c03f804d123a0e94139831080ff15745d78c5526320e9c0da8c190711018e34f86bf0e11013600b806b0272157406a402d8122018c1f1400d80be0504071800d020204e408d81330122016400b83e3075e0134016806100be038c264800d0272024400b855d00c6026477a87410e8621a48748573047218f2016c05f0282038c264800d020204e408d81330122005c1f183af078a0eec1e3807f0aba022c03a856f18a23bd46b78f551f2a13a401680ad10f2403c40388090fea1f04104832501b901fe1f183af01220164026c07f009a445203fc7991dea35bc7aa8f9520361bfc86b887880c3005c2ae805f028204e400b810509c6135c052806100fe19742b7872d04ae0f140b1834a80ff017c08280e3002e04e40528061215602442cc807e80c3138c26f806100d5029602f810509c6137c09c806b002e0294030c2a300c21d0c2c385d3074d029602f810509ae138c0808139026601ac00b80f10cba15bc39687291b9e040c18883152b560e9c13880a50c1a0f141f140f180be038c080813902660244035801700ea1d046e7800301e20c42082c05f01c6003409c806b1dea37a41b3835b204242ac7dc410387760f8a078c2350749032e0dd8dca8153088c03540a58b3e16bc0e1409980d61e64821405f80be04e403580170aba53cc06a40978f32539a04ac139002e1e64043c0d500d501860438edb00c23f0a045c69f0d4a0c4202fc06b00be537c006811b0266016400b902f069e058404587a123a60e94082809528fd022e03583a700bd01fe035879900e72abc7054071802e0f8a030c3671ba9003602c801700e601fc10f808b00fe01c407a800d00c2147402c80170a8614c404b81e92bb22b2204bc09d00b220c4542408b80fe01c404e800d02d101fe03f8071013a00340d6407f801a018428e805900fe419408e95e1015101fe039807101ea0034030808b2bb215144d3407380e203d400680610a3a005c039807f0a76025c8328182812f01fc290853b00e20274006899280ff01c404e800d0a7a05a2039c071013a003402c807300fe14dc53b407f801a01c402c8073013a2652039c0170a7614cc0524071802e0164030800d00e601c407840738a7214f44e6407180e20814aec823c80e32e74aec8204801b01840488059002e00340388073173a038c0a08a6d07c601b40504073801a01840808133002e03d40394071801a018402c8017099201c404e80f50a4614d403f810d150a420453b407f8a3a01640db94d9159101ce02c83e3091209b2038c00d00b2005c0388535172901c600680610a3a016400b852329b22e82036c04d2bed003600b83e300c2046c099806d001a1e6475087151c9101b6035805f002e0f8c030851d023604cc03f94f70222053c065827117b90186036807300c2147408d81330a8a14fca6b8059002e0294038818301ea26344e4810301c612fc2fa4071a6de01c2045c5450a7e2692036c073002e01b4030851d014201641f1821f14da) (ReplayFast.packedGroup 6 0x1e2ae809f002e04140248081000e036c0718097002e05940da81a881b7001c040855d002e01c403580590c621dac06d800b007b00f456e40078aba005c04f81050092016407080070326039a003c55d00e2003c00b809f020a10c4040886100d6001c1e583c901c203ac02c81810b0a04dc03c85a32bee1bec0778ac915a618fc50040ef807a01aa075c0590f2d038e02c80e681c300142ae403d807a290206bd48900e1020e1e181d88103157421880350aba10c404f801700d602040168082810301ac08280d1012a00040408d9e81a3034406b8da106ae395a06bc35906ca3652069c2c501fd0146028808f057e05d4673835919f1023e72a8e9d06b23992029c08f00e1014672389331c6d00260cc810d2272014c0a5400784d6001c004805106b20afc12140d19c960ba46cb40b183820bc40709499005e0ffc068819a812b0f0c0a3408182de3a7203bc3c3028601da013c0270252067203dc05b00d5012e2338e8f042d00ce47380d6805f060c07a89ce801f157403d806b002e10c404f80710356003c1e1802d03ea07140828ca9005e02c2016c0710786068a007c1ab00e2109c04f8431002e0244035802d24d204146708c550cba1c9c3a1803303460f2405a8083012a16042bf803f059a085c272808100d21324007815b0b6e120c24f8153060a1d9c0094033802e0414025402d8356027c218801700f601ac01681f5038a094401982bf01c60552019c033115900b6035843100590266005818080f7016403d84310f4101ee343868b0caa01ac03d902f005b0264016806a812f002c0c9943680f71a2c0358687153e19541a683c300b2068c3d0404f8636361402781011aee358c0358105009235e404b807b1ad604d432a868b295a35cc6a483591ab20374132810318d9013e18d82bf05623ff47ae806b020a40a406980452c1a013a069c2bf1ffa012480a831b020a40a403582b11eba04d423886550d1652b48118fbf06b23f8406e8265198606fc793407b80d6011403d409780d611c40ea807bac1a08c2037cba70a8a29bc013808d00de032407b858e80df2e9c537861500de2e5c44c887f2132009c04681cd2472499c971813107d6025c5ba406f974e15145378027011a18540378c33026101beaed8b9f174e081caed8b9f14de2e9c013931d0119017602e909d174a01ec0648a6f169605dca57874300b23fcc6ef81810a62273ca228523173d01760338a6f00b218b402e807b0aa215242a68ba5139e2e7c5cb84730c3a173c06986b505f2357a02ecb4b14de0164064805d174a1d0ca57817700de06046ef406f94de4814431909900de02340e6814f2316273a037d0fd04f62dd202ec1e50c3a03bc02e8199033d017602e8b7501d62d2a02ec0ef00de017406440ef9696287c1cd805908a5017653790fd011a01744e780ef173e154c08d8b9681d74f94046407b80f61b7c537407b8b7e2d2c39d8a6f00de3be45ba406f969629bc03781c9174901be537840f00de03ac355807a81d701642a885490a9a50dc075850101f63582037c61d00b23f5c0b0806e80f702745a586350142019c0468119029e027408c808d039a07944e793e7174a15ac088866100f5046604e8a1f011a446484e8ba48223173c30e809d00b218b45cf82f90a0503be29280ee8213060405a81510c4200fc954962f00ce063c207837c81c7038c1b283571ed1038e6e483591b8102c6121836519a636d203cc62101610146654826b13720acc72f82c2806700cc6a383571aad00ce1b2835f1a8100be024810500d600bc0288cd305663acc6b48d7500660d9465480dd18d6038c68b824500f235c4078c27f03a1038e132816a80a30414017804900d634a466c8cd106be0d9468e8ca901ba05ac13f826501e100be03582b1057e3d6c0718dbb043a19540ea81f51eae00bc0288359205e3ce2017c0491ea203740178c9c81c701247a8836506be3d0479c80dd193a05ac017c02f047209fc13282771eae01e4783406d8d1a03cc08481df00d9018ea7a837f0272018c0888017085e038c233411182220e9a031c1110e8616042b990e900c6016486585f1023207ac97e8017022e13243d089170759046608880712c2e00fc95490cb29ea04e43a185810ad64c64874809106fe04640b982c5040610c421787a5058a01c409c8ce518260f2c272870d10e21a1c093c1551d3e1c6474c4119809a04463a18581263243a4a7a806300b202440dc817902f601c409c8119024e0b143d0810b022e1d0c2b98e870222382c98f87812635049e00b8423085e049a08cc57300b2055c002800b0746212c08c84f482af01c41d78059058a1e840478e331d3e3a1c67d88771006222a093c00b0746085c1138187054e2c9a088ce0b1d0e4c7c64287911d3103ee27e809d0bc103be30d80d30c02118c0b388510fc501c60ab807081af0854154806c815708ec1b88c7280ef03bc0f0404f9f7e0d7c6f6402b839e274404e89988013281c0d08ca900a200243a48a231a960ae479d400980a2035c6548a070056124409380090572115c78188411e76098c3dd806b03aa36dc17a8d890246013c055817100ed00266898d1f04c6352c03581cb03aa03ec2388d5719ae1954004835f0cea0bd46a0883905ee33341a9880f1aaa0ebc088412780a22ba406bcca9140e035c15c8f3d024e))) (q (q (ReplayFast.packedGroup 6 0x54005800f00020084085800d1c66382c98f8e9f2862007a010c0110589005616281168023005ca1b8015001600440f990b5009207b41d1803d0381004600b943703d60054005800100d6008410b8929016e02cc2e98621005a071c2d7906714a600440194015802a005c0f590cb0043005c007800100d6029c16f80211fb100560078001002a00a408b82df014d00a6000806b074e3f6200fc00b0002321400680291d3d0056005800100d617c40c090cd042e40ac2b9810b022e132498f8e0b01aa116c2c18e8680170054005800100d6016c00a800b000201ac00f812e802b005408b8031058900d6000800f014d00c60188033801e000405d4031806a002e00a9399001600b600b8021885e007600780011c66382c1578e4880170e9400a800b27320074007800100d608e414182891c66392474c8da31c16088c01882af24ea58ac00687f3075e2bd474f400b802a4e6400e800a802b00540164019801e000400c401d83720e9c1bf800f0002005c06e8e332996055200cc2fb0065005600780c50032003400a80e5003a0a0c03a401d802a0004035812f003a005400fc00100d6132c7ec401d801e031400c800d002a039400b800100d60074a838072803b0054000807a8033000400a800f018a00840a68001018a005400782fb0032008400e828300690076011833e80330074006800100323a7a00ec01f002a0314007809100020bec010813f050e1a1400e827506321b34110869f229a57b4438401f803e00540008037056a382a01bc01f00320054062800f0002003407281491df6408c09f901d0cf2363c388902705ee3c9c120864d00fd00ce00680e4803f006400a80c5001e00047ae81070019006600a800f018a1b840a080010042092a00ac03b018a288c009800d0502000400c8e9e8027069c0078001009e3e7c05c8d3e80232ebc0db400f80a60b140088023001d0046007806b00e20f0c008801f0066084a008c013000201c41e1806b0022018c0974011801e00440008071077a0bcc83080130786078a009c00f133a09dc199827902e604540008011016233ea008c071001e10bc1e183310396004a007c2c5000201ac00786dd03e2005405a82df09ba13bc2768083014a16740088baf0c1a00dc2c38063012500de00780150dba02d405280830e8600460f884dd09de167427682df22be004404c8216802b003c01a800f00d600540d2803716ca020c3a1811f126205fc0de4037801e00540d28195001e07c4310856b002a069401c800100d601dc03180d4802b00540898037001e07c408280cd2c1100e61e58070802b01c41e1800f030a005201bc1af0029003e038800f020a0f0c000806b006e018c1114037877a000421f400f801e00ce00f8033002e03c41bf8001024d00ce00f83bd000210fc1e1806b01a2007c00b833103a900b60008cfa803f034c007c3c3001d007621282c50495006674c87191c91005600080a8802700040454011807201aa007c001010d002e000805e800f027c0008e39002a0074000800b03e213b427786d3000e011400c40078002027c00e8015001607c427380171812085401f80b5042e001c0a9818d02ba15c486784c9001e004a005c015003a027c00b80010112007c00b80b503da002c008800102121e5a00fc015003a027c000801701120b24020801f02b211c200fc001002e005400e80b5013e022402084370266194c09a40078002027c00e8015002e00b40448c41086e00cc0dc80f3000e1a3498681d2800f005c00a801d0002027c0168089188210dc01981b903e2001c9c980430302161400f40338002027c00e8015002e00b40448c41086e085401b80f300ca07c427784ed000e4fec0b480430022011402380330185011e00e8015042a1b4c0f8806d0369011634694e10cd100b600e8015013e005c00080dd002e02d421b813303160b7c36c870a803b005404f80170002051469082df1bf5005600b809f0002005406782cb013e000400b94811c7100567398e39057e33aa003c007284a027c00080a2800f001c0f88015003a027c00b8001005a13b4067402d8c4216340af90cb019d005600381f1005a13b426e84ef00aa007400b8001035a03cc1e88015181204b4306939d01d9007600381f1003a13bc016c09f000206ea00ec001003a027c0dd401d800e00740f884dd035a03cc05a83d10b3a011486785af005901162d5802d8016005c0d882170385007600b81ad002b182c2ff86050bf20f3c05f40078002005c0638006801f1dac0d940078002027c00e80c1013e000400e80e9002e08bc331834c80031574000802d0102157400081a3086200d40028427013e005c007807107920f2c0038cdb18261394035870b0e360c040554007806a091a000c0810aba027c00b8431006a005402281670aba027c00b8105009210c401a8005000e003c66d8071007a085c034800b03ba057c0c080790b3e16e403880c500d6016404780010796139402392dd136a28c2023c6410e3500f62f8819316c90056082806b154e025402840078aba10c4213800f010201c400393f101ae463c0be8df3219606042d285b3008e12c402c8005006a188400a84f4800f001c02c803d00d5001e2ae8081013e10c40058007002e00d402540078aba02042138017043a195404b902f000d025e9f880d71231) (ReplayFast.packedGroup 5 0x20d400b8327083e0fcc3ba8020802727ec2e38017064e004a015ca81084218d400b83270016222441a887f213218d400b860f0e0e0084015841f004b0fac1f7802514cd00ae00b837f0056026c08e402b8c1e008400b92eb20f63f5c0c4912314cd00763f38016800b001400e4003800601ba014c00300b9006e001801a804f000c0984025800623f2011c00301910086001808c803f000c26a401d8006273a00cc003174d00460068413021a1564a48400d8006004402e8003001a0ebc0874011802a1724006801117b622aa008c6b50029003600c800d013a00548b689970006027487e89fb00221f544268775092a032200cc00d013a299a006c0030019005e0018a6e802b005404e8a78802b000c5cb40138716058a008c1910939003e001823f14dd002e001800e800f000c0054001800239aa001c0070005003e0008450801b0174005c00126410026000873c800b02744cb40039cf2000600280030022004c0008091024a045c0044001800a000c092801303de003400b80110016003c00080150ad23de47f08caf003e3d0a00ac0050099000e00c80050022092c00a81670026000403580cb0006018200cc0130022001418d80190122037c00a8167002e002c035838700420e9c1d29217003a015a010c013002200040f7800f1e8600140068fe1001632bc00fc01f021a363200ac015000a005c007800100d60e1c03883af004200941d380231e850096009807103b62d3c0084023800a00340088121001600047f08caf1ef2008c0858d588043004c002801700d60e1c03881db001a00440008027005200840128fe08053004c002801700d60e1c03881db0022002c0008025195d009e0098005002e01ac1c3807103b600440078001004a3d0a010c013000a005c03881db03de004400f8021004b2d3c1d3402180d60e1c00080211b19008e056802501b20a6a010c013021a004200fc0af01f900765a781d703fa021403e40158026001400b800f000201ac02c813d00ce0e1c00e8ddd002a0fac3c6874b205e1b44013401d8026001400b8011121e0e9a00ac06b000a005c0098059000204f41c38fd11bba10448ad80268027001400b808d000a005c07c8010800b0b140028013006a008c16f801c8027003c00080a7001e000401182fb0026041402481a5019a015412e81ff0562047c6bc40118022002c007800119f638cc6428071075e005401081230256361c724801f020e382c0068e9f0536201c3fa821b1971007e000801119f6002c6428071002a00840958e49003e0492010c001005619f4017401f80220b1400ac00f0002005c09d8023014d004603883af0022)) (q (ReplayFast.packedGroup 3 0x8c18380168003005c00380210012104c53383ed0001001e0058023000e00142988017064e005c1f9927710564d42003c007002e4254008802080170034002800b00362a3c3ba801d0041006e00d80168017003400280170016006e0fc8013a12a0082006c017064e003401380170026008405e801594ce559c00d4013a276005a006c00d151e005c19387750e0e0084a478a810a7a004c533840f07e6184c73d854d0029004e8f08016801b005c31a8013005600340108707004a005c00980150a82222441a9588805718d400540138a8a005c19380130a8e57b471f4013802e2a0401589fb0026009c1c584211112) (q (ReplayFast.packedGroup 1 0x2c001800480170024000809d001e007a004c001013a00a2003c635014200060038005002e004c0008027002e001c002916d0029001e00080270016) (ReplayFast.packedGroup 0 0x404e80050032000c00340058056000e0048001013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30884 : (runProg 6 (evenMask 217) (s30884,get4 s30884 0) p30884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h62 h64 h78 h80 h87 h90 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30884 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7797,(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z4932,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1600 87),(R (R Z6255 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2322 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z172,Z3759,Z172,Z172⟩,⟨Z1031,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1031,Z1031⟩,⟨(R u107 Z1828 107),(R (R Z6775 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R (R Z7378 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z4274,Z328,Z328⟩,⟨(R u87 Z1187 87),Z5384,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,Z6934,Z2020,Z2020⟩,⟨(R u56 Z2795 56),Z7489,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4749 u62 62) u126 126),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u27 Z1414 27),(R (R Z5736 u62 62) u126 126),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2200,(R (R Z7056 u16 16) u80 80),Z2200,Z2200⟩,⟨Z3241,(R Z7655 u30 30),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7842 u64 64),(R u65 Z34 65)⟩,⟨Z922,Z5020,Z922,Z922⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6322,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z7320 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z190,Z3861,Z190,Z190⟩,⟨(R u87 Z1071 87),(R (R Z5206 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1875,(R Z6820 u30 30),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,(R (R (R Z4462 u62 62) u90 90) u126 126),Z353,Z353⟩,⟨(R u56 Z1217 56),(R (R Z5462 u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2051,(R Z6962 u30 30),Z2051,Z2051⟩,⟨Z2893,(R Z7545 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z565,Z4773,Z565,Z565⟩,⟨(R u60 Z1433 60),Z5769,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2228 107),(R (R Z7186 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7686 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R (R Z5071 u62 62) u78 78) u126 126),Z993,Z993⟩,⟨(R Z1677 u80 80),(R Z6576 u30 30),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2475,(R (R Z7338 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,Z5272,Z1114,Z1114⟩,⟨(R u109 Z1924 109),Z6879,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7422 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z386,Z4556,Z386,Z386⟩,⟨Z1254,(R (R (R Z5606 u62 62) u90 90) u126 126),Z1254,Z1254⟩,⟨Z2067,Z6982,Z2067,Z2067⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7593,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4836 u62 62) u90 90) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1496,(R (R Z5821 u62 62) u126 126),Z1496,Z1496⟩,⟨(R u43 Z2246 43),Z7227,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3378,(R Z7731 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,(R (R Z5126 u78 78) u90 90),Z1009,Z1009⟩,⟨Z1771,Z6718,Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,(R Z4146 u78 78),Z277,Z277⟩,⟨Z1141,(R (R Z5312 u62 62) u126 126),Z1141,Z1141⟩,⟨Z1982,(R (R Z6918 u16 16) u80 80),Z1982,Z1982⟩,⟨Z2734,Z7451,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4668 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R Z5632 u90 90),Z1321,Z1321⟩,⟨(R Z2100 u120 120),(R Z7005 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u45 Z3117 45),Z7633,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4887 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R Z6037 u16 16) u80 80),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u45 Z2300 45),(R (R Z7264 u30 30) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3455,(R Z7765 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z7817 u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4980 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1607 87),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2326 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z1035,(R Z5178 u78 78),Z1035,Z1035⟩,⟨Z1841,Z6781,Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4294,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1192 87),(R (R Z5395 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2028,Z6938,Z2028,Z2028⟩,⟨(R Z2834 u120 120),Z7502,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z512,(R (R Z4755 u78 78) u90 90),Z512,Z512⟩,⟨(R u27 Z1418 27),(R (R Z5745 u62 62) u126 126),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2204,Z7097,Z2204,Z2204⟩,⟨Z3252,Z7660,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7851 u64 64),(R u1 Z38 1)⟩,⟨Z932,(R (R Z5040 u62 62) u126 126),Z932,Z932⟩,⟨Z1656,(R Z6348 u64 64),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7325 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u87 Z1083 87),Z5217,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1880,(R Z6830 u30 30),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z7401,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,(R Z4466 u90 90),Z360,Z360⟩,⟨(R Z1222 u23 23),(R (R Z5486 u62 62) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u56 Z2055 56),Z6967,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2928 113),Z7567,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4777,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),Z5782,(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u107 Z2233 107),Z7191,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3323,Z7693,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R Z5083 u78 78),Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6609,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2485 u80 80),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z251,Z4048,Z251,Z251⟩,⟨Z1127,Z5280,Z1127,Z1127⟩,⟨Z1943,(R Z6883 u64 64),Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z7426,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z398,(R (R Z4582 u62 62) u126 126),Z398,Z398⟩,⟨Z1299,(R Z5612 u90 90),Z1299,Z1299⟩,⟨Z2077,(R Z6991 u64 64),Z2077,Z2077⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7604 u30 30) u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4860,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,(R (R Z5837 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7236,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3393,(R (R Z7740 u30 30) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3712,Z139,Z139⟩,⟨Z1019,(R Z5149 u78 78),Z1019,Z1019⟩,⟨Z1777,Z6726,Z1777,Z1777⟩,⟨(R u113 Z2518 113),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4172 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1145,(R Z5344 u90 90),Z1145,Z1145⟩,⟨Z1986,(R (R Z6922 u16 16) u80 80),Z1986,Z1986⟩,⟨(R Z2759 u62 62),(R Z7457 u30 30),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z460,Z4692,Z460,Z460⟩,⟨(R Z1328 u30 30),(R (R (R Z5641 u62 62) u90 90) u126 126),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7018,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u109 Z3145 109),Z7641,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4903 u62 62) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u126 126),(R (R Z6170 u16 16) u80 80),(R (R (R Z1571 u78 78) u90 90) u126 126),(R (R (R Z1571 u78 78) u90 90) u126 126)⟩,⟨(R u45 Z2308 45),(R Z7282 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3462,(R Z7771 u30 30),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,Z7823,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4985 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1614,(R (R Z6271 u16 16) u80 80),Z1614,Z1614⟩,⟨(R u45 Z2330 45),(R (R Z7309 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3829,Z182,Z182⟩,⟨Z1040,(R Z5186 u78 78),Z1040,Z1040⟩,⟨Z1853,(R Z6792 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4363 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1196 87),(R (R Z5406 u62 62) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2041,Z6947,Z2041,Z2041⟩,⟨(R u56 Z2846 56),(R Z7511 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4760 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5754,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u43 Z2212 43),(R (R Z7173 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3262,Z7674,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),(R (R Z5049 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1664,(R Z6448 u64 64),Z1664,Z1664⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7330 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,(R Z5239 u90 90),Z1098,Z1098⟩,⟨Z1887,(R Z6848 u30 30),Z1887,Z1887⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7410 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4530,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1232 87),(R (R Z5497 u62 62) u126 126),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u56 Z2059 56),Z6972,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2946,Z7571,Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),Z4794,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1477,(R (R Z5794 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z7200,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3339,(R Z7697 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,(R Z5101 u78 78),Z1001,Z1001⟩,⟨Z1743,(R Z6672 u64 64),Z1743,Z1743⟩,⟨(R u113 Z2506 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z4100,Z261,Z261⟩,⟨Z1131,Z5292,Z1131,Z1131⟩,⟨Z1965,Z6904,Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R Z7433 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4604,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1305 u90 90),(R Z5619 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2084,Z6996,Z2084,Z2084⟩,⟨(R u60 Z3067 60),Z7614,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 Z627 45),Z4867,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1510,(R (R Z5852 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z7244,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3433,(R Z7747 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,⟨Z1023,(R Z5157 u78 78),Z1023,Z1023⟩,⟨Z1781,(R (R Z6764 u16 16) u80 80),Z1781,Z1781⟩,⟨Z2522,(R (R (R Z7365 u16 16) u30 30) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1177 87),(R Z5351 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1990,(R (R Z6926 u16 16) u80 80),Z1990,Z1990⟩,⟨(R (R Z2782 u120 120) u126 126),Z7468,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z471,Z4708,Z471,Z471⟩,⟨(R u27 Z1365 27),(R (R (R Z5652 u62 62) u90 90) u126 126),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7027,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3153 u126 126),Z7646,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4911 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,Z6227,Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3467,(R Z7776 u30 30),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,Z7833,(R u65 Z29 65)⟩,⟨Z894,(R (R Z5010 u62 62) u126 126),Z894,Z894⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z6292 u16 16) u64 64) u80 80),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R (R Z7315 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z186,Z3854,Z186,Z186⟩,⟨(R Z1065 u23 23),Z5199,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1863,(R Z6805 u64 64),Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,(R Z4448 u90 90),Z344,Z344⟩,⟨(R u87 Z1200 87),(R Z5435 u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2047,(R Z6958 u64 64),Z2047,Z2047⟩,⟨(R u56 Z2853 56),Z7527,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4767 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1428 60),Z5760,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2223 43),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7680,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R (R Z5060 u78 78) u90 90),Z989,Z989⟩,⟨Z1673,Z6486,Z1673,Z1673⟩,⟨(R Z2457 u16 16),(R (R (R Z7334 u16 16) u30 30) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1105,(R Z5246 u90 90),Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z6856,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2647 56),(R Z7414 u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z380,(R (R Z4548 u62 62) u126 126),Z380,Z380⟩,⟨Z1239,(R Z5598 u90 90),Z1239,Z1239⟩,⟨(R u56 Z2063 56),Z6977,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u60 Z2961 60),Z7584,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z605,(R (R Z4811 u62 62) u126 126),Z605,Z605⟩,⟨(R Z1489 u30 30),Z5806,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2242,Z7222,Z2242,Z2242⟩,⟨Z3357,(R Z7722 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R (R Z5119 u78 78) u90 90),Z1005,Z1005⟩,⟨Z1755,(R Z6710 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,(R (R Z4116 u62 62) u126 126),Z268,Z268⟩,⟨Z1136,(R (R Z5301 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1973,Z6913,Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z7442,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4632,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R Z5626 u90 90),Z1311,Z1311⟩,⟨Z2093,(R Z7000 u64 64),Z2093,Z2093⟩,⟨(R u60 (R Z3076 u59 59) 60),Z7625,(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4876,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1516,(R (R Z5868 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2277 107),Z7253,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3439,Z7755,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z164,Z3733,Z164,Z164⟩,⟨Z1027,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1027,Z1027⟩,⟨Z1807,(R (R Z6769 u16 16) u80 80),Z1807,Z1807⟩,⟨(R u49 Z2526 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z315,Z4236,Z315,Z315⟩,⟨(R u87 Z1182 87),Z5373,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1994,(R (R Z6930 u16 16) u80 80),Z1994,Z1994⟩,⟨(R (R Z2786 u120 120) u126 126),Z7484,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z489,(R Z4733 u78 78),Z489,Z489⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z5723 u62 62) u126 126),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2177,(R Z7036 u64 64),Z2177,Z2177⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7651 u64 64),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z750,(R Z4916 u78 78),Z750,Z750⟩,⟨(R u27 Z1584 27),(R (R Z6245 u16 16) u80 80),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2317 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3496,(R (R Z7790 u30 30) u64 64),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7803,(R u1 Z18 1)⟩,⟨(R Z774 u80 80),(R (R Z4935 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1601,(R (R Z6256 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u109 Z2323 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z173,Z3760,Z173,Z173⟩,⟨Z1032,(R Z5172 u78 78),Z1032,Z1032⟩,⟨Z1833,(R (R Z6777 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R (R Z7379 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z329 87),Z4276,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1188 87),(R (R Z5388 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,Z6935,Z2021,Z2021⟩,⟨(R u87 Z2828 87),Z7491,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4751 u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u27 Z1415 27),Z5738,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2201,(R (R Z7058 u16 16) u80 80),Z2201,Z2201⟩,⟨Z3242,(R Z7656 u30 30),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7845 u64 64),Z35⟩,⟨Z928,Z5023,Z928,Z928⟩,⟨Z1652,Z6332,Z1652,Z1652⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7321 u16 16) u80 80),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z191,Z3862,Z191,Z191⟩,⟨(R u87 Z1072 87),Z5213,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1876,Z6821,Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,(R (R (R Z4463 u62 62) u90 90) u126 126),Z354,Z354⟩,⟨(R u56 Z1219 56),(R (R Z5471 u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2052 56),Z6963,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u49 Z2902 49),Z7559,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z573,Z4774,Z573,Z573⟩,⟨Z1456,(R (R Z5772 u62 62) u126 126),Z1456,Z1456⟩,⟨(R u107 Z2229 107),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3317,(R Z7687 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z994,(R (R Z5075 u78 78) u90 90),Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6588 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2482,(R (R Z7339 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z244,Z4010,Z244,Z244⟩,⟨Z1123,(R (R Z5275 u62 62) u126 126),Z1123,Z1123⟩,⟨(R u109 Z1925 109),(R Z6880 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u120 120),Z7423,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z391,Z4558,Z391,Z391⟩,⟨(R u27 Z1255 27),(R Z5608 u90 90),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u56 Z2068 56),Z6986,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7596 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4854,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1497,Z5823,Z1497,Z1497⟩,⟨(R u43 Z2247 43),Z7228,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3384,(R Z7732 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,(R Z5140 u78 78),Z1016,Z1016⟩,⟨Z1772,Z6719,Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,(R Z4148 u78 78),Z285,Z285⟩,⟨Z1142,(R (R Z5325 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1983,(R (R Z6919 u16 16) u80 80),Z1983,Z1983⟩,⟨(R u56 Z2737 56),(R Z7452 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4676,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1322,(R (R (R Z5636 u62 62) u90 90) u126 126),Z1322,Z1322⟩,⟨(R Z2101 u120 120),(R (R Z7008 u30 30) u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3121 45),(R Z7634 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4892 u62 62) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u126 126),(R (R Z6038 u16 16) u80 80),(R (R (R Z1568 u78 78) u90 90) u126 126),(R (R (R Z1568 u78 78) u90 90) u126 126)⟩,⟨(R u45 Z2301 45),Z7270,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3456,(R Z7767 u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7818,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4981 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1608,(R (R Z6261 u16 16) u80 80),Z1608,Z1608⟩,⟨(R u109 Z2327 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z179,Z3773,Z179,Z179⟩,⟨Z1036,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1036,Z1036⟩,⟨Z1847,(R Z6784 u30 30),Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z333,(R (R Z4306 u62 62) u126 126),Z333,Z333⟩,⟨(R u87 Z1193 87),Z5397,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2032,Z6942,Z2032,Z2032⟩,⟨(R u56 Z2841 56),(R Z7503 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4757 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u27 Z1419 27),Z5746,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2205,(R Z7117 u64 64),Z2205,Z2205⟩,⟨Z3258,(R Z7666 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z933 u90 90),Z5042,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1658,Z6356,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7326 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1093,(R (R Z5220 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1884,Z6843,Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R Z7402 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,(R Z4467 u90 90),Z365,Z365⟩,⟨(R u87 Z1228 87),Z5487,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2056,Z6969,Z2056,Z2056⟩,⟨(R u113 Z2934 113),Z7568,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4779,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z5788 u62 62) u126 126),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2234 107),Z7192,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3324,Z7694,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z87,Z3654,Z87,Z87⟩,⟨Z998,(R (R (R Z5086 u62 62) u78 78) u126 126),Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6622,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2486 u80 80),(R (R Z7343 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z255,(R Z4052 u78 78),Z255,Z255⟩,⟨Z1128,(R (R Z5283 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1955,(R (R Z6885 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z7429,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4583 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R (R Z5615 u62 62) u90 90) u126 126),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2079,(R Z6992 u30 30),Z2079,Z2079⟩,⟨(R u107 Z3037 107),(R Z7611 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,Z4861,Z618,Z618⟩,⟨Z1501,(R (R Z5841 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u43 Z2251 43),(R Z7237 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3395,Z7742,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z1020,(R Z5151 u78 78),Z1020,Z1020⟩,⟨Z1778,Z6727,Z1778,Z1778⟩,⟨(R u113 Z2519 113),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4181 u62 62) u78 78) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1146,(R Z5346 u90 90),Z1146,Z1146⟩,⟨Z1987,(R (R (R Z6923 u16 16) u30 30) u80 80),Z1987,Z1987⟩,⟨Z2770,(R Z7459 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z463,(R (R Z4702 u62 62) u126 126),Z463,Z463⟩,⟨(R Z1330 u30 30),(R Z5642 u90 90),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7021 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3147 109),(R Z7642 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4904 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1572,Z6174,Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z7288,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3463,(R Z7772 u30 30),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7826 u64 64),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4986 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1618 87),(R (R Z6280 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2331 45),(R (R Z7310 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z183,Z3830,Z183,Z183⟩,⟨Z1041,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1041,Z1041⟩,⟨Z1858,Z6794,Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4364 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1197 87),Z5407,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2043,Z6949,Z2043,Z2043⟩,⟨(R u56 Z2847 56),(R Z7513 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4761 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u60 (R u27 Z1423 27) 60),Z5755,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u43 Z2214 43),(R (R Z7175 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3263,Z7676,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z968 87),Z5050,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1666,(R Z6460 u30 30),Z1666,Z1666⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1099,(R Z5241 u90 90),Z1099,Z1099⟩,⟨Z1888,(R Z6851 u30 30),Z1888,Z1888⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7411,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4532,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1233 87),Z5498,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2060,(R Z6973 u30 30),Z2060,Z2060⟩,⟨(R u60 Z2949 60),Z7574,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z593,(R (R Z4797 u62 62) u126 126),Z593,Z593⟩,⟨Z1479,Z5797,Z1479,Z1479⟩,⟨(R u107 Z2239 107),(R Z7201 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,(R Z7703 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,(R (R Z5116 u78 78) u90 90),Z1002,Z1002⟩,⟨Z1744,(R Z6700 u64 64),Z1744,Z1744⟩,⟨(R u113 Z2507 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z4104,Z262,Z262⟩,⟨Z1132,Z5293,Z1132,Z1132⟩,⟨Z1967,Z6905,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z7434,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4616 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1306 u91 91),(R Z5620 u90 90),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2086,Z6997,Z2086,Z2086⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7617 u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4868,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1513,(R (R Z5855 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2272 107),Z7246,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3434,Z7750,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3719,Z159,Z159⟩,⟨Z1024,(R Z5158 u78 78),Z1024,Z1024⟩,⟨Z1782,(R (R Z6765 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4186 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1178 87),Z5367,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1991,(R (R Z6927 u16 16) u80 80),Z1991,Z1991⟩,⟨(R Z2783 u120 120),Z7469,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z472,(R (R Z4729 u62 62) u126 126),Z472,Z472⟩,⟨(R u27 Z1371 27),Z5712,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2155,(R Z7030 u64 64),Z2155,Z2155⟩,⟨Z3211,Z7647,Z3211,Z3211⟩⟩,⟨⟨(R Z747 u16 16),(R Z4912 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1578 27),(R (R Z6236 u16 16) u80 80),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2313 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,(R Z7785 u30 30),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7836 u64 64),(R u65 Z30 65)⟩,⟨Z906,Z5015,Z906,Z906⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6296,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),(R (R Z7316 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3858,Z187,Z187⟩,⟨Z1067,Z5200,Z1067,Z1067⟩,⟨Z1867,Z6808,Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R (R Z7392 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4450 u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1201,(R (R (R Z5441 u62 62) u90 90) u126 126),Z1201,Z1201⟩,⟨Z2048,Z6959,Z2048,Z2048⟩,⟨(R u56 Z2856 56),(R Z7531 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4768,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1429 60),Z5761,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7180 u16 16) u80 80),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7681 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R Z5062 u78 78),Z990,Z990⟩,⟨(R Z1674 u80 80),(R Z6492 u64 64),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7335 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5262,Z1107,Z1107⟩,⟨(R u45 Z1899 45),(R Z6862 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u60 Z2648 60),Z7415,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z382,Z4553,Z382,Z382⟩,⟨Z1241,(R Z5600 u90 90),Z1241,Z1241⟩,⟨Z2064,Z6978,Z2064,Z2064⟩,⟨(R u60 Z2962 60),(R Z7588 u30 30),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z606,Z4812,Z606,Z606⟩,⟨Z1493,(R (R Z5809 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u43 Z2243 43),Z7223,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3359,(R Z7726 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R (R Z5120 u78 78) u90 90),Z1006,Z1006⟩,⟨Z1756,(R Z6712 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R (R (R Z7353 u16 16) u30 30) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,(R Z4124 u78 78),Z269,Z269⟩,⟨Z1138,Z5302,Z1138,Z1138⟩,⟨Z1975,Z6915,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z7443 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4644 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R Z5627 u90 90),Z1315,Z1315⟩,⟨(R Z2096 u120 120),(R Z7001 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7628,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4878,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1517,Z5972,Z1517,Z1517⟩,⟨(R u45 Z2297 45),Z7255,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3451,Z7759,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z165,Z3735,Z165,Z165⟩,⟨Z1028,(R Z5165 u78 78),Z1028,Z1028⟩,⟨(R u107 Z1815 107),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R (R Z7371 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z318,(R (R Z4246 u62 62) u126 126),Z318,Z318⟩,⟨(R u87 Z1184 87),Z5377,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1995,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1995,Z1995⟩,⟨Z2787,(R Z7485 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z500,Z4735,Z500,Z500⟩,⟨(R (R u27 Z1385 27) u59 59),Z5727,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2178,(R Z7052 u64 64),Z2178,Z2178⟩,⟨(R Z3237 u59 59),(R Z7652 u30 30),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z761,(R (R (R Z4919 u62 62) u78 78) u126 126),Z761,Z761⟩,⟨(R u27 Z1585 27),(R (R Z6248 u16 16) u80 80),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2319 109),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,(R Z7792 u30 30),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z7811 u64 64),(R u65 Z19 65)⟩,⟨(R Z775 u80 80),(R (R Z4950 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1602,(R (R (R Z6257 u16 16) u30 30) u80 80),Z1602,Z1602⟩,⟨(R u109 Z2324 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z1033,(R Z5173 u78 78),Z1033,Z1033⟩,⟨Z1837,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z7381 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z330,Z4290,Z330,Z330⟩,⟨(R u87 Z1190 87),Z5391,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2022,Z6936,Z2022,Z2022⟩,⟨(R u87 Z2831 87),(R Z7492 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4752 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u27 Z1416 27),(R (R Z5741 u62 62) u126 126),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2202,(R (R Z7065 u16 16) u80 80),Z2202,Z2202⟩,⟨Z3246,(R Z7658 u30 30),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R Z7848 u64 64),(R u1 Z36 1)⟩,⟨(R Z930 u90 90),(R (R Z5027 u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1653,Z6342,Z1653,Z1653⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7322 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z192,Z3863,Z192,Z192⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨Z1878,Z6824,Z1878,Z1878⟩,⟨(R u113 Z2605 113),Z7398,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,(R (R (R Z4464 u62 62) u90 90) u126 126),Z356,Z356⟩,⟨(R u56 Z1220 56),(R (R Z5479 u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2053,Z6964,Z2053,Z2053⟩,⟨(R u113 Z2921 113),(R Z7560 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4775,Z579,Z579⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R Z5777 u62 62) u126 126),(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u107 Z2230 107),Z7189,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R Z7688 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,(R Z5078 u78 78),Z995,Z995⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6594 u30 30),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2483 u80 80),(R (R Z7340 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z247,(R (R Z4042 u62 62) u126 126),Z247,Z247⟩,⟨Z1124,Z5278,Z1124,Z1124⟩,⟨(R u109 Z1931 109),Z6881,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7424,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z392,Z4562,Z392,Z392⟩,⟨(R u27 Z1267 27),(R Z5610 u90 90),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u56 Z2069 56),Z6988,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7600 u30 30),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4857 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1498,(R (R Z5826 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7233,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3388,(R Z7733 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1017,(R Z5143 u78 78),Z1017,Z1017⟩,⟨Z1774,Z6721,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,(R Z4160 u78 78),Z286,Z286⟩,⟨Z1143,(R Z5342 u90 90),Z1143,Z1143⟩,⟨Z1984,(R (R Z6920 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u56 Z2746 56),(R Z7453 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z455,(R (R Z4686 u62 62) u126 126),Z455,Z455⟩,⟨Z1323,(R Z5637 u90 90),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7010,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3125 45),Z7637,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4893,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R Z6040 u16 16) u80 80),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u45 Z2306 45),(R Z7271 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3458,(R Z7768 u64 64),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7819,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4983 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1612 87),(R (R Z6266 u16 16) u80 80),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R (R Z7307 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z180,Z3810,Z180,Z180⟩,⟨Z1037,(R Z5182 u78 78),Z1037,Z1037⟩,⟨Z1849,Z6785,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4361 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1194 87),(R (R Z5401 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2035,(R Z6945 u64 64),Z2035,Z2035⟩,⟨(R u56 Z2843 56),Z7507,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4758 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z5752 u62 62) u126 126),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨Z2206,(R Z7136 u64 64),Z2206,Z2206⟩,⟨Z3260,Z7669,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z934 u90 90),(R (R Z5045 u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1660,Z6384,Z1660,Z1660⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7327 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z5221,Z1095,Z1095⟩,⟨Z1885,Z6844,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z7406,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z369,(R Z4468 u90 90),Z369,Z369⟩,⟨(R u87 Z1229 87),Z5488,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u56 Z2057 56),(R Z6970 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2937 113),(R Z7569 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z589,(R (R Z4782 u62 62) u126 126),Z589,Z589⟩,⟨(R (R Z1465 u90 90) u124 124),Z5789,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2236 107),(R Z7193 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3325,Z7695,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨Z999,(R Z5096 u78 78),Z999,Z999⟩,⟨Z1731,Z6624,Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z256,(R Z4072 u90 90),Z256,Z256⟩,⟨Z1129,Z5287,Z1129,Z1129⟩,⟨Z1962,Z6891,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z7430,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4584 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5616 u90 90),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2080,Z6994,Z2080,Z2080⟩,⟨(R u107 Z3042 107),Z7612,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4863,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1503,Z5842,Z1503,Z1503⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7238,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3399,Z7743,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3715,Z146,Z146⟩,⟨Z1021,(R Z5152 u78 78),Z1021,Z1021⟩,⟨Z1779,(R Z6730 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z296,(R (R (R Z4182 u62 62) u78 78) u126 126),Z296,Z296⟩,⟨Z1147,(R Z5347 u90 90),Z1147,Z1147⟩,⟨Z1988,(R (R Z6924 u16 16) u80 80),Z1988,Z1988⟩,⟨Z2779,(R (R Z7460 u30 30) u64 64),Z2779,Z2779⟩⟩,⟨⟨Z469,(R (R Z4704 u62 62) u126 126),Z469,Z469⟩,⟨(R u27 Z1361 27),(R (R (R Z5645 u62 62) u90 90) u126 126),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7023,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7643 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4908 u78 78) u90 90),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u27 Z1573 27),Z6186,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2310 45),(R Z7289 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3464,(R Z7774 u30 30),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R Z7829 u64 64),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4989 u62 62) u90 90) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R (R Z6286 u16 16) u80 80),Z1625,Z1625⟩,⟨(R u45 Z2333 45),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z184,Z3842,Z184,Z184⟩,⟨(R Z1063 u23 23),(R Z5195 u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1859,Z6796,Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,(R Z4426 u90 90),Z341,Z341⟩,⟨(R u87 Z1198 87),(R (R Z5410 u62 62) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2044,Z6954,Z2044,Z2044⟩,⟨(R u56 Z2850 56),(R Z7522 u30 30),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4763 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1425,Z5756,Z1425,Z1425⟩,⟨(R u43 Z2216 43),(R (R Z7177 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3300,(R Z7677 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z969 87),(R (R Z5056 u62 62) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1669,Z6466,Z1669,Z1669⟩,⟨Z2435,(R (R Z7332 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,(R Z5242 u90 90),Z1101,Z1101⟩,⟨Z1889,(R Z6854 u30 30),Z1889,Z1889⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7412,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4534,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1235 87),(R (R Z5501 u62 62) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2061 56),Z6974,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 Z2950 60),Z7576,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z594,Z4805,Z594,Z594⟩,⟨(R Z1487 u30 30),(R (R Z5800 u62 62) u126 126),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2240 107),Z7215,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,(R (R Z7704 u30 30) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,(R (R Z5117 u78 78) u90 90),Z1003,Z1003⟩,⟨Z1752,(R Z6705 u64 64),Z1752,Z1752⟩,⟨(R u113 Z2508 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,(R (R Z4113 u62 62) u126 126),Z263,Z263⟩,⟨Z1133,(R (R Z5296 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1969,Z6906,Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z7435 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4620,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1309,(R (R (R Z5623 u62 62) u90 90) u126 126),Z1309,Z1309⟩,⟨Z2088,Z6998,Z2088,Z2088⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7622 u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4871,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1514,Z5856,Z1514,Z1514⟩,⟨(R u107 Z2273 107),(R Z7247 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3436,(R Z7753 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z161,Z3721,Z161,Z161⟩,⟨Z1025,(R Z5159 u78 78),Z1025,Z1025⟩,⟨Z1784,(R (R Z6766 u16 16) u80 80),Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z4190,Z300,Z300⟩,⟨(R u87 Z1180 87),Z5368,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1992,(R (R Z6928 u16 16) u80 80),Z1992,Z1992⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7478 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z475,(R (R Z4730 u62 62) u126 126),Z475,Z475⟩,⟨(R (R u27 Z1382 27) u59 59),(R (R Z5715 u62 62) u126 126),(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨Z2175,Z7032,Z2175,Z2175⟩,⟨(R (R Z3232 u59 59) u64 64),Z7648,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4913 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 Z1579 27),(R (R Z6242 u16 16) u80 80),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2315 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3491,(R Z7787 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R Z7839 u64 64),(R u65 Z31 65)⟩,⟨Z907,Z5016,Z907,Z907⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6304,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z7318 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z188,Z3859,Z188,Z188⟩,⟨(R Z1068 u23 23),Z5202,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1869,Z6814,Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R (R Z7393 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4452 u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u56 Z1214 56),Z5456,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2049,Z6960,Z2049,Z2049⟩,⟨(R u56 Z2859 56),(R Z7537 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4769,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1431 60),Z5763,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2226 107),(R (R Z7184 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7683,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R Z5065 u78 78),Z991,Z991⟩,⟨(R Z1675 u80 80),(R Z6532 u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7336 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3997 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5263,Z1108,Z1108⟩,⟨(R u45 Z1905 45),Z6876,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2670,Z7419,Z2670,Z2670⟩⟩,⟨⟨Z383,Z4554,Z383,Z383⟩,⟨Z1244,(R Z5602 u90 90),Z1244,Z1244⟩,⟨(R u56 Z2065 56),Z6980,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z2971 u62 62),Z7590,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z607,(R Z4830 u90 90),Z607,Z607⟩,⟨Z1494,(R (R Z5816 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u43 Z2244 43),Z7225,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3372,Z7728,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1007,(R (R Z5122 u78 78) u90 90),Z1007,Z1007⟩,⟨Z1768,(R (R Z6715 u16 16) u80 80),Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,(R Z4126 u78 78),Z270,Z270⟩,⟨Z1139,(R (R Z5305 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1979,(R Z6916 u64 64),Z1979,Z1979⟩,⟨(R u113 Z2726 113),Z7448,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4648,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,(R (R (R Z5630 u62 62) u90 90) u126 126),Z1316,Z1316⟩,⟨(R Z2098 u120 120),(R Z7003 u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7629 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4881 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1518,Z5976,Z1518,Z1518⟩,⟨(R u45 Z2298 45),(R Z7256 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3452,(R Z7762 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z166,Z3756,Z166,Z166⟩,⟨Z1029,(R Z5166 u78 78),Z1029,Z1029⟩,⟨(R u107 Z1818 107),(R (R Z6773 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4248 u62 62) u126 126),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1185 87),(R (R Z5380 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,Z6932,Z2017,Z2017⟩,⟨(R u56 Z2790 56),(R Z7487 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4738 u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R u27 Z1386 27) u59 59),(R (R Z5730 u62 62) u126 126),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨Z2179,(R (R Z7053 u16 16) u80 80),Z2179,Z2179⟩,⟨Z3238,(R Z7653 u30 30),Z3238,Z3238⟩⟩,⟨⟨Z764,(R Z4924 u90 90),Z764,Z764⟩,⟨Z1588,(R (R Z6252 u16 16) u80 80),Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,(R (R Z7793 u30 30) u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R Z7814 u64 64),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4964 u62 62) u126 126),Z776,Z776⟩,⟨(R u87 Z1606 87),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2325 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3763,Z176,Z176⟩,⟨Z1034,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1034,Z1034⟩,⟨Z1840,Z6779,Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z331,Z4292,Z331,Z331⟩,⟨(R u87 Z1191 87),Z5392,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2025,(R Z6937 u30 30),Z2025,Z2025⟩,⟨(R u87 Z2833 87),Z7497,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4753 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5742,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨Z2203,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2203,Z2203⟩,⟨Z3248,(R (R Z7659 u30 30) u64 64),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7850 u64 64),(R u1 Z37 1)⟩,⟨(R Z931 u90 90),(R (R Z5034 u62 62) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1655,(R Z6346 u64 64),Z1655,Z1655⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z193,Z3864,Z193,Z193⟩,⟨(R u87 Z1082 87),Z5215,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1879,(R Z6828 u64 64),Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z7399,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,(R Z4465 u90 90),Z359,Z359⟩,⟨(R u56 Z1221 56),Z5481,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2054,Z6966,Z2054,Z2054⟩,⟨(R u113 Z2924 113),(R Z7563 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4776,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R Z5781 u62 62) u126 126),(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u107 Z2232 107),Z7190,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,Z7689,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z996,(R Z5079 u78 78),Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6596 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z7341 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z249,(R (R Z4044 u62 62) u126 126),Z249,Z249⟩,⟨Z1126,Z5279,Z1126,Z1126⟩,⟨Z1939,(R Z6882 u64 64),Z1939,Z1939⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7425 u30 30),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z395,(R (R Z4581 u62 62) u126 126),Z395,Z395⟩,⟨Z1279,(R Z5611 u90 90),Z1279,Z1279⟩,⟨Z2076,Z6990,Z2076,Z2076⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7601 u30 30),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4859,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1499,(R (R Z5830 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2249 43),Z7234,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3392,(R Z7737 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1018,Z1018⟩,⟨Z1775,Z6723,Z1775,Z1775⟩,⟨(R u113 Z2517 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z289,(R Z4168 u78 78),Z289,Z289⟩,⟨Z1144,(R Z5343 u90 90),Z1144,Z1144⟩,⟨Z1985,(R (R Z6921 u16 16) u80 80),Z1985,Z1985⟩,⟨(R u56 Z2750 56),(R Z7456 u30 30),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z459,(R (R Z4688 u62 62) u126 126),Z459,Z459⟩,⟨Z1327,(R Z5638 u90 90),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7015 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u109 Z3143 109),Z7639,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4896 u62 62) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u126 126),(R Z6100 u64 64),(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126)⟩,⟨(R u45 Z2307 45),Z7278,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3460,(R Z7770 u30 30),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R Z7822 u64 64),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4984 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1613 87),(R (R Z6269 u16 16) u80 80),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2329,(R (R Z7308 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z181,Z3826,Z181,Z181⟩,⟨Z1038,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1038,Z1038⟩,⟨Z1850,Z6788,Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z335,(R (R Z4362 u62 62) u126 126),Z335,Z335⟩,⟨(R u87 Z1195 87),Z5403,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2038,Z6946,Z2038,Z2038⟩,⟨(R u56 Z2844 56),Z7510,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4759 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1421 27),Z5753,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2211 43),(R Z7169 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3261,(R Z7672 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z5046,Z936,Z936⟩,⟨Z1662,(R Z6416 u30 30),Z1662,Z1662⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7328 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1096,(R Z5238 u90 90),Z1096,Z1096⟩,⟨Z1886,(R Z6847 u64 64),Z1886,Z1886⟩,⟨Z2628,Z7409,Z2628,Z2628⟩⟩,⟨⟨Z372,Z4520,Z372,Z372⟩,⟨(R u87 Z1230 87),(R (R Z5492 u62 62) u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2058,Z6971,Z2058,Z2058⟩,⟨Z2942,Z7570,Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),(R Z4786 u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,Z5791,Z1466,Z1466⟩,⟨(R u107 Z2237 107),Z7198,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3327,(R Z7696 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1000,Z1000⟩,⟨Z1742,(R Z6628 u64 64),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z258,Z4080,Z258,Z258⟩,⟨Z1130,(R (R Z5290 u62 62) u126 126),Z1130,Z1130⟩,⟨Z1964,(R (R Z6901 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u113 Z2712 113),Z7432,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z402,Z4592,Z402,Z402⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5617 u90 90),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2082,Z6995,Z2082,Z2082⟩,⟨(R (R Z3047 u91 91) u124 124),Z7613,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4866 u62 62) u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1509,(R (R Z5845 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2269 107),(R Z7239 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3432,Z7746,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨Z1022,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1022,Z1022⟩,⟨Z1780,(R (R Z6732 u16 16) u80 80),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4183 u62 62) u78 78) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1175 87),(R (R (R Z5350 u62 62) u90 90) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1989,(R (R Z6925 u16 16) u80 80),Z1989,Z1989⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7467 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z470,Z4706,Z470,Z470⟩,⟨(R u27 Z1362 27),(R Z5646 u90 90),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7026 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3151 109),Z7644,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z724,(R Z4910 u78 78),Z724,Z724⟩,⟨Z1575,(R Z6200 u30 30),Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z7292 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3465,(R (R Z7775 u30 30) u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7832 u64 64),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5007,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1630,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1630,Z1630⟩,⟨(R u45 Z2334 45),(R (R Z7314 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z185,Z3843,Z185,Z185⟩,⟨(R Z1064 u23 23),Z5198,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1862,Z6801,Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4446 u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1199 87),(R (R Z5417 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2046,Z6955,Z2046,Z2046⟩,⟨(R u56 Z2852 56),Z7526,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1426 60),(R (R Z5759 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2218 43),(R (R Z7178 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7678,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u91 91),(R Z5058 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1672 u80 80),Z6476,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R Z2456 u64 64),(R (R Z7333 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,(R (R (R Z5245 u62 62) u90 90) u126 126),Z1102,Z1102⟩,⟨Z1890,(R (R Z6855 u30 30) u64 64),Z1890,Z1890⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7413,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4546 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1238,(R (R Z5508 u62 62) u126 126),Z1238,Z1238⟩,⟨Z2062,Z6975,Z2062,Z2062⟩,⟨(R u60 Z2960 60),(R Z7577 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z599,Z4806,Z599,Z599⟩,⟨(R Z1488 u30 30),(R (R Z5805 u62 62) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2241 107),Z7217,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R Z7711 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R (R Z5118 u78 78) u90 90),Z1004,Z1004⟩,⟨Z1754,(R Z6708 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,(R (R Z4115 u62 62) u126 126),Z267,Z267⟩,⟨Z1135,Z5298,Z1135,Z1135⟩,⟨Z1972,Z6907,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z7440,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨Z1310,(R Z5624 u90 90),Z1310,Z1310⟩,⟨Z2090,Z6999,Z2090,Z2090⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),Z7623,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4874 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1515,(R (R Z5862 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u107 Z2275 107),(R Z7248 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3437,Z7754,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z163,Z3722,Z163,Z163⟩,⟨Z1026,(R Z5160 u78 78),Z1026,Z1026⟩,⟨(R u43 Z1789 43),(R (R Z6767 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z309,Z4212,Z309,Z309⟩,⟨(R u87 Z1181 87),(R (R Z5371 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1993,(R (R Z6929 u16 16) u80 80),Z1993,Z1993⟩,⟨(R Z2785 u126 126),(R Z7482 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z478,(R (R Z4732 u62 62) u126 126),Z478,Z478⟩,⟨(R (R u27 Z1383 27) u59 59),Z5719,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2176,(R Z7033 u64 64),Z2176,Z2176⟩,⟨(R (R Z3234 u59 59) u64 64),Z7650,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4915 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,(R (R Z6244 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3495,(R Z7789 u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R Z7841 u64 64),(R u65 Z32 65)⟩,⟨Z921,(R (R Z5019 u62 62) u126 126),Z921,Z921⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6316 u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z189,Z3860,Z189,Z189⟩,⟨(R u87 Z1070 87),Z5203,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1873,Z6819,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,(R (R (R Z4461 u62 62) u90 90) u126 126),Z348,Z348⟩,⟨(R u56 Z1216 56),Z5458,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2050,Z6961,Z2050,Z2050⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7538 u30 30) u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4771 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1432 60),(R (R Z5766 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2227 107),(R (R Z7185 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7684 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R Z5068 u78 78),Z992,Z992⟩,⟨(R Z1676 u80 80),(R Z6568 u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7337 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3999 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1111,(R (R Z5266 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u109 Z1918 109),(R Z6877 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7421,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z385,Z4555,Z385,Z385⟩,⟨(R Z1253 u120 120),(R Z5603 u90 90),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2066 56),(R Z6981 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7592,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z611,(R Z4833 u90 90),Z611,Z611⟩,⟨Z1495,Z5818,Z1495,Z1495⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7226 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3375,(R Z7729 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R (R (R (R Z5125 u62 62) u78 78) u90 90) u126 126),Z1008,Z1008⟩,⟨Z1770,Z6717,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R Z7355 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,(R (R Z4140 u78 78) u90 90),Z276,Z276⟩,⟨Z1140,Z5306,Z1140,Z1140⟩,⟨Z1981,(R (R Z6917 u16 16) u80 80),Z1981,Z1981⟩,⟨Z2731,Z7449,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z4656,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R Z5631 u90 90),Z1317,Z1317⟩,⟨(R Z2099 u120 120),(R Z7004 u30 30),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3105,(R Z7632 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z664 109),Z4884,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1547,Z5984,Z1547,Z1547⟩,⟨(R u45 Z2299 45),(R Z7263 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3454,Z7764,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z167,Z3758,Z167,Z167⟩,⟨Z1030,(R Z5167 u78 78),Z1030,Z1030⟩,⟨(R u107 Z1819 107),(R (R Z6774 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R (R Z7377 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4262 u90 90),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1186 87),Z5382,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,Z6933,Z2018,Z2018⟩,⟨(R u56 Z2793 56),(R Z7488 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4743,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1413,Z5732,Z1413,Z1413⟩,⟨Z2197,(R (R Z7055 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3239,(R Z7654 u30 30),Z3239,Z3239⟩⟩,⟨⟨(R Z772 u80 80),Z4929,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1591 27),(R (R Z6253 u16 16) u80 80),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2321 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R (R Z7796 u30 30) u64 64),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30884 ok30884)
