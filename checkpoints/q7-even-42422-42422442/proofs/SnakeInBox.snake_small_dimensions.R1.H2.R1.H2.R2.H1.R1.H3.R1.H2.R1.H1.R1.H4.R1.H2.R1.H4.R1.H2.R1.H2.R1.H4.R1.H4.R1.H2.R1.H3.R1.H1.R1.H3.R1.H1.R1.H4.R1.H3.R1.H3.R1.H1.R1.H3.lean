import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s37663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 936852086116188174) (lf 57349)) (node (lf 10805780629) (lf 756683904920027152) (lf 10805780629) (lf 10805780629)) (node (lf 12953559201) (lf 7822230222052832739358) (lf 12953559201) (lf 12953559201)) (node (lf 7852564549) (lf 950363984509779982) (lf 7852564549) (lf 7852564549))) (node (node (lf 22541666164741) (lf 107212048171024) (lf 97867273240626) (lf 22541666164741)) (node (lf 99517413499013) (lf 918813495263854608) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214667) (lf 7822284270745919422504) (lf 5302214667) (lf 5302214667)) (node (lf 7449976937) (lf 1004407181648838694) (lf 7449976937) (lf 7449976937))) (node (node (lf 112711552835717) (lf 139648916504604) (lf 103366038798384) (lf 112711552835717)) (node (lf 16040583311) (lf 9297996766251510611992) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412305) (lf 9371810779537410097204) (lf 53331750412305) (lf 53331750412305)) (node (lf 115457101795695841518534718) (lf 5239505895649074839560) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 82814444134824463330082835) (lf 102265520914490) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576115755) (lf 954862082686615580) (lf 34638576115755) (lf 34638576115755)) (node (lf 614427) (lf 1144024264971386952) (lf 614427) (lf 614427)) (node (lf 3326245) (lf 1062924286635638792) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3539297) (lf 87970863284244) (lf 1204363)) (node (lf 12550627467) (lf 7379409277394614468624) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 864777996316704798) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 1062965520469164052) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122371432581) (lf 878304192119652376) (lf 130852622024808) (lf 84122371432581)) (node (lf 57727112241189) (lf 900803493189877784) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 98967590010932) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679219) (lf 1062972119015325738) (lf 7852679219) (lf 7852679219))) (node (node (lf 113809185431691) (lf 1134996726899245086) (lf 1062963868517138480) (lf 113809185431691)) (node (lf 92487031319405306755432466) (lf 9371864807339775852568) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912791199944) (lf 7600923351756606799930) (lf 114912791199944) (lf 114912791199944)) (node (lf 3293443) (lf 8781289765007005958152) (lf 3293443) (lf 3293443))) (node (node (lf 29138736029701) (lf 954868679756505152) (lf 29138736029701) (lf 29138736029701)) (node (lf 9224227824150619963546) (lf 105559559241756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 116009483362340) (lf 2056347) (lf 2056347)) (node (lf 3162419) (lf 936836692819181580) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 103364026073108) (lf 4630814725)) (node (lf 105014166282383) (lf 918828891647868944) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302181895) (lf 9298086841542593069086) (lf 5302181895) (lf 5302181895)) (node (lf 16846282987) (lf 116011631378500) (lf 16846282987) (lf 16846282987))) (node (node (lf 1006739467) (lf 1144021517937393688) (lf 1071946878650023972) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 711652310450946072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707800064226900869260) (lf 1144019870012129344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389615675) (lf 1004407182454145074) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 11543511107) (lf 936853188714823742) (lf 9346855575561)) (node (lf 12685058227) (lf 918821190502694940) (lf 12685058227) (lf 12685058227)) (node (lf 121510330671253) (lf 954865382027067450) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 7674584199774221926408) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 1144026468625399884) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 1135020364117164060) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 950367282642059272) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506491) (lf 76972793659404) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 103365234393126) (lf 2617368583)) (node (lf 303139) (lf 7822257235954015617040) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 1135001675372658728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1135037413930598604) (lf 116011094540324) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 42333143932939) (lf 105564055535644) (lf 103365233475622) (lf 42333143932939)) (node (lf 130304812884109) (lf 1144008873553674264) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 139649520484448) (lf 131405532717199) (lf 131405532717199)) (node (lf 1711436586065756268) (lf 130856045215854) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 114908697059469) (lf 954862082686738484) (lf 1071986466303623276) (lf 114908697059469)) (node (lf 1396180759832051750) (lf 1144006672784883740) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1728711) (lf 9371864829330008408128) (lf 1728711) (lf 1728711)) (node (lf 3375389) (lf 7674647250169005228040) (lf 3375389) (lf 3375389))) (node (node (lf 10671562903) (lf 139651063988320) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 9297915704756752678942) (lf 17114325179) (lf 17114325179)) (node (lf 1892547) (lf 116011094343692) (lf 1892547) (lf 1892547)) (node (lf 3424585) (lf 738678309348737038) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155659) (lf 3539287) (lf 8781532962685419290638) (lf 155659)) (node (lf 1269787) (lf 864770297587531792) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 7084387480700872769566) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1071972719321268238) (lf 15906676901) (lf 15906676901))) (node (node (lf 40134926016521) (lf 89620398440472) (lf 12617777256) (lf 40134926016521)) (node (lf 8412526040113757855906) (lf 954842292282884112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758980235) (lf 7822320299542938452008) (lf 13758980235) (lf 13758980235)) (node (lf 7449944113) (lf 122606687420454) (lf 7449944113) (lf 7449944113))) (node (node (lf 918828891447050372) (lf 878300893987373086) (lf 104466221613104) (lf 918828891447050372)) (node (lf 130854635782286) (lf 7600923333064909127704) (lf 130854635782286) (lf 130854635782286)) (node (lf 44535388905489) (lf 9371864822732938641460) (lf 44535388905489) (lf 44535388905489)) (node (lf 1148555359906676926) (lf 846753704886501384) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013723795) (lf 1135014320964337722) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 864793387331960860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810643) (lf 954875277631717452) (lf 1810643) (lf 1810643)) (node (lf 3309863) (lf 639588116121894924) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3309923) (lf 7674584206371291693076) (lf 1597587)) (node (lf 156132597514252) (lf 711647912404434960) (lf 156132597514252) (lf 156132597514252)) (node (lf 125908377247941) (lf 7600959365160463040542) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274537) (lf 122606553661476) (lf 7047274537) (lf 7047274537))) (node (node (lf 110512261111941) (lf 878307490654584856) (lf 747687701318516772) (lf 110512261111941)) (node (lf 26940786647049) (lf 83569326391320) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 900822191598796858) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329415221) (lf 14161510448) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671497359) (lf 94569275613224) (lf 130849266532400) (lf 10671497359)) (node (lf 1089973376486105250) (lf 954846690329395224) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1728595) (lf 9371810782835944980538) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 738678308946083848) (lf 3547567) (lf 3547567))) (node (node (lf 46731190509573) (lf 105559559266368) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399665325) (lf 927851479636181020) (lf 103916399665325) (lf 103916399665325)) (node (lf 16980353229) (lf 950340894362599432) (lf 16980353229) (lf 16980353229)) (node (lf 3309875) (lf 6567779557548658819084) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 936830094138802196) (lf 13221568645)) (node (lf 8191210140627843104910) (lf 1144008873016803344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 9371900839435329765406) (lf 13490512007) (lf 13490512007)) (node (lf 1941613) (lf 14966587496) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 107213658325020) (lf 7674647265562168016932) (lf 5033287691)) (node (lf 102815948431499) (lf 6862945483724127797272) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 1144024268058640456) (lf 1695823) (lf 1695823)) (node (lf 8255266875) (lf 1062965522482430002) (lf 8255266875) (lf 8255266875))) (node (node (lf 44531361898505) (lf 139649520787582) (lf 936856487249707076) (lf 44531361898505)) (node (lf 103915996995733) (lf 1134993975837704220) (lf 103915996995733) (lf 103915996995733)) (node (lf 117112082825364) (lf 1144016568389992506) (lf 117112082825364) (lf 117112082825364)) (node (lf 3522833) (lf 6567788562548890320904) (lf 3522833) (lf 3522833))) (node (node (lf 7822230218758660702340) (lf 1144027568137027662) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592287) (lf 1144030862041055260) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 122604674154504) (lf 876647) (lf 876647)) (node (lf 3440961) (lf 882808890453426188) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 107215269134371) (lf 103365502828586) (lf 11208302727)) (node (lf 1351843) (lf 7379562399781945344016) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 810740298346299432) (lf 114912455614661) (lf 114912455614661)) (node (lf 9298226494919463764140) (lf 116009483436068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887580933094851559428) (lf 112161125400604) (lf 801732000116785190) (lf 9887580933094851559428)) (node (lf 1062952877763674252) (lf 7527082313574408159256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125297806) (lf 7527109350565335220276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 208915598835820) (lf 1071972722542493758) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 88520417976457) (lf 864793387331960867) (lf 8781587035567761784900) (lf 88520417976457)) (node (lf 11437512784544167936022) (lf 109962706092060) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1630359) (lf 954868680561950784) (lf 1630359) (lf 1630359)) (node (lf 3490077) (lf 936852085713534984) (lf 3490077) (lf 3490077))) (node (node (lf 711652314142883974) (lf 6198790635077291409424) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581121) (lf 864785697058848798) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1071979316256817164) (lf 1925283) (lf 1925283)) (node (lf 3375437) (lf 1071944681774759950) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 738678309751390228) (lf 1138821)) (node (lf 3959660571) (lf 954842291477118992) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 7822257243650597011486) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 950350790772703252) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605869319544422404) (lf 94568939978776) (lf 936853186835775550) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 1143993478645809168) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 9371900844932887904296) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315529777) (lf 116009885630506) (lf 7315529777) (lf 7315529777))) (node (node (lf 17043571204103) (lf 878307491057238046) (lf 129754989428784) (lf 17043571204103)) (node (lf 3288670225) (lf 9371810764144247308312) (lf 3288670225) (lf 3288670225)) (node (lf 6510223433) (lf 954862083492184116) (lf 6510223433) (lf 6510223433)) (node (lf 17047716032) (lf 8707493781512778776584) (lf 17047716032) (lf 17047716032))) (node (node (lf 15944596496403) (lf 918839882200645667) (lf 15944596496403) (lf 15944596496403)) (node (lf 105016045559987) (lf 954865381221548060) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827019) (lf 1144026463994642508) (lf 1827019) (lf 1827019)) (node (lf 3244331) (lf 8781289767206029213708) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 103364025516052) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 6641584550441164013584) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7822338331541218279556) (lf 9371846796239801221150) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 14966587440) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 954846689523687448) (lf 7674593222366639472676) (lf 110512261243017)) (node (lf 11342766245) (lf 774706007527112728) (lf 11342766245) (lf 11342766245)) (node (lf 130306960662733) (lf 1135009372222488634) (lf 130306960662733) (lf 130306960662733)) (node (lf 13724904574675183108148) (lf 116012436029488) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 113810124955787) (lf 105564660326464) (lf 936852088532107314) (lf 113810124955787)) (node (lf 1482805) (lf 1143997876692320280) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 7822338323837052616762) (lf 1745107) (lf 1745107)) (node (lf 3293449) (lf 103364831543304) (lf 3293449) (lf 3293449))) (node (node (lf 83418980840616371454885892) (lf 1144019869408149568) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139101174472885) (lf 1144024264971190300) (lf 139101174472885) (lf 139101174472885)) (node (lf 1040479) (lf 1004393985495842824) (lf 1040479) (lf 1040479)) (node (lf 3522869) (lf 8781388846397831544844) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 103365100175396) (lf 11074183301)) (node (lf 106113677910169) (lf 7600869285471334072336) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 810742502201393192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 14161281140) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 98966985670684) (lf 103365099716644) (lf 13624254603)) (node (lf 95119232770189) (lf 810742501127651352) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 954876382243618894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980598971) (lf 116011228954686) (lf 16980598971) (lf 16980598971))) (node (node (lf 44533509398541) (lf 878304193998700596) (lf 107764756938820) (lf 44533509398541)) (node (lf 12148056213) (lf 837761893560287260) (lf 12148056213) (lf 12148056213)) (node (lf 729111) (lf 7822320312737077985344) (lf 729111) (lf 729111)) (node (lf 3277077) (lf 747672312719130632) (lf 3277077) (lf 3277077))) (node (node (lf 2080579607) (lf 1135023667417153620) (lf 2080579607) (lf 2080579607)) (node (lf 8523341883) (lf 774711505487986718) (lf 8523341883) (lf 8523341883)) (node (lf 106994141370981130044981282) (lf 116007604486152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 1071960074803331084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 734173610343907344) (lf 107762877497392) (lf 13355835527)) (node (lf 1351717) (lf 864770299735310352) (lf 1351717) (lf 1351717)) (node (lf 114362699792580) (lf 7527109343968265453608) (lf 114362699792580) (lf 114362699792580)) (node (lf 8523735143) (lf 1071979317867429924) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797112474035109892) (lf 116553869975580) (lf 936839988938145830) (lf 9887797112474035109892)) (node (lf 11476983951) (lf 9297969744653746339864) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 9297996781644673400884) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484285) (lf 116012436226128) (lf 16980484285) (lf 16980484285))) (node (node (lf 720655664502898824) (lf 900827140340645946) (lf 114356994768976) (lf 720655664502898824)) (node (lf 1482921) (lf 11543511068) (lf 1482921) (lf 1482921)) (node (lf 5973385241) (lf 1144019866924875840) (lf 5973385241) (lf 5973385241)) (node (lf 3473695) (lf 7674701293364533772296) (lf 3473695) (lf 3473695))) (node (node (lf 1261056275853262868) (lf 7084234350616960499728) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 94568603975710) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 950349690858405902) (lf 1876069) (lf 1876069)) (node (lf 3359055) (lf 8781388847497343172622) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 103364831641620) (lf 1138823)) (node (lf 10671579283) (lf 6198817656675055681552) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 7379562407478526738462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 116011094409236) (lf 7449927751) (lf 7449927751))) (node (node (lf 92918464454791) (lf 878300893584719896) (lf 1062963872007028816) (lf 92918464454791)) (node (lf 1035920284480454790) (lf 94568200765464) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386436) (lf 837768498280611892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657385142991847472) (lf 950367284923760682) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 9961376916589078724614) (lf 927848736225869854) (lf 936856480001851440) (lf 9961376916589078724614)) (node (lf 3959857203) (lf 7600977376260437671960) (lf 3959857203) (lf 3959857203)) (node (lf 114912858317001) (lf 1144013269855109172) (lf 114912858317001) (lf 114912858317001)) (node (lf 3219847) (lf 639585917098639368) (lf 3219847) (lf 3219847))) (node (node (lf 46731190509587) (lf 927847087293972544) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001394393267) (lf 900825483422728220) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 1135023662652194900) (lf 2056403) (lf 2056403)) (node (lf 3211569) (lf 7674512144379207122956) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 7674647256766074994708) (lf 2483134469)) (node (lf 88521357615247) (lf 756683908678221840) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 9298077834343338311710) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 14161510560) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793297612932) (lf 89620398997528) (lf 103365099257892) (lf 7379454317793297612932)) (node (lf 1400875) (lf 7379409281792660979736) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 927847087897952320) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056315) (lf 130856849883184) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 113262785298510) (lf 855781792715096114) (lf 13892706439)) (node (lf 64324987297813) (lf 810734797835190300) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 7822347331036307374138) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 738665108900970504) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283283) (lf 1135017070347386952) (lf 117110136283283) (lf 117110136283283)) (node (lf 1135012671898730676) (lf 1135019264605519900) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1826975) (lf 950357387037261832) (lf 1826975) (lf 1826975)) (node (lf 3506487) (lf 103363488645132) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1062939682751217700) (lf 1105927)) (node (lf 105563922088088) (lf 9371756716550672252944) (lf 105563922088088) (lf 105563922088088)) (node (lf 44535120437257) (lf 918828893258481704) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590605) (lf 950352990869733412) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476885643) (lf 102265520603164) (lf 8781532974780047196196) (lf 11476885643)) (node (lf 130303739125901) (lf 927836091439497240) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858267791) (lf 116559776055380) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315707) (lf 116012436914256) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389090457605750792) (lf 878307492533633076) (lf 114361826705488) (lf 10035389090457605750792)) (node (lf 4228276247) (lf 927833887449874460) (lf 4228276247) (lf 4228276247)) (node (lf 974919) (lf 7600977398250670227520) (lf 974919) (lf 974919)) (node (lf 3424537) (lf 882780298319101960) (lf 3424537) (lf 3424537))) (node (node (lf 2080563207) (lf 138549404860512) (lf 2080563207) (lf 2080563207)) (node (lf 106115691405471) (lf 7379454321087469649950) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876163) (lf 1004392886252634124) (lf 1876163) (lf 1876163)) (node (lf 3260741) (lf 8781587004781436207116) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 878304191582781456) (lf 130852622024752) (lf 1122313)) (node (lf 10773348927598900822020) (lf 7822320286348798918672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114362699776136) (lf 9371783751342576058408) (lf 114362699776136) (lf 114362699776136)) (node (lf 17114718439) (lf 122606686961702) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835723) (lf 10939531292) (lf 103365502369834) (lf 112711552835723)) (node (lf 16040419471) (lf 7527109335172172431384) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 7600923348458071916596) (lf 53331750412361) (lf 53331750412361)) (node (lf 14093884496544902529118) (lf 14160920680) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 936836693155233928) (lf 954865386523361338) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581209) (lf 864790088797028380) (lf 1581209) (lf 1581209)) (node (lf 680011) (lf 927851480844189768) (lf 680011) (lf 680011)) (node (lf 3195173) (lf 8781587002582412951560) (lf 3195173) (lf 3195173))) (node (node (lf 10268893333) (lf 684626314640162832) (lf 10268893333) (lf 10268893333)) (node (lf 12953575585) (lf 7084360459103108497438) (lf 12953575585) (lf 12953575585)) (node (lf 7047258149) (lf 122605076348942) (lf 7047258149) (lf 7047258149)) (node (lf 3490127) (lf 855761998687109134) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 103363623321614) (lf 90117)) (node (lf 10268876937) (lf 94567663894544) (lf 10268876937) (lf 10268876937)) (node (lf 1581217) (lf 810734800788160542) (lf 1581217) (lf 1581217)) (node (lf 7852564517) (lf 116008007041038) (lf 7852564517) (lf 7852564517))) (node (node (lf 40133852209157) (lf 1135014318145765392) (lf 104466222415934) (lf 40133852209157)) (node (lf 125906229502117) (lf 7822347307946563190800) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 864783493874843688) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976913) (lf 950367284655325222) (lf 7449976913) (lf 7449976913))) (node (node (lf 774698310208405636) (lf 139651063988252) (lf 855781789896425520) (lf 774698310208405636)) (node (lf 104465014505614) (lf 9371783742546483036184) (lf 104465014505614) (lf 104465014505614)) (node (lf 5436465169) (lf 7822320306140008218676) (lf 5436465169) (lf 5436465169)) (node (lf 17114816751) (lf 720652915320127496) (lf 17114816751) (lf 17114816751))) (node (node (lf 10134659219) (lf 102261024383034) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 98962489376796) (lf 32439015923739) (lf 32439015923739)) (node (lf 1007643) (lf 9372081006510169096264) (lf 1007643) (lf 1007643)) (node (lf 3162407) (lf 720654015100207116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3162467) (lf 738671705970737172) (lf 1335435)) (node (lf 837756402512576650) (lf 7526983229984559317008) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342661) (lf 9298023791147809767454) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 1071972719723921428) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 864774695634100248) (lf 10738368616) (lf 92918464454789)) (node (lf 26940786663433) (lf 918817891967795224) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 1135006073687605300) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846315699) (lf 1071972721200316458) (lf 16846315699) (lf 16846315699))) (node (node (lf 87420906365063) (lf 1135014319085289502) (lf 1071971067906097200) (lf 87420906365063)) (node (lf 133603213615283) (lf 7822347312344609701912) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912791199888) (lf 7822284280641524072506) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326211) (lf 846758102933078024) (lf 3326211) (lf 3326211))) (node (node (lf 46730922074117) (lf 954870336271843392) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224218816401005428890) (lf 1135012667535654940) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 116009617580070) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195187) (lf 87970326315020) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9463472261) (lf 3342709) (lf 855765300040679444) (lf 9463472261)) (node (lf 105014032031887) (lf 954857688666898448) (lf 105014032031887) (lf 105014032031887)) (node (lf 6912794631) (lf 9371873817837565493278) (lf 6912794631) (lf 6912794631)) (node (lf 16040943819) (lf 116012436684880) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 89620801110044) (lf 90167738499108) (lf 2885787659)) (node (lf 12550774955) (lf 9297870665461944008728) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 918844286689706056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523833459) (lf 950367285460631602) (lf 8523833459) (lf 8523833459))) (node (node (lf 26939175854093) (lf 13087637600) (lf 104466221957182) (lf 26939175854093)) (node (lf 12148170917) (lf 927828389891653660) (lf 12148170917) (lf 12148170917)) (node (lf 120960574963908) (lf 9298113878533520130106) (lf 120960574963908) (lf 120960574963908)) (node (lf 3293455) (lf 738665112659066888) (lf 3293455) (lf 3293455))) (node (node (lf 810731505810817156) (lf 954876383787122766) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592315) (lf 1144027563506122780) (lf 4362592315) (lf 4362592315)) (node (lf 843877) (lf 950373879711924232) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1062926485121531916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3473791) (lf 936839992696242214) (lf 4764852231)) (node (lf 319523) (lf 837748701971038224) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1144008874627416104) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1135037413930598572) (lf 950363985986175012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944059559941) (lf 105557613084700) (lf 936839987327270950) (lf 15944059559941)) (node (lf 846771849111306380) (lf 6862999526919656341528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405532684431) (lf 1144052855360962684) (lf 131405532684431) (lf 131405532684431)) (node (lf 208915598884980) (lf 14161510516) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 88520417992841) (lf 954870335466537012) (lf 130854501122158) (lf 88520417992841)) (node (lf 1396180759832051734) (lf 98967589650460) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1728663) (lf 7822347334334842257472) (lf 1728663) (lf 1728663)) (node (lf 3391773) (lf 801715507442368520) (lf 3391773) (lf 3391773))) (node (node (lf 10268893319) (lf 1144052856904466556) (lf 10268893319) (lf 10268893319)) (node (lf 140200551866527) (lf 9371702681051725103134) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892515) (lf 950363984375562252) (lf 1892515) (lf 1892515)) (node (lf 3457353) (lf 87970460073998) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 8707800029585975410702) (lf 548875)) (node (lf 2080612379) (lf 900799095143366672) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 7379535385880762466334) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 116009215361044) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926082057) (lf 107212584484888) (lf 129754989854828) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 9298113855443775946768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 7822338313941447966760) (lf 13893197963) (lf 13893197963)) (node (lf 7449747505) (lf 1062965521677123622) (lf 7449747505) (lf 7449747505))) (node (node (lf 918828891648401540) (lf 837759151492251678) (lf 107764756545584) (lf 918828891648401540)) (node (lf 130854635749518) (lf 7822284261949826400280) (lf 130854635749518) (lf 130854635749518)) (node (lf 6510223437) (lf 7822347327737772490804) (lf 6510223437) (lf 6510223437)) (node (lf 2089213) (lf 7010393326728413020168) (lf 2089213) (lf 2089213))) (node (node (lf 12013756563) (lf 1144021520219095098) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 900822184887795740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 9298113888429124780108) (lf 1810635) (lf 1810635)) (node (lf 3326247) (lf 846754804666581004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 846767999343181844) (lf 7158066364012550996100)) (node (lf 156132597465100) (lf 9297870661063897497616) (lf 156132597465100) (lf 156132597465100)) (node (lf 117111747289221) (lf 7822320294045380313118) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258185) (lf 116009886548010) (lf 7047258185) (lf 7047258185))) (node (node (lf 92919001391241) (lf 900827138058944536) (lf 6567788577942053109796) (lf 92919001391241)) (node (lf 57727649128485) (lf 1134990677302804504) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 918836590108311610) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727329300565) (lf 14966816816) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 113810124972175) (lf 107213927809064) (lf 1071986461069115440) (lf 113810124972175)) (node (lf 1089970077883973778) (lf 9298113859841822457880) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 7822320309438543102010) (lf 696403) (lf 696403)) (node (lf 3178761) (lf 747685508200841224) (lf 3178761) (lf 3178761))) (node (node (lf 46732801187861) (lf 107215269396544) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100906021045) (lf 954873077803057180) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553297895628) (lf 950349690455752712) (lf 138553297895628) (lf 138553297895628)) (node (lf 3375413) (lf 7231862344203410636812) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 747687708834709540) (lf 10000375941)) (node (lf 8191210140627843072142) (lf 6862999522521609830416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 1134993975838244894) (lf 15503843527) (lf 15503843527)) (node (lf 8389501035) (lf 129756533358700) (lf 8389501035) (lf 8389501035))) (node (node (lf 9597722763) (lf 11544059932) (lf 801730900605157412) (lf 9597722763)) (node (lf 12550758539) (lf 7084306412609045069848) (lf 12550758539) (lf 12550758539)) (node (lf 61028197556295) (lf 954875282731991116) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114833147) (lf 1071972721737187378) (lf 17114833147) (lf 17114833147))) (node (node (lf 44533509398543) (lf 139649520484419) (lf 107764756840516) (lf 44533509398543)) (node (lf 99517816152213) (lf 1144001175226662940) (lf 99517816152213) (lf 99517816152213)) (node (lf 729171) (lf 9372080998813587701818) (lf 729171) (lf 729171)) (node (lf 3391763) (lf 846767998537875464) (lf 3391763) (lf 3391763))) (node (node (lf 954862087049461892) (lf 116554675683363) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 138546787385372) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 1062965519663857672) (lf 843843) (lf 843843)) (node (lf 3473729) (lf 936852085981970444) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 878285499884830736) (lf 93469226631210) (lf 13355786375)) (node (lf 1368227) (lf 7527136352371890192400) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 9297969753449839362088) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413527748780) (lf 122606553202724) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 81000833945388945089052676) (lf 112163272884252) (lf 855787294433984550) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 7600869289869380583448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 7600896326860307644468) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980599021) (lf 116011228364862) (lf 16980599021) (lf 16980599021))) (node (node (lf 114908697043081) (lf 864793393975787578) (lf 1062957271984472132) (lf 114908697043081)) (node (lf 12953493673) (lf 112161729380380) (lf 12953493673) (lf 12953493673)) (node (lf 122059885166742) (lf 9298113881832055013440) (lf 122059885166742) (lf 122059885166742)) (node (lf 3522845) (lf 103363220668424) (lf 3522845) (lf 3522845))) (node (node (lf 1253401) (lf 774702708455309328) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 900814494077878302) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 122604942688268) (lf 1990851) (lf 1990851)) (node (lf 3391821) (lf 6125057700878335901710) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 765699907515662356) (lf 1204357)) (node (lf 2080595987) (lf 79171279880208) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 837756398552432670) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 950352989795991572) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605869320014209030) (lf 107213927677976) (lf 107762877792324) (lf 79791760605869320014209030)) (node (lf 10847144904496058220550) (lf 9372080975723843518480) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 1134999473396383784) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047094321) (lf 122606955397162) (lf 7047094321) (lf 7047094321))) (node (node (lf 43432789811215) (lf 900827138461597726) (lf 130854501072944) (lf 43432789811215)) (node (lf 4362477585) (lf 7822320290746845429784) (lf 4362477585) (lf 4362477585)) (node (lf 53331750363153) (lf 9298113875234985246772) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 720654014831771656) (lf 3162371) (lf 3162371))) (node (node (lf 29138736029715) (lf 918839888039215168) (lf 29138736029715) (lf 29138736029715)) (node (lf 105016045559979) (lf 102261024309276) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056415) (lf 9372081008709192351820) (lf 2056415) (lf 2056415)) (node (lf 3260715) (lf 720657313635139596) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 1062930883168043028) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 6862945479326081286160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 7600977379558972555294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 116010423418930) (lf 7315742763) (lf 7315742763))) (node (node (lf 6198790635083801870468) (lf 954846689523949592) (lf 747687705076613156) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 6641539518842936737816) (lf 11342766217) (lf 11342766217)) (node (lf 121510062301325) (lf 1144016571477246010) (lf 121510062301325) (lf 121510062301325)) (node (lf 974963) (lf 14160822320) (lf 974963) (lf 974963))) (node (node (lf 13892706443) (lf 107215270019136) (lf 103366039240754) (lf 13892706443)) (node (lf 29140480991253) (lf 9372080980121890029592) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 918836585008037946) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 87970057879560) (lf 3326217) (lf 3326217))) (node (node (lf 83418980840616371656237060) (lf 1144021520621748288) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 139100905971885) (lf 927853678659469340) (lf 139100905971885) (lf 139100905971885)) (node (lf 778271) (lf 950352988990685192) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 846767998806310924) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 882795697656070180) (lf 13221666949)) (node (lf 106113677910161) (lf 7822230214356251344912) (lf 106113677910161) (lf 106113677910161)) (node (lf 1646665) (lf 837764099965665320) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 14966587508) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403045515) (lf 98960543219740) (lf 103365099814948) (lf 10403045515)) (node (lf 130303739125925) (lf 837764098891923480) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 113261241172046) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114816755) (lf 122608298721342) (lf 17114816755) (lf 17114816755))) (node (node (lf 44533509398537) (lf 864790088797028387) (lf 114361826607184) (lf 44533509398537)) (node (lf 103915996881045) (lf 864783491727163420) (lf 103915996881045) (lf 103915996881045)) (node (lf 680007) (lf 900825485033406528) (lf 680007) (lf 680007)) (node (lf 3326229) (lf 7674611221371986198536) (lf 3326229) (lf 3326229))) (node (node (lf 204823) (lf 1144030864524427348) (lf 204823) (lf 204823)) (node (lf 69823216705567) (lf 6641584558137745408030) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 1004380791624548364) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 103363489202188) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 878288798419763216) (lf 114359947362352) (lf 11208417415)) (node (lf 10773132748219717271556) (lf 9298023783451228373008) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 936859236700815496) (lf 7822257249148155150376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927759) (lf 116009483534372) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797112474236461060) (lf 116559171977244) (lf 1071947978564812838) (lf 9887797112474236461060)) (node (lf 16040419495) (lf 9371756720948718764056) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 9371783757939645825076) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980353213) (lf 1062965524495695952) (lf 16980353213) (lf 16980353213))) (node (node (lf 7674566190327676371080) (lf 918841538850160698) (lf 8781713142954398154832) (lf 7674566190327676371080)) (node (lf 1482905) (lf 138550008840220) (lf 1482905) (lf 1482905)) (node (lf 6510288969) (lf 9372081002112122585152) (lf 6510288969) (lf 6510288969)) (node (lf 3490079) (lf 7674728314962298044424) (lf 3490079) (lf 3490079))) (node (node (lf 10330573011789929414664) (lf 7526956208386795044880) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028272) (lf 1135001674701570078) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315726437) (lf 1004392886386851854) (lf 7315726437) (lf 7315726437)) (node (lf 3408207) (lf 846767998940528654) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 936836693356052500) (lf 1204359)) (node (lf 10671579275) (lf 6641539514444890226704) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 7527136360068471586846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 950363984912433172) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499207) (lf 837753097467224088) (lf 1071971071261786192) (lf 110510650499207)) (node (lf 1384489) (lf 810731499300290584) (lf 1384489) (lf 1384489)) (node (lf 12248998395249496195084) (lf 864790096044884020) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657384043480219696) (lf 950373881993625642) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 9961593089371192508422) (lf 954870333990141982) (lf 107759119401008) (lf 9961593089371192508422)) (node (lf 7717953587) (lf 7822338305145354944536) (lf 7717953587) (lf 7717953587)) (node (lf 114912858316945) (lf 9372080995515052818484) (lf 114912858316945) (lf 114912858316945)) (node (lf 3227907) (lf 846754804398145544) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496389) (lf 927848738507571264) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 918839882200645660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 1144030862041153620) (lf 1728667) (lf 1728667)) (node (lf 3244337) (lf 738678309214519308) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 855787293226024980) (lf 4630618117)) (node (lf 105014166282395) (lf 9297915697060171284496) (lf 105014166282395) (lf 105014166282395)) (node (lf 5302198343) (lf 9371864810638310735902) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 14966816928) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793767399558) (lf 83569326710808) (lf 936838887815643172) (lf 7379454317793767399558)) (node (lf 1342104577679573002) (lf 7526983234382605828120) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130306960629901) (lf 954868685662224448) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523849851) (lf 14160920624) (lf 8523849851) (lf 8523849851))) (node (node (lf 13892837519) (lf 116561320181844) (lf 8707718984583891894322) (lf 13892837519)) (node (lf 1387137825643986964) (lf 837756396002066460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 64327135043605) (lf 927843784262795322) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293453) (lf 6567779555349635563528) (lf 3293453) (lf 3293453))) (node (node (lf 99516071190661) (lf 927853686511222860) (lf 99516071190661) (lf 99516071190661)) (node (lf 1135012671898730668) (lf 1144026463994478620) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1585320401457315920) (lf 116011094310920) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522871) (lf 855760899175481356) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1071946882005975076) (lf 1006706695)) (node (lf 105563922088080) (lf 7084387473004291375120) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933166948361) (lf 927836092513239080) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590573) (lf 1004396186398179364) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 102259078152220) (lf 936838889426518052) (lf 13624500363)) (node (lf 103915460010125) (lf 954857689203769368) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 1135023665873649748) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250171) (lf 14161510504) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035389090457605734408) (lf 927848737702264884) (lf 129754989428840) (lf 10035389090457605734408)) (node (lf 7986470963) (lf 954855485616750620) (lf 7986470963) (lf 7986470963)) (node (lf 581655) (lf 7822338327135587500096) (lf 581655) (lf 581655)) (node (lf 3473689) (lf 936823494652854280) (lf 3473689) (lf 3473689))) (node (node (lf 253975) (lf 138546787385411) (lf 253975) (lf 253975)) (node (lf 12953575583) (lf 7527028273677414498334) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 950352989259120652) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 936825696092291084) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666164743) (lf 878307490117713936) (lf 10738368560) (lf 22541666164743)) (node (lf 99517413531813) (lf 900799096754339856) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 7379562412976084877352) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 950357389050527782) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743109) (lf 13087014940) (lf 8707800044979138199594) (lf 95117487743109)) (node (lf 12819161231) (lf 7600896311467144855576) (lf 12819161231) (lf 12819161231)) (node (lf 5436465225) (lf 7822284277342989189172) (lf 5436465225) (lf 5436465225)) (node (lf 14093884496544902398014) (lf 1071986467847127148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 936836693155217544) (lf 954865381221621818) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1384601) (lf 900818886352863260) (lf 1384601) (lf 1384601)) (node (lf 1007699) (lf 954873078608461896) (lf 1007699) (lf 1007699)) (node (lf 3227941) (lf 936823497069035528) (lf 3227941) (lf 3227941))) (node (node (lf 10805780631) (lf 9297843639466133225488) (lf 10805780631) (lf 10805780631)) (node (lf 1581247) (lf 7379508364282998194206) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 950357387439915022) (lf 7852630117) (lf 7852630117)) (node (lf 3539279) (lf 882783596853985294) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 1062952875682791438) (lf 90119)) (node (lf 10805780617) (lf 810727101253779472) (lf 10805780617) (lf 10805780617)) (node (lf 1597507) (lf 9297969747952281223198) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 122605076807694) (lf 6778560549) (lf 6778560549))) (node (node (lf 22541666230281) (lf 1144003925214478352) (lf 107764757299268) (lf 22541666230281)) (node (lf 125906229436549) (lf 927820694518611984) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893214411) (lf 9298023796645367906344) (lf 13893214411) (lf 13893214411)) (node (lf 7449976881) (lf 950373881725190182) (lf 7449976881) (lf 7449976881))) (node (node (lf 918813498284261508) (lf 878294296917508126) (lf 1062947375842476080) (lf 918813498284261508)) (node (lf 130854635782310) (lf 7379562404179991855128) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750395977) (lf 7822338320538517733428) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114816703) (lf 6051162634893771505672) (lf 17114816703) (lf 17114816703))) (node (node (lf 10403094675) (lf 107214866743354) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 1135006070465789980) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765696389844098957338) (lf 7822347340931912024140) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3211559) (lf 6051171644292049518604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3195235) (lf 846766899831537684) (lf 1597579)) (node (lf 1279038238836817932) (lf 7600770206279531741200) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 9371810767442782191646) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857387475110) (lf 116008409792532) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 110510650499205) (lf 864780748853870616) (lf 1071986464424575084) (lf 110510650499205)) (node (lf 57727649128487) (lf 927825091356753944) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 1144013272942362676) (lf 114912724082829) (lf 114912724082829)) (node (lf 137455262646450) (lf 1071979318270083114) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 9731956871) (lf 1144003926154002462) (lf 114356994572336) (lf 9731956871)) (node (lf 133603213598867) (lf 927825092565123096) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912791167120) (lf 864793389479493690) (lf 114912791167120) (lf 114912791167120)) (node (lf 3350935) (lf 7674512142180183867400) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 105559559241763) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 1144019866924613660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 116011228192830) (lf 14832804045) (lf 14832804045)) (node (lf 3227955) (lf 1062937482385784844) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 8707745989688981749780) (lf 10000343173)) (node (lf 8191075032088930599054) (lf 94567664451600) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 954849988864278558) (lf 13893181639) (lf 13893181639)) (node (lf 16040943787) (lf 122609506451536) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 107212987154460) (lf 846774597486788644) (lf 5033271307)) (node (lf 11611234443) (lf 9371657641756916432920) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 109962706288712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523833403) (lf 950373882530496562) (lf 8523833403) (lf 8523833403))) (node (node (lf 44531361898509) (lf 138550009159804) (lf 1071961177536184382) (lf 44531361898509)) (node (lf 12148170901) (lf 954849988058529820) (lf 12148170901) (lf 12148170901)) (node (lf 990909030104334484) (lf 9371900854828492554298) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3375377) (lf 8781388844198808289288) (lf 3375377) (lf 3375377))) (node (node (lf 954846693886673028) (lf 113262784675918) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244511) (lf 116554675683356) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 1004417075240370184) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 1071933684510490636) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 91270203375654) (lf 9597689991)) (node (lf 352291) (lf 9297996761853464100880) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 6862999535715749363752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1067481769849749676) (lf 1004407181514620964) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42333143965709) (lf 107215269134364) (lf 91266444820518) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 7084360455804573614104) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297862) (lf 7084387492795500675124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 208915598884972) (lf 116011228266558) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 114908697059465) (lf 107214464090164) (lf 104461390118974) (lf 114908697059465)) (node (lf 1396180759026647062) (lf 102266124582940) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1827015) (lf 927847082797678656) (lf 1827015) (lf 1827015)) (node (lf 3440925) (lf 8707664918298619166728) (lf 3440925) (lf 3440925))) (node (node (lf 10671546515) (lf 684626310076760080) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 810742501530304542) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1004407179904008204) (lf 1990891) (lf 1990891)) (node (lf 3539273) (lf 103364831592462) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 8781587005880947834894) (lf 77978150488493595035746308)) (node (lf 1946378259) (lf 918813493921284112) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 7527109338470707314718) (lf 1630403) (lf 1630403)) (node (lf 129757741613220) (lf 122606285127700) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 79790579942186610048679940) (lf 734173610880778264) (lf 130854501482606) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 9371900831738748370960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8634004080183119200394) (lf 9371864816135868874792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315726417) (lf 1071972720931880998) (lf 7315726417) (lf 7315726417))) (node (node (lf 1171471) (lf 878304192522305566) (lf 114361826410544) (lf 1171471)) (node (lf 35737416572945) (lf 864774697781821464) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 927840485727911988) (lf 53331750395921) (lf 53331750395921)) (node (lf 2089153) (lf 7231754255613330292744) (lf 2089153) (lf 2089153))) (node (node (lf 7748434236364146507923) (lf 900825489529700416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 918836583665713180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 9371900864724097204300) (lf 2056413) (lf 2056413)) (node (lf 3162411) (lf 7010402336126691033100) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3211625) (lf 7674611227969055965204) (lf 1089541)) (node (lf 1302559) (lf 9371657637358869921808) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 900806793335734302) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047028777) (lf 122606956314666) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187435657) (lf 918841536568459288) (lf 846768000416923684) (lf 110511187435657)) (node (lf 57727112224777) (lf 1143997876691763224) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 954865387127341114) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329300533) (lf 116011227922480) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892722831) (lf 864783498371137576) (lf 129750157590576) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 9371900836136794882072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 680003) (lf 9298059835337991585850) (lf 680003) (lf 680003)) (node (lf 3211529) (lf 87970057420808) (lf 3211529) (lf 3211529))) (node (node (lf 83417800140907063963435012) (lf 1135012670153392192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139100906021037) (lf 109957605818396) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 1004392885984198664) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 7674584201973245181964) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 90170691289124) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 7084360451406527102992) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 1144001175227203614) (lf 13893165191) (lf 13893165191)) (node (lf 8389501029) (lf 129757338665068) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 13087637532) (lf 855787294299766820) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 7600815246673852039192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 112161729544268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980599027) (lf 116010423058482) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175837705) (lf 139651064365182) (lf 1062957276816310340) (lf 26939175837705)) (node (lf 12685058213) (lf 94569274605596) (lf 12685058213) (lf 12685058213)) (node (lf 729159) (lf 7527172407557188288576) (lf 729159) (lf 729159)) (node (lf 3178773) (lf 7674593206973476683784) (lf 3178773) (lf 3178773))) (node (node (lf 954862087250813060) (lf 116554675683395) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956063) (lf 139646433230876) (lf 69823350956063) (lf 69823350956063)) (node (lf 942187) (lf 1062972116733624328) (lf 942187) (lf 942187)) (node (lf 3506497) (lf 103363489103884) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 89619861569552) (lf 12617777200) (lf 10134610055)) (node (lf 1400995) (lf 7600923328666862616592) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 9371756729744811786280) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 1062965521542905892) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 113260637044764) (lf 103365233934374) (lf 9887797105876965343236)) (node (lf 1062952877763625100) (lf 7822230218754297856024) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8781650092016033906830) (lf 7822257255745224917044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980598973) (lf 122608298131518) (lf 16980598973) (lf 16980598973))) (node (node (lf 114909770817677) (lf 864793387533336634) (lf 1062963868517335120) (lf 114909770817677)) (node (lf 1581237) (lf 113261241024540) (lf 1581237) (lf 1581237)) (node (lf 6510288981) (lf 9371900858127027437632) (lf 6510288981) (lf 6510288981)) (node (lf 3359007) (lf 1062952875280138248) (lf 3359007) (lf 3359007))) (node (node (lf 1261021641035644936) (lf 6641512492847125954576) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926223028272) (lf 918828892587393054) (lf 175926223028272) (lf 175926223028272)) (node (lf 1597603) (lf 950340894765252622) (lf 1597603) (lf 1597603)) (node (lf 3457357) (lf 7231862345302922264590) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 87970862727188) (lf 1335429)) (node (lf 2080595979) (lf 1134986279256293392) (lf 2080595979) (lf 2080595979)) (node (lf 55531042054213) (lf 9297996769550045495326) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274567) (lf 116008409235476) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869320014209028) (lf 810731499300347928) (lf 1062957274937262148) (lf 79791760605869320014209028)) (node (lf 11342766215) (lf 711652306021744664) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162573) (lf 1144006672785342504) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657385143260479568) (lf 950357389318963242) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 43432789794827) (lf 918841536971112478) (lf 12617416752) (lf 43432789794827)) (node (lf 1369129474381381648) (lf 900803494800850968) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 5436416017) (lf 9371900851529957670964) (lf 5436416017) (lf 5436416017)) (node (lf 3187075) (lf 6051171642093026263048) (lf 3187075) (lf 3187075))) (node (node (lf 46730922074131) (lf 918839882200670272) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916399648939) (lf 1135009369000722460) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 954876377143345230) (lf 1826971) (lf 1826971)) (node (lf 3309867) (lf 6051198665889813790732) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 81371645476884) (lf 4630585349)) (node (lf 10551960982613777367054) (lf 7084306408210998558736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 7822338308443889827870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 122607493185586) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379382255801213173892) (lf 954870333587488792) (lf 7674611236765148987428) (lf 7379382255801213173892)) (node (lf 11342749833) (lf 6862900447727854010392) (lf 11342749833) (lf 11342749833)) (node (lf 130306155323533) (lf 900825490133680192) (lf 130306155323533) (lf 130306155323533)) (node (lf 1040503) (lf 14966128688) (lf 1040503) (lf 1040503))) (node (node (lf 10671480967) (lf 112161730093132) (lf 1071960077353467954) (lf 10671480967)) (node (lf 64324987412517) (lf 756691601501437980) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 9298077849736501100602) (lf 1990867) (lf 1990867)) (node (lf 3178765) (lf 1062937482117349384) (lf 3178765) (lf 3178765))) (node (node (lf 99516071190675) (lf 927851487487967304) (lf 99516071190675) (lf 99516071190675)) (node (lf 864795044787683500) (lf 954875276826345500) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1827023) (lf 1004396184519131144) (lf 1827023) (lf 1827023)) (node (lf 3408183) (lf 8707610877302113878028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 936838893184614436) (lf 13221798021)) (node (lf 106113677861009) (lf 810727104206766096) (lf 106113677861009) (lf 106113677861009)) (node (lf 40136939708425) (lf 864785697729937448) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 950350791846445092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 107214463729692) (lf 7674728330355460833316) (lf 11476787339)) (node (lf 103915460059277) (lf 864785696656195608) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 1135020367338766414) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114816747) (lf 116011631607876) (lf 17114816747) (lf 17114816747))) (node (node (lf 10035389073414974177288) (lf 864790095440904244) (lf 1062963873886077008) (lf 10035389073414974177288)) (node (lf 846776247694688404) (lf 900812289282998300) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778311) (lf 9298059838636526469184) (lf 778311) (lf 778311)) (node (lf 3375385) (lf 103363220209672) (lf 3375385) (lf 3375385))) (node (node (lf 2080563219) (lf 1144030866671910996) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 6862945487022662680606) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 116009215295500) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 7674701295563557027852) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 107213927612432) (lf 10738270256) (lf 13356032135)) (node (lf 10773348927599102173218) (lf 9371810759746200797200) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 110514207752328) (lf 837761896110571560) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523735119) (lf 950352991003951142) (lf 8523735119) (lf 8523735119))) (node (node (lf 95117487743115) (lf 116553870237724) (lf 103365501911082) (lf 95117487743115)) (node (lf 12819193999) (lf 7084387477402337886232) (lf 12819193999) (lf 12819193999)) (node (lf 5436465229) (lf 7379562419573154644020) (lf 5436465229) (lf 5436465229)) (node (lf 1139548160517701820) (lf 129756532932712) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 936828446616682632) (lf 927848738104918074) (lf 1071986461069115496) (lf 936828446616682632)) (node (lf 12953395353) (lf 139649520484380) (lf 12953395353) (lf 12953395353)) (node (lf 6510288921) (lf 7600977402648716738632) (lf 6510288921) (lf 6510288921)) (node (lf 3522847) (lf 936823496263729160) (lf 3522847) (lf 3522847))) (node (node (lf 1261056275853262856) (lf 7600743184681767469072) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 21475369008) (lf 1144008873956327454) (lf 21475369008) (lf 21475369008)) (node (lf 7852597349) (lf 950350790370050062) (lf 7852597349) (lf 7852597349)) (node (lf 3440975) (lf 7231871352502177021966) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 87970863185940) (lf 1335431)) (node (lf 12550660251) (lf 6862900443329807499280) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 7600923336363444011038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1004407180440879124) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001325703) (lf 837759151089598488) (lf 114359947657296) (lf 92919001325703)) (node (lf 26940786663461) (lf 837753097467166744) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531386380) (lf 927840490828185652) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1990771) (lf 116009886089258) (lf 1990771) (lf 1990771))) (node (node (lf 87420906365067) (lf 89620801650718) (lf 1062957271447273520) (lf 87420906365067)) (node (lf 3959840787) (lf 918817893310365720) (lf 3959840787) (lf 3959840787)) (node (lf 114912858284177) (lf 7379562422871689527354) (lf 114912858284177) (lf 114912858284177)) (node (lf 3252619) (lf 7010402333927667777544) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 954868679756480547) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 927847081589604380) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 9372081013107238862932) (lf 2056395) (lf 2056395)) (node (lf 3309873) (lf 87970325856268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 936852086518841364) (lf 2483200005)) (node (lf 88521357582479) (lf 810742500590780432) (lf 88521357582479) (lf 88521357582479)) (node (lf 4899528711) (lf 7822347315643144585246) (lf 4899528711) (lf 4899528711)) (node (lf 15906726091) (lf 116011228725310) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793767399556) (lf 107212585041944) (lf 90166933192740) (lf 7379454317793767399556)) (node (lf 1342130966965346338) (lf 7600770210677578252312) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854109071898132676) (lf 105564659777600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389615731) (lf 103366039068722) (lf 8389615731) (lf 8389615731))) (node (node (lf 7600770206283894702214) (lf 11543511075) (lf 8707746006181656166450) (lf 7600770206283894702214)) (node (lf 1387172460461703188) (lf 864777994168942620) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544182333624451366932) (lf 9298086856935755857978) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326221) (lf 846766899026231304) (lf 3326221) (lf 3326221))) (node (node (lf 117108257235077) (lf 112163273048140) (lf 117108257235077) (lf 117108257235077)) (node (lf 1135011022429913260) (lf 954876376337989660) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1585320401457315920) (lf 950363984107126792) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359035) (lf 882782497342357516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 90170691846180) (lf 2617319431)) (node (lf 864779649745617040) (lf 7527109330774125920272) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729259970569) (lf 954857690277511208) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 122606552743972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 107214866432028) (lf 8781587017975575740452) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 94568201322520) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717255) (lf 1144030865128407124) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372081034555501134010) (lf 129756533588076) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 79724190736521) (lf 954862082686615587) (lf 130854501073000) (lf 79724190736521)) (node (lf 3422871575) (lf 92365419511836) (lf 3422871575) (lf 3422871575)) (node (lf 974871) (lf 918839883542921280) (lf 974871) (lf 974871)) (node (lf 3490073) (lf 74773770403848) (lf 3490073) (lf 3490073))) (node (node (lf 188423) (lf 138551552344160) (lf 188423) (lf 188423)) (node (lf 140200686117023) (lf 7822176178857304195102) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 1004396184787566604) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 1062926485121990668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209159) (lf 918841536031588368) (lf 103366039699506) (lf 40133852209159)) (node (lf 95119098552453) (lf 7600977371862391160848) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302231115) (lf 7527136365566029725736) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 116011094556710) (lf 17114718415) (lf 17114718415))) (node (node (lf 112709673787525) (lf 138549404860444) (lf 936842188766707754) (lf 112709673787525)) (node (lf 16040583335) (lf 7822257240352062128152) (lf 16040583335) (lf 16040583335)) (node (lf 44535523123217) (lf 864790090944610356) (lf 44535523123217) (lf 44535523123217)) (node (lf 14093884496544365527102) (lf 129756532998252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1204243) (lf 954870335869190202) (lf 1204243) (lf 1204243)) (node (lf 105565197238424) (lf 918833285130780700) (lf 105565197238424) (lf 105565197238424)) (node (lf 679963) (lf 9371900862525073948744) (lf 679963) (lf 679963)) (node (lf 3260709) (lf 1062924286098735112) (lf 3260709) (lf 3260709))) (node (node (lf 10268893321) (lf 9371630615761105649680) (lf 10268893321) (lf 10268893321)) (node (lf 12953559201) (lf 7527082316872943042590) (lf 12953559201) (lf 12953559201)) (node (lf 7315693637) (lf 116011094360078) (lf 7315693637) (lf 7315693637)) (node (lf 3391829) (lf 936826793187737614) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 103363623419918) (lf 548871)) (node (lf 720660063086346376) (lf 837748699420655632) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 9371756724247253647390) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1062965520066510862) (lf 15906676933) (lf 15906676933))) (node (node (lf 40133852274697) (lf 1144021517400522768) (lf 114361827065936) (lf 40133852274697)) (node (lf 6641602578041397330052) (lf 9298086833846011674640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772262603) (lf 9371810772940340330536) (lf 15772262603) (lf 15772262603)) (node (lf 7449944145) (lf 116009617653798) (lf 7449944145) (lf 7449944145))) (node (node (lf 918828891648401546) (lf 107213927727134) (lf 97864319909936) (lf 918828891648401546)) (node (lf 130853293572238) (lf 7527136356769936703512) (lf 130853293572238) (lf 130853293572238)) (node (lf 5436448841) (lf 918833286473154612) (lf 5436448841) (lf 5436448841)) (node (lf 17114718399) (lf 630578717843881992) (lf 17114718399) (lf 17114718399))) (node (node (lf 12013707411) (lf 1135009371618508858) (lf 12013707411) (lf 12013707411)) (node (lf 11584834533905444192282) (lf 1144013269854748700) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827037) (lf 927853679867445324) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 6124958620587021942796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3228003) (lf 7231862348601457147924) (lf 1335443)) (node (lf 156132597514260) (lf 7822131135164449013776) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111478853765) (lf 7527172388865490616350) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274569) (lf 116009483894820) (lf 7047274569) (lf 7047274569))) (node (node (lf 110511187370117) (lf 864774695835664408) (lf 129753110446188) (lf 110511187370117)) (node (lf 57727112241161) (lf 954846689523630104) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 864793394579767354) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329415253) (lf 116009886187562) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 113809185431687) (lf 1144021518340046878) (lf 129749620686896) (lf 113809185431687)) (node (lf 837768498751226002) (lf 9298086838244058185752) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912656949392) (lf 9298023806540972556346) (lf 114912656949392) (lf 114912656949392)) (node (lf 3514795) (lf 8707529810309797806088) (lf 3514795) (lf 3514795))) (node (node (lf 29139004465157) (lf 105564055797824) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115557187757) (lf 918844280247222300) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980353237) (lf 130856044576863) (lf 16980353237) (lf 16980353237)) (node (lf 3277107) (lf 6125057699778824273932) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 936830093333495828) (lf 11074084997)) (node (lf 8191210140627843104918) (lf 1135001673762045968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 9298113863140357341214) (lf 15503794375) (lf 15503794375)) (node (lf 15772246187) (lf 14161281128) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 92369915805724) (lf 7231925407792333471780) (lf 2885804043)) (node (lf 15772000427) (lf 774711505085333528) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 1135017068803883080) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8255332411) (lf 116010422960178) (lf 8255332411) (lf 8255332411))) (node (node (lf 26939175854089) (lf 138551552737404) (lf 104466222055486) (lf 26939175854089)) (node (lf 103915996995749) (lf 86867861291036) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960574963860) (lf 1135009369001033786) (lf 120960574963860) (lf 120960574963860)) (node (lf 3457297) (lf 747672308155727880) (lf 3457297) (lf 3457297))) (node (node (lf 954862087250813074) (lf 1135020368882270286) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823350956091) (lf 1135023662652096540) (lf 69823350956091) (lf 69823350956091)) (node (lf 942181) (lf 116007604387848) (lf 942181) (lf 942181)) (node (lf 3408193) (lf 8707664920497642422284) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 1062940782262845478) (lf 10134560903)) (node (lf 417827) (lf 9371783738148436525072) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 7084360464600666636328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1135037413930401964) (lf 950373881590972452) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 42333143932933) (lf 109964249595932) (lf 1062940778772693030) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 7379508360984463310872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 7379535397975390371892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1711436586065756268) (lf 122608298033214) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 114909770817679) (lf 1144021519816441908) (lf 1062953973449588798) (lf 114909770817679)) (node (lf 1396180759831953430) (lf 105564659515420) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1826967) (lf 9298086860234290741312) (lf 1826967) (lf 1826967)) (node (lf 3473693) (lf 882808890184990728) (lf 3473693) (lf 3473693))) (node (node (lf 10671546503) (lf 5829855753602429288464) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287689374) (lf 837764099294576670) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925315) (lf 116007872823308) (lf 1925315) (lf 1925315)) (node (lf 3244363) (lf 936836692953399310) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 1071934784022577166) (lf 1106053)) (node (lf 1946378251) (lf 927820693310242832) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 7600896314765679738910) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 950349691261059092) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 878288798956634136) (lf 12617777268) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 1134986279256850448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 954855486422417448) (lf 1679437) (lf 1679437)) (node (lf 7315726385) (lf 116009617752102) (lf 7315726385) (lf 7315726385))) (node (node (lf 17043571204107) (lf 864780749256523806) (lf 12617318448) (lf 17043571204107)) (node (lf 4362477609) (lf 9298023787849274884120) (lf 4362477609) (lf 4362477609)) (node (lf 5436448785) (lf 9298086853637220974644) (lf 5436448785) (lf 5436448785)) (node (lf 2072769) (lf 7674476113383164837896) (lf 2072769) (lf 2072769))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 927843783054671900) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810587) (lf 1135019264605683788) (lf 1810587) (lf 1810587)) (node (lf 3195179) (lf 7674485122781442850828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3342697) (lf 801722100888240148) (lf 872488965)) (node (lf 10551960965571011592206) (lf 774711504548462608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172896167502018) (lf 9298059819944828796958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 14161281072) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261177481) (lf 927848735823216664) (lf 7231871364596804927524) (lf 110512261177481)) (node (lf 57727649128457) (lf 6198817661073102192664) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 102266124894266) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329169461) (lf 116011630624816) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671480971) (lf 107214867365946) (lf 855787295239290930) (lf 10671480971)) (node (lf 1089973376418857106) (lf 1134990677303361560) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679955) (lf 9371846811632964010042) (lf 679955) (lf 679955)) (node (lf 3227913) (lf 801728703729385480) (lf 3227913) (lf 3227913))) (node (node (lf 83418980840614172431630340) (lf 1135014321366990912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115557138605) (lf 1135017065582231580) (lf 106115557138605) (lf 106115557138605)) (node (lf 778319) (lf 950350789967396872) (lf 778319) (lf 778319)) (node (lf 3424565) (lf 738667311682322444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 801730904363253796) (lf 13221601413)) (node (lf 88521357598865) (lf 7527082309176361648144) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503777927) (lf 9372080983420424912926) (lf 15503777927) (lf 15503777927)) (node (lf 7315693645) (lf 130856044986478) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476770955) (lf 98959536447516) (lf 936852087592583204) (lf 11476770955)) (node (lf 103915460059301) (lf 756688306724732952) (lf 103915460059301) (lf 103915460059301)) (node (lf 100948774286038799349235726) (lf 1135019267827138636) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980599019) (lf 104466221785150) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 837768497676632116) (lf 1071964476071067716) (lf 44531361882121)) (node (lf 12685058197) (lf 810740295393411100) (lf 12685058197) (lf 12685058197)) (node (lf 974937) (lf 7600959383852160712768) (lf 974937) (lf 974937)) (node (lf 3227925) (lf 747672311913824264) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 116561319559252) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 1144052852273938460) (lf 4228341791) (lf 4228341791)) (node (lf 876611) (lf 1071972718918615048) (lf 876611) (lf 876611)) (node (lf 3522881) (lf 1062952875548573708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 107212047613968) (lf 104464342564912) (lf 11208351879)) (node (lf 1466531) (lf 7822284257551779889168) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 7084387486198430908456) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735147) (lf 1071972720797663268) (lf 8523735147) (lf 8523735147))) (node (node (lf 9887797112474236461066) (lf 113262784528412) (lf 1062952877293404198) (lf 9887797112474236461066)) (node (lf 12819194023) (lf 810731502253277208) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 837768493180338228) (lf 1712209) (lf 1712209)) (node (lf 16980484317) (lf 1062965523690389572) (lf 16980484317) (lf 16980484317))) (node (node (lf 114909770817673) (lf 878307492936286266) (lf 1071971067906293840) (lf 114909770817673)) (node (lf 12148088985) (lf 116559775957020) (lf 12148088985) (lf 12148088985)) (node (lf 5973385289) (lf 1135012667535917120) (lf 5973385289) (lf 5973385289)) (node (lf 3408159) (lf 1071960074534895624) (lf 3408159) (lf 3408159))) (node (node (lf 10330573011789929414664) (lf 6862873421732043227152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 21475369022) (lf 954857689606422558) (lf 21475369022) (lf 21475369022)) (node (lf 8929278100447367282850) (lf 122606285078542) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490125) (lf 7674584203072756809742) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 801728704534691860) (lf 1597573)) (node (lf 3959676955) (lf 1143993478645252112) (lf 3959676955) (lf 3959676955)) (node (lf 46734143692805) (lf 9371783745845017919518) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 950357387842568212) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432583) (lf 810731500307120152) (lf 114359947558992) (lf 84122371432583)) (node (lf 15503532199) (lf 756688302966538264) (lf 15503532199) (lf 15503532199)) (node (lf 59928551661581) (lf 9372080988917983051816) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657385143260282928) (lf 116011094589482) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 43432789794823) (lf 927831144039825438) (lf 104461389774896) (lf 43432789794823)) (node (lf 1466419) (lf 9371846792941266337816) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1135006070466150452) (lf 6510223377) (lf 6510223377)) (node (lf 3195139) (lf 6124958618387998687240) (lf 3195139) (lf 3195139))) (node (node (lf 29139004465171) (lf 918841539252813888) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399648923) (lf 1144016568389681180) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 1135020364117311566) (lf 1728715) (lf 1728715)) (node (lf 3326251) (lf 7231790286609372577804) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 846774596413046804) (lf 1409392645)) (node (lf 88521357615255) (lf 7822176171160722800656) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670172895966150788) (lf 918821191845249054) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181262891) (lf 12617777235) (lf 7181262891) (lf 7181262891))) (node (node (lf 7379454313395251101828) (lf 83569326448664) (lf 801730896981262372) (lf 7379454313395251101828)) (node (lf 92919873962120) (lf 7084261376612771282968) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306960629957) (lf 918839888643194944) (lf 130306960629957) (lf 130306960629957)) (node (lf 974951) (lf 129756532932656) (lf 974951) (lf 974951))) (node (node (lf 113810124955783) (lf 112163273670732) (lf 103366039339058) (lf 113810124955783)) (node (lf 64324987412501) (lf 94568603435036) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 9371864826031473524794) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 6125057697579801018376) (lf 3195149) (lf 3195149))) (node (node (lf 117108257235091) (lf 954873085252239432) (lf 117108257235091) (lf 117108257235091)) (node (lf 9298023808194401697964) (lf 112156629106716) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2089183) (lf 122604673695752) (lf 2089183) (lf 2089183)) (node (lf 3424567) (lf 765688910251900940) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 90170691747876) (lf 7231862348606289805445)) (node (lf 88521290481808) (lf 9297969740255699828752) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729796874309) (lf 900814494748966952) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 1004393987374891044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 102258473984028) (lf 882795693897973796) (lf 13624270987)) (node (lf 130304812884139) (lf 918828892184739864) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967751) (lf 1144027566593523790) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114816699) (lf 114361826435152) (lf 17114816699) (lf 17114816699))) (node (node (lf 10035389090457605750796) (lf 864790088998453300) (lf 1071971073140834384) (lf 10035389090457605750796)) (node (lf 4228276263) (lf 918826688060915740) (lf 4228276263) (lf 4228276263)) (node (lf 778263) (lf 9371846814931498893376) (lf 778263) (lf 778263)) (node (lf 3408153) (lf 855758700152225800) (lf 3408153) (lf 3408153))) (node (node (lf 188435) (lf 138546787385379) (lf 188435) (lf 188435)) (node (lf 12953575611) (lf 7084306415907579953182) (lf 12953575611) (lf 12953575611)) (node (lf 1990885) (lf 122606285062156) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 8707745985290935238668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 837759150552727568) (lf 129753110380592) (lf 7305658333200028598407)) (node (lf 10773348921001831055364) (lf 7527172381168909221904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114362699792520) (lf 9297996775047603634216) (lf 114362699792520) (lf 114362699792520)) (node (lf 17114718443) (lf 1004396186532397094) (lf 17114718443) (lf 17114718443))) (node (node (lf 112709673787531) (lf 116561319460892) (lf 936852087995236394) (lf 112709673787531)) (node (lf 16040583339) (lf 7379535382582227583000) (lf 16040583339) (lf 16040583339)) (node (lf 44535523155985) (lf 7527136372163099492404) (lf 44535523155985) (lf 44535523155985)) (node (lf 2089087) (lf 130856044576872) (lf 2089087) (lf 2089087))) (node (node (lf 936836693155233932) (lf 954865381221548067) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1581225) (lf 837768490630152220) (lf 1581225) (lf 1581225)) (node (lf 5973286937) (lf 918844281589432392) (lf 5973286937) (lf 5973286937)) (node (lf 3178789) (lf 8707800026287440527368) (lf 3178789) (lf 3178789))) (node (node (lf 1261056275853246472) (lf 7822104113566684741648) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575613) (lf 6862999530218191224862) (lf 12953575613) (lf 12953575613)) (node (lf 7047258181) (lf 950352989393338382) (lf 7047258181) (lf 7047258181)) (node (lf 3457359) (lf 103363622862862) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1062937482922655764) (lf 1597575)) (node (lf 12550627475) (lf 7084261372214724771856) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 7822284265248361283614) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 116008409694228) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370119) (lf 837753098071392280) (lf 129753110380648) (lf 110511187370119)) (node (lf 22542605918217) (lf 864774695634042904) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531337228) (lf 954862088592457780) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8255348851) (lf 1062965521945559082) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956875) (lf 107212987695134) (lf 114356189265968) (lf 9731956875)) (node (lf 7718002739) (lf 9298077831044803428376) (lf 7718002739) (lf 7718002739)) (node (lf 114912724066449) (lf 7527136375461634375738) (lf 114912724066449) (lf 114912724066449)) (node (lf 3285391) (lf 7674485120582419595272) (lf 3285391) (lf 3285391))) (node (node (lf 46731190542357) (lf 954868685058244672) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 954868679756480540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 1144052852273938528) (lf 1663131) (lf 1663131)) (node (lf 3326257) (lf 103364831576076) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 103364025974804) (lf 4630683653)) (node (lf 105014166282391) (lf 864785696119324688) (lf 105014166282391) (lf 105014166282391)) (node (lf 6912860231) (lf 927828391100006430) (lf 6912860231) (lf 6912860231)) (node (lf 15906726059) (lf 122608298491966) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 1135014318682636312) (lf 1062939679261065252) (lf 1138699)) (node (lf 1342130965958639626) (lf 7822131139562495524888) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8117504253868195217548) (lf 1135012670757371968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389615723) (lf 116011094655026) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187857) (lf 11544060000) (lf 936846586813218866) (lf 1187857)) (node (lf 1387172460461588500) (lf 900806791724777500) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308436063486623764) (lf 9371873833230728282170) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162383) (lf 7231862342004387381256) (lf 3162383) (lf 3162383))) (node (node (lf 117110136316053) (lf 1135019269370642508) (lf 117110136316053) (lf 117110136316053)) (node (lf 1135012671898681516) (lf 113256140750876) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 193520556818520) (lf 1004407179635572744) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391803) (lf 936825693676109836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 91270202916902) (lf 4764803079)) (node (lf 105563922038928) (lf 7600896307069098344464) (lf 105563922038928) (lf 105563922038928)) (node (lf 57729796874249) (lf 94569275064360) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 950357388916310052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 105557411520540) (lf 936838890231824420) (lf 1155085)) (node (lf 130303739076749) (lf 1135001674298916888) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 138550008840288) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072701) (lf 129757338894444) (lf 2072701) (lf 2072701))) (node (node (lf 88520417992845) (lf 954862087988478004) (lf 12617416808) (lf 88520417992845)) (node (lf 1396149972701069334) (lf 1134999473395925020) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 103367511432038938879508502) (lf 9298077853035035983936) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3522841) (lf 1071931485487235080) (lf 3522841) (lf 3522841))) (node (node (lf 10268893331) (lf 139648916504672) (lf 10268893331) (lf 10268893331)) (node (lf 12819325087) (lf 756691605259616286) (lf 12819325087) (lf 12819325087)) (node (lf 1990887) (lf 122604942131212) (lf 1990887) (lf 1990887)) (node (lf 3408201) (lf 1062926485658894348) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40134925950983) (lf 927848735286345744) (lf 936846589766008882) (lf 40134925950983)) (node (lf 125905692598437) (lf 7822338300747308433424) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181295691) (lf 7600923341861002149928) (lf 7181295691) (lf 7181295691)) (node (lf 1144045712696983758) (lf 950363986120392742) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112711552868493) (lf 138551552344092) (lf 1062942977796407338) (lf 112711552868493)) (node (lf 16040386703) (lf 837753100017549336) (lf 16040386703) (lf 16040386703)) (node (lf 6510223439) (lf 9298023803242437673012) (lf 6510223439) (lf 6510223439)) (node (lf 14093884494345342271550) (lf 130856044626030) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3422724115) (lf 102261024309283) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 927840484519739420) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 1135017065582428232) (lf 1007691) (lf 1007691)) (node (lf 3309861) (lf 74774576168968) (lf 3309861) (lf 3309861))) (node (node (lf 88520954912905) (lf 711647907975233552) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581245) (lf 7600869293167915466782) (lf 1581245) (lf 1581245)) (node (lf 7315693605) (lf 122608164126734) (lf 7315693605) (lf 7315693605)) (node (lf 3424597) (lf 78072305287182) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p37663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dcc7928f0f0816061c0e181cb03f2150441385d70d4603342b5802b089210cc25485a3072e0c9a413c26f22f11e1e0038f410e4b180c7bd431b86360d047b447199ef2186c31a91fc876b03040a180e886373d34137831b064e001c7a0837f04c2209c3c68783057a0aec2e4800505250c6e3c68f4d1eb609bc01083b50e320ca42f28725059a3da416b831a8e4b3d4c8fe86171ee91c661bf80071e82098415e8826876b001c7a0878d0f063d3413085c9052600140308f1f076a0dfc413863184c20aea1dac3b51eee3da41ff86f107710ed631986311ea60be47bc439380ea0a621a3c2ff1e3d0a263928842800f0a24158800680170afc00585d08013088410f802a800f3da40048343000e0e4c1a383ff19350e4e7ba91eb1eb50d1e004834700120d0c1c980071eb63dc418183c917ca04a41898a3c80b3016401540099ec23d34144829b07263d4c7ba861700121e3c38c878506ae3dc48e08f1f1eb60c048e640099e9a0a247ba861707263d4c14d80070f0e00241bf83811ed23dc41a683f70769002613282bd05761734002800905264774190478787263d4c3c391e8a3fb09943c1878d0526001415f473790961cda3c3c0c30f0d47a61c98f5304ca0afc31991e8a3af1e4438e91c0a39f1c4c00651c782860c5249ac21f073d0e4e8e387a30c8a475c1c9837f1eea09a41668011019e24d238bc71700190e4e1c987a39eea47347ad439387263d841a1800705f21e8c8e78c98a3f7182433147a39e3e001c7ad82d105863c3c0ba814314950e4e3d191fb05120ac47a683571ee2471c1c951fb85120ac47a68263000e0d447bd8f250d4205fc1904393800e32641c98f688f470a2414d82b11e9a3dd430b87a30e321e1425cc26305260d5c0308f7105ea3c7a21bc40b097210da8fcc4070c0214ec20e51f786ae3d328fac26900a20d4c14751ed8e9e211439c44b7896e129c2d1428985123da23d0c8490f411d7e0fa87298e521d7a8f3c59d098547162058436908301d42b547d990622102144c34d05111c7e3ec871f10821ac2144cf5b0512182418d466b84d2013416d828685133dec3348f730c02101c1348289051a0b3c16d82dd005a01447a98f0f1eee3c9413280c30c66125c29d82bf083a1e3442487d2863747147ba4007a3ce3d848f6831b000e0dfc19882690cd547ae16e91c4a3d347ac7bb51e786360c64003471590921e0a18dc2651ea6471c1338f6104ca1c547a940078662001c134831b0c1247ac14447879e1e0b6c7b4466984d20154305828c86373ddc8f38f5a800f1e1c8e387871eea0ac47a686170cd23d8414d8f5323d20c6c3c787190f0a0a4c00391f51eee17cc36c51f5a3d61e1e3348f610f0e014479283371ef51e1e7ba82b11e9a185c3348f61066209a414785d50be218243058f771ee63dec20386a11ed21b647a98935019e47d238ec71d0f0d24d6134828f0c163dcc3048f771eb63c3c260849712691b6636c86330f2e20ae2e88725105547d6166839306ae3dc28f9c47923df103403884e30c3e1142413d1cf1ea51b6631982bc8cd319a479282690662014436c828f0bae45e236cc6691e4a061c028829b066209a48e38f5323de0ac47a68f7523d2185c8bc878f0f2217ac34e86d90e321c747bd8785104e17d414991c1000e016478f85d1005618d431982211ef23ddc16e8301074147c631d863d0b4547be3348f25030e0cc413483268cd319a47a98715238f0b3c7b44715866209a438a85d50bae3da41ca832d00420b3238ac33104d20a3c0088013239e0cb42f282cc8cd347b47ba8f5b238e0cc47bd85f51ed209a41478013005a013402a832b1e1e3dcc2f284070e2a123c24b8f770de219a28f6cf5b1eea47148f5c2dd1ed147a68f282bd1e1e18cc16f8f76a3cf1a3c7ba51e581860aea3d3c71f0f4d470e8ef8734868f09a41a391c2a3c7102c02a860b0865478620580550c1610d28efc8490f1947763c291db90961e8a263c05905311306263858b09811cee409873aa3b31ce43ebc8450fad475e1a68f68a3ab09a402a860b0515474e422877aa3a317fc01e8278a39f0e547b44935926a471c14751cd8d123de238ac0c323961c543c682bb06320dfc1938f60a3971cd43e980f1035610728e4c71d104e17428e3c609238b1a3c7bb51c3872219ae19383290026175c14746678cce175433551c184ca018414951bf90ba1db28ded0d1067240fa8ddc05d0c2e0a4a8cec0db0b451f8e41d87e29e870a9414e8f429bcb16d48ce4de39bc637942b551b98c8219fa36dc6db0db217ba8dbd191049a190e10d802a8c83190c32085a2a36b205c8d9c8510ff946c610d80dca35f08942de91ad8ec646ae4288816a35311f424d51a7891613b23fcc5b70ad51c9e39387f8a34b0f946a245578aba155c37d51a38b6a1114242851909cd46861618308a33f1b4416183ad0741467622284eaa3371b4437a519985f20e828cbc76d10ba1d528cac6fb23271dcc40f8864873b08441c5439b873a16841cd519183ca086412646538ca619642f7518f8b66082c8c2518d8caa196c2f7518b843a091a8c4c3c3230f0c641b15185879246028c1c5ad0ada16fa8c0c1db046145fe286849aa2fb16b428b917b8aea16ea066c0cd01a2168a8bcc187065545de13082769e1b45dc01c80331e1945de7d5802f1e7d) (ReplayFast.packedGroup 6 0x8c291bc6d50da617ba630c5350da61a9262ec36d06f231440ce8ac6876f1c2c6308c5f0b5a2d341db8c590ca2142c2e0881710a21d8c3f5884f0dca1ba42c1857f044e12640c784110a763174517c5310a910ede2db923724d62d345178c5f0e1631841db923724e62f4462986c1078a498493ac85d0eda463a939c5ad049e2b1c908881710a21d8c9348c530422089c0c7819f24e349bc62e52698b6e1b5c1f18708a4af04ac273523798be16b491b85c1102e21443b18b4d24d2314c1088227031e49bc92b8c5ca4df14c4937526998be0edc2d692370b82206442387590e0e2d3451785b724d22f4410e824f158e15d49388129049949c60e7856303e2063c0cf8c5d24df16942a3526998be16b42e0881510ba1db48c78b4ca46f317c27f923698af14c42a343b78e16317c2d683b724d2460c2e08c5d0a1614442988c5918ae1694936c41f0a8549a62db926918a649ae36b83e10e1149a640e881f0f9a205c428884f18c20fa41bf86c107761b94846868524cf0f0c1f852658a36121425f526383b6214a930c5ad0f8a205442683f10b821a44372525f88f6131262dc0df045124a606f8170876f1c1c381866d0e16318462f85ad145e0fa42db83b7158e15d42df8815102e207440c885d10a2207c42387f10ec6213c3e687e10eb22d341fa86770cfa19e462d84ff12521b942c1857f0452134426680df021a156c0b8892b80f207d2494cc61125224ac32486510d1e31647239089212e147c1df8c5706820d3421d84610d4a104430685eea4bb1944374525b8a62150a1dbc373076e1dec7b9cf7317a10ede1f48c53076e0f0c8415259903e207292bc19f03562b1c1b98c50a4ab061c19352538aea488c2df525183a607c2927c211044d4936113924b9ea61d5a3c7c20b03a21e3c1185197a32e07c2517ca2f18be492618985ad0a2e491e2e09245903a207c3e683f4a4870f0c92040bd83ce11242b540bb8176003c05e524186260fc291fc76d10ba48f63e283f0a47715442df52398cee19e42f752378cfa316a8d5c52b23551dce8c083190ee60e7440f87c0a46b1b043715233863244ba918c70d18a948be18c907ca45b16b48c1881510ba1db48c051dd8b624772915c85d102947762df881510ba1db442d91dca453086c08e8244a44f0c641ce51eb8ae214ac8f547bb8fa21eea912d18324470fbc910c81d103e1f3290fc815243b217442d521b8d76460c40a885d10b6484a90cc6bb242f16c435a83cb0df5485640a91829eef093c7bb85c0a42716c435a83d50df548462ba85bea41f1bec906c85b10ba482e3e283eea413085c36085b303b60c641e7838b0f7e21443b78230a40f214442748538b660f1410b82308fff214c3ff853ea40b205c8c148019002207c42b86e2a407199c07286511f491f7e23387fd10a21f7a900c6e322f2460a3ffc8470ffd47fe295856d0a7e46d48c151fd909e47de428885ea3d714fc0f891e98ffa21443ab51dd8462157437d51cd8eda217440a85bea35714fc3ff88470eca089a8bcd1ab109d3dde2868a2e9ee73d345a64f71903e1dca7b0d1ad044d3d4e42887629e9b0f248c78f4187de1db4792c85d0f893c7e35d86e29e1f082c8c7878f844e1e0e3b6885d0ec11dee0f0918a8ebb169c2a34277808209da392c5a5083e151238cc08f0f06212439546118c4615aa1c9c26b0c460e4a25cc2c70bdd042e40f875c800f1c640058f61000e3d047bd8f75066a12e4422810a897312e47ad80071e821e443448f7905e60bfc7a986111e3d05f63d0877682173d6c0038f410ef605f408544b99eb612e47b8800b1ec20e047a9871905e63de43448f748e3312e47b8800b23ee3d8225cc4b9000e3d040be8f5a8973002c7b080071e82098425c8f4d05de0bf417d8f531ef23c7c2e48791108a1dec3c744b980163d840038f410e4a12e47a980071e82042c2e187771e3e212418087188973002c7b082f71ef2186c25c878310921ddc0058f61000e3d043c7c10b0e4b0cd47bd410b800e3d04130872504e9041e08380110215172631a8dc48b870184130878f0526170c2e482750fb637123c7c2610f061e14424884b0eee1e3c13a85c51b8901b6036856a9b8b031c15f4dc3880e125c20e47dba3be1dda3d1c8130fb512ee38a8776895712ac25d85a28f1b111c23b4787830e1c4e02581c28a83185c3174347889200aa18dc4070a76106a005cf5b000e3d04005817d85563dd2005c26f000e3d04130831b02fa0dfc3d18f531eee3da41a0878707323dd438985eb0d3a0c947bd85410eee21243c688230c62002c06383471ef115060038f4104c2370c6e2827504ee0ce4016804100723c940158f731e1e03342a081ca8e27001c7a0826f04c245e43898f251ef200f417f82771e3e1ddc06388490f1a0aea7bbcdc31b8a01d4421c0730ad51c4e13780071e82098431a82bd0f2221143bd827504ee0cc401e91791e491846063863082fb3d6c18d826f000e3d041308dc51eea17e43d18f531ed20d0419483270d3a05f40c58189030e3dec792803d067209cc3bb87791092212c389878d10461e640058f7905fa0bfc7b8824d1e3e031c15f86310b9e00341e1831502220ffc5fc400b8c6a184400547a386360bcc3d1431b84de001c7a082611b86371418d88490eee3da41a0878704ee00b4020803d0072)) (q (ReplayFast.packedGroup 6 0x93c0568206a61b082c96f485b90ba16c442d86fa98bb16b436285bf18ba20523d2c8450f4947de8fb8cbca5db31540f651f782b2329c8fb92ed15aa4c2e2d69307242147de3858cc1197a056465385b123ee28fc28b85c1260f205442e885b25af1b142d883d1260d47de9848be903c2093c1b98c9b0d6a4c1496b87bfa3ee1efa984c6c504220f4c8eed1dd232b15442a79194a60f1ad437d53058d8a0f4491353038432190a980c47d0999497e34a84cd0c92497a92bc5b9088a147492b52ff825632e297ec0df09394b5e36285b10b721bec37c83c10cea4b5c12552fb81fa00aa29ec52b0a791d760f0824f0b720f04094824a8eb31d743ac52f9879249d491e52b98b664ae297bcf530f8d4bd63368de4a5df10ec232474583ee1d1241bc847106d48fe0c78c6282b30564977820b0b660edc8c283c9061e48fa978c41308c147362d991cd23094bbe0ac8cbd04164bc442e876d25dd4bce0d58226a5e31d8440a918319764b6e29892daa5df4b7c976c70b19814bae285851109fe32dc65a91a3197146ae0d591aaa5d31edc1b34721801a204c39052e784162b1e2d98ac6a5cb07440f852e3879a0fba970d27510294b6e2d392daa5bf16cc1ea9180a5b7089c0c7854699af15a4103475b8fc61d6a3aec8470eb91d263e8874883ef21743f841ed83ee15440f6477b903a207c3e68543861e0fd20acc15917e22fa43858bf5079649e41f787c70f9a214440f8763103a4b748c1818f18c62fba0acc1590756335c2a18ca10e1632943bd8c5315a11dee1d583df043a16e40f0877b049a0edc1278a3d061a16b41fa813b0f9a327440f8501103a17022a1c3ab06fa150c1db8cd70b720f7c385877b19c2093c522830d07ea1f1c428876325b649e496ec583044d4b6e0c781ab18c633622a1ccd70756150c1be494983e231543e445438b5a0edc10e85b903c20f7c385877b049a093c09d812f026a0c3c1fa87c50f8e1f3442e8851103e216c3b1881d0b82460c96d85310b4e150c631840b00a6063c0db82270056160c90b8948a5b7290c2808cd0a5b314042d6847d258a1d143a3885d10761fc440d84cf0a9a16f2936c53124d94b1607284f702ad4a66298872499af1c2c66b524788421302918c8510f5a0cea41cc83b1071335e6608cbd0b5a0eac64d83df19ae1ad42d6821d0b7207843bd824d049e043451f813b197214042e0881510ba1fc442d86752589335e56a819d17d7074c93f41598e1605623aec7c907e905660ac8bf519c22fac57085ad03a60f7c96c856324fe063c0cf875d19b92fae1db8cc117d6078410e85b90b5a0f7c3bd824d049e292409d924719ad2fae2dc830d1492093c918415982b24a641db8beb17e12fb60c78209044d2fae2d883cb061e0fcc3e6881f103a17048c185bb0a162fbc5f58bed0a62169c936529987be4a6296cc21d0b72462c5e8824ca5330edc1e5830f2211491e2809246a52315c494c47b38a62169c948415997d20f7c10e83b7197a16e42d8815915aa074c2ba87b304be28fc1248085027607d465c87590a02211c40c917a8f67074c2dc85b1025209342b1927f031e067c3ae8cba82b31ad4368821d073e0c5c1db85b90b6207843bd824d049e043451f813b197214042e0881510ba1ecc3f8815906ca156c33a84d282b316c428085c110421f443a4881d103e20f40ac83110cea1a620acc10d054e0a940ac850125af04ec65c52d5833e089a7a0c5b31e814b4e90387c6a5a30674943924b03e14b3e1e991958b624652907c5b1241d4b360e081b900554b2e1089286a593169c37a52c781ca0892962c6f90afe1342961c4850b454b062cf84c4a52f16b435d9296a57f1d8411452bd8ed2207c42b5195a32a08c295dc58d0b1e0e7a95cd23f04614ade79283f0a56b063c11352b38142025c01552b18d822002957c21706c60e2c3dac7b5255b21443df52ab90ba1eca954c43b100b2174402855ea54f160c90b52a5a4420fca951c58324251f3e3e887cea543218c3fbc83b0fed4a7e32880e509394a7604381f4a5370c4c1fa5299833e07c2628c5b307aa314294bc6fb243e16fa94ac3c307dd4a4e2dc83e323154a460df85468b7715cc28885baa51f04ac8d1528d810e001a945c0cd00554a2635d9212a50f06741135285810e07ba91dc5b92475314635d8c5123014a0e2b985130b7948ee1ec918a98c714c43ae4c5f825a468a62ec85d10b6485a5e8c12904bd2d363e287cd10ba207c3b6881d247608c2563d21103a2208411887758fa21dd21dbcb4d17a20de456381d3076e318c2d88c5d24fe317a940c3630f6f211c3db527f8aea484493ec1f124f7206462ac8470eb131468c9921297a331445e88b4d1e9a3152938c851109e1b92628cc5118bd3dde35d927898b31b1493c4c5198aa0edc63183cb18a2494c5634c5198aa0edc6318c510b6208041f787cd103e20747bb918324e231627b9c7cd103e20742df4c5198aa31447b94f419e8208c2628cc5118bd49e61e5920d242d3c96792885a98a331545a68c5124f22b1a93bc5b924ed49e61db8c6318a70f2c9294c518b7231449188c52a4ef0f7c8c552538b62494a628c3b718c60f1c36285b106e6314418c86b5073a1efc428885f0df549ce2dc923187be1dea1dbc3b7246149ae0e983cf24d548ae915876ca4d715d42d68217232e) (q (ReplayFast.packedGroup 6 0x169465b86670ca245b265cc3b710ba32d43168cb91979393602280490a893306035856a99732b542bb83b701162d9c3fe933f10324c5c233841124b524c62888cbc885310a492d485d96ce47dc65f87fd0a622b54498885d09de147c65b8667197a194499f8e4d102e1fac65c807908da3dcc2b54cb99e6a0edc84f8cc1054e111c224829920cd21764988b6715aa1ff465e91f7197e484440b88190fd6315442e8cb90a1649b465b4cb9997e32e465b86670ca2426265cc0792532063c0f6485d997a217428584ff196e32e420f844508e524c65b391f7197e1ff456a893109de147428f8cb9196e32f423e8651267e205c7a987eb240e126420886e525ba46060c78a2ea2f701445174b4d8c921b92499c6b50df124c65a6807902c6026c0528b6723ee2b544988933197a0964388918107ca20bc7b9c1cf0fe13d0e27a86511b8b12642668dc383ee1fa25a6cb6723ee32fc3fe8ad5197a09648c09211102e1fac42ec47925fe104420f917a90a31b7c2a4484b8b5e497a424c4072395211e2d793008db3099436c48458b5a49fa41dc5ad1ee51e3e2d9878e906316b45a644c784d6131a417c5b9236d20a62d691ae904b16b494142778c0a09da05ec5b90179208e1318dc4903f17f46e1481385463d0a408c2a72375203e13291e48fa309848e842338b6608ca190c26706410a4e1318292857f099415f42bb84ca0aea160c26505810af613282bc8833101c20c441b880e106a20ec407083909d6130827484f3098413c44cf8b5e133a29fc52b0a7d17062d685c08df716c437d422f8b6608ba11ac5b304691bf62d886fc8df316c437c47018b621c02269c5af09a513362d784cc89a316bc268427384c209ca3d8c7d10f611da640f87688e37211438d474f908a1d3a397c8450e5d202642588088e2f212c38b47d590961f523bcc84b0ef11fb641d87ec8e8f20ec3a34723908e1c8a3d7c8470f5d1d2e428874a830321440c047eb90a21faa3d6c8510f591f9e42e87e68f7b21743de47c38f8620ba3eec7c30fb91d0e40987428e63204c398475190621d422e8c8490ba1203642491ce8e7f212439f45d190461742405c8290ba1202641285d08b0b20442c24807901e16123f3c80b0b091d2e40685848abf20242af4723900e157a241c7e7090506063a58180801b1c8c006471b8e360032967c6c5042e4b3a2ddc5ad0b754d060ed82318b6608c299fc5750b7b16b42de526d8b4a49b299ec1e1048d1bfe2d886fea30b16cc8c2525584de49528fcc03f23f1172613285c8a34f16d48d3428f84d20a3a146c269051910be205842e886b102c21a46a58a6a1a920c6c53703190a2e134828a850f09a4143429984d60a622a2c5310a891236207848c8863102c2184433881610ca273c5b509cd11462068450859b09b416644e98b6a13a2272c5b509c913ae2da84ea89db16d427647098b6e1c22196c26f06590cbe137832e865709bc195432784de0c9a194c26f0651092e2dc824a848b16e4122518b8b72462a123c5b9048d09262dc8248a32316e48c8533b83be081a126c5b904994cb6223856aa60308bc2c084ce99834bfc65c847708ea147c2088cc1196d4bfe222851d08ed4bae27f92eb025a32e28c0c4ff25fe4baa8bdccb7197233063288ca788fa12625f4c1d30fe315d43f0c5ad03ea49ec8bd47738aea460c3b6c75f10411d8e914802a8e4b147c23945bf8b6a11142b545498dee1c422a3c7fd0a6205641b983bf1936151c0fd81f92032423c2a4833923aa41422a3c159197e0dcc64d8547197a16b43fe85310b7e2fa4105877318a2329c66086d70b6e15ac21c8445197213fc2e08815102e2174428876d0fe21d8c8c082270782063c38487250cda4c0465b45bf82b20dcc1df85470ffa14c49968201049e1c949924547997a32d42b985ad0ffa14c40ac83b706e60efc99d820103f616fc2a3926f0a9220642c38cb708224754423856b0a0a1f8421c839308c2118c15682a721594cee0ac8373077e0edc31690888ee7082c36083cf0ee54ce6956876ea65b38ec1b98931076e0784844856b0726418415382a11e6241440238286a45316e49144ebb8a763aea3ffc6af0ffd4afe3b6885d257d4c960ac9325076d1ff665d8cbd0ffa2b54995c19f17d716b45f547fd82b232ec9968cbd0ada32fc2d685bf102e21443fe852b265614fa8d5c6af23554cde1058c50906f1a6441b87e0a66b215c3f7c81f0fdd1ffe29587fea6571abc99553338876089c29d8460a663063c997c20b044d4cb60d5932a8fff1b8c0d587fea6570dcc64d52118b5a4842992ca3f06224c92994c11d264f048c0155325947e32fc65b8667020e19440728fc2a647078494953218b5a16fa98fd24d03d9213e428884f0dc54c761a7837ca63716cc0e88230a62b067c9274cc989f24bba0acc70b02b132ae62a81f4903b063c62b4159903a33848fb881d02b231646574ca98d9e1b342f7481da3ee05641db8ca91956317418783f50f8e1f34428881f0ec620749279183031e4c52655c5ad061e0fd43e6881f103a460c2e08cad0a16169c9368caa995347dc2d68159076e32a462e931b199132a62d68ca926370c3c92285baa633163c2d086f4a62f211c3f0531598c63372989c851031e1d8c9274c5d878e1b1462e854f241d4c46410924f0ed71f443b5530f83c2) (ReplayFast.packedGroup 6 0x4c6a90fc6ff243e16f2a2cc67f060d515e2b685710ade2c52a2ac7eb09395136a26908ea8a71ad442dc85b0b79514630482df051d513e1ea8d14a89b41f419a9050a8970f5ca24c2c30741511e16182e2a88b0b0c1d147bb8f76219a3d5d2d7243a1eaa940c6b5250221823dac1d306320f4435a93050f6a0d8aa21cf831e2605347f154418a2e1702a1fc3c9287b20ec1f7543b842208a2a1cd1df057d50de1ea92e6a86b06740f8524da49a07ba42dc85b102948163b487c0839b3d4c90241c7839a004c0e348298a1a03944145433833e2112a18d1bf261950be09d91a2a84f315440c9182a81f4e0c269540783a61abc8f553ffa84e460a9fec19d108919be390866e801b1f740064cd18a8e1c3c668529f890a04ec2764cd1a80e4ff42a393ff17de094c66c8a4315b6484440b87eb102a487466d8cd1195a4b5c3868cdc99a3145c386821d07b2337435d86b50df219b433a8cd1027609342b484ed08f6121494f8ccaa7ff501c9fe854727fe2b7456f8ab104a627ac8c188170fd6205490e942f15a64b5ca07542f8a2e1c3410e83d915c21aec35a86f90cda19d456c813b049a15a4276847b090a4a7c56b54238d761ffa9ffd3fd0a8e4cac66f93ff0e1a338435d87ff06da3282337c66f101550462e887d2a3f718fc8fd54078a8e504456d8cd9242220548df921d045a1c34a035411a7fa151ca118add28222b7aa16c19f2849508e2a3870d284607440cf884519c150ae9279429a35a4842a13c8171ea64cbaa12cf612421508e1058c5107aa4b9c66f5421864617baa0fc1a503e150768c1941ba5be2052a0cc40f0b45505e9159182a327464c37f5415a60232eaa09c6af2469504690d940f8e1a2b82a06c3cf042e20548df9340a5471ee43db8f7110c24a8a9fec5470e1e4ff2a05c21707a61b148ee5409809a0a3aa03ccdd25462fbaa02c67d0e1132d60898cb509a14ff62a393ff27f9500e089822ea76b085c9da54018e1a2dd29ffd3ff15b615d466c53ff8ae215b456e53fd95322dbc5b98b7123060db440b8b6323664eb29fdc08517d14fe63ee8780a7ef181c21953f5843604c412253f3841608c29f8c4510ad54b3e0ed92cea7df1b043f353ed8d5e4fae0d59040a7d346fc0fb927da4fa08ba9f3c53b08cd4f960ed822ea7c74cbc9f0d1ad26414f7e0898fe6a7bb1b5c38453db888a13929ecc5bb102e3d4c9985355a406205a5b3cf53240e4d523fec57f0939151e3fe8b6706f6151a9ebc85727ab49642e053d388fa1f9a9e8c04f08614f3e2cf84c2a79b10ec94153cb8ada1414209935ea793049c01553c7849a4f16097813500554f0e9d486f4a7831b441d586f4a77f0a5403b53bd827609329ddc6b526ad4ee635d89338cea24ca9dbc60b23894e1684b9063054241529c1c7f7103549f62ad84ce997f13cc9414cbd8a3e11cc0ba842301ee00aa65dc3cf042e4d0265cc1db108d32de33a84d309a2156c65ac581045d2b562228522947f48740fb86bb0cea1be42ac84d28ffb1ff465d8cbf0b4e2b545b38cb9147e32f428b933f1032205c2ba881d24b610449018cb724da32d40439382a40703949ca4cbf95aa32e451f8cbd0a2e32fc9018cb5010e49f2901c7fd24da32ea65fccbf197228fc5b39385196e041c90147fd997a32e451f85170ff91f7e20987df0a794e0e98b8c5527054ed61e9931aa7671a8c41352a1899a4a8437c53b18e5221629d7d31708c54eb60d286af0a7d4eae0c78544a753167426253a781be13129d2c49d0fda1d9a9d1c06501694e8605a939f8036070a9cec7f70ee14e6e65485a2a7331aec37c53978092010c26053959ea61fac112858109354e4e2bf86f8a723160c37d538f85960e829c6c0a9084e11ca96fd1bf243a4a8e95192dea717087412653898042070a9c3c67d09d14dbe1ea936f24254e1665c825ea707318c0c7925b03de10449c0c55b08c5138632084e109194dfe22284e6a6fb10e4269537b83a607d29bcc489097d4dde21d84ce901320244165375809210c29b9c3e504994dc624385a2a6df21947b88234a6db04b4274536b825a05e29b4c1d1041608ba9b3d32104164bae40a91bf045d32e665e92eb19714d9605792fea6c7487c99053618a7a46cc40b93208f3f1e7c18a535f8a7a46cc9aec8170b794d6e26686950e4e20f29a7d34f0e114d660f2802aa6af1aec37d5355a5ba1b8a9a9c12902e14d463288696a69f19b4269534d81ba00aa9a5c48509c94d2621d84d2a68f1604267525f8b7a46d68da853e993707940c647fd8ffa0dc464d8ad50aea069492f85bca68b1c844054109819e04229a1c6510d291d36406874c8f3f20ac3cf532580aa182c1475301a37e20542de528388fa133293fcf53250d49f656a81d30fe232f292fc81918aa494456a51f78ca2479624c91d18afe1b9265ccad5197a15d456a81d316ce2b5499f927d0ffa2b540ce8cb890bb217407651cf890a139a251c4a30b45472e2668581044d46ee33a84cca36f074c9484cb986e2326a42ec71b0e711ff665c83b715aa217451f808516ce1ff499283111e5a49b405d4cb990ba097a498c18f24dd2176498885d197232d28d7c819267d32e61db862d09de2b542bb808b197a4cfc40c931708ca156c3f8493190ba32d44988cb89ee716dc3884cb9876e217465a862d16ce47dc65f87fd1972)))) (q (q (ReplayFast.packedGroup 6 0x16e413a950d1bdd0af61f4952884eb54f413a8e0d1bad09d615e82750b2a164c1b783a105e238ec1f48f732a9e54a47558db1076d0dbe13a82f587d23b4a15ec27507d216542c9834d06860e7c7694275aa6a09d41a68dff04ea0d0c1a683e90b2a164c2db85b907ce0bd41d14275aa6a0fa419885b70b720dbc6eb8dd31bbe37646f983e704ea0bd4180837f0eee37746f491df0c6a0af21b7cdad00720dbc7188df92a9e36dc6da829f05f639e26dac33104e61ddc38a91df05ea3ae4749436f9ee616e46da8def1c0a0dbc1db4e298d420c82702c2ab1c0936d66da8e491be7553c17d8db09b6b00e419885b70b7209cc3bb83e70e2a477c17a830105f60dfc4078e2d1cee3a94aa7861b1b6936b62db85b91c5237cc72e83e705ea0c0417d837f1cb639c472b880f0f221c74aa78dad1b62186aaa7c5b92a9b081412ec16304b954d6a9a953d87d254f2769d5211da5552e3978790a637085c98d55498e6e03b2a9fc08f1ca71cc43bf4e3587922cda706c3e9066216dc2dc834d069e0d047148e0d1c6a394c01c860304f205fc35087770f420c841bf83c32a7d54d67188dd71c763dcc19885b70b720d341a783411c52383471a8e530072180c13c817f0d421ddc3bf87a10e760c841da8f4d18b22fd2661c497198554ce30195329cd716542c994489b9354d46e482a91cd554d61559534aa8f0b14015554597220f445e44f7386da3dcaaa1c6210531392671482ab1c91550623e86bb29a53dce7b9953d1c7554fe1f38e3eaa7b0dcca97553b84020962a92c03901824eb413c4eb59cba36dc1568eb4aa4316dc2dc95252a3f5484a8f8c248fb71f6c13c553980d20a62a9bc633057d54d61578dacaa6700e413c55319b6239e46db829f1cb936c66d8829d054636b26d8cdb10552395aa97c5b904b13a26a9795311cae0aac7445531854a0a74735552f9cba3ad41508e78aa5b050402d808ca59f1ad4967552b88a61482a94c5b906df0dbc12c55278ae63542a92c3cb0b6e16e41e183c9182d4eb69d680e8a88b16542c985b70b7251141f355238ae65352a90c3d507a2302230dc05d0c35547e1e78d28aa3b18cca81551b8b2616dc2c386f50e21546631a82be9bd704fc082427584ea180c6f54eb9aa323ae417e83011cf2170c6fc55198c6a172415f8df9000a0bec30d8e78aa2f018414954d1a9a21dda7b9c3af1ee5186e30d8292aa2b0ea41d055138cae17baa88c0610c2e0a4aa87c20b044954361b98258aa172054a84c56d0b791e2e3e1878aaa0f019409e4f7387663dcaa82c03904e54a8e3ed82be86c3076c1ea92a306d10d7e1b0855d06bd03ae01d841923b203aa399c7dd0e65540e06182bea8eb0f6ca3a5501887613e426754df89fe1342a3ac25328e90576021815d29bd35d62858d74a9ff13d427d8d769aeb13fc2888d74a9fb18e433054fb8b4e496a9cdc5a9273553e621c866d09d953de2b984f90b7953d62b985bca9e72c149368b06a9a713fc33a90a90df2153c2ac85bd21d34e0c26650a990c621943fb9259099a15342de50a5814206f410350a18ae6144442d5079a14a41e434790a09ec720e440d4f47a9a6206a081c5a70b524712011c0150046040a79ccf3905560a941578f369e733ce415682a11e8d3ce68548f389e933d8c15682a11e913d8e874829f1ec553c615082a5217153be02394ed8c120a2a7cbc03d008200e47cb525f8ada497aa75c749104153a61288246a6bb15b498048039ea64d723d8c8030f620cfa854c2a72151539e92d81caa9cb012c0e554e38a1616f2098c137026200aaa70c04f29bf032c08254dd819e0412a6dc00d083553661358269056d535e02880550a895356a0d9320a9a720e434b54d1a3be0af2a67c2c307365304a625455a8aa205aa66c57f0999532e2088466a993092c2cf856909d9530e92d94c318ad531e84486892119531662b925b030e530e02981c2a98316342c783a0a97f0b0c172519387aa464c9864625852e1892a5ecf71261952ee22284db08ed52e629292990a4552de8c894b5049a20bc2cf844d09cd52d62b481e709ce122c01554b389d613a42b4859f049941c6796845d20e152c6025804f0a894ca6a499328a7670e849d9839aa95f0a541815329a65252b6a49824b0492079c32154ab823e049401554a9814602640155451809a5142a53c53b214d5046a08841aa94b175c19454a389fe216aa37c25328dd52860ed820b07aa505c118549f8b3a12f2a4ec21d0491526e2b48474a933147c23c549783a250ca093c44d024e139a25dc5f922ee12ec1495495a4564cfa94bc6b5252d524e10c81e5048d524635791fea91f1ad41b1548da7f2106264dc2191935522e0f2923aa9130b0c1745487902e4842a42c1d327f9520e26d8522a903010c082547f89e651f623e84d0a3d706948f5547b85860e6aa3cc6750dfd087e10f832aa8ef1a8c195535983ce4d628ddc50708fa10ec8dd547582520922a39c0e51f25465e0cf85710416465aa38d305255a217c96b546f87b651b6094824aa8d70f6c12552a98b5e4aa2a25c3a7289551a608680df257f4afc117546784164c6aa32c65128c1518e0728228a8c31b04372545f82760922a03c1a5280d517618c83cf225d2006400853ea8b71b5438453ada3a61ce2958c5710d5e4ac49d65427a84e07c28cbc1d1232e) (ReplayFast.packedGroup 6 0x2e72b0ec19f19f5009e00a802703854bd628e92f4ac3753146305619831e0892b0bc3cf1a4558562209344ac2714442858d4ca38b181c8e25611a41e57ceaf983eeac1f01440e5560d875a51eab04c5112c11582e41883f0ac132054a7a5607aa624b92b02c3c92445580e21d94f5102a07dc65f5601878a0f345cb55ff8b5203fc32f95c0a80b0f04a0255fd85860c0aafdc1db079208d2afcc1bd2b6957de1d69446abeb4ad462b55f38f8e3d4c96e55f19ec61a62af7c83107dd57b69709182abd7488c2de55e98546186aaf3c0af02f157963839090a6bb11149ae55e3970e06945e455e184de09b41cd55df99d2468c67547e38fc6206aaeec18f249d576e0938008abb34cc493755d7887613c423155d5861201bc14c5139a27200aa3adc60724b507ce0f9875b25dd574e13d82c307520b9295ed2bd0dc9473e28d91ceaba30f3c56355cfa85250ea036c07100d94ce699c838cab9b019401555cb8a3e11daae4c3f125ee08a29e8c4af27a1571e04b916502ed47b68f680ecab8b0f84ad2c3a92b49570e23d8eb4ab83121428d84c2ab7f17e413c55bd861e2d6aaddc3e12b6d171e19085c704f156e621d8460ab6f0ea4a3d55b5884e3934a5894d700ad4cee3b3876b0fda216499d55b381be05da9e6c4f12799526620f80ad293156c6360951b0dc556be1dc9082a75f4ebc40c50e9887613e487447278e4e134aad6c4d70ad556ae0e8822eab530b0c17355a7a3de15aa393c7270f994e9607293a528c5569616194c0ab2f11f4acb55a383c655d2a9ed53d0b4556866cd87b31a31567e303842eab3b1c7439c52fd85ca0b8c32492fcab2b478caca8432a5a74b4c1f7553d8dae54f41d086478c8e1232acdc4f7235156668df9184ab2f13dc2674347881a0d1aacac60705c9564e39b872cab23556c176558f8e961dbaac6c411093120060d28800ab171aec3608d28ab1311f49f7471984ea017438c527187de3d043e3858324e1476e3c291db0641561e28e8de4900f1fdc403558588fa07dc3f385532505560e04581f4ab03184414c55638ba6558a2f1c26b0bc51b762f585e7081e1b72abfc2fd09d955f690e86fea76f01549db557b86a20144146536b8a3a4daa147c051051d55e60c3832caaef16d433f557588923ae2ab9c26904da0b8aab8c3cf07aa3522ab7c27b05c51a6e34d8854aadb09ec176556b830e0d14195439f830e0e7aab4c6070c7a1982ab3c6090519559631f8660aac717743305561852a0adaaafc0650165199e16f8666aabb0744a01555b8bae179433053e58b664f92aacd0a90dfd4f2627985bc851f1824147412182424f22aabc64905d1555622684ecaaa716d42228eb8aaa30b0c182554f827200aa404c6bf10112b5623a8ad508f154d627484ed088a149aa2dd4fd28b61982320c5a30c8254d2a9ec5b70dae46741d055358cfa1232a98d27b242154be7268206aa530f2c1e18c16aa374b4c1f849e9861e0c4c4f4550da73a133aa7fc30f076d53b61e68f410b06483aa2cc217078a4ae299dc7fd0dc93bee75b8ef50d123bea2f1c5e304da17a4a2c516581ea03ec0155139836e4cea821d13920860cdc8b247b1889a148229fc7b10a7d06360ef818ca9d3078c03b53bf824a11249df54cda216445429d9030a86b143c28584f515094ffe42f92ad07154fbe295874a812b23cc47b802a8127024c0008094a7cb085c9f7537f9242248c015536f87be52729afc12d0a3a4dfa9aec12d0cfa13aa9a8c4f50d2d48ee2f1826b04da17a433f8304a3d71abc8f5520183a650d28b6c1db26dd1f7e2b787dea1cb1abc900452f89fe53fa0c0c52f0301120e2048482a16716dc738427783c253a2130c26104ed207e01d881ea02f15b49af4ec183c23b027a7c32318c13d0e33a94cd0df93bb60d593fe9da716ec288881b0d3720e434d4ec184a248ea75cc5310ad53ad627c8eab88761332270c5a301ae13826e2c47d1b893a9623e8f429d2746ac2c187fe9d1308742dc86d10b52168a73cc6b50df539de10e82449ce314cc206856a9ccb1b14a694e5d825a148272dc5750ae2273a72bce49128d200635788009c93194449b4e3f8a3e37fa36ec6dd0b4538c636286bb131137e68b6911f0d0a45ba409cf391bf2204c85982a91e9d38b6205840d08e938761e986fb1c1b15741184e0589e611f4a2a95089bff102c20680ad08e537e679c8f5d217a0a7c8724df3834a067447b4defa6ba08c26f4c1ab1e1d377e80b833520213776287935087130ea4161828305c50e1e1c48583070d376608993e49baf20548df93e484af16e412b4dd38b8248ac1194dc98a0236dea0d85c09b6305647b985469b5b321c1ea8bd6886f013c3038436902309bc13683a286c31ad41b0415986e2056213ac263102105f60be832082b33dcc1db837307d236b41b98db102b209d46da804300d202cc0b48e489b6b372475a415982b216542c9834d06860e7c17783a29b6309d46da8043009a54c46d84db59b620fa47b98e89069a0a2c304951a9b633dcc1db4dadaa5e38c217ac83b07e505661f485b70b720f9c0ac42bd809a53b20acc2f507d254840ac41ada48a460a0acc3e90b6e16e41f38341069e0d341f48f73066216e47328e1d1d823bb401e817f0c0609e43be87511c7e0af412c83bb03d605640d6436f8de21c4213ad53507d2)) (q (ReplayFast.packedGroup 6 0x18cc2e256cb84de09b41d24bfb97f6104c600432d8a6a0cb2b26c4990d021182a15c1e104894a8e7ce81411e594a2e8ec80f0951b078c6604a8b8c664a8c3e84a8988da01ac2284a8383be4a2a320c5b70e061902537c57724a1294e10d82449487093c9914a378b52197c9e041fb83f615aa513c1f7243a4a0c508c5590df127de5448a1113ee15d451b8a6f14a61c3454686b50e1e595c9908a8b144e205435d83d9243a1be43368675150604ec18482c3148528465298a37142229ba8fec50b0b8128467608a271422082c3868a8d18a21c3c5454a61a3fa5192529ca89146e29bc529870d1519294e53092d710ca4964b658a52a84b45e42de53ff833a50aa9dec19d2849294e5298a611422084451b8a6f0e1a2a349a5c6c507a229fe18c93ff25ad29e6360839c946f28dc54683cb0d6a5b5c4fb8a79102a487496f92d70dfe289c530867503c208741ef93bd150529e651b8a8d0796284435a8a890b8216ecb2684ef0a1629e42228a7f2696468c336813b0dfe289c4328f71231d5b5e51b8a8d0796494c5444a378e1628dab69c21d2da55b5699088152d9b487490c4a37951628dc7bb8a8c946f2a2cb668a89146e27dc2ba9321102a20648df8c5514862a244fb857507c21b5c50896d52402294ab6ac2c307520e848c7821d144d5b36b668a60a6e34dc42f756d387be467aa8ac2c32a295b460ce96cf8d6a0f2cb0856cdad9e5b34529483b8aea20ec94a56cfad922842b66ca89252a1f3492c96cba64215d41b989f6ad930f0c36096bda44e4ab43e39294946f1c345378a111e9a289c544837b14de28dc2a187cd24b21704b2684ef2d795b1e65d86c12d8b46fc93053919f2e205293ac7c5107620c490e854f272146568ca8e1d1029475e2ba95ea9eeb49d43b04bd18aea4802411c57308763dd22e6c24717a209322e2d1d7104505f62e285cd02fa09e238fc53b0e3e0c6a82ec333066e4172b61d083070241a22e3c79123a61e942e35691ad220a32144c2890d61210e1c98843053143161eb95b6a0830ce43e840198032004405b5025a0824094869833721894106b619037066a4102b61c339066644dab60c1451f3906be0bf81ae9ca700d4729808ead7f031c2e4811b0e861e52b5ec3e50cfa04eca59529d8aee4a72b5dc3470056027c239545f87b6517ab5cc6c5078e1bf2b5bc2190489048e0f1824f02460912b5ac0ad0b4a107c94c851f2bf211cc0db834701ee4de256acad50a4d5ace40a96b18cea3e5a975c20b25d61702ac7c47d2b1d375e1058dd70b815abe105922c9ca7394c13056adaa1e3d4cb55c8170b81374e1058dd2a8ab11f4279865128aa1702a75d69d29d6055a399c5f708ba024c3998418850f559c1748286ad53215c92c9508ac2b10fcb0a56a78a6e14c40e5546b83c20944a35552f837a54baa37c1e128dd200e072880328755a5e02d802f0282023aa9ec5f704ea10643ea8784a33314042e0502787c6087436b85b72a79391610e86d7233249a2721ce431c8a168a7cbc1f7243a5a5a7cacf97204e3e5401f8faaa04f00dc01d9026ad4b18449f856a38d6a0d9ab50c19d0f1d5a7e1d69488ad3b14342e0569ba7aa20f29e9c54d09994b162d793d28e8b1d149625699830a070a2a9c129049a05d48c881e722c9132e2a984cb0e955a5e26984d10ab24e4ab4ac5012d065a4e40a85c0ad23004c007832b0bbe0a62b47c5fd092e2122b46c13f2c8a14546a9568b8f9e4a52b44c00925855a1e33a8fe884670f34119565f8272597a8cac2170d8a46542de4233a43a46fc11956858cea34a2b41c1f7237e58b2b40c771260255a63fb854d09a54c6e980931aa77f02bc9df5529879254a2253c4a72ad1212601d8848a96b0794a5a52d183a64b4270ec217243a46fc3628e1cacff0f3433a8e0cac9b17048c1964c996b19f4b3c4557822614049a385c10782205438491bf03ee19b465a42358a2e36da119c233046a160c2ab53478a0217049a38814a4bf069492f567d8a02044c2b988250876205498081f7108d59ee336967987c24f72b3bc4ff0b8159d67a083ef0b06213e42787c69c1b46fc90e86fd0dfe160c70656738cda5902769c62d1da548ae91585c0ace349ec0f7566f881e102c262566d8d761b92b35c66d09993e3e7c7814d1ff959a629b85350655599e33e9640a48f147c92356658dfe15647a156638aea50fab30c2cb01b9597e2429554ac4b1444b12565d810a07d2b2dc51727f5596692c9210acaf15d4a6a5655a7aa2192b29c08b17d1594615c8308a68f07dc8df8113046a08cc2ad9346a44348842de535d8a3a4d72b27c10d28fd593627f8a82ac9713fc685564989120372a0cc5332831591e28b85bcaafb55f440a56458a22145c534401d8ad600742285643898a13042428524ac8304b4b1fc51b090a13a2b1ec65f0de958ee17c93dcac731b04b1bd3212c6b45e43725633852a53a2961c5b5258549f6280811303ee46fc2c1857f24f958c621585448fc3144c04387e0996f044c65b562f89fe27d2aa7c1332a9d58ae3368696996b58ac2808cb4ac5b044c65a962b8ab6134ab14c67d2c4f121428c93daa75f32d40fb8815267d3dd627c93af29ed0a7e7ba90db053e43c29f0d3e12a1d589627f8d4ea517158c0f1928aac47082c9a0538f80124e3c015562183be06d4103561f8cea) (q (ReplayFast.packedGroup 6 0x272447796d5138d23be49c89c9137622bc0df899b138a15d447792112e1a205c40c89191ea631544ad89750da221fc2d389c3136b067c928495b937622bc2059315136924e64e28939123223bc4dd88af0aea4c8440b8f5308164cbc0c7819f145e270a49cc9c5284e25d436b89bb115e15d443f83e32642206462a88ef2402256cad28938a84f26ec45781bf1076266aa0cc1e1216526ee4dd8919242716e40f08e70937706fc4cd8f4d11dd26d6a7d89c290ff16e410e9418837f2714a5e81bf06da256c90988af138615b443f9747102a4874a6a92d712323b044ba487f8a16144428b89bb136a38fc43f5213938615b40d281d3284d06fe205921311de496c51789c50b1a163c0c781bf115e484440b8f53249e25d4a258938a427102ca7d89c72e9e25d438689c92e96484c7608918ae9f256c4779471297b1c344e452138d76484c43294bd11dd5d2e20580170052070c51757498ade46aaba3c9c32a122712b9ec5990b2615aa664c5731991497e357925e80031cec3a180ed00020462b54c5f508ba0c6a752c43b08263a92a09d6a928253c0e0a18f02ae774c842a79356a94b529414654ed8ada216a91ec26d04d604a41ed830299470f446514a7f8d8a29fa671c675144d337e27f867527211eee1e886b50f764b5a658c2450b3e495a651d6f316c92fce95b92d696e70c4c1e5966524790d1e23b847908460d1a56fc1d129d9291e966926e928b337c5238bf3128a2b7cb2b8ce316e632c4386854707925d225b9ca4717e6251456f83cf2e8d291e66f894515be291c65181d32e9d1eee3dd8b72948f251456f8a472e76094c66f85472dc2251456f8a472e76094c2a38cdf242220843e7929519625cf467183e32e955cf64a28c5315bd5cee66f894515be0db42a38a47242220843e792952de632c29d3c427145d4de61f48710948f251456f8cdf148e484440c8c552e5e461e1b883b699b74b34a5c4b7383a6461a4a2cb7317e65d642a38ec11962337c4a29183102a487496b975e99ab460c667c8210f9e4902663c649274d2dce5b9894519be460c40a91bf261a463c67189478e1a151a4a2ccdf2eae291c4a28ccf2d3a205c7a9894728c62dca4a3d73d17e6082c5b94945ae7a2fcc66d973b198e2dcc1058cdf253206dc0de818f0b4a107cbab8a47128e2514bad85c12d5a205406f91bf26f214646ec8cd4aeb75d5c523851719bd5cf666d973b198e2dccbad82511d8232c4b9e8ccf253206fc92a8ca3077a48bab9ec21119be5d5c52396bbae7a5a729bcd3792d755d86072969d235a08aabadc5472eb3337cbab9249148d5ceebab8a4719be2094bac975b17e6078466f9757148e206498b85130ae614c4044862d2e755d760df8a2e861b0c341fa575baeb62dcab9dc46525de10e4b9d8cd4aeb720548df918f06f2151ababd75d17e65d6c2a39757102a4b7cbafc70d19c55d76bad946f0a8d48567069214aeb75d5c41087cf0a865d661bd83b6aeaf337c4a291832642170466d8573198e5ad42858cceaeab06fc937575383c2093c93b52e1a5c21702ba8c3cb25be48f2b32d21d03ee19d42819664ae9b0f242a3574bae965d32ba7d3fd16e55d365f981eb2e9a595c671574d8e1a0962ba5c1eb128e2514129821d0a8e2dcc2e69211039e0f2c40a93fd2866211467181f71946336c0c7967924de19b433e8f4f145e333c66a9239279a109466357498a8e337c2ba96790cfa335427f95eaae8f4b9c5b957458a1e0c4c8395743909a5192ba0c1e102520912b94c13b26dd5b36b3696cd10995c9eb949726ae7f069497252858aee4a12b52c52b0abd1e0e42096a48463082c997878304615cf68d69462a55f076c957573b8b6a15aa925d24b03dd46269559188a74301149d0573983a65cde98a924b252107a600f802903d239c2b9ac22f102a15442de57338a3e130ab98c04503915c9eb938b62ae5f15d4b96c1d32cb95cae7b88cba84470094014822328314c1698282110f821da497947df8116067c3ef5729833a067c64f5233878648ca957c319255d5c9e0d2819d16dd470693d92508ea701848e081190e861e22063c265018e016c406432f86fe0cba18dc03f06350a2614487529c5305fc714572580924fda3c5c78b0c5d5c8e38a8274a12b427c22e9094ae43114c05a571f87de1f24b8ecc5524a145a69e2882e9c1b0f347064f799ef211748b453f9a7f20982b8dc25f04b607849c557198792465ab8bd3590ad55c5621d84fd09a54e469c89508ae271a143478ef6ae2304ec6875393a7263ad2b87c19f0a795c361e692e6ae17094cb795709aafa4842b83c129265252c47268170a66b4cd43725705843a168ab81c27b288d5c061059462adff02d400356fd8822480ab7dc19f0449566e072959aadf34b3462b5355ad3a14349aa46fb8ec23d4c90e88170df6153c99056f7843a07841278246adeb07841ef938aade704a49b756f18b3e163c28f842301fa12fab77c423014a11ca9e1c5a90cbe4f0ab76c4af29c15bae1a59254add3087436b83e307410a7eb7490b1054e0a7ab74c271055a0a7a3a2c47d0e8a133a807d00f201211747904f0d806a3c32b73c3e502761c242ce85a109da15a412656e5acd2209c35185a2adc742cc4d956e1a4464842b6fd21110325b7662a9200adb705040f756d98a4649b429256d78c2e) (ReplayFast.packedGroup 6 0x18b497749098d6a24449bf83cb0cea55f4a844405880a06fc484894d09fe240c1ea86b517da1aec42d857313a12fb6a0e899a929b242420281bf129a2fb410589e3138e48b41e4870f13652fb696f88152ced2536484820b080a06fc2f385e10cfe314449dc20b09fe17040ed881525d646fc086934107820c24161894c9213101449d81bf124e1ad44848911123619d49cc886524b248442dd888f1c7e244a48dc70f124524261e597471c7e244c21d84f929ee20540fb921d1e85101649d81bf0816103c29985b70e1a1b5c3858405118a248c48884ff0b82205c4108f530f9e5d1c71f89130ae6242448d85a510d22fb42d149099d2624241fa830f120e2414ba5c0ff2e070ea4b815747918a223cba181d32866246aba1c40b2c9b169492d48698b4a1512202c70d037e13fc2e08815237e10144729185041247ac4664405927616dc0f4870d037e13fc2e0881503ee46fcb3c866d2d3604fc2d7840b081e42cc71f81cf231e21a44c7843b0ae63ad42bc88050a8e1acc07f91eb0b1e212c262862b0c9210128f5c2c307c21b5c2db840f0bd614cc01485a32b4a593249dc93b2de5274647385751c7e222a49dc40f0a663a2410e81bf049e094cba186d707c621fc2d285cd039e24ec45f88ff2866274249dc0170052009400f893b111602548f588cd2b8a235249dd6771032315449d88b50ada3a4c44995c5113124ee2ba9251033e067449d95c512c55d0e1299735881e14cc7448710ae3b03fc32f969ea75f074408985012d024ebab71c20b0a02044cb4096832e695a9618992f8acab1b5c43f83e3043a17ac01495a50586593619583a4ab9351943cf88570a964964a714cc78816103c7a992070452331c37242238446249a1eec3dd04ed4f7e27b93de9bdf093c0f08deea97b0f0cae4546da8524c524bac3c312e94ed6927876b10b248d2909d4e327064f326f7c3e528d92596127946c915713fca848819262e205c3f58573087611f4209964d2c051e7e360974284471b2c11143af837e22ac3cf83af12ca484c4548501267e205c7a993b511c90ebe38683ae92cb0ebc455870d13550ebe0df879f075e1404909950b1bdd1c0638789dc875f484c0df879f1bde1c04909879f12ca22ac4d581bf1bde0f441ed94bd075e250aa5ec1bf0bce178433f867522891c0690988bd037e1c0448f4965837e484c3cf8def2caa22f44b287b511f537be46089e10a02240c10894bc8f3f484c0df8def0f3e23044f08903042213fca5ed33f102e3d4c11394a38816063c0cf8a2f13a91e7e38694a28c4f08245634405837e13e421d840b080a19b475a884b0d2e11fc31686270f3d528e90988ab115226ac4729211102e3d4c9dac40b249e063c72dc19f145e268a6f7d213115606fc3628def135622a42ba86b507a2528a6f7cdef1cb60f4435a85750d8a528c0df4e5b9bde23ec3da836d12c91c0635a81d107a6085c36285af276a1dbc3ba8f5310ce1c0426594bd1cb65a944e754bd88165c7447d4def8dee484c2f385e110d619fc90985e1003e37bc44783db02520c2ca1cc377053137be1e89213117a085c0ed8c51081622fca1c94fb1bde22d2909c379115606fc909887b297a24440f096e313565956280950bacaa4b5aa5ec9ab079e4d1aa0ac0b11c594dfe20580170052009400f891b29f64dfa909c1bf11560de44d59213135e50544c78e3f132e11f4732870b136550562059213135e53eca0a91bf243a52f465d8910a97b078496b96e2a82b26ac27c950b1345484e4d59213132e38fc4c7857309f252f4a0a8910a97b1b04a5e52139356239410892130d82152cba1d2c52e85484e27986c124262444a5ec1e12dc60f44a295213a81a4f22906c95928e226ca8e1c3db04ed2716903838d11df1b04a1d924f0dca00dc06180ed238654da455c8ab11de27148cacf4d11f523be1e188ab11de22f4455941913c2483496b4dff8d0a1b924e2c91f115706fc45592131bfe102c4e2892329f6246c8c18815243a2724385892693930f1c4e449c5837e22ac9098dff232a271485981cf10a646fc40a94bca32b0f140df84ff2329271610b83c50816278ca7d89c49bff37fcb49c1db2b3137feb498dff260e249ab49d0b3039e56641e192231bff53dc2e09199122613bc6ff8872ab331b041e296c510a5484e45588ef037e223c10b96771273566440a48ab91de06fc49c941911561c2c45f48aba8320f0ca1e888b0ada22d42b988ab0a961b04108921324da22b2909c4f3258a5a4a49cc8ef081624e490988c1078e222c96b929710be15b47a988b52e3b4604927570d9eee240aa5ed677037d50e627f81be927306fc49c89c7284f4b5c43292592ced24e68c1968b104123be477893893931b1433a86fc938b278491689d4927327144e4899b12064b5c49c886493932714b9c8c59138f102c4ea94fb13c526ee20589ba938b3ddc41d89e093875c743b249bb93ba53ec4e7499b8816005c0148025003e0254a7d88fe92eb085c9164939a4b21da498a918311f523be49c81d32e6e23ba49cc93911ee08441e192950f8a1f1c3de8f53240e1c2c4e886c114f250ec9439235071a256e372831f018618cc2fd86b1287220fa49cc40b145e063c41d88fb1233493c97b929491df20ec47d48af8da221fa400c571100106fe4dd88af037e266c4e285751272))))) (q (q (q (ReplayFast.packedGroup 6 0x20b61d78973105a2704b2a8936905b0ebc4b981bf0cea5c2c4cb9753115a1ad41e5970884a3056c05a81bf10f2094427f882d1b6e2702416c1bf09fe1c344cb85c1102a46fc8c788ea84a302d40ad8879075e06fc44382510e1a25bc416820b11b920b627989390b81094605a815b110e06fc2798879027e102c206870d0e1659e433688b504a2580c4168875131d0946279813f081610342e09603102a20640fb8c55197e156c2a6882d115209444c7482d8ca213ccb4d869508fa170440b87eb093217dca2a803b102a07dc65f843f0a9a51f408a92071ea61a5cb0185af061e18bc41687370faa03a420d820b27de46ac96e86e90d7a1c7a45ac70d09e626bc2e08815237e463c47f48938b82205496f89b2910f21e44438903075e262c0df85e70bc219fc49d4887837e13cc6db4879837e245443c870d124e550448d4879875e243448a81bf10f2221cb3c8926910f13ccaa0890890f3179c2f081bf122a19b433f85b709e6102c2069603122607a443ac0ad08e91d26a7a8e0d1029088e2b9921282b702d4111815a880b11f48548a270df220542a785bc82b706fc0ad840b081a148c20286df0e92044c48a937f115611c44894749880a1d24291801f004a04f40df815b0a02179c2f0870b0cfe403433a89271382096c9ef44058e92148c00f8025027a06fc0ad8501075e179c2ec8661080a1c4443a900b147e2454328892290eb1404089891512462444b3c83130cda5a6c6ee47498a46007c012813d037e056c2f385e10e1e1c3433f874902262454493954112451d262ec85e70cc21404805900d0d0a3ff2202c5d90bce19844b98989121a044c328900a844702d40df8223080a08743a488750e1e278c4df847d29a61ae4a25894490eb02d43a481bf02b6140400b802510ea265c08288e501ca21e2441c3df10fb5c6c9b74879936606fc2f385e10a4619fc33a8fd890eb02d43a48405037e056c280852310ea170445a881490eb005c01281050a022704481831301ca4b647d0810d07be5c6a435c3cb0dfd1d262028223037e102c206870b283249a429189bf117e19b42ba921308e226e2202c3af08161034291840484470ebc205840d0a46088c202c9d108e225c2111c6df0bb2179c3308523037e056c28082232132392420296550e2110161d390868447088c29181bf02b6140400b85e7004a1784202870d0cfe04143a488ad13824cfc33a88151f2e3f640a191228e935504a2a80e51205101612f82238dbe5064760871082b706fc43e84f30bce1764291815b110619843289541110e1c3484c825b2832097a0adc1bf075e21e420594fb13ee1c2c443815b0e1e21ea0adc675242a21d4b698872816b06fc2058405016a056c4398223110653ec4fb856d0e9221ec27f85bd102a59fc38588868e931014111870f1105088e202815b037e088c43d8873079221bc27f922b2c45088e202815b10e61c34443928910ca3dc4986886e82b7088c202840f0a663a240ad886b0aea102c990881918aa074c928818f10d227dc948886e82b7220ca0c8ec1110e3ddc43d40b5837e140420280b5112624ac4db815b02261d246eb89028e93056c6e481be82b710141118893125626dc0df8501124e19d4b4d825b0b82205441081f7243a1d240ad892f1225056ea0a890506221a5c3248e2d00f2056c06f966f120e16342c7944a936f1c3412d492f8d6a2fb2495c1bf1256044c449892f124e2dcc1bc8910925706fc111892b136e28fe36b8556936f24ac0df934707aa0f241bc89b29257224c495892f8e1a4924488492b803e1014012813d124e06fc2f385e10cfe5a1a449c893044522d61e5966491273b04a0c9734816b06fc2808223080a103c29980b52e8622d4a848815243a24ac74488bf1126097c38693b91181224e207853304463a2445f9509102a06fc9b7810d112628fc4604893843a47ac449492b837e1404ba188b52a1220548df888b111e1b761058dd8816b1b742ba81bf0a0216f440c8c55002e5d0c202801f016a14940e9892f12564a74473492fa51a26da495c81918aa26d236ec575037e1404205840d0b7a206462a81d304a324ac23a4223880a0ebc0df88790a0227444b885c11032315411188a10aea102c20681d308ea01e40f7818f10d225f40cf88dc844706fc1d7840510f214042e0881503ee46fc20586dd29f616a44be8223131619d465b9665272224341e0810d03c2092c12883cb12dd088e37b85b728321b2c2ab82228dbb237428085c1102a4874ba1897d125e1b742c68933131650642ab890c8dbb14042e08815125e26242b68e9312a21b7440b492f9c6249f4977898a8dbb26242998cc7125e08241058f7325de1b724e8c3af037e21e42298525272622844e888151049274621d850103ee274426986751c7e262c4b790b325dd274690e81f7021a044c486941928d6262c4e8896ea727114c43c8501002e007c0f580872dfd42ce8cc8815022659f411981cf2166262a977d419121938fe33a92ee97db19d49c94405880a0ebc46e8405075e2fb445081d32e8650cc4be4bed880a0ebc0df8e3f12e210ec2b984f911ba2fb44b785bd102a46fc0fb921d231e2434a0c89d113152fb61d7840511ba38fc0df83af12e22fb4977c70d13153d0e1e093f297db15cc27c85bd102a46fc986946f121927461e58f42929b) (ReplayFast.packedGroup 6 0x38641a78ee28583383c15d8e730f221e9449d417d81860cc4138803902fa05fc335417d82fa171c160466b81860cc470780391c4a180c13c866b0eed1e4e1a68dba8cd7477c15d434f92761e9c3c982ba851f037c2c484110b2e13142988dcb1bb236a200cc0191cb20a3c0238e970b2e14d429885370b12274474c866b1bb63a9c1a7834d056a384cab3853b1d3e131424b8d05066e0cac74a466b8032396474b834d003239641478e97056a19aa4e8c0191cb23a5c30589d105b60d34a0449d18a62006472c91e1051e11bc9db8e970b2e162426182dd069a4c923e9c37b0cd10a3e00c8e591d2e3a4474e8a3f1d3a274400c8e591d2e0d346d98561264a3a6423a845d16e60a3c75387d31c252dce74c8ddb0b2e162474f84c519851f4e6d980191cb23a5c1a693251d32117474882af0a6214ecb548c890fa60ac46bb49d19d22006472c8e97069a51444e84a3f85ba27424dfc1632abd26f629885372c1d248e22991e08367011c298853706a2080c0e44019803226f470940199d4e28fc00c81b302c638aa3a8c049238906ce00c803d1d3a17e419c82790efe1e8c51f81b31d320c6c22b8e9b02de38aa0d9ca3f196e166c2cb85330a6e01243a88e7504d601a48b2934c803300f474e85f9067209e400c8e99036639d43a8ce9d0c2e0a8451f80490eee1c5465b82710a623a44a8b8df70ea210d42378b728ea3176c30389bf05cd06ce51f8049056601a466380b2803332dc01e8e9d0bf20ce413c877f0f461df43a887770e2a28fc13885350a6214dc29d91f9063627dc229801905360acc73a86172a2e37dc0d993a30086376c07281b102fe3a54195834105c506ce51f82b304e2248c7154019891e14c44fb80bb003207ac0d980e52902376a4deca3f008a26f251fce91147e3a6c3498e9c947f36cc7148a3f1d3938a66d98e9d055200cc714877f0e62278c6fb87770e2a1a2475182ff04ea39d251fccb704e228fc173853108a6117474c84ad2b3d38a68bb86031d4d28fe2988a3e9bb314ec24b8cca869f14c429b834f04065cc245ac45d116937261ef83a49aef5c8c73a4cc7840a38aa65bce9d1d223a5c65b89450de2274265bc6df1d2e0ffc74e82ab076e0dc41df4b738d263a6a51fc45308ba117c74c93d11d35278e02d8147011d27463478e9e9383012cb5349bd937a38aa4dfc0430a6614dc06595cc937b14c429b81ff038926ee4dd850f0a1629ea4ddca770a2e35da26fc5b50ac2137c2d149b987e63c9437e49b7ac86149a4c7c45327ed262e0c381c4931358d42de498586e20ca22aac3cd24e9132e2aa84ca92e70f8c72248b5806a54f2399c0350e65200e28688028fc315dc3f04041808222d24b8c02f2a59027604e963292cb15c4b87441d8c0a10724a1c2d323f524ee19b8e28927301e4786493782c25bb218dc60106350af616f82bc8c8f036c32344298b4a10a20f9c57703e524ae2d79584924f15d4b03435386a601440e1441d80821072491c205056d246e28694ea90ab21542c0857f257a518a42ac0e5093a4e943f6858310aa1b9248ac2172c15244e18983f30f9a4964a20490983c24294994490798c6063c482c1db046122fe579819f170d22d6302948d04c122be01c8495028a03b2456c5a52c61221e44388ad21760a9486d48ad85420a7488f4887a1e2438c15590b08e3f180438f487f8b72168c2b1824690d72a8c57c947116412116a3889fc905b41e43ffc7ff0d0a1a2484f47ffa0ee1a0483a43758e7e1cd213bd49300a209dc2c7969903960dd43bac66924b509de028949304ee070a380c3d9025652722f0d46511dd13de33e96e6875f030408b885c84a315b43ff41bf83c225920adc5a7115d02d605a81bf13c21c344d5815b232a247a0dfc0b502b6247c47d820b18a202d40df8701135506fe05a88fb016a056c48f81bf079a4c3435a877510ce51e20adc0b5075e06fc00b840f0a6600940ad85e1130a220412888bd283227841e588fb1eee277474489bd020a13dc07283df0a463f52128c0b502b60ebc4c285e107d207ac12f882d1eee09444f0482d91f607ac4408017081e14cc01480251376277429c819f1d1207144de810528e51d662b885e78eb249422f0c0b5135602d41d78985105a1c342f385e10cfd20b61ec89430bc2007ca1c955082b702d41d7815b130a5c2c4d5415b82b60ebc05a882c82b706fc05a815b049e22f447d86b50796074c4228f77137521169488755243a51e2416d6f31309056e05a83af02b6261405a8251843a47ac4a1415b93c202d605a815b04a221ac4168887043a06fc279847d045a04fc422870b24d21b5c8f5866d10fe395cb01969b0b56170429c8815102e07dc3f5947d197e126424e8441018200ec08c87410fae106c2fb8694908b221cba988c11206074ca518844910f0ebc0df898b110e1c344b74887a832228427985b90816103444389711ce2073c3f8807908e9221ea0c88a10aea13cc2de88210f9e205c90396030cda1c2c4c483ef07ea0f0443cc7090d7237fa435c1bf016a056c128882d10f2221c33a84f308fa42a443a886a910f06fc1d784f312de19d4202870f1c6121e605a815b04a220b40df84f308fa21e435a86752ab121e627996f30dee0f2c205824f04a6170447288a9103231548db89a329f61c4243ac4f30a9e15642de93832505)) (q (ReplayFast.packedGroup 6 0x450a15dc53706590996328869b28c905f61ef93c6818f09040b3825a80d305f40348efb02fa5c4a034c26500d2031c00c82d7230d09960be835d1dc105fe7108efd0a763bba034c0c700320a6c03482a302fe0aec169826485770e14034417f80d20a740be817f00d20a9415d4265a9de1e4a034c06904ca3a2c0be86851d19099613280690536031c00c863f05a618241458011059a250c1d58e7c84cb01a472a82ab1d0d05fe73786851cd901a6034826502fa031c00c834d058200dc19882ab02fe1dfc39d83b505e2380a1a6c069065e0d34132803702fa031c00c83310b3616642b182c10556391c1a083fd040a3b1c0bf8ef90d421ddc3be86030f421f6449d837f05e20bbc3848ee5049a1ac4a9483d1033e2c421a6c0691cc20aac76d432f865e0aac1548dc6865f36ac1578e68851f2dd41ea8b3680d30a6c0349539018e0064034834d05360cbc6dd8dd1059e47541478dc0869b09b429a85330c7e18242f7406980d20cbe15782bb869a3b6a034c7930ba60a6c063801904da14cc29b804700d2551c145426584ca0d3470c42659c1e0aac70f417d818e006419782651c1e05f414e83f882fb031c00c832f02fa099470783831bda19b419882730eee1dfc3bc87150e7e1cec3cc82bb07f30bcc7084383818e0be400c4265818e006417c826484f30a94a884265865e05f4063801904ca09e41c18e6105ae39b43478e6887ef01841318715101a172ca8b43838cda0cc414e82730eee1dfc3bc87150e7e1cec3cc82bb1bfa0d046fd835707050aee060814300c2545c1da80ed238e046408d861d231e11f427a939d099909e6132832f02fa031c00c82bb05ae0d041798e551d1e39ec6fa8e8b0182050c82087770efe1de439f87a10e761cc43cc893b01da22bc24784971d0a3a0c13c80491b5e0bdc154805b238e39fc1e2811884f314c42188e8708a611bc15589e31b5d0996197817d018e00641fb82bb06620d041798e8f1cf6395430183ff04f2151c3bb87a112760f0c13243f7865e461c1c2c29d0cd50e0e17b8e00865f031c00c82f7069a0d0c063801905e60cba1a7c2a52b3a5442197cebf1da20d5c73e42bb85e639f2132c2f71cfd09761d48546818f031c1a080c704ba0d0c730425d818e00e406183310a6a14dc15d817fab7e099413c417d807200dc70740c784ba05f470b8ebf006e030c0bf877f0e76031c1da80f101d237ec247813f02a2520c76240c7806e030c0bf877f0e7614c42b080c7065e3b140a880ed091e125476491c52b3e012423b432f818e38cc061834d06620cbc1a786390c0e53f41d98664869f397c5458ec8865f397c01b80c30572037c24784ad05ce3b243e8877f08021cec2a3831301d9031e1a68e5f006e0cc4761860504f21ddc3bf87a30e623b342038e33006e14c429d91f901ca124c4fb8ec502de059c6dc8dfb0552031c0c8897085771ddc8ef832f0575097612e817d01860cc401b834f06860d047708e611dc6546430187da869f030c7658ebf2a321e448e9817f86620d3472f817f1d9909760be80c30662385c711951906861e447078e2523a654ca0bfc60304f105f6061833102fa0e0412e803902fe386c712860304f21ddc8ef95191c460bf4708829d0b860c046f6417f84ba00e4061833102fe54643c891d304e609e415582658c063be20bfc17f04ba00e40be83810186099419884c7069e3b847748e8d07ee0a74a8285c30eee38248ef95030b9e393c406824100ba55346e7434f87020e141bf8383007216140bf82710572037c2948e7d05c63b4471c83f9069d14a601c80c3066254143bb91df02fe0994294951d2a06173c406805d0c1e380471e8dbd07fa08140b1825e8c1f0fdc1808e070e0e0dba2c2c29d0a53183c73f438387060aac14e8e8687070e0c1c280c3066214a4a8285c30eee1de46d191df0f32161415f44c784ba00e40be838107060e1406183310a521bf46d28eeb0c0609e43bb877923be1e6426382bf0c6a3b9237ec25d02fa0bf401c8383070a030c19885291b4e3bfc30182790eee1de48ef879905f6382415f8ef70c6b0aac2c2c637238e5a2c2c2460f860237d22e3c24104b1131e70082ff1dd10d763448eda84bb030c12e835d0b8e18d4a8c87910f2a1cec06182b904ca037c298834d05623864771803702fe131c76a93b723aa123c17480ed095a054476c44c78d42101c30087212392183c26345c782fa0e041a68ed105fa3b821aec25d02fa0e0473182fd058339bc3448e6884bb05f41c080c30572171c72a8e611c1e398c1fb835d1cde54643c887950e3a1d0caf48dab1c4e0814160825d060d0d760bf80370702398c6d08383070a030c29486fd0f2a1cec3a1835d060237c40a1806102360ed407681192b1e4fca160c22d04820b046f846fdaa06173c38b87851cd20a94a8886fc8e2f00dc06182650e2e018437ec3011be119ae1528e688b8f05f41c0838506fe0d3470c8ed102fe171c1fc8e388b8f0d3473e803701860ae42e3866d2a321e4438e95e90f2638e402382b5040a26fc18345c79da209a415c80df0a6a14cc770834f05060ba431c85ef1db6183c152870701860f9c180822d1bfa050c3a9434f9dc23b4406182650a8e1c1c1f38301045a37f40a1806107de04643e28741243a1c6c37e894a8583050c030811882fb030c0be82c1069a) (q (ReplayFast.packedGroup 6 0x16ec9168c7d18f649b46404d0f96a22d74acc8b52992f31bc1e48f0f231e063c8df922d102a31cc2e0926f0a1631c2196cb5f18ee2f8419686c5192e1c347a68c84998f10cc5174cc38a1e19443ca4cb78b3e163c07e851b025612fc0248172991304ac0bb4b738a164d0a545d2dd0dc928fe1e5945293a3205cb4e494b8dae0e9249dd21d24b25cea457d3112305170e2e18c68909f531c83646598cb213123edc559269d1f6610b83c52bdd1f463e8814b02a63c4a3e8cf2d02923f8a3e0c5f9055a45da3d3c50b15511c6615387188f4b16a42614719805e1c623d1c5a525851e8630482dd23e91e562c08583266a12723c9d4c3038d1df6b61907c8ea709ac13683048e0b003c9cf46e781fe130a1eec51707b919ae285942528c91366386834c87bb17041c58816869b19ac36986cb0dae0ee41a6870306320ca489a91330d1244021c1c64d0d561b9a1a6c34d0ea61b2c36b83b907060f74335877d19fa08442db870509b22fe465d83cf245a1dbc1c58cfa89b333f42d0859d0d7216642c6824f03c20934526856b0a2e1b842e08cf7102e3d4c90382290dca037c32484c5098611a426c85248efb1684382933d21060f3c5fc47638ada46aa3a9c66b0ea61b5c36983290d960ee41c183dd069a168435c858d0e0a51743be8b0d18424ac42e687631ad11df6a2e93ff04a22adc58585cd0ec70794a614753870619ac108834d15ca33f4a168cfb0716521a38ec1ab033a2c2a38bc01127111bf609187628dc3518c32880e5267519ae1a686d70cd61c34672466b87060d34335870d0dae082c2ce87031a4a3bb4691838b102e16ec2e08d1d09de13fc9ed8d208cd71c34335834d0dae3492335c3dd07060d3436b86b90b1a1c34604866b0dc2093c52d85170b82205c90386e30d5e0fe469146e187060d3436b948515e919ae36b85a10e0a4cf412383fd15e90e0e38683828b9708048124383869a172c54f8b7907ba1b5c5c486cb077216842c6870507060c64a2e8b3d267a44dc1fc86af173d172e1ee834d0da61b2c36b86b90cd61c341dc8b8906520c648998ba10aea1c0c2e591348d371444b29466b869a1c345bc460f834a2e7a301c2172ba1173e8bc86e087bb1b2c1ee834d0e1a2e8a1eec5a10c06183c1ee86030c1e07842e7834d0d961b5c2d0858d1a4e08443828247049e29cc6b785170b82205c7a9822725e6063c62b8d6a8c1f1b2c307834d0e1a308a307c70d0b9e0d3436586d70d720cb469346038c06173c1a686cb290a1c346b74603869a1b2c3868b0e865b0f3c19692268b9f1b2c1a6870d19fd0d3638286cb069a1b5c2e783e907722e143018a571a2e183c60286cb0dae33c41e28d1704221c0c418914507e21a248a1460f8d961b5c67883e5037e20ec57846038e0a1b2c1a685cf027e1b5c67883e90772180c60283c504b6420a301c6cb069a173c36b8cf109ee343c68b85010d3617022e7c5cf0c1e1684382933d049e0d3436b86cb07d20ee435c84f70cd6180c1e1831322111a6e41087cf2485180e5028a550c0629441088ecf24c213fc3cf87bd0b820e3440b8f53240e23ba335c5a10b9e13dc3078705267a093c1a686d719de292c6758635a332208430ec7cf2535173e36b834d0b9e1c1436b834d0d960fa41dc86b90e06451430e825b0cd61a6c6018bf70422498431a87bd22820e340b396508d371ae497c918f0ede481c6ff466b8dae0d3435c8b7717062ce4332c2172d8a461231ac6830d16546c372461d8d961b5c1f495ae8c1f1b5c1a6858d0b42183c30e863515362bbc1089295244a1f1c1c58aec8c6b1b5c1a6858d0b42183c30e883b03a62e0cb9b82111a224a541c587c68c3b2b8cb708cee8c1f0fa41e083c907862ddc5fb8ae319de074c2e6943303ca530c67646038786292a2e7c3c307922fda2e5c6870d0226221a6c6cb0dae0fa41dc834d0e061c148a291430d1244222e1c31918e91616927920514f114ce95982068a53069455444018c3e11421a6c3c10d961b5c1f483b90da60ca4919834d078216842c684010a6609348c885288a670d342008533047a0f041f485a10b1a0fe42e64533878216842c68247292614a60f094c288030d3436b86d306521b2c1f483b90b1a100483e835724b6513483082b10cd110062c6825907f3080462b434d87920d3436b86b907f230448728c1287f30f042d08401048e073c0f086d707f22e446a093fd15f910061a686d70d72100435790e507f2093c53184c7909e4a6a200c3e90dae16845c88d41249227dc12785cd15fa0ff60e793fc87f3071c1a686cb0dae0fa41dc86af280e4fac54e438b8b1a3d4cafa43838da61b5c194434d869a1c147a686cb07061b5c60a83e907721b4c1949232870b182415b438387ca1b5c36983290d960fa41dc92330dae0e0c3658385049e351c9248a64870b0e141f485a10b990e161f4837d069a1b2c36b8b01033a1b4c19483e907720e140e3903b206e0d5c81582b120490e160f2858d29850e0e1a686d70d960fa41dc85a10b1a0e0c1f28247292615a40f08b01033a40640e381c31c9a014c8448f31210a11d422e8d2c87071b5c36983290d960fa41dc922e869b1b5c36583e907721b4c5ca832907860c64897834d07ca2d221aec7bd0f890d3636586d7172a0c641e186b9042e0e2c196d72b0f810b068759109054a) (ReplayFast.packedGroup 6 0x1b5c1f1821d26f607c41fa870900f2064c0d083130cda2dbc4fb85cd09ee154c161812903ca2ef428f83a506062eac18b832b052201f475a869d06ca15fc23f84810d6e2c6c37247e183a615d49908815243a1c345e486b52cae1aec37c8b450cda0874a3a89f70fc22eacb138675177922c6338861b07fa484441087cf1032315440a921d03ee4aac8df857503a62f444af896119da344c4ae8963116233ec8c7925124320fbc0fa8c010336064468a83c100f208742e684f70dae0794685964b2cf24a6c3368c9f13ee0b0c2a98129074a147c18183170656340c148869d1d6a01f41b2857f08fe120435b8989163719349a248b1a422206462a8bd119da22c4908881918aa2f4440a921d0aea1ad4b2b86bb252e24cc9cc8c010782342c3368c9f116704ec8d048b18e1a3452338c61b07fa22cc4588aa716562bf43388b0b1e9a2afc7bb821d165a13641f192690cda49244fb8b1b077e322c40a8817255607dc7a992070b9a13dc09482c3039e079459183a506060cac27f831705221a741b285590d6e1f6c26685810afe11fc24082290dca0004326880a991717042dd84ff16264a3c5914b1b96163ddc59683e3043a0e841618ada8ce32bb459586710db31c34596467195fa4cdc55f8671074e2b6a338cafd043a1aec35a88b328ea27dc28b8b1b0b823c7c37288150d5a1aa456d921d05864e6433886850db243d258dc6bb109a215c90e92590df21704412866d0a02332a30dc3fd0e1e2c6c6ad861b1a092fb62ba82f48c37356c90885a90c36348c656865f0766322c40a921d242e1ae437a461b86620eac30d8bec986b5b4c66e4bed87561c2c6bb8cdc8e4b1c2c6b6461b83a6484441087cf1032315440a921d255615d435a96570e4a49441e592172e1207d4b51819106c60fcc36182a323b6186a392c6b50da248740fb85a9133e268c60f821d07be17342b1856903ce079474492c3271e11ec6b18c3517da04346a8887d084602943924d5b95fa28dc56d4d318d6a53548c985730cda19d4665cb132c4e2c8a58dc70f07fa2c6c6658d05973e314c3858bc8999f4a3c5de4ccb87fa1c3c58d9211103231545e88cfb2422206462a8bd118a61c2c68a4b1b96162c6c92489f70d6a0f2c1f787c50f9a487492c94790b762c8c62f8b1299171c2c6a24c358cea537a5dad20118012c6e3858b2c87fb386c6678d8907fa34c46c2930b1b1929fe1e9821714fd0ff670d836d1a0a322c6c48bb5199630d41ec8ec123160ff458d4ccb999627dc6c48d85046a3632665cccb2e1630d2665cd8919964844667c3791635332e5da8d851b1a50c440a4c8b999e356c5da8ccb191634146c48379290a2c6a645c2c3218a0c5c6c5836b1915362e1eb8d851b1a1c3c6c586bb1c3e30d48b68361021a388e14883029c3f362476082531636596c4fb4e1b9ab6333e6678d889b0b36243868d5b199f36146988ccf1a0a385e1e1943d252a15442a791890f89333e6c28d310786333c6c6930b1c2d36166c48d851a0a388c707d24913ed36166c28d8d1eee362c6658e0f2da630d26c2ce0f186a08746c485b907d21b5c1f1870b24d2362c2d58e1f13ee21f428b948309c2386c76c4ccf9b12383c61a870b09ee362c6c28e1f09fe27dc66785c09c47387c6c58e230e163632711cbb51b12383c61a83cb28e2494c69897531635387e70f8f771b19387e6c48e0f186a387c6828bb51c46484458d824f26465b246984e23976a383c61a8819104231543e78bd107de4a5458d83c12dee34c270fcd890dbe383c61a8373163620ec69883e3025213dc9c585ab0ac6409c70dc3a91995385e1b98b1a9c2702b497f4e0f9b12383c6c68e118aaa4b8a707ce0f0e16362a707cd890792383cb638d309c1f3624b3c867d1b0a13fc2e08815237e463c5da4e09a56e485a655c3f1241e1f242ae854f195525362bb808b129910769fc841c9c0f16e419583272cd21a8cb82471dac3a2b92307c71d0c1e2a7a701c179008605da6e4c6d11b9138061018c569bff0ce48834dfdaa860c0a6fdcfdf066e3f1a6fbc6d1074537d62c5858f01b937c622e871889cb103420784e5016937b62d7958896c732846528b6319324c245f24ddb8356067457e4dd9a78a52b26e8c7bb1551373e2838413093d372e10494749b83169c2a24dbda65e36e6a1887609b6707fc6d7c045038536ae10b9339197536a60a981471f1d369e33c96789b4b0e6ca3b83a09aef1b44635c5a92c790cb637d832d18d5343e19186a4991b147c32f84c094c3298496b45858782161237dcc8d17be2f5459a8d0f155e084436086fb17ae0f0c5ec8bd324c21ef41c68da317b65d545ee9183102e20847a992070f9e35dc1f84da3a8ca2f8e28593d697b30f0cb5e435d86ba0fba37dc6fb0e1a2f8a37dc2110b5a1b0435a83d126ae542c94b86fb10be152c2b9856d249e50ec3a58bd917ba063c248929917b5343e2ba883b17ae1c345f183d1252d325e9568a78991b325c687820b191a31443868c78991b343c64b870d041632346288c94991b0f3c10581db197608c4628876f237e063c903881523065194648926f1919343e64b8b51042e1c346288b60992f076c6878c9718ea320c6d0c6c104160f3c8c7876f255a0e349038f5328ca4be46bbc31311dd325e1058c972d2632ec8df88150ede481c1e7820b28ca)))) (q (q (ReplayFast.packedGroup 6 0x5ce2ba817317921b141bf95450d6a4b5c62c8865173e49648be89f704a6216c5b784ef09fe03fc6448bbc82e72d149678bc88193202c36c80c900fa05cc2a383c3036237bc4e941b19c2e0dcc62c8d1482e701f436c880b01920ff40b983c30362274c4058def019106c61e189d303c203fc1279229025205dc12281710a36086405a85e3256505ce0da89f72882205440b87bd02e635ac0d8837319f506c6360837f06620c641dc81b082e71c2c0b941bb8af61b249a281dd088220120dacdef02e7268c4cf81e10dc635b4362947125ae1ad467d8865214249646a8944113ee03fc1279229261e02b428f81bb036a4c9c0b9480b80fa032436c81eb16262fa41e1880b188e274c360821124c21ef41c683fd027e258440b8f53240e1782405c3c310152fa65f4833104220dfc60f8d6b2c2e32ec0ed86c10ede46fc1188dab1ea64ab440a822914f2170401b80c3035e145c8f64be997d2385c60096931a252fa660f8cfb241235aa589c70b16252c6e2c6859d097d2c4e58987d918ba3122589cc1f0e9b4c246b646e387a20f0c6b646d986f203222e8d1ad0b750da628b950a819301f41b480c90db2484440a91bf197620ec60f93ff19f6206462a870b09ee35ac6b185d113ee5cbc3a645d19076484440b92070d821b9432586e30bf63d4c108822901be13fc40a91bf1976307c4d0899d03a6206462a87bd27fe15d41fe813f025217841c7831f03ea1ac403c883f02ea174428f86730002354236cc0c900fa0da431ad30b107635b2064c36900fa0ff4585821107860324596870b16561b0436c926109ee1ef4591838d09fe170440b88211ea6481c3e792410bc1032636286b52a164284064436980fa1c341b441b1842206c41c7436986da0da22bcc403210506c615c81b086d30da468a93ff16590da6985947115d901f61fe807d0af22e441b48b451d8208740f0975307be2e7c12689f7027618d45de4863a48a170230dc5010d6a0f2cb3294790cea205443195692c8d0da61bc8b9f07920da44fb9347177a186c96f8cb517910da61bc8b9f0792076c5898bc907c24f74b33866d177a13fc2e08815237e4aac0fb8b6f2bf64614161810d041216044a58303099a0c5c148855906d12c4e5cf8ac7879225de96f920a8c372054a20457980fa0ff42bc83791a46186c7078d452cce34e427f85c1102a46fc8c78c11234a06fa30dc3cb0c3625dc4e9c91313ed186e35a91930dfe3044432861b27a925de33686752c8234e230dc5170a2213fc4fb8d2b251e34e2110c0f70912088408f96608af301f42bc861b06e625dc939975307be5c6c4e997531c1d274e086813b1ac65d4c4fb851713a60f7c0f0821d0b7259e433682f90b82252c40a966903ee27569be856a93a735b44bdd6b30b8125de1fe8c1f249227dc4b088210f9e150c4b1c37b17b925862dd85c1185613fc62f8c3c91eb0eb46bb4879a3be5a3a428c54309fe1c969ea87cc8c3701f42bc8f4d07fa076c10587250c3659e4336867d1ac65b8c27f85c125d6205c08b81151ea60dcc4d0899d19f6089c11481a7032e2172392c7250d6a53548c985730cda3544b1386751ac5202e10595ee8c3735b46288d6a8af30de403e44218cda5542109c4ed016906c67a9920704521b9406f95568343369cae995bb0cba195ca10419389fe3e5a064c51709fe2c4c4fb8c5f164501f61fe861b00fa06842ba836d0326350c5c88d2312ee25ec0e992111eee205440b881910423d34b708d451ea6481c62a87cf18220f040fa83f500f2492465689f70252599c07f81751a7213bc28f8d2b000219b443c4001887607dc2d684d31d6a16042bf8579019211fc11486e5100a000432686b70d66202a0c9c3fd032608740e9857524222064410931718aa1f3c0d883df0b9a084c21081f507ea0dc442848f181ee4bea428c21d07be17340f281e70ad2214436b84f724d25b2c05a8f4f24724924a7f89f701fe0e22428c07913a62754648972f011627dc6be81291979108610e83df0b9a15a44cf89a31ada13dc9348d631e9e48e4210874d86e23202210c4ff2e5e25345f489f71aa201e428f842108e5084e2b49211102a487435a92190d761be43368933253e358a0d8c193043a35ac1ef8c531b3a1b5ca8a89448327074c2ba833104b2064c47888f5173e2d1499083c92a62205497281f5158e46fc0188213042a57ec0d8805b0e99064e9088815237e48744b0896310a22c6c0c98c1f249227dcba58bee8327484440a91bf03a615d48c793671ada04344d1899f1e9e064c2a34b1ba42220843e78b1b183e150c5ee4b1ba422206462a8815237e074c2ba918f26ce3204086972f03ea27dc03c808b1aa2147c0bc485187820f844284963acae486460f4961988e463c6b5495f81fe0e24a89948892bb04ec47bc4ed11e715a49c548b3acae1c345e448b1895e0bb2428d2e7189106865958afd03421b644288b2d15b61f861d482c32dd11b665538b0b0ce33d3455f41a19656068410e86710b82205490e86d9165a1b5ca258ada8db30f6435a86bb0df224cc3368adb11662c8a338c51709fe27dc59182530e0106865538abf1a621b620c9d5d32342197491c407d8c360ff43388575116223c447a88f711e62e045e38b9103a61f845cf93211eee50fc40a8817103220845e48b45255607dc9038c550f9e) (q (ReplayFast.packedGroup 6 0x8ac11386e501be00ec2c0820f0c92194407687390fae106475a8ad919122baa07ec10b00c603f4404870b165d22de095963e90132bfc27b8b250a5608443cf86c1078604fc1f787c50f8e1ef47a989c489233d4c3e383ee81fb042c03180fc885b08748c582490ac6138207ec70b165e49a433683e3043a22ec45b83e90a7213dc2e68b25039e158c07e85ab163a409c32884f5092210b40d58aef07522b72248cea508fa13d432885af0a561d843b3876b03ee1fb441c8859099a126434b869524ba1b942a6843f0bee0c3c24886a7101110b623e92dd0dca213456e81f707521334577854d1d2503f61f183e9043a17340f3856309ee2c94b7992690e162cbc33686d7117222f44b0822128ae2c549ac8e9309f610ec07e8aef1a1e48e42168285130625fc0c78057014605bc5679543110d260e36b85b70ec207dc266847b15ba57142d1497fa5ba089c2c084cd0fe6481c372864919122b72031c571033e270c6458062929b19cc75a406380c61c2cb9c8d4680c72f1c09f84f7033e15c40e99251129a5cdc3aa875718aa25fc4c18d3b03ee3d4c8d987c9044e08ac4b283f50b020834107803b01da1a1434884cd09a21ce4031871a9387067c2b88c8b195a49a433683e30dae0874b65870b033e15c41f489c31b1e277492887550eae07dc7a984f712c2365c6bf84fb0876472a4e1ccad13852a2e09591ce93871b5c1f1870b24d22a2c2b185710cda0874b65819f027e13dc05a8ccb04424d6401680fd24a2253465e87550eae192432684ef03ee3d4c8d98227045625942c0820f01da104439c87d70832333c75589c2999f1b5c6879239050a1832665c5711d2614e42d58d07204e0ea46664cbd833e15c4928894d0eae19248d984c108222592656d2690cda1c2c1f1821d033e15c45e381d324a21d5495581f7128a04a427b82c31b2e252c18184f508fa133418b8291192f15641b24bc78ca22532545c21d07d217324a6c19f0ae249443ab8f53240e2a2a447c4fb129913862d584e082171c2c0858bc7027e3d345618abb158215b49908e93102a205c55987bd1ea6481c4478ab504221b041e18c90911f223c4468da7192e2ac264fc3c92459325e7a7895f8752257a648c5e107192f1eb8c819f0ae232446458bc699230cc40cf85710c5e322e8e0921099130ea4a44462f833e15c40e992512e6e1d5c6098f530c5d2f1e6258e931805270e6cb8e931a19042e385810a892b142c34b410b82162f1c24a8c4b1582067c2b88e93138618be11382090c2518569d886e48c271b5c6018bf107c2545224ac10b178e30ac1058f7504524bcc06f8add15de0b0cadd83a906860b8a248c62f0c261854402410b978e12445608571033e270c0cf8571262a305432892dd0dca215c085925089233dd46158491165e082c11384f519111246615820b0a562cbc1148c8b092a12446488afb0a0e4d7457b4c918d824f9442686e4991730ac597820b044e32268c78c3d0edd30ae1058571033e089c3b28c5525c92f1e6158bc697df142c5f74c2b8ada4c8440c8c55102a07dc61584f32bda2fbcb3d8cbf0ab64a425f7c56d2642205c7a98ac30ca22fbc61ed20717d31fac3288be89857142c6154be997d24972615c56d2642205c7a996790cfa57b455e8c41033e19445f7d2dd13112fa629d91e4978f15b499088171ea620548df8bc7262a463c6d18ac2978f15b4990881918aa20548df89b5a31e26d455a4137a7ea04dc0154bb58cda46842a34b6f814a05d2591c3c1021a21f2589c2112979274e1f1887c93a3065c9a249618a3e08742e682210ad25bbc9ac495b84221b041e1929517b21f143e387bd1ea6481c53c838d2876256c91a48b38d2e20cc41a81f7240e474426847e5929a022c3afc75f0fc92156a6e82e490173d4c4e84701992e217a03ec37900f91b8e2858db68a13043448d41b1815a4daa0aac7710e8e05520b9c509000d01f60b98aa7178a15d403e83fd0362538c40c8c550dc60874a3a89f72e5a0ddc5ad46e382e62f1455388b316891b86a9a852282e71c3c03e81b10b5605cc3718b2916560ff4285870113ee039466186e08e030f6410e85b907fa094ca4e82470e02158c5919541165a1b5c27092688dc70db43718d99290a344a371c1b102e601f41fe821d28ea27dc332c6510a1e21520b9c665165605cc55f46658cca15d4908881710323d4c62a870d06da2ed4973820b250e513a36cc3171c460d92364c50709ea35ec9ae8d9483631c3c3648d4315fa06c42ba807d07fa142c328870d1a8a1aec4c446c98d921c3c595807d07fa1c345308b2c8d9306c4387807d0db21c3436446d98aea19ac1fe41b18e1e35046cc807d07fa29840d846c996564c2c6ce457b8b3a167ca2541738e1a4cdc596407d891e01f40b98d41178a15ec3878ec10ccb31146cc870d266e366a2bdc403091e01f45948bc502e635041b681c71a22067480c83a719b106d6343910e82e70de40b941b18e1a366a0b9c70d06da123c03e817316521eec6cd4173891e344403ec3fd00fa03240b981b1036a2e7c2bd83c30d82244c4fb8def0cca2d122f1d40d2c8d06c655381b10c062d122bdc70b178d06c60da8b9f0786488c2ba917d0b7616f40d889f6836b1c340b941b189fe333c5d5417386fe2f24aa292d710ce1f3c0b983ef173d05ce0b98379154d) (ReplayFast.packedGroup 6 0x150c51949e993d2084497992d714b127a65258ac914cd0bd6000875913d2460c40b8f53102a46fc17a8acd04224bcc5188c0685eb57b417a49e9837e0f0491247598eb2298c52a930515211d664f487591a3237a462649e983c206fc127812907820914104880907de1f143e3921d1ea64bcc96b8d18901333bc5648d48869b000451d810b101227e45e9834d151a27a25e9c00114921d667a682f5964a460c41087cf102e1fac40a921d0ada14e435a83cb1592485c2a182f528f21bfc5e9857f17fe19b4342868b26ca59043ac849917f92c965648c02949329241058de9146129266038c4d2306489440b83c11ea64bcc104919f17e927e61b9810a93d32a44a0b8b2490135d4cb6996f5021a04ec1b9880915922922404ca5514b2337c528410b8216000440489e913f22a361e5922493f3460c41087cf252a2c0a4f4caff18b22cc24a6c5a924c9202600081d313d25cdca1983cb1a91042e51d800102151d665fd8bfc821727e440483e9129a0964546875902160f3456e855507e1042e0858ac119130f2c17a4a8d875a41b24a6d6d30eb22b741e5894c90130c3c4048c8915922a3455994a115dd2a367a68371155d2026b6994ff19122b2440449f9951a27e4626932b15892a361f496d313ba338457081cf2865226e44d8a8c99130f2c4f449b5835626d25f9c3cb17e530f61e5891297df08741ef9448978f04ecb7a4b25a31e28b245fc1ab117d2c56a388d1695d34c1c8c14acda31e305a355c7bd1ea6481c3554ac983565b3a51dc00126f12256161821d02525d4c1ef89dd23220c0c1d0830903ce225431086da9463327c68c49f98416327c1e49197166127a60cf85712e3d277610e83df0b992716afe94fe93870f0c48949b58d5e2d9a4c1c62d08cd0c8e8c7876f1ea60c8a4bfc65d2a250c8e36b83e11b4e0ea4add82c32bc20c8c1d082090452037c1c482e301fa09ec4b2d5d52aa125362b682f48eb3067c3ac48ef8c0e11e245ed29123d2259243ec3e509ee524c05a8dd88f5b0f9418445e787c608741d2453d894a12cc2d1433d8036077c9f8410b8ada15c456040fd8cfa02d491c4001867a03f4000810b0e1615b499088210f9e0dec924854314763a4c518433d81fa0004085833d0e160d3429e8d171bd2312a29ec31325f2179a1a6ca291bd2295219ec70b07d20cf41dc83e50a7a0d341899109222a0f0c3578cee8a7b2a3c6a38d17062610b610883c30a790d3653196c914a90cf61f4834d07ca1c2427b870b0b6e087443e82f9074a0dec45d8317021a19b40f096690ad610e41fa87c50f8e07dc3d6833d151e22f46cb433d885a0cf468688bd8a06134a19ec1ab0d5e0cf2216ca39085a295245dc37b06260c3c51c489b8b36091207ec0fd035a226a45cd2452641178610885e10d820e3a44dc0fd00024be444d489f8792076c95c489b8e1637bc2f38c4a912f1b0410883f10f8a1f1c3de862f9ea6481c648442d83561abc21685428bcf0dcc60181ab0d5e0fd4216cb670f8d03f607e80008343312c60996c91805042e1b9800081fb0dcc7a6870b061e37bc1bd8bdf17c22f4c031c1ab2921000600080fd00c60684085856d2642205440c8821237e31543e7842d0626499c4da41a1acf21c2c33e810b0ada4c8441087cf102a46fc05a918f111a2b0c5f78e9315762ac42a18ab303422aba216d18f13cd042e4fc96a51581018e07e800100c6042c2b6870b2642205c9038f53102a1ef421683c312261aac4fd442da49227ba031c10b0ada0fa4385932110421f3c27b83e504be16dc29c837f043a1b5c934842d00c65b2c0d580b507ea27a445c8313034227b229ed2f325ee0faa085c10b15fe0f0c4fc831307d2097c1f2906e82171c2c29c85b707c60fa412f92690dae10b4a4e821d06fe27e418982f900c641b44a581ab06822bba07ec00101fa067c2b88c8b2e321c2c2b88c4b1d2618ba07ed73902161b5c07e410b87ca1c2c1f4825f0b6e14e4384810b085a03f2085c3e904be067c29c806301fb067c2b88c8b14c60c4c2f3406387ca1c2427b80b529261c2c1f4821d293a5b2c17c93c52dd2252c0168341038e0efc809810120423e4c407837d0f22407414d827d23a617d48bb90108003042c03180fd000215b499088210f9e1c2c27b853d0c034a54580453d8ada4c8440b92070a7a3a4c41087cf1ea620543de813f0a861aac571860106e22b32300c56d2642205c9038f53102a1ef427f8c3d06e22b2410886008d5708446d18601878623bc360838c8a7b15b49908817240e46cc7a9881503ee04fc8ff924f0a7a08ac11392dd0d4e1aac44d889f15f6104406f803b0b02083c37286490ca2192c57c80ed09821ce428f91c9129a2bda000d26907c61b5c10e96cb0e160fa409484f71b4e173433b9191016a073c0f38601035600045788d0f0bde251444ad165071100061f183e9043a17340e7860103560f8c1f4821d0b9a073c27b80b524d219b436b96cb0ada4c8441087cf102e481c7a98815045a04fc45d82c32dd20ea444a889715d613fc61e800115d2258457348bb87ea22e6a7f880986e22b42300c4f7025249a4336870b07c608742b69321102e3d4c40a81f72556180459384ff128a0b0c4a58303062e0a441138581192e1332300d1ff0ada4c8440b91b30a7a18049038f53102a07dc09f949125ba))) (q (ReplayFast.packedGroup 6 0xeac40880da923324641b9975313ad24661f48b2d186a18d46a2442d8dbe271c6cd89df18c653ec0c780531232078412781b72452242401583c1085a048a48ccc63031e276c48c8d4893b7318c2d389df07d20a2c06dc5b90b4e087429886d10b46318ca7d805307564f040dc93f7017a00ac06d83451bed275e6cd8d151c2e35124b0cbeb249e2c0a478d3830b81225e0db818c8493205c12446c781a24de2327c50b0b82205c166cf530fd6481c16540d18e1603420ddcaed1c2e2bf2073c58f29850346068806b059a039c1f483b9025237bc1f284f723220c9c0dd864f15fe48cc577462f8c5e2c720ddc1bb0d8e48442ba88171ea61fac90389892422206462a883b17a233c2363c4d90e120fa41dc86c71a8e48cc68b46c78cda291c3e387570fe64a546778d3b240211f427a93d2837723c4908881918aa2f4441d8ce881cf13dc6f7813f01ce06ec327c13f0c5e142c2e0881710423d4c3f592070f9e0b2c300462f95f22c7c58c821107861b0427f92610b821ef4317881683772bfc59783c3112e0c3c1b88ace81cf13dc1f280e70376484440b87eb240e3d4c2ba898910421f3c41d854306e231da0ddd21110421f3c2a1883b06e231c2073c8f112c2351c4eb89db1b2e08441e185af08fa13d41f787c50f8e07dc7a987eb2876493c07080e7031e064462b8a2f0b1a104438484990cda193c941892b0a9a156421f86c70375258652387c706e22582523cf530fd6481c165946509ea34ea4b0c543252a31d2478cd3312b6363a068c2cd00d623c406842cb8ca2258437240d194860fa44ee80d105960df249fc4e701690b2e36b821d07c65b2c93484f7016a079c094919105960bccb7485e7077e0cac8b2955b1bea0b9c13e9358859704a48c8830305860b2ca549359056e4c948bd48f1927e23c24c4c50b0ca226244b0d1e525ba10448c0493fa4d219b41f18a430a6216e409487e11b4e0dc4421893f15ae2514328850b29fe3d1c2e0493fa42220843e789c507e923c6934866d0fc213dc6668371128a1944a7f83f50f9620e49a88cd28dab109451742cd80d600041fe86d511e22584166893f10762fac6ed8cec92c334446cc96c91a8123c600086d511e21d4a49fc93f165523c636a8def11e22cac41d8d4291e30ff4478893f9b462bf2478d211107620843e7854306e231ca448c52102e91d4e00089611b311b5636a85ab07d2034693486d707c6290c10e85b9025213dc33c89dd2322158c2d18641204e191c06883bf0bce0cac181955b10860ac417346d587d21b5224ac65109291b5610e86d70b56290c2dc84f713ba158c2d190270c8e0d042f3466384d609b4181406b800201ac1668def091e1fd41278c63031e12460df9741078210b61048491044d0b361f48def0e2101ae000806b059a123c38587f518c649b40c7842d16622c0c2e8cb170ba2493a216c18f17d6063c6a48d810aee0d261e1971e859b16a424785b907d21c2c10e86d10fea14c463194fb096e4f04145d4c303062772124d211264215cc58b406b885a123c000806b0fea09245988b03042249bc0c7926d044e174458b4249885a01ac000848f0fea29546a4895b1b3d01ae2478001069228ec03581290b4a0f948c896670492168410d87090cee0b34a618531127d092609485a507ca46442dc83e90b9a09240f394c30b4a14c4214866307d20eecb3380b524de07043a9859d0daa1b4c381828a8ea7169429885a3091222449664349800223c4546806b8b4a04a41f291910ea6168410d94c307ca1c24214853101fe599c05a81290b7249bc5248ac92c9a09b40f392390ad61a940358349069605d425682ec8ea7599c05a83e502520fa42e681e7159a1c243a9830909b20b145234acd87ca0fa42e681e70252169429891910b721c0c2d1848929862b26b3380b524de292413692cc951b123c00080c9146625866a0895b8002256a478c48f12c223c452ad211103231542ba926f031e4942478c8f10b4a04a41f291910b42086c3848677059a530c524c53107ca599c49fc12924de07049368303016a16e413593590f0523c62d284290a620fa41dd812907ca4644b3380b50b721734124866303ce24fc384859d0daa1b4c26c926f03820a2e3a9830b11e217bc261829702de0a2ca7f90b9221e3d5415683b6927f169429887030b46530c244926f127e4b32216c0010859198e8f88662947703245944a33819236624fcc12b11e62a2a4b0c0c919b110b61f4842d0e211fd60648d9a885b0fa44ee8569151602d40f281e7039e0f7c110821d091e1b5c93496cb0cda2584015842b019235ec5948d9509f615dc21d87e5191e10b496883711a2110b61f48581099a33643fa842d18aa4804688442b885659324f4c0b52955226e0c78f0e912b141497848099eee312a3acc08b03d9187e09d9190826f07842dc93f5026e226c01544438b3609320eec71b239207742218722885b0f7cadb83a904de22521a6ca5528e2298a17ac6b5232506b607f93c28217187c8dc400185ea00044fc810b069a30f40d6434d835a0c4c5f98808835b0c4c9248d49085a3462085c9f902160bd451d8001035a0d3461e831325f22c921a6d6f5027630f418983cb15920fc468696650f8906b652483132da606b467042f5821600041a689f90eb2460c40a8817243a3d4c17a89e89463) (q (ReplayFast.packedGroup 6 0x1854309c027189620244ad8c4d18260dc45ef85430f8e3d4c1b183310c2518560008615004e1b6e14480c90d920a240648c010a16170440c882118aa1f3c5e8854312c62afa30ac0270002185433886db01923d346d18c108db731146d08d408ce3311c6cc86c9146518561b986150ce11b2628592e08c2b0fa438896790cda142430a86db0a161b2230ac3e90c2a1c4236dc3f50f961f3441c92590d2e48443288d988c2b0dc418794ff06462f72284c0c905133d3462240d187963822035c3df027623cc2734059833a4b4492885830c29009e02c800100d6009c14486c301a227dc064969d102a487495396ba81a31b0c06840db962a351a013c06b00b20004144802703c21b4436d815b18c606dc0de8248804f0fa436d815b18c653ec06d80270e2e014c28446db879627dc36d831f01911b6eb698cd885130d540354249843a0f7c3a3406b80b2000403582890db61c2c12487f50f6649245338e1714b11fd636d870b04923524ad08c63031e0d261e195f317b109261a4870b18c6063c4b089d71ea649b412443498e1635245988a910422318c0c78349252a15dc3e38d811ea649b4a318d908db727dc38587f51b36351410896ba851301ac144937900b21b6c3fd837309ee0f9492483e910ee0f0c70b8a5109fe204243bca5f09fe170441087cf06f628c23fdd24909ee0f941f4825f0ff60f0cb6c9091107658ba3fdc9ef14ca21dc2ba921117d621f440b818f1ea61fac90388ad131229723a9cc6101f91b6e36d805900021fec1b983e909ee0f943a98d471b2e0f0c281881187725b648a0475383d61d4c062c3c301891d4e33287531a6616941fc47fb80b20fa412f86db07ca13dc05a87fb1a8e27646cb83c310fa140c841800f0022424466d83b88ff71b6c332805907d2097c4ad8753930234cc215887c8db70164547805912b6298a144c06b000201644fb82890ea50c7e911969c85130324072969d102e3d4ca1d82291986350a062c6c117b20c4cad88b1307e2038c3e287c70f7a3d4c9038a79249e1b9418f81af0c9a0a22035c059000201ac36d80c48e8f5b2c9e346db8db6078463181b70e8e4924a7d8c6300a6056c385821d110a05f23a3cc630db606dc0f094fb00a6056c385821d13be05f236dd4fb18c6014c06d815b07d2009c38b8509a6b227721c5c5310852169436d937086af06dc0de93c4818b000402c806b018a0d5c1c585090e8b0394b4e9761102e063c7a987eb28c616048bf8411145d14263278a9287172a443328d9e86af14c402c85b907d2274c934810d0cda0e2c1ab81e10ad6138c28480e50626246a286c4f311e251fa284c50b0b82205440b81f71ea61fac903947f05962a1a1abc48f07d2274c934948305fe097c1ab80e50a1a14221abd293039e142c2e095e5210e418c40b83571ea61fac903907f05960d044fd93fd14ad0e2e1f4805913a6043493485310b720e2c0f0856b0872138c3a383130a1e19943a28d968e8f14c42dc81e10ad6138c336810d151e2a14a1a8651117622ca1c5c059091e0fa44e992692906097cba2838a8a133e84a7080cb020a012c517438b87d2097c1f19493091e274c934948305fe2a3c3288a45071613dca1a438babca421c831909907520d5caad832b20fd031603583e9018a1c420abc5310b0211ec1c585a2818b14c42dc83e913a649a4086866d02ae03140f0856b0872138c8f7926d2492142230ed1990a02503a284cd870a06134c30e87fa818b055c93483e913a6097c062948324920c4c27b8d870a0641ca062c3e32316087436b96cb2e8603120abd2690cda0fa44e9810d0a6216e40ab81e10ad610e427191ef24da2a0453e84c789fe503c2e0415787d2097c0ab83e32316073c10e86d72d9621f421589f314824ff43f08a4e82af0f8c8c5821d0dae5b2c5408881018b169443f848908564d62035c9f700d61c2c3fa80e51b3627dc1f4831312262c8c48d406b93ee0fa403583fd01ca0c4c3328d9d1b3214244e9406b891e03243fa8a3300d649a433683e913a604344fb83131396273428188b30c9a192c66c87e11a224a6c3e287c70f9607dc7a9874709a2134c0ab85810afe031421f844101c6089c26381970d524d12035c4f71b290166035800100b21b0c1aa46c795fe51c457746c398c6063cb67455d8d6a5842216c3cb0d76486490e926086c7163c10495f485170f2c14543558dee4de206dc15b0756036a145d5f30375036e10e85310b721b4406d85a729f612dc8cd41bba41e0fbc2ae854f1291016602c835505160f2c35a83630376078412797412452086462e961112f225f40c7853286c70dcc62e8afc86ab0f2cb70828b80b2034662c8d4080b3016421696d32ea62b6a02cc0590796494c1454059885a0dcc02c96d315b5016621680d107fa0f2c92989cb139a273c0e986b50da208741d5881106620dfc93c83ef2c22160c36187c50f8e063c0cd819125563d4c1b18229062e0c8466c80e106aa326c6fb87a905020b2402c8720885b08742168f7709222caa216cf7718a63662068c48f01a208742168a3b0923093cba0442d891e0324145d6d11a21034624780c91eee366451b8cd880d701ac00080d10d8e1b7c4e3842d1232318c0c7828b049e1242145c28b13af318c0c78beb12c22c847a9881723f90a2e63185a707d20a2c06dc6d1043a) (ReplayFast.packedGroup 6 0x4e04942457d874e0674a03807d24da04fc0f58d81010e100c30c455fa9160b0c6d2443d8306530a107c6b50d76140c33a8933087a21842a696dc81c71ad40e985b1033a15dc94292d10eaa1d5c394857d041a083c90e8f5316ce157c9cc80e30455186679893a1203110f635d92a10df2160493f885e81c7186421e86a90d5a038c33748818ae23a4a363c6c70e1e22023e5c7cb19c12206363887f8002151c610800119fa35c4b69888089bb13742b546c780021b1c2a38ce115ba2fc476087cb995e08443e546c790fe22141bc86c6910b000467e8d71110351c4692487f90fe22041bc8ac091030b0c1eb83a707365304735857b043a3b04b728b2f15de53149f6807c90ff00046b78cfd18422c346b88bc70d76359443f8d69136a217c499487fadea04d40008bc71aca5d4c5388d6f1ae21aec35a81e107be16e44d589a7058614c41ab887f243a1be41bd866d2b020c1243fc0010fd228bc93784112b363572210c291084121ce1ed945f02765322438d4711849214690e89328d8f1b1c59848318ca22c1a408c1e504321732404c29125d11f2e650934b195d1f067aa81411fed05f610e817c8f6311a42b54747a14a44e238fc5312aea1ec42b541938cea064a36dc3cb28f11b26ae381788d87093c48446ab878a2452202c4f3080915761e7855c807f00fc38f46598b521962338c0ff1919193e2b188428bcf1b5c2f3462f80661f0230ac07d173d09de1a882768c2757849c7455d8d824aba299c56715050a7e03c829e8a13510c95181471e0513c6430921684934d64124442b8252198cb834425853e001a1c5c76f0fe658b21aacc9b03d10b2ea5894d705cd0a2623e82ca83d3078412792290a65056691b870882af10342078212804f49bc663401d851a0baa000c027003a00040ab815905121c2c63181e906aa0e2a090c1212b0d0e2e3858c63031e0e2cb678c071c2e305a1c5c6c30e162fd447a8c3b0a1606841d688f5124a1b4463181b729f6014c20583c105864e3c73595a32b2907a60c78f0f2d9e07a2144c70b18c6063c1aa8288859b4b3c6774289ad9e31320acc70b02b20a22145c50b0341055e0ab870b05160d54631818f0f660b342ae87b318c6063c1e582cc86ab226c63142cd97d62b12145c70b02ae056606481591892142c1e581a18e4a0fba0acc6c90191055e38581571e9a1ecc631818f189a0a2c56041578e1631141e489771b3503160ac89f680b33d4caec401d818a009c00e800100b21b6c7a68157034249245168f77145506860ab924909b216dc0ab83e904b628ac50d864f1c2e288c50e82cd10421f3c0d083ee859b169443888730a6217042dd84ff14422894ad195f92d11068621485b70a620f043848da70cfa5b64512926f09fe0decabd8a1910864e120abc3e904b628a462582cd0342199426c929b186e1f143e381f71ea6055c2d28a290a6249b41b18c2d25861454b6c95e52cf1055e7a98665186e16942db83c10e1219b433e8c3f24da0d8c2818c2d02ae3aaa02cc0590db50d261e4891280b33d3402c924913ce521450d405980b20b320acd6bb019103161aa83731e9a009c00e80010692184c0628c4f02b22042062c0c502b24de2062c6ab084a031455a434993ee19c4332850886470b0c4b242cb89e24dda0f4cac5290a301a00ec0270c2a0c8c0f482cb1e9a0fa4388801d180a385c60a967906f619f45f0885118810cb60de88ac843f0e6c10f83a0803b00741bd832d0a861f3492c85c10b76142c27f83492cce4d74613434998520e2c48b96b4803b16dc29883e11b4e59e4336867d06f6210c327838b293249bc0fc801d06910e2e619885117b50d2605a818f036e06f41a494ab138a0fd43e387cd1ea6481c92c92dd0dca1a342e04349837a06dc05a94ab138a0fd43e587cd1072496434c85bb09fe30a4b5a8c328597009c1658f4d05990b2e0138615064607a47a681a1189616dc2988da72cf219f461f837b17be210c2a187c71ea61fac903836306924b740c7926f186e13d41654349923a247c1f086e517e219441618c3712960c0c215926f030e52aa0f4c3e903d21c42166c809189907a630a8323004e3d3416681e91586521460241e983d2109455a8e17156507a6b3c867d1b4e16dc0f4838b111a2af427f85c1102e3d4c3f5920706c60b2c1a48aba8717369c1f085b703d213642ba9211102e20647a987eb240e31544c483632d960d245e88bfc869316dc2d2961b07150b367a680599896300c560819d0692304c3178c370ca201642a696790cda19f461f84f525060b343f9462f923a10a42d294c518c21fd2191c37306451806285969b16e50c8e1f48711004e1d1c30a887f0646082c31783c925ce20c4300462facc604fc440926d0d924d743174881a31e36848df960915ed0c8e1b892f9064653fa43fc13f02b21aae4088425156a368c55d926d0d552046561883b18291aae2128ab515720f0c36085bb24c21aac40b44258aea484440b8f530fd6481c4c48beb1076063c9378c0c82b359e4336867d02b22b0c620892124222fac3fd8815031e10a40fb8a2f18724f342128c2e82b359e433e83e11b4e05640f48f4f0dae0dc44088abd10a22aba43bc7250a8520462ba9211102e20847a987eb240e1f3c1b189890a865b2c1c58bda8e8f3d343a347fb9e9e1fd607e96788e8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e9c05e802b023a20224b2c9930e462d4c2ba866b17361854360834118c2238427b83e5173a13fca8493fb102e20645049207262e03fc372888f0c922e64923851f01fa259438449938aea4c741a0926f193610243358b9a881315d42d692112b9e205440b881908123d4c62a924f033606443358a2f081614c42ba899318fa2644b9781d303ea01ec0458d4d017a4e9c01580bf10b92bfe12e8af495fb09746934aefa656348a34dcc6f0d363472576c56d26662c12391c5752422205c7a98722959b154c12f8a368e4719ac98a80c88a5b2a641d48a9c881310242968acc86b300045e541dd8f7a1f9c23f81dd0f220afc1c7838d06b2585439141c183824e9a56ec0df285208a256dcb3f19762e2a566c6c104221f9a564c18f18c6578a560c18f18c6183a0ddc3c70d8a06940dd475f8aee1d7caeb4217842e2e2255fcbc10002359a55ecc2300022d22559d5292a3d2abe9048b86951b082c0e88a8c95274b5c6b04a918d8a0e32312c67b0c492a3e2b8819f03dd2a362b892d5033e492a2e1c6630b8600aa364d4ab0d9110ae000842a91d3264c00088e8950f307c0008b44950b000459d4a8394b600045034a79943e00044ff4a779832000459f4a6994d200045054a63a5ae2bd241bc62d106e223a52fc571033e492c9274a5d8416302252bcfdb1ef605348924a55a0ba420419c904e865f0cbc7564a499e5a41d4156904c906320c45874a4787aa308a522ca9f174a2de43dd8b8894831eec5554a3b85f2527251bd4931bb128ce27d87e4946359cc37c4a2b80020c4c5014a2580020c3c1898a009443104450dc7eb240e479250cc6512cd928461f0894a93e7140cb584133826603724f0c14b02a23c024efc14f1f11276e01982ad08be54fc31749d98a1629aa4ebc2d323a9272e0e8857526cd25264a489ca8047463401149cf8372318a4dfc9bf11f127360c48326911b223461049cba2a63da422e9148938f32a4352918c8a5f35d429749c5808e0a324dfc001134d26ee0f296b6927f1034207893e924300046b2465380260c9a083c9211d51008e0118653020d245e48b90b91eaa0ab4887491f84b2422a3e0c91f0f8126260b494808df71bec836498188a6149a033c067198106360c692b292fb29cc0448d5492f35524396497780ba24924b2c58d23cd258e2c693a892c3163c9e742138bd6103c07e821292b714544dd49499292452c22f8f669293115c22c8f6a8393060c0fc81c88f831f047dc49419ade33f4a038d68927b16e4b8b4919a6b2093237dc9191fc903ce37d8b5e81df013402a84c4800703bc00180f2924b00bc047492180d2378248fc91f1e12050c78d491f828e05347c5491d82a6421a48dcee31daa14ec70c4919828e3cc248bc9171e7a0abc868491785560aa47b54213881a084a219c45308650a4e1518292922b081412f490980664eb431748ef8a2e23ba479c005011d23c601d928b083123be28588ee81d7115c24985f701d523be2888a76917723bc33048b394022a5c0438b54913f03040a080e8913715c4b9f488d87920f546b8403f8d4200fa442d61f1749220644083c307962e5a440cb8907a22e9243fcaa90f762e0a297c52f1af2141c6c34809858a37d23e5c50715011d5610b889e8e531eec59c43d3ac022e241e98ba48e0318646b746d99836194461145b18b622512356cbcb0ca22eda30cc6511ab916c63288ccc8a9f11f433a84f50a9d15f60438577262e315430c455fa5ae0f44380454f8b621d2c3f9885f142213321cfc1c32d320e7a1b0c51b090a576c96142cd9566508c56140e3a66e33fa06dc0e301b60b34670857d19410b3607186ad0a9e0b34071855f06c21ab2363c3a7299d1ab668c854f81c6036c2af820b250e1d848df9369021a4aacb5083c103a255c496883a70a9e0b0c36c839a8d53318c67d457d833a36f206dc55f01b6338407193370af31c3c4a240db8af2157c071870f01b615f22e1c2c51bfa0c2206dd33701b515f62be870f1b3d15f668c92091a9115e62af80e30af20d861d383d705860e6c18b82f508420d822bcc37916610fee1fd85788abf038c000855f19fa35a40d5857c8abf157c631818f000215f66de8d708abf00046b793371ae110ae3328d1e81c7038c387887f01c50d361a68a35011629a21a6c087010a31ea160d6851a41038e363871101c6300c68c8ca106ee31a40e986b507fe0f6c2158cef07a24b5c1a682c0885708742af434d9012218213bc18f033e49bc03e40e38d8e1c440f5819d01c625146258d9f06ee324c06d83a707b20874a3a82c3151e36949d980850026522c8c889bf1e45038e363871103d6038c5f88c4d0d76200403e947118260e9c1eb94ce841f53141cd40e38afa09dc0718a4504a65bcc3e540e3928224f433280e3041e3334662942f19a509de2be82770b860d3435d880100fa0f6c129949303d610ac0e1804b008a4d4a215c25328ea163c215840b0a89170e10e83d90abf0e9c201c4030abd09de2be8277033a0ffc1bb840320da406492a907d0622170a13bc19d07b20e9c35d880100fa07ac201948b203209dc0e194c3289a012c2d29591065515f6670857d15225c2c6a486c1100201f412989e10cdf0f6ca3a858f085515f60ce86651b22220403e857d1a92493c93687651b02593498b8c550aee021c28a84110c33) (ReplayFast.packedGroup 6 0x214ab641af86da06bc118838d05d6318c0c78bea871b1c2c1c68c6324224c4c40b438da65618d2118c1af06da00041c683a90b7615b41188b0a871b205490e8a63117107069e58d1e835f06bc1b680010382349c1c684f71a420bac1b884ff0002484440b87eb0d3649b45f58d1f031e194423e958d145d0e360009211102a4874694958b0d6a24cc9cc8d210cda04ec1b8869b18de561cb2d8a5a85d7000457741c1835e2a1c1b6800105d64c2c6b983e509ee20446b384ff265635ac0e08a732cb60dc464241c186e204a44d78c850382594c6aa42eb8422484440b9207102a1ef4543836d010a1b04ae786e501be19241c68317071e0ae41a182ea871b000439185750776063c9378c9b06e210220eec0ff075506be000836d161e2bd43608211114e228c19885ad035e2a4458884f7161213fc2e08815102e20643de8f53240e08a411392350dca00dc0c7864d0c9649bc585852b0ada4fbc0cc86a70902077435b91c90f2254dc1c6835b071d2a465878831160e2f8c37243a98b760ea2543c00106da151a52fc00119a119be129866e82b30a5c1798158947749a451d96e8946713d467149f5927e52d24d5c93f296d256e09f895a9327021406d489f805e227a4b2c0852add257603e8a8692770214964464f8ace193a1dec08507790efe04283be877302141dc46cd8d9a1a921d7c113075d1f962bb87e4867b14dc19e485b827602d49e247c7927e380c99443b1821a04ec1d843b381be5152035c9fb13fa1ad403585c1102a4874499939913ea19b44ae406b89de13fc03589f4876327cc56c43ab92fe0bb2042c08507560ec41d98b70824f121428d81272586086c10c8cb700550ec604283b100021f1a404c56d0aea2a9a1d5c37310b620240008085075624ec4b0ca9d18a62e5a49dc809000202141d983ab076222041f787c5243a4b5c5ba48fb8e162e9247cd30911731c2c588485b8e160212415c5730f2d202604283b10f8f0ecc2a3452d8d8a14b21d4d4e307511e5e9b192d68f1f23ec00089aa8eb3286c40b475596960004612474f80022e5a3a5c84d1276215a339c001179917ee6108001168d157e2c792c08a9735cc0008bce8a5b13bc42d4483825a561a211c20b2422205c7a992d5265e063c93780c8810b0db404243bba6224c82042c0850e210ea658385fb160906be96b885f240e59b41e88211255a2a44319886524b23d4c530855f26161b042d692972a1608a411391830a9613fc0618037035e1d2c3a7848286b35d4c53a40858a5a0ea41ac808487530214000852d07762e4c1d48b708777108c1bf852d010a0fa41dd867300022d741878755168d19ce0008b4704f6076c1e286c10002516465d8dab06261dbc15c8a13240e51945db80ff169a0b9a211c4230a5a021400083731551108e1bf852d010a0fa41dd86c100020dc45ae85430f8e1f249038c5528ca2edc3398bc50dca19242b8800111f623e40f583e903a65cb40fa8a1300f2022c07f8bad0a3e13044b0842307ca2b32339d26f24da063c3ac8bac8a5b0dcc04283e90ce60eec3c7837f0f2e00042964797acc6000459b4673810a1e3c33983a90f2e2022339c08500021e3c3398b492cc62aaa339c3a90ce620260008b3b2cc62a72339cda3000220ec339966715451e3e1b9808507d21e3c40483ba8f4f1e9c551480986fe00041b894ff0a5a1f9e2ba88b88f2f20ec00089c313c91e3e1d48085000213dc3c78b8f09fe170441087cf0a860dc45a8478f810a13dc339c001078620ec552834189fe068218ed033223a14ec896425d8ada549a042c3730e1a0212118c5c10a1653ca042c2311ade02146108b0d174230ac6b4825d18420f3c65d878f0ede063c903926f28ca3572042c231010a097612e8d24810b0dfc1188b0d06e2320c0e989a717420eec108831d068229c412f808514be4c7c6b4818f274e21f21a0c31d17422c340e989ab07ca204409481c12e6e35a20e0c531017a07042e1431d961a320c0e98d530aee13dc5198d6484630c741a08b0f153e2adc57f820b03b632ec1e7876f046248b4903818f161651949378b0686830c741a08ba3157a4b9c1e78afc86830c741b88673167a180c1a04673863a0dc41a085752642205c9038f530d82493c39186e5031e49bc30186d8863b0c743398afe8997144427f84cb160919ce18e8afd063a0dc41a0c25d171248445778beb0d36205c0c7926d145e347c208850b0ca2286a18ec809153e2c3c1b88acb06fe0eec4b28b0b13260d04630831c8bf751042de89f109fe132e9478b08863b15b43358b070a562a7c10886c11146229c2d684f7161213fca848815102e206440d87bd0fce3d4c903883908fe120491a86e50bf61a9c57684cb0d3218a441587972a6e0e341c7831d06b607740d4822689971f9c240847f0f7a0f94336867309961c2441585a10f2e1734a9b81cf071a0e3c1ad880495db1924452868f06221a144f880ff0a3e491c07e916e932708445658b050a2216ec316881710323d4c9039317246a13dc5768b0892cb084458786c1263a49bc62b8831160e162c372866b109a215c2a58573258a49645828b092882495c4f8480986fe0eec1b889650aea0dfc1dd89af135a32145d18beb03a60844908818f033e205c40c8d6b1ea631542988c5704525cbc0fa80df14e6022c1a08d551936)) (q (ReplayFast.packedGroup 6 0x16ec288862d2be109460ab806b000209444d8947106e62552128c06b03c2093c91481570b7200041bd837309161264248858f0b36167c10c8e07256607a412894710632321c2bdc56b07263d2486590ab054e3cea24ccd0125ae1ad41e886c510ca428492c8cf5093233e4268c12b1961126673284ff08fa542467b926d19f5122e000920c87633d84a2041af83c206ba175c68122450946334805129cd06be12294e90c85055e1bc806b80d615d4b6f815680d70944035800113e206bc17584d902ae097c2dc83b1043a49a494989d30e1619b42b1810d161e510428b80630cca20545858b0703ee169410785a3161211ec26843b180022bd4108844106325aec5858b070e1616941dc94c520f90ea628985011a3a16fc69042eb82ae5214128800100d6097c4f88b112882205490e8a6326de043409d89f31611055e0d7806b04a2097c000815705d6274c93483a9021a4a4c2b4866d149a2b94908881918aa5cbc633881503ee255427b887d19f25b64b8a938d19e90ea60008ae503a650cc67d42eb80d616b20abc1af00d60004128825f149a2b9490888151a0218d49b7810d027627cc67c406b8e1a1c3c03585752422206462a920102ae0bac03581af2422346c40a921d128a08741ed83a717de0b0c35c8da512665c448c8415780d6484440c8c550aea4804175806b2422206462a83a9035e5cbc0ab837718d9055e10e83db00d6484440a921d04a206bc35d86b50df219b41d8813b28be4e2c47b81572966162c2ce848b090a15ecb6593590a4e297c726842729350ec69088815243a4cac03e86bb043a0f6c4998c9d074e0b0ca6093b318ad0ea60359211103231542ba9201043a0f6c0359211102a487412881af14b21aec51e83a705863694499919102762942175c06b035e0bac908881918aa15d4900857519e21e5c68d42eb80d6484440c8c550aea48041d4806b035e0bac35d83db075201ac908881918aa205490e88170aea09440d783b10776145c49981d30d6a33ac94281ef0df204ec67380790cda52ccaef96272dfa2b521d8c3db07521aec03592111032315440a921d0aea09440d7818f033e01f435a87972e5e1be44a7895118ca19b433a8ceb193204ec8c8830b061252cc14a82c5005622b4a9a85270b1656d21d4c06b2422206462a857504a206bc9009211102e481c2ba8a4b0776519413b8a4e85d715d46798803077609dc684406b8e1a01aa107c5310f4501ae387806b04a227ec59982eb035e510440a921d128a0f6410e83a70586512c6d286b9232224cc09d8b2680d70ea4035806300fa0bac1ec81af2882199440a83b116422b842d283a70586083a1d8c66507b21b1c56b83b10b4a4644a61406b84a227f435d82eb07b227ac2bd806a875306bc5798af10d7606bc12889ed05d60f6410e9441102a2b4490e83a7058624cc6d2861f15d50e369eb8a1885d71c34175849916060ea41ed825113de510440b92071ea6205490e81af071a2c042d38c632986063c0f2864b044d0e36450889d0d7628644998af9071a49bc1b1964d02761c5c02989188c9708242c08583049a534c09d8afa85d712641d48211035e192cb5d886b0b4a49b41758573103a0eea325c3a904a2211224cc3a900fa15b424c8b0328461c3c5804499875211060d588ae87531c3412881af13da2b8c1b48af284a31264a42825109ee192c00088a71146094424c81af09b22c241d4870b161e13fc326821d24d219b4b4d85c1102a205c0fb8f53240e1a6c5838831152251545b9928314361ba435f86bd25ba00ec07085f5088210fc4e8469b8a6216e424785a50b4611ec75a94f28c9b192c00082510e162c3c57a849906322c2409f84ff0b82205440b87bd1ea6481c2f043a98932192c12880010c1e2c2c2b6870b161e1abc8da83a8893309443258001035e126427b8cf8893306bc325800104a21934934866d0e1633fc57292110d3633dc328850b07c6205c3f5881503ee1434111847d2506043467a8499087252749c58411293605bc238469b835e192c00082510c9a49a433683e3043a13642dc869b13f233e234dc00115ca484440a81f70d3633ec29885a50b4611ec75a926d19e91a6e000932b15c9193632585ad800206bc572864d000233941089211102e3d4c2d6464d800233949088817240e3d4c67f924f28ca1c8c0c7926f19ed192e38682508c6b00045728d01261633922d6c64b044d0e36a388afa84a30e342ba8251035e484440c8c550b5a48040949211102a48740d780010d6a4c2c67283df0c6a102467f464b8002063c0cf86a88c6b00045da93988b5b00049008d00899716a4545856125850e3612881af00022b94588947115ea27742b4838d08135b4c2a343ab89fe170440a8817243a3d4c96e8932871b000458786bb1522132c54585c11612214440a42518e1e094cb7982512422206462a857504a606bc90083ab19e6259c1c643aba422206462a85752402205490e930b0d6a33c49cc866d0cea21cc675438d8cde51b403e425184a65bcc12981af07b604a491e87c709de09445998b0315e623041c64251835e0eaca388b0111421aec337825100f90eae35a8253247a0f6c09487c709de2264571866f07a21b14a76807c871b504c337807c85d72b9c58b947115ed06be17581af2da62a1a175c1af150e1f841b687108463) (q (ReplayFast.packedGroup 6 0x7bc03c808b02ea31e425682308763055c93683a9162e15cc1d5c93107750d6600e8c1707522b12166c15706b24c241d5933714ca261cb5a82cc87570d6498483ab286e2c021d5d33706b30b040ab85a5003a0d6450e8c15121603fc35d83ab2d6a302c2dd8815102e4874903966d0c9257044998c0e8757007455a9211102a487435d89330d6a28c4607435986f20d621d4c57504ee0eea1acc157003a49bc936818f077615cc2ba8ab885830b04659815705820d6400e8945075248245b143a9891e5d54937842324da063c2e84359803a2fd2160c2c102ae0d6494c8375831e36f21acc20b18a24c24166d5231a590b0600e8be705820074a388b628583055cbaa926f031e0b04984848f08462b4a160c01d17ce00749278f53102e4844558422585da0ba414184b8830306640c042138a2e0c44044862d091653e423241cba612360a0d7c81918aa205c7a98815237e082c0cf81d126d25b6cb7d415782ae01f477683790e1a01f40ab836d2942525c579415b8b7630ba0abc70f0e1a0db403e83790ada00740ab932b0599055e00e88bf180e524462741318bb2084a04ec139013902f67b1869480d70dd408d401d803a056c09f806b03c2055c2dc8131017a1c2c4e992691d720434336843923de138c93680010a2e510440a81f709a6359c3328d58826302f427b800102ae056c05e870b026203243328d6a826300741f1821d0002055c0ad813f13a6043428b94410a8e0b0c4a5881503ee01ac0e592690cda1c2c0f085b90262134c21c96690ad504c600083b0817b1264098801d817a00740ab80011a521c2c00e8157000202f4694806b035e348c1b984d902b6349c1dc842b24da25ac4b785b903c23ae419682c10a620ea411242c1841e113498142258b4a04fc29283f9210d06be00e8157017a0004694870b0002055c00e8d2700c618d4672415b817a00740ab806b000208940d7821d058253ec631815b0e16014c0db89b1088229d2160c06b02ae007405e8225035e07842dc80010932290c4e992691d72043433684e30872131c536422580d602f40ab8001044a0b0438583588583089405e801d02ae00043858d28844b01ac05e801d02ae00040d784991486274c4fb8a7300c629340e5c08512e506be0008a5b1bde34a2098c15700021022093c1ab279502f60ab8001024e102405e41278dee126205ec01d02ae000437b8499017a06bc69194fb18c610440c781271a3a49b49aa8d1e824f00740ab80010dee12640d78d2318c6063ca7d841100d606f40db8127017a209428988171032480c98b8d1f0a8e12142b9851312d625bc09881c118de027401582c5043603e406e409d889a02720e0c089130506be09380bd00d6078400e81570002460c40a8817243a3d4c0e0863519ca06ac09d942f1a3e06bc96341c1817a460c40b8f53102a4874093813f003a055c00086f7093201ac0f08d1d0a2604ec31a8ce50356405c9e585470822347c32f85a92c86037c11281af8412160c12683c11cf1049e05e801d02ae000437b84991a4214042e08815102e07dc90e87eb024e348ca7d84112b36347c93681ae824f00740ab80011a42049c67281ab075506be4978d1c824f02f428085c1103620e440a801d02ae000437b849900d60784042968513e6599408683c1049a4c642a386490cbe1a5c68f81431c0902f600e8157000225ac37b849912de01ac0f08a5b024e093c9148c63036e06f4361849106ae00ac959859f017a3484226957f035d02f612781e124521ad44b5896f0d860f0463181b7037a00ac29880bd0dee34742b984f92d0a487a093c06b024e2f1c093815700d600040e089f714da5bd40868cde8383049cba9806a824f01ac31a801d02ae0784000896f1506348c672824f035612442c7859b0b4208640f481cb0582134409381c11a390b0635a856d1a4216b468e96f11a3e4f2440a81bf243a0f0416086fe8b5b53dc40a81f7243a24ba220c1e1049e1bf21d8ccf900c6359a128c50b09fe2664b5a8d58839b145c4ec401d84a208440e686350b5a1c2c2f0801d031e0ec21c7c817288100762d6863504220dfc0ab806b03c200041dc85e12d76110406292992aa652e467b8d5f0d820c64a2085170a8e205440b91310f7a3d4c194838f0452175caad837b274e0ae406f801c8883055c31a85ad0bc20dfc1dc806b03c216e400084410a2e0dec63383111d5253343d8910c8bc3055c108806b03c200045268a7308820314936955314d6572453645ad8c6a08440ab80012c8a170440b8f530e164ad400081572c8a170440b92071ea620543de806b0b5a0dec10896bb000259142e088171ea6089c1bf83b910324c5c90385e10c9a48d46aa8d5f190a15cc434862d12fa532a326d26f145e33dc29391e30672433a2f0c5c1102e3d4c108822710324c5c903800104ba03140d58cff19ea319c91a862d01124f9a2d6c001149a29cc18c85e0839b09441088157000218d424c869b039a318c936818f0b5a089a0e6c21100020734062856d0356193234dc0012c8a170440b8f530d365774631469b8422000412e864d08820312326c7971a01192ea388a748b5b1d847a9921d102e16b4b4e8a928c8716e4738885b22d209342cd80bc8c6b0dcc035461f90aa0bb20e6c227039a03122d6d2d714e912660ab871084a301ac6f782508917) (ReplayFast.packedGroup 6 0x63c27b8b6d0cda5c9c9d3926f16d2088c5b542538e1a2dd41bb8579166e094c65181a08af30684116866e851f06841bb85790eba0a3a2bcc1a10c6a2cdc386974c8343068438681a10af22dc45ba93bb10ca4964354921115311aa61bc81a196e20ddc0d086a909fe2db2354c50b0a222dac62f8b688d4f0ddc27f850b0a222db45b5928f16d11a6e2a3837129fd06860d085468c6b37bc1bbcb7114060ddc59b8635046a2dd231ac377166e2dc431a870d196a151c5b28a2b0d550dde31a837709ee2dd21bbc63502762dc450186a70a8e51ac54c869b10323154b978377076d1a9e31a813b07d21a6c40a921d25ae220c5b2469b96e218d4501969d104a2daca178b688d074e5c1a3466f8e1a0a3a31ac6350a8e50045018b6d16e2140431a85470d6a19d42e08815243a4e642bc46538d764392326c72507e518d65018b6d16e214043928a2b07e918861f18a3a89cb1394296425184a2178427a8921177d17866ae8001176d094627f82510a1617460008bb28b9f007447045ad92aa000446845a1925a0004463458381ee12243d2457d97ae000459a455d85d6447c893868322510bae175868d0d0e44aa175c2eb224114b66fc868b0d2245d2272c6890d2645ca271c07902b5131e2ba8573154112fe65293bd15c112e62bb95828933142c5c644418cda0bd2215c5070c5a1f7a211c12d13d1048609080b50a3a1392098c5ed026110864ad88ef0f9629ea204cb87003a3462201ca0d003a2a021fcc1a3032a1c6a1eec6510b9e538a1edc68d221d0f6638680da87772f3443f8b9286db1b5c00483a082671c3c09941578ca65292099c70d02ae0eec1b6813301b50f5e2858b5687770db420483bb07ae1c34129837907b22a6c46a88d1170e0f4435a83db146e04a47018b830aea14b21ecc3790e1a0f7436083d9100201f43dd89030cdd0f665568dcb26950f5e1bc84090e1a0f741eb83d908062e0a1ecc3d707b2502c1fc440986da055c46e88d917262e541dd8b7706f22a743868b972cae2cec1ed8253025219bc3e3807d09de497a201c7bb17990eee38783bb02ae10241b6840306ee04cc6348c750f6a1c3464a440986da055c1dd840306ee07ac5008b4f16a22d7c5ae86c10aea45f4335880110322d5c03e8c5524da22cc9bd440388060de40998377159d100e1bc8377152d0eee38783ba87f7007406d43d7955a2a541eb8a9a87f32abc5a543d98e522d2a1ebc6b50ab90eee1eb836d0e1a0eec06d43d78776055c5c9836d0e1a0de45c18dd117990eee0ab836d07fe1c34099837907760f641eb43dd979e29045c243d986f20f641e883fa87b3596c55643d7942e28143dd89e487772a74b2d8a068763167c2c784bf05be12f2166ca49059a3ca4157905682af1c3c0ab43a986a2315a1d3d66906120c0c3108842871f12b4458438d977619445e7425580360caa0abc15707b208741d3836d0805055e38683a70586055c12a836d01b509565a383d707360c5c5e6838d1795055e1d383d705860e6ca60838f02ae09541bc94c4871f1c341bc838f179e2d24b2b8aaa871f0de41d383d705860e6c18b870d07521aec1c78a950aea074c35a9321102a4aac90e836508421be21c7c3a707ae0e3a1d4c3a707ae0b0c1cd836d29822ab45c39407298a01f21c7c2c307360c5c1c6c1db07aa4a04944436b89e62f0a1acc2a51e550b3652482ab05523cca160c4ff0a2e283a13bd4c5126a530a12ac3d7218a56941a28c56836315d40e8876d2421056e2ba81d12ce24842098c0b5025a04c2099c70d013b027400e815b026630546a586e31a6904ce0ad809d06da04cc0ab801d04ee303460b87450d761944aa08a1d0dca303c12a885724b206c42dd8c0a84ef4cdc69b82318a1619442e088171ea6084c997413384ee082c09993bd0761084e0c78a21145d0706285838c82b702740ad81c12612364c0e5ccbb237e20548fe41c182b60074627809d1872142ca85415b813a056c98481cb03820dcc6d192091a11072e301815a8383368c590415b8422027400e815b2d760da461d415b813a00741b681cb27fe056c0e08211003a51c461d8a2d2b9219ac6218573036230c20e5c01d17fa298460341c184aa288c5308a2c82b700746d18aba813b1c340e5809d0462056c11a8d4a82b7072c04e823102ae49b410593371a5e51041ee81db102e59f47a98d3f06c6083a099d33719e5027600e81cb182a056c5fb823102ae2f9c109809d0e1a305a04ec32d2882206498b88171ea6145c00e890d12161aec936964d24de0d8c6058411031e06dc2b981c1044e08ac5ea858101be534c6078485013a00ac16281328427007455a819d24da593420883a8839708c40ab838f1ea624c4927415b82ae5d541608231003a056c5808c150aea48440e8881926ce4c5c08681131a7a12148d1836b1a5a084c63b415b858208c40ab801d0e1a49bc936964d031e10440ad81cb2612209428982cd1665056e5618c2f06b2056a160c1572eaa1c3400e8231091e055c937926d2c9a063c20882c10752108c1d8d33716050ea655a8c0b22fa0d6628b82cd8afa2062160c157003a0eac1d4924f0ae61d8455c8e1d162d08c6386823084ef007455a948517ed08c61bc82cd0582055c1ac820b0762299c58180ff0aea074490893bd26ce2064679810d18aa49b4b2682771a5e)))) (q (q (ReplayFast.packedGroup 6 0x1a8c0d047cbae3a06823e3d5ff034119c633881a08f634bf40d047a9a78606823d2d69f03411e8eaa881a08aa7154c0d04791a91206823c7d4bf03411d76a2381a08e9358340d046998d3206821c4c38903411d1ea2281a08e8b39ac0d04741a34206822e7c5cf0341195e32b81a08cab19540d042dd85ba068216fc2df034109f613e81a085030a040d042e185c2068216dc2db03410eb61d681a085a30b440d042d585aa068216cc2d90341040608081a085af0b5c0d042d385a60682167c2cf03410b1e16381a0858b0b140d040f981f2068213dc27b03410b9e17381a08cbb19740d0465b8cb6068213fc27f03410a0e14181a085c70b8c0d040f581ea068207dc0fb03410b2616481a08e5331ac0d0465f8cbe0682364c6c9034103fe07f81a0844b08940d04723ada60682390c3cb291d1c6e529802a8e030c645c945298a522e0a124ca39003a280200bc0170491089600b82248dff005caa74355802e0d520acc01702b1077600b81dc8d93005c36445c3802e170a37ec017138d008e00b802286c3005c1b046f9802e24f2363c01712311b0e00b874683d3005c0f44137802e04da1abc01706ad1af600b91688d53005c4bf46a7802e5be2351c01712bd05f600b817c8d37005c9ac4533802e14ca309c0170c25154e00b85528d33005c8b2466f802e4e6a004c017001118d600b94ac8bdf005c65445ed802e4aca2f5c0172599178e00b92368bb3005c41745cf802e46322d8c0170bdd00ae00b802a8b5b2df400e8bfc86db005c1b6418d802e080c0c642ed85da0682161c2c3034115e619880da8a8f306c0008b40826716c4356813300021c0225fd6251aa613ec6b24483802e15ac49e823d236110feb22968d14e1103e1f0840d86421c42205ceaf1d7638521ffc3ff06f90fe61788170877b04cc38783bc877f50d41df84ff0a062a021dfd43514fa145c6c3435f9936216a137c26f06420d7c1fc89ad12aa0de4470801d121e4cdc90489b1196a25aa137c32106be0de41fc89ad12aa09b4135826f133213fc2e7890f03b6102c47092eb021a48244b583e1073657f41df440b86420d7c1bc83f9135a173c48789b1266e23821fcc35f06420de41fc899f08161c2c4d8440b91c215b400e94d5121d0fe6190835f11c20de400e890f0e160fe46dc89b087f34cc463143dd84124d2a1dbc00111b10d9e8c1927b11350d7e1bc8367000223641ee88890aea4c849248815104221b48df87cf07de0f04331835f021a04a41db88c3041256aa1eec00104da09bc1ee88c30bce5d4cb7a8bc71202043447682c112f50f760008e110792076c4808f4104120ede136826f14210d9e1ee837f076e0c84137836707f20ee41f2923287f30c841db871087bb0de43ec83dc876f0edc385800106f2240470888c2876f0004136826f076e236410e8dc8876f1c2c62c83b687bb000446143b7800224021bcc321137d0ddeab981a085cb0b940d04367864216b21afc26d04d648ec096830282ab044c0aa955c851f23d40d04285850a57ea098c58d293d02d6abc86a30de9025667e802980022e0a012d34b0412470a00fcb7710562dea00bc321003e02d4012851b0bda005c0148094804b1e3c0128131000223ac38580010a161b7c4cd9509102a487400f89030a16000405a8017081e00a42f6840d26be108c47384ed0cda1d2446281a12da65ae446e4131804a1e3c4cb88e50a160074488870b11250256211893e804b1c44098801f86420a3c00f88a90002222a00fc32106ee0d7c1bc818f076e37cc46a8029003e005c01280950ae22394147878f04be0d9c40c8c5507ba23140e8965d06e223221eec0170bda314c43e8902876f102c5174379831e102c0008e5a86ef21bc000887a86cf45f43c7435f86421e3c2ba91c128810a3e147832182660682147c28f000221bc924878e851f0a3c19089af11ca17ac2f685d90f1e00744889209041625bc62887f513650a3e190840b0bda17641af887b11ca25644d7975d13461e3c2b6801d1222486c4d985e3051d0d7e190800111fe23540148001003e005c012840b2eba02542f685d90f1e460c1af8815118a4b7c4ba89030ff62372190c40b29f61e3c1b38377000224444d1870b06410dde1b3878f0dbe21bc47288c513360f2466a43678f1e1b7c05a9419003a240c4cd856d0f2e2f1c46e435f803a5064b864321a83a26ca174c2e903410a4e85b90c3066e408a147c7fb12dd042616c810884cf0f24b3a426384c6099c1af428580b60654018852b03a60fe439087410f12016c955811b050a20141b3843f05250a163d487890d661adc190829306bd094e0e9941e83eb15b41ee41f18cda120a0d0c1f1050a094c0d041f1834200042a3837903ea068400085470e1e2514386801d03e10276386870f01390a160d08001128d094e0fa80da83e307c41298bf5041612fa129d337290a2ac20faca87034107c600e8be5266e32920d0c1a104a6151c71a82530a8e0a3c54c81a107820ddc46688cb07960f0c0e98b7516ca1b5c094821d0e124e2c8c88b710cda079c2ba86a70b7a5a6c40c8c5503ea01e438583bf0742184c17981f106e21fec34d83b7050a3ce434c41f184a6151c0d083c316ca0f2c5ba86d7119a0f041bb812923224e2c0f3870b077e184c1478a9903a62dc42ba87090d4e16f440c8c5503e2) (ReplayFast.packedGroup 6 0x4c404a83c903b61c2c5e58f4104ce1abc5e2853107de1f148df95fb021a1f2462a8209010a13642db826f0b4a49bc936964d041e168c0c78bad00a62efc25484a114de044c5548a13036e1b246d9817482630f240ed870b07de1f3492c8f4104120004b31943f0b82070412881310f4d0946042943f0ae60fa41dc84d90002510428584ff04a2121c1078ba684a300041f48cb5141e49b412841c187920fbc3e2943f0ae61f3492c85c1244a46fcafd810d00022eac28584ff07fa468c5de41a380022ab20becac70ce5038e35a8ade812b038c042809501c602141ec8b8281c702140be8321034634040e0801d0aba038ca508cfa8347070400e855d04160c840d1817d010a0f341de8cfa879b0704042856d003a15740ed820b02fa0c844a9895703461c2c67f918326ce205c7a99207265e08a465a81a9033233e427f8be9075d038e07181c1003a15741058321034605f404283bd877a089c7a988170b8232d427f8cf8877b063c19080850e1605f467f926f19ee142c1bad6ab0427142c328821281c7070400e855d064205f40428d0101c60ef41ba8c62877b05f4190808519f634040e0856d003a53542ae40e3810a05f41908d0103820074071855c838302140be832116f1068e0be83bd010a07040d183cd1a024c245bc43cd8e16073a1b2c5752635073e1de83b8838315741de817d010a00745bc41a3810a05f41de8ce482fb000404283cd045a05f45c281a308fe2dec0e7840924da07045be41cf8002021423f8b7b079a08b40d181cf24da16b20e7c08500020f341f4817d077213dc5bf83e327ba19b40e796f5021a14320e7c3cd07d205f41dc808500022e141f193dd0cda13dc5bf82c30bce0c5c43a865109fe2a6c4ee9211039e51543008815102e49243f892ab143637c41b2447f810a00041e6822d02fa068c1f483b9043a16e42dd881503ee11fc5c384d907c64f7433684cd16fa088c27b8b7e899b14c42d2820f0b46570c5bf447f810a00040be8b850a2215cc35d8a3e87e30c4c952882482fb0f34116808504de0fc40d185a718c653ec029847f03c206dc0be447f810a0f341f4879303ca27721f8c3cd010a00045bb870b18b210221e6c08500020fa42ae83cd16ee0ee4a05870b170d0f36042800108fe2e1c2ae8555079a0fc41d68b850d761d2c37292610d0a383223fc0850002157465a8b7f09fe58142e04383a3062e020d1c55d0346007404283bd16f202141c1840907d21c2c1dc4383810a00745bb8ae91701068e2ae801d010a160c2b68321075a2de45c281a32daa10220d1c01d010a0eb45c288cf11a60c842b6821d04de0f8c36b93dd0cda16c4b7b8a9b2422074c3b98815102e206403c92ab03ee481c62a84f70aa604a4161881124a22dfc27788030bce068c0ca8291062e0cac1b2869d0ab21adc3ed84cd00b615fc240847f07064d122d8c085003a2de49248a048b0700740428b808abb02141908bf900022ce2262c25920a912f65bb800119c912266d48f8f02823efa200cd2500022e4a185c11d106104c609884c6844b0c2c11280f707ca04a48c8867904d209fc13d85e30fb20c9c3a9422581ee1c2c07b83e5025219e413485b9044a250c35483030a6a210a112c0ff01ee0f94094830b0cf237bc134879105d20b141be8281044a1b1c630858f0b3e5bacb99840124de4782200c0f707ca04a413480ef097a13140b68634861703dc33c808501ee0f940948def04d203fc16782dd060620c4185858f0b3e03bc262869b0bb252bc334430b825209a42dc85cd0d8e158c13e884283d326ec2f641ad8b7648445509321026349b440440f786420c2c38880f700aa53ec026894d00a2004c2d4826903d206b404286f107f6130426284ef08f610042ae8131155209f4244413187f604c2200c40117422e745cc888521d254220d6c71101ee01540d6413182620fd22aec30f0aba09f45ae455d80aa01344a6855d0b520c3c32f827d098a2d843d2847b1cca2d422aecb9d061e09f45ac4489890e2efc5d68b5d034220da243c487177e13ec5d644878a2213fc5d4430b8e2203dc02a867083432f3433a8bbe81ef1c4407b851f0b5209a42dc865f0f8e06842c18597090e1a6c996867f09c903de18582690b52197c07f87c701ee1314260896308f6167c24486f5075a0fec2d8826909de04a41fd869b0d8e09141e0824f07de1f143e6921d24b215745c98bcd13922efa2d8cb8917422e947328b9c8abb131c2de4131898e488207bc5a9010a1bd498c813112c605840b680f70a5b1a6c12244018c2a00746b4430b861603dc08e821b058a5922185d1e1061649bc2d2860b2af6006c13d837b29850c2e134869b23c21c4493785a50a62182c2dc86a7005608640db81870cbe1f1c366866f1d7216c4200862306161284272c55d09ca1a3c296430b8e220a3c07f865f0b4a130c277812906160f041fd8a450776131caf5466f8bba121c337483181ee086cb24482f800200746b7482b86a20d0c64d46e79e6a3e94158909f212a1c64833407180e200aa0d0c6e703410ec61d881a0903b51ec0d0461f8c3e06821c7c38f034107760ee81a08b87170c0d046fd8dfa0682402d5f703410c8e19181a0900757f40d04801ae0606823f0d5a903410b2e16581a08fbf25940d046a98d5206820d6c1ad03411f665f781a08d47)) (q (ReplayFast.packedGroup 6 0x784000824f09a22e0c2dd8b7a803f1564000855d170e160c5028b830cea0fa425e800125ae219492c86c504de13fc202950916fa2e04b5a801e8b0700041f48559097a0f0c4898b828abb15640008def140a2e0c1f489c30979156600080952dea5d4c1ef8bc7021a28145bf8b830c3639145c34555978a318c5e545418ae62252143c28705c514fe09294ae87ff02141ff44b9815a572a129c57104a508360e984b8830308340c0452f86421d1a037c26b00dd13ee32d86fc898b13ec3f244a99a9e00045d4401580220054009868285c304041704489895212247c181511fc512260a596c085c309f41764173811205ca0a4c64b141105160a48007028a122478c414982920b8225bc65f098112c600e8b5280df032c037802a894700241d144899b52278221fca71003a282220dc001238d0fae33e93dc877b082c9de809487733b94773856a872f03fc3f0438597963ddc5e640b988a602e21b7d0d908ba3d120fcc1f90c210cce14d881304060df20a2c14b028a3c1a0a4c14909110b867c7815313bd0a4e14982e1205e0cd481a42e1866637fa16ed3ad22ed0b5e52a8ddf2041083e59a813116a5062699f927b04a503c601d832123f214ec3ee873d01e200b600080c91ad1005e016865f0642083c190802d0cbe197400b818906dd0ace2da95ac8313021413785b701fa19e42f1853507b20ee41cb875280af0dec0e34017802e00b432e865f010a09bc19083b906de136435287f4802f005c016865d0cbe0b5c190836f07720e641c88397010a09bc2db96790fea14d425b964d07d5005e190802d010a09bc32e836f0b6e123c00b82d705ba0b8404a83850e0603f433c867d0ea614d419e84b707b2015c297837f0779015e17f88432c920acc14a805708f200ac0c4878287b312c425143bd9f2a221c1ec83bd0bf245dc3bb91df08360ce47ed880f21f9106e8168f99018618c21eccfad216a40a486d90df21aa030c40785f523be21221ded1710672411a19ec085072e062c193402d86420dbc016843f067a005c16e809506420f641de84c5040241521dec2dd002e10fc016809507b2106c10083bc8837025416e8017087e00b404286f107b2556c16b826f06420ee40e387f51422163c3ad402d805a0e163788321041f0dbcb3c83b8805b1bc4ab1843f067a005c16b82dd05c202141378095064219b431c94fd0be2181c107810d05fe0c042aa84db2906059c2a9811f024a0594229867f027e0e14a4d85b708ea1c0c1ff84390ac2335c0f586c3031e0ee42708009005a156420d833522ee1dfc3c087310f86024c7bf85411ea1106e1858f2901261cb43ea841b215e435c38c8faa8837025420d95090ada205429f81f70d5e134c55f45598ab245dc7d490ab21963cec6f890c68ab31dfc39880931e5d083e37894fd0c0e558c19e82d705c20c84107867d0a42148c38383030ab205c423a839306f609622acc0af2a71155672e8526887f021421f83290de2556a2a9c88702ca204a21fc33d05ae021419083ad072e0e441cc955b087e096410096690656006c2a94385860a0e14a7e443f875a556c1cc8391072e0cf400b82d705ba02141909669104e0cac00d843f0aa7558c1bd8323053218e4a7e83030c0e28bc27085b72aed10feaad808506560084413966907220e5c21f836f27ba32d4a7e86410a421b542d5443f812a131480d833921390f661ec90df21920cdc81443d9887e44fc1999048877b41fc19a909c867b1bc416b8321067a0f641dc83df07790f6610e83b8867b1bc42dc808506420ee41ef955b065620445e383d9067914be37881ce895341cc7d081431fcd0eee20080950776000458687b51ae10eee04283ba88ff31645e6443f866a0ce481c433daac60cf21ecc3b907be5bdc9398bc70a46245445d863927ba0dba1e6c5992cd20e921dec94b06dd0d261de8349087d0ef6285850f14e10d261a482472c4e07321a4cd5d2c4e091a1a3cb9d02622d0a00bc3210de20ee400b967906dd0c96000801d1a3e35849848546802f005c107c32106dd06fe28584ff0ba20ef200bc63909de0b5c170808504de0c842db867d0de21c1c381834901fa53f41ec820f002e06fc1b5430b97be04c464141bf8de2021413783b904421a9419283cd068d005e277808504de0c2c0df812910220ee42048b6f002d083e190820e848f091c6b2850314e1091e28b84ff14d9083e24785350de213bc1dc86a5072e12dc204847908e224542b4824708fe0e34254850d04ce140c107450d812a3bb406444a985822e8223fc00102620b045a34409897e000424343eb838e07e41bd82030ad647cc1d343d9810a169462b925b24da1a940c384a71c0e0daa1a4c4ef010a19741a4852f077e0f3605780ad07fd09461de825109ea099a1dec50b09fe35621c6cc2109fe30721b5c4bf02620dac13384fb18590dae28884ff18510d2632e865b117614ba133cc3f02623592128cc3702623572107ca29026229c20bec00113c904c6000813102fa38441078349142d083e098800102fa38441078b61079250fc91283ef0ae62f243e68bb124da49649b28bbb06d61702107c17d026238440ed83c900020c3ca2c83eb172e1f341d69259179e4c8491292710ae62f245d8926d071905f6098817c838306dc015413183b60f24000870b02622f2c93886ad0002) (q (ReplayFast.packedGroup 6 0x37342d184a100161a4c7be4091829a25e40494031810a0eb40c7870f0de23f7c7ee815705360ad41588f111f6a00c402e82750f0a1e243ea87310d3a3f5c35681eb18c6248c04846ad8e1e096412f870b18c603dc9db469dad523c4410282b506f91a0e83b8fa5029a3cd2339d16b208a0cdc89e44cb9f023c9c19b8f6484a7132c1298b9089970c845c48b97099619c450388d92d6a2e2c2b985110ce2281c1908b970d6a220490f94d50cda19d459d88b7171d094e1908b89230620843e782530a862d42129c3212306206462a837b153a094c1b884048ce30c849248b888997314c54e448794ee29a45d38487043a132a337ca9f003a2c3210bc2170422297210bc217167907060de81c08c971efc1c345598ab20252322c1e107cd19062fd850b0a8d137e2da856b09be0c1a26ec67f0b6a13742d1455994f204c42ac40d781ae0c0a046c02f011918c63188b3d28162e92318c095042218c460f9183235a4bca318c0951dda1d32311c9931741186e38583e68c032d740bf922516b501c664d86c700e21be21f5cd6f0a2e2e8c00e8abd07d62afc0898dd687d735bc5d186011aaa209440a91bf003a2af4105930d268232ec2a583c107d6349a300cd6f0a2e2e8c00e8abd0c0236dc2a54601ac52357c6b7880b2c52357c5d18d6f003a5c0455e43e987d22e722f1c2c10002091a2e8d12d20660cdc88240d581aa032c17340d981b246722d8cc8300022d722d6c00115821c722cbc0051ca516261878311098502d68cd80b4885b09a413682e483f307e421645838642096a1bac43f143e15645388a4d06ea296c301858886eb130c21f8a1f14121b7c53885830ab210fc5048a1f041629c4526837513ee50b42c4c373013915662ac8a73141210fc50f820b14e21d8c90489f714b616241baca73031e130c5388cb524de091c1ba8a6a8b1329c421f8a1f098628242c1c905265e0f047a993dd102e19f412385c08ab31c2c261c43f143e29c45048a751b6e0bd41a4c66d069112c637f95550055113e5238d72885b113ca7443e980022f047bb8bc287ab28542168a168367096c0bfc4b1190500960128a750002285a0bec37f24a905268ad88b52299041e8858f55221e22d487040f18c8a18e417240dd91fa00044d6409d82fa0c844f8407d80ca00aa012c321013a01f400e8a0900fa027400e802518a6279204ec09d004a01f450f8c5313cd0276012807d0262595c4f8402580fa0254012809d003a03741908a7914e63bb41ea890713ed037603e809d0642007499b8a78813b00941908a08804b01f4012813107d229e400083cb178e0d045074025813a01f404a86f701e2037400e87bb13ca009462c814881e3027453f809481bb51c44ff409d80fa281c04e8a8280fb1bdc4c98a1280d301f46914019803214c49db8069010a0b6c2cb8589002e130c23780f10cd101a600c8531020e11bc15a8669036603747598ef100d21a446f384371de903762988019056a11bc33481b301ba05fc34786931de505fe758868d1d6d041e00c83210a624edc2b084770a3e03c433483730ab103c600c83210a624edc2b084770a3e12b41bd858281bb10dc06e401980320d4400c80f1010a3aa2078c0f10032021448d810702fe05b471c417f84d214dc2b0817f08e5041e29889f7003214c4190827b020d05fe04d8698820f0c441898c8081e3006406ec085020d0066134817f0b5a011c2b084710b620b3c2f18019002e0c844de859b0b2e14dc2b185d1013e00ac06e80f1018e1af412d40f1802e03c22f1c59b0b2e14dc04d816501ba00aa2e8c32104be03c22d8c5ad008e16c415a95668b6305fc2d6804704d214dc17485b1013e0b1401545b1864215842d684711c7205bc12f45ad8ac211d224bd5bd0c2903c66ea8e4b1c82125c078417f93820c842b0847528a21584238816b02fe02c42c1c25f1c9638bc3478e4682ff1584238816b05b63aa4a2882db1db6160ca2885312cd21a3c5128ec91c4205fc19b8cfa8b071a3c77e40f18a6237547208e511c16030c078455d97420c4c509455984be38e2266c07d16160004553444d8a16145c5064421868a55e2160c4cd0582140c5df43bf89de0efc6f284208273113409c84e6899b0b0450940b380ce02ca24ac3bf1c85101600f8b78846701f467d41ad821a272a014c4f3194d007e0008b83000208cc0d68b81080a2ddc40a91bf00521364000801f1672025416183e107060e82202c01f000225d459c41ad800200a40d68233103620e433684d9012a1c2c5c2840516fa368c24a8b77061e2d3c16183e106f6530413b4405800200a42db81ad003e08cc40a81f7237e19b426c8b3924da2dec266838384124612119d183046506b6000801f16720fa40ed81ad097a214c8df8815170625d4119c5bb23fa2e045bd926d16f906b6b3c80298002007c59c8b87005206b4a918b7a835b007c0148001170e2ce40d68235140906b60148001046620541c18001005208cc40a91fd16fa09bcb5a81ac8467007c0008b87167208ccb3f8e0d021a4bd45bf401f80022e0c00f8a9b080a314c5c3440587d2000400f8a9b170615d420285bd10421f3c04a84d90fb24a5425e44d18d6a1b6a202c50b0a2e144427f8b7d140a2dec9478b7e803f00041f48559097a15745c392d710ca496400f8b7f080a2814a208b82880b) (ReplayFast.packedGroup 6 0x16e43c18eb923de1e8a091c1350b7209bc42d832b274e177c2288eb882170b0c1ef96f5043a225c1d2885b0b1a0b2a048c21d03c20214137824f024648a4b7b86c307220632012c00b039e0b0c5e39753002a025404885e7004a0fa42808725061a0dec5af8b5b0ca62d82048c00b039e08741ef808505860f34b7a810d24e604d45e3975303c216e400b801507320dec10281fb2b0210e43d1866d09c2024440982db0cd2130427788768123092430e8b58806f13fc12e8d510b7a10ec40a881703ee481c372857f2cd659e2018ce131aa900560188ba100162e8c00b88df11c6073c042803714860dec1078cb5068e13fc0488b99015a00545cd865108fa042cb3d8cbf1b8a4d6c3f981f70bee18a43f59207102a127437286e92a1200ec35f869f2821042e21c854d08ea16f42088758802b02b407f84b9248e147c1c98015051a1092048c4ff0b6e15cca7b862d0876205440c881b03ee4c5c41c846107c259e416184110cda4d24111810d17360e9c07f884b0b1e284201bc0311742282428b800b039e00dc2e0881503ee073c4e9810d24d219b40f083e3043a2e8450485170b6e02145e382c3173a0f344ea4037810a13645d08b3d0aae32d45ce40318e22002e385800b00620eb43878095006e2e245d28217269500de00583ad03d1002e01b870f075a002c15c80310e160244440809517122e9418c864b25ad0246387870b00620eb4440800b05aa021413781a5012100de018870f0e160eb4440800b05720214522803702160d741c3410b86320252018c70b00020eb438780310129002e005810b075a1c3c04a870b006306ec0c781ab18c600c2085c00b0e1e04dc085843f0e160eb43878b8917420da45d2410b821604de387800b075a2cf45c492cf11f5042e1d6870f00162e2408580950e162e941ee849082171c2c005870f0c46002c1d6870f012a04dc085866f153e2bd49848ab682171c3c1d6800b010a291404a808507f64ffc0854137962234a49ff8ba48017002c09b82410e161c3c00083ad006e009423f80010e1e0eb44408912848300041d6870f01fe1c2c440803707760fbc3e6925923fa20ec55141378e16002c09b83ad000204c43878755012222041208913004909061d68b97012a0c640f085b905b60214137849101ea166c19e82190d3217b4ab0857b16c104de04881310002002c16d83ad0e1e02141378c59167622041298b8d063e009424880f504321a642f6956116a20c3c0f085b901220b6c387808504de02544898025049e124491480fb01fe0cf410c802b05261b2438f94e4812304c400083ad0e1e02542008bcd168e0f1c9a592d70412219c24887cf0aba0fb2005c3ad0e1e1bc4173827100160244000870b04822f342008001012a1c0409b92d684831c2c048800b0de20eb412082e704e200dc0008095063220ec19d87ab1559090600083ad0e1e0214137888103d2069648981a5004907a60008131167631645a541a583c204a4127922903d205c2048c00b01221c2c0d283ad0e1e06ee04283fb012a2acc4828871181106961d6870f012a2e845c4870b174a4d2c96b8209042e219424892592882009209bd23110bd0246048870f075a02143858a4481230eb4387809108022bd400e810b877a3022048c09501224ffc385899281231c3c3378ab711f22c32005c6f105ce1c3c04a800b15820eb404a8085000204c404885390a5206944048a95153a1c2c55686c5078e244c04e80f70f4e28fa048c18f0e16000436f8c630aaa13346298bc8806f00044b08b928063021401b86148017063c63183ad0e1e1c2c00580310c2a2e4462c8bc8806302540008d6d28e2348a005c37b012a06ac387870b075a2204042818f18c6002c37882e70dda1bcc137866902ae02441f386450b720d540188025047609043008589081608142b585a3028a0e4c26a810b060d02460c790430d1e445c19b910280630214334870b0de21bcc13785b903c2326c1aa8207008e0a3409b85d30baa19fc27289b7151200642b5400b831e1bc417383ad0e1e021404a800b0062318c385837b0cd2055c04894a70ce502460c78095010a055c2e88497000200de1fd80db0c62348a018c0310e1e063c1d68095010a1c2c6318ac10b5a04c45a5895d167606ec54a403180161bc417380310e161c3c04a8ac1075a1c3c0428327077649244dd8129004900c6385870f012a2b040c78c630de217441898091004a0ad49a9400b831e0eb43878095010a002c018870b18c62b042d6888107764894b7084cc8063063c37880951bf61744387820509960534018870b004900c63788095075a1c3c12780310e162acc89d833722cd00c612783ad0e1e186a005c6f105ce002c01b83ad010a00c201bc18f0e1e1bcc12c825f006e1ab42a240378de202540c7870f0c1e00041fa87cd24b21b7c38580f7276e0c7426692110aa9002e37882e7075a0214005803186f6055a005c18f0de20b9c018803700163704387825904be024415d84b7044a03dc0b387ac85771bc417382b1075a02143878259139a16e415d86ed0de60c9c194833d0042177c2f285a30e16123426e84de81231c3c04a860f0002125c18781a5152d002e37886ed0de61ab40428669056a0a6c1d682bb03d6318c8f093b7067a114c0058ea121fe168c250869321f5002e24780c30122))))) (q (q (q (ReplayFast.packedGroup 6 0x2e62107c001003a35920ffc00b210d073e00582e3096a0b920ddc44b0c4901bea49826b00de18d20d9cb5305ea321a0a4cc6f00022d42049c00b1c7101f6202801f003a33f2030c00b0cbe0b9200ac00b29e2443c14e90d0801b0c84005908b00c2096c006807d00c200540f08403087e0004509850b0016018476e91550a4e16fc291401580c2097a006c00b0366005403e806104be096c21f8001001a44440058061055e0522006c00b00fa01840f58453091e09240588f6d0e66024c8a6872d0e6e000c7e784af001906ce005915a817b0f54509401580fa005403081b314d2096c21f80011426144405e85ba8367002c00a916100c23b7c12f825b03c206cc8a681bb001b00348aa41bb80160e3c29291e109ae3ae20d9c00b00fa0184534845d029324547b6407d8016444403e9005028e3db4845832100c2245203ec00b002a458417c800b0376018400a916129060ba425782ff21de032c888830109b614942478321085a456c0a482a51eda01f4a83831303ca0864a4985cd016206ca0ddc00b222245540a5900521160c84030825b0276178a063c321018d0056005866d002906d600582e480c3002c00a800b22b6444403090ef03760bcc10782e880c3002c845800b22b601847b6911102de07fa030c00b2222073c80282790f121d0c39882a500c204fc84582231f9e03044b8811903d608b40da42238016083e0b681ff8d2645520e7c00b039e002c0dd815f05d2455488882f90d1645820f4c001174d073e0b3908a8377002c84541b580160c8448f41a58e1a027412f8a0914260624b318a78831b20ec54141898016188209bc00b129104d600590888263002c176412f80160ba2092cd231ad22c2c3018c1e80fb010c065807c82470ad44e2411f80720b72085c56d031103de12c80f704bd03863348a2e81af177c2eb85ef0e51035688681b5222503162ed85e90cc210b204ac5af2b2e11f4403409195662204000801d1ae20f4420040859ace357c6b782231aa900f65878c231ade595c6b940319596009e5eb8c872cae320a012c2a121cd005e00b869107b5005e8a9868f22190056888915b0d124582006c68d0d264442005c321001a005412c8031059e0b6c012827d04fe005c15a82b10016025401e808508a6009c048868f20e1024680e906b1f46424c06188792a39021601882cf05b6009415a82b10536021483a906b1f464194799814d2a3a552c4bb40858062009415a80850d1e3cb2042c5f30062009415880850d1e417a042c025053609d430b878a807b09f413f8fa50d06427c8338f350dce1c6401bc453004f009c21a400b80620034005818706a5002e012803104fe1e84005808504de20b43a98710806300dc00b800d0016073c0188710806f002c0e782c3006e005c04a803d203e0ce4853403d8016073c1bf80910bfe1a3c80e906b0c6600f2048c095202a0ce483d403d804a0a6c01e94d122ed00de00b904d20ae1a3c82c40318062012c3f04031810a0b0c3f096990f0e2842012c00d07fd0056012801500161c44042826f039e0f8c934938b2322079c34c80312a86200a018c3e3271615a42b1949d002e16e4042826f05860b9c13e869b09060ac406b4025802a002c38889d3039d0056005800d010a09bc04a8015047a07940e7801706fa00946d782b505ae03541ca869b00860b9a012c00b0e22005411e81cf24d20bfc042826f10fa09f415b4015801600344ee81ce801b002c0428095002a00040e7800d0b72078441783fb003a4a4c52183e314e2274c08693dd0cca19b42f080251ad206ac74986af136a15342b787f31aa600c42df94bb03fe3892018cd65048e134a012c53124da569a006c00b0e22005400685590016073c0008095004a35bc2fd86650416178465a9679048e3594336968307161d844da8227126235a2012c01500160dec000808509b200342ac81cf012a510440b8f53004a082c7768557265e0314b5d818f196a49bc6ac40258a2e16dc12d8abd0afa19940318547019216942988775196a369c42196d927090036005800d002a000404a80911ade3bb46b581cf010a1c441bd80250a2200c4091402580020094642400d802a0244105800b039e0004388837b0216047c09284ff0b82205c7a9932f04520034109812f00b231f2006c0951ea64cbc0cb81a7240e13fc7768001133a2684286865101c2076c01b8a1b0dd24bac229831b022e0032097c00b0e22021401281ce824b02547768001010a358c63f80250247102493681be823f32d40e7410b821632d4133410b86f60c2c1058001012a0214264810b1aa60dacba480251ad1042e000809506f6082c00b810b1ad206ac97986af0eca1dac3d78859067e1ba413883970c31042e185808524da09440124091802a0004610809500162af4031895d039e0214388837b012232d460e40918afa13fc012c5b70a6209bc1f08da71086200c2a98125023e19a40e08a2e802b002c00a8131039e009455e8b471eee2d2c1bd820f0a861f3465a92592cee0d1a012c0250016073c1ef96f5021a2f1c5df82c32ea608740f085b9002a02141c283cd09b21c242ae856b0cda178c1fa84390e4d00960f0800b002e073c042826f004a0244b7a812f178e0d5c0858123002604d494c81050fc20dec04286d5051904d600581cf178e0f7cb7a853103c2) (ReplayFast.packedGroup 6 0xc840bf800118a62a84ba98a771b6e1f2c0f441ef82fe00045d78f7702fd06ce62c817e835b1aa44b1417f864226340bf8321035a355c582821914ee595c0a441ad8e160c8458281ad064235545cc821914ee06cc99b8d5683670c845cc8149043229dc6aa820b277a33d497383c1131a369c9ee87fb0cda19f407993af14d20c842eb898d0d460e241d98d4c835b0c8410c8a77160a05243018d1c82ff0c840d691bf04322e6453b930d02fe355a0d6c321102a1d840a48219173229dc8c19441041617046a88a69097e07a429883730b4a0cb40d692db1aa906b61908cf517324cdc9048d571a3a13641b0417f8642052410c8b9914ee32ec68e8cb50e1610246aa85c1102e0dcc7a98cf500c64cbc6a8818f042649bc6a641498642354c0008bac81e70c8425440598642097a018c001283616ec2e08517089a49b45054027864201640a48027000200c462c8b6080b30c8402c80310e2101661908027000200c45b085b10e4615f46db828f07ad00c602c8027000200c438580f280630c8401385b100b215f40008031152e0f2436b83e10586189c1ab4059804e000402c8b5102431b5c3094059864200c42d88027000220ec54b40318642009c00085b100622d6427f88630642009c5128def0afa16c4000803116b213fc2e08815237e016436b83e1058602ee1c1835680b30c842be802724c60522018c321004e00042d884f7196a1c2c2be814916be368c3558b572cce2892013c0310e160c8464285b116a605fc5eb80271596082c02c8c810ada46ac1b98c6680b30c8464285a10b62009c56580310176205c903881503ee16dc298805918fa51946378da707c232d4b3c82c318fe19b4421964f0605016619085a10b622d4c0bf8bd7004e2b2c05d8059102d02ee190918323fa51042dd8c8118fa28d4b5a8c7a806300c41908c87004e2b2c5a9817f17ae082c2d885a1036636b499b94d51b6e19b49168c850ae63204a7d8c6318f6109c20f81b7024206fa018c32102fe2f5c2d88c8703660d246db4027864216c49088817240e05fc0188c7d035a009c3858c85196a51940a440278642009a018c32103d605fc05d870b006102ee0d683210b622d4c0bf8bd7139604348d1848503d609640f7851b069a02ec16a41ef86424e1c38841ad864216c463f81ef09de05fc5eb8b530416140451a81ad064205fc0f5825916a62f5c10585b115ba05da0f7c32118fe188463d8b5302fe2f5c2d8933f1032315440b8f530416140451a81eb04b207443118c7d03de1894a8796fb031e49bc6404625864201e40bf8bd716a616c499f8815237e4da408681eb04b224a20f7c3210aea208c54781ef082232040c788688c470c8499f8815237e4da408688171ea6082c63f8501146a123c31185212b651886190817f17ae2d4c2d8933f102a46fc9b4810d1032315440b8f530416140451a81eb04b207442ba86210a3e31f431180df02e201e42378a8f03de320410994fb1909188e190820b2a1e5beca2a818f1902318c6424621864205fc0f5825903fd14060e88501292a500a30fc043008e04c230ec321105e2e8a10cc3210431134e00a831f0556134a30dc3e50e11095612a82988b5b0c845cd801d0bc1078e0f1884083d30c84b09850b0a2207a2204c3210811035e1908405064e16b2005c00b01ad035600580d4802f002c00b40c58016031230cc00b109d10b6005842c820f002c08340b5801602d2078c00b01e10b8600582e08947002c251461380161f62307c00b0f511806005872886db002c1b6437780160dda2ffc00b103909de00582768be7002c30f438f80160e3a0eec00b03b917b600589168bcf002c3e045db80161bea2e8c00b29991736005891c873f002c1cf45cb80164c6210fc00b043d16be0058df6850f002c14345ad801648ca2cdc00b0b951626005877c8aff002c3d8457b80165ba22aec00b0c25156600590248aab002c8cd455380161e42297c00b0f1d14a6005875c8a4f002caf0450d801614ba270c00b0e89137e005944c89bb002c95d44db801646f226bc00b1dad13560058fb289a7002c85644cb80163f3225cc00b1db512de00590ec8943002c868449180163f4a246c00b22b1120e005914688ff002c8a8446180163f22228c00b2215112e00590848817002c8a54403801645221ffc00b0de90fd6005900087db002c8a743e98016455a1f3c00b22250f760058f6e87b7002c8b143d5801645721e6c00b1fa10f1e005908c877b002c86643bb801641421d6c00b20310e960058ebc8747002c89943a1801640c21cdc00b22610e660058ea8872f002c8844395801645021c8c00b1e450e2e005912e870f002c8414385801640f21b5c00b1c6d0da60058dba86bb002c71d435780160e821aac00b22010d4e0058f6a868f002c887433f8016457a19ec00b22290cee00590d28657002c847431f8016438218ec00b21710c6e005910c861b002c7e5430b80163c22180c00b1f3d0bb600590ce85d3002c81f42e580163fca171c00b20c10b760058f4a85b7002c83642d580163cc2167c00b1f710b2e0058f548577002c80342b98016400a14ec00b1f150a4e00583a284e3002c1cd4267801643da12ec00b20d1094e00590f884a3002c87a424980163c6a123c00b1fc909060058ff6847b002c17142238016454a10ccd53003a)) (q (ReplayFast.packedGroup 6 0x340b68016857b0af42f645b3804e0b6c2d982bd06e916ce16d800d0b660b540b5869103fd16ce16d8027055e04d2269c1e10429130e174840b0a760cfa222c69b042910fe31486510c4d0fb6153831e87bb11742284015802a134c25b437587760aac09a42c183fe112c22b8134850b1a14340834684c70f741f6845d07a908564dd871a836704c4ab2823c817b0f242b885b3245a460c5f6965917d606c410a88150f7246fc1318284813b111405d4031813a02f404e84c30002284c50b81b30e1e0b0401889f685831c3c04e84c30002285ca0e8a1283671c8c388809d0986000462c8a1681af037c400409d813a1c2c1ba86a2813b0004509809d0b061c3c00080d70e225a4c3858a1481af0f841e48386813b02740d98710813b10fc04e837b087e0b0400983e506fe00041b980d6858310fc0f080010242284c43686430b7e0b040138877087d190e29b83e50c85181617c823c8837050c13086050ef2047c3cc841a8e8b19cc0008b4289bb516c3ad860709ba0d1451745818b0247323a1caa3000218a239ed2ed10c10c8617c812e824b0c8409240918642024207bc32101ed01f6190807c87d70c841f5464186421902227c321089d085e1908216810b0c84042402d864200b2399c321111900f6190803c8cdf0c84337443f864210fa261c3210985178e19085e286eb0c841ba40dd86420372202c3210809152e190854a86670c841994729864254ea393c3211489100619084008a8f0c842a345fb864217ea0dfc321037d0c961908324897b0c8425e438d86420e322f0c3210bc1073619081cc8e4b0c843aa471f86422afa38ec32115791c461908a828e1f0c8453c470d864223a22e3c3210b8d1b6619086d88e030c844a043d386420f4a37fc32110211bf619089dc8df70c846d846f586425482379c32112ad1bc619089528ddb0c844d446e78642269236dc321134d0966190825886fb0c841be46c986422292361c3211ac11afe1908d588d7b0c8467b46b586422652356c32113211aae1908d5c8d470c84539469f86422e7234ec3211ac51a0e1908cf88cf30c84584467386423072332c3211ac9198e1908d6c8ca70c84585464b864235a2322c3211add18d61908d6a8c630c846af462986422c1a313c321161d18961908b0c8c470c84588462186422e22301c32112d916c619089688b430c84672457d8642347a2adc32115e915261908d248a7f0c844b5452986422e82290c321173514061908a9e89af0c845d144c786422e9225fc32119f912a61908ae4890f0c8459e444d8642307a213c321181110261908c2487c70c845fc43d786422ada1d9c3211a010e5e1908d7087130c8469443838642349a1b3c813056e009a166c2cd004d02f619084c3000202f200cc53100324782195c32b07760ce41d64361acf214a433b818c801300ac00486992cc10d361908ba5003a35c21a4c0ad017504de09b832788f202ea12fc321171e0004690425b84165a0411785510ab6503c2de42259ea6067c96e8dec84331e7c27a84d6841f12140f7d3db0175062e16186d707c217fc29f835703160db434c81ee83e7000441d8aaa824305fc09041dd8fc63322090c4f7081202ec0908def06f61494013862d0445048619084f703ba10241f2812106fe19bc40881d303e608641b8807d064e083a10cc3210cde02ec262802683e70c8433781d309ee0774204812106fe02ec290852504320dc4013862d0116223c0f99317031e206493794f51742067c6b4421986420f94408826f00fa136419387090ea6089421481c70ab1083e18c839a83df09f411e41dd8642083c5ce412182420c842008321003a04845c4817f89ee1024090800101760f940bf81dd17260f0c1cb41dd8ae649142de417f86420f940bf8def102204a427b8121061e198c01381ef06e2007c19381dd04fe1d4a0eec6790ab231843898daf03ba22420f7c3e50e120dc426c41a5825e08f40c6c6090cc105fe1908219031a05fc541418d8002284c05d8511078607ba04ec3210002284c04e81a503190866190817f0642086405d8401078614540f7c3e503dd086600080bb0a2606cc1f284f70ce214941e1839483670c840bfc3e304310526952933e81e7194400640bb864206cc0bf8001176203cc53b83e5017605241e18b8b0433274c109d63b0af5052619081b302fe00045d880f314ee0f9405d8a690292145c0f7c4f70a4a0e52079c321017629a40a4817f062606cc0008bb10d562e2c36b8557196a03ca05dc321036605fc0008bb103de1b5c0a48213148629dc65a83e10812170440a82c3237e02ea109c321036605fc0008bb102922a849088815237e07bc36b83e10c260b0c05d8a7683df05fc0008149171607bc41d8aa083df0c840f7817f00022ebc5c586c103662ec40a48def14ee0f1493091bf15b507be0bf800103661c2c5d841b382fe06cc0008c59171507a618982da836707a40d981ef0b4e53ec631855500a60a3c9fb41b3842606cc9394213864205fc0008149042610140f486d11542131c10c83cb1912475c189850b090d08660bf814903d200041b38927247e2eaa109c17f0002084c5508c530291084e0d9927303d21ecc0f7c32114ee05fc0008bab283a05220f4c3210a9106ce190817f079600040d98b8b03de05240f48a6904b60c4c1ef839683d3) (q (ReplayFast.packedGroup 6 0x269db80550c16040c1d4866904d2318c8f180ad0aaa0b4c06c85670aca16442ca85b508ee16bc2918187277e108c00440d980aa182c08193b70aaa0ea463180b123c602b406c8469038a3ae20bac5cf07fd005e00b800c81b309a43c684fb06965312059c175006102c69db87b300aa182c081837b0ee902b602480b3015a182c9db91e302061ecc0588774815b02cc05680d90ea102b60598049031602b42f9418b81664dd406cc5a71c0102ce059818b009216842f940b38316012432d87512e4a040c298846f03e61bec06c837101650366057802701b209ac38683790a16221a06cc09b18c6273c37d85310d3217ac37580d9047907ceb92846b08de012432d81030ea2315c1be80af03e610f475c41f38b22164c2ca85b504ae12520e2c43d18ad062e024860b02064edc1d4812282ff11e405d817f0316185c7ad418b88ae117c7ac417f88f205fc05d418985e20d9a0afc23702bd05fe88f8f5d08b2446a0afc23904761762090c563088503763168026810b1a7c27f8528807b05fc01881210002187438e820b0c8a02142a580dd03121c7c01e844f29aa48b46db85730c6a13cc0af80ba83130484000817f006202142a5861d0e3a04b40c480bb0882561a0c4c121000202142a586450c3a548c38e417f824200041f5415fad6a18c2042c08502fe048400086450c3a1c7410583c1268248b48df8635120a20540c7929923fa18c2042c12100021914042861d0e3a13642db80dd0e120fac336867d00621c7c27f825b0b82043440a91bf1976057c1c1417f82420004322861d0e3a02ec2b99321102a46fc65d838304164d041e081db26ce043404285b701ba0fac018815f8bfe0b0c0c583a6819301e40b840858242000430e871d03b6021432280dd06e6189c97383cf07061fec5f59433031e1b5431a4085817602142478121000219142b99321102a46fc30e871d01ba076c65d83830ff60dcc214862728660322042c1210002191405d8573264220548df861d0e3a082c65d934107060f049ee866d0cfa0212090c1210e3e057c2a584d70796134490e81c482bf135c0bf871d02be06241f28b9507860e1a0bfc1210e3e05fc01884d707924d1c5e5417f89ae05fc38e83c9038a46fc65d9185172a082436b83e103070b0c1ab417f82be135c0bf83c303122e520bfc4d702fe048438f8bcb09fe057c0c18bb90a3e0f94848418389ae0a2c5e54121824200c42068bcb09ee060c38e41219796135c149840d02421c7433e81f309ae0a4c1f880ba8527145c26b831302be0a4c28c907285272ee48fe84d70626103441087cf09ae13dc33e871d07e607ce1e083c527ba2e520afc40d1796057c26b81f30e3a093c27b80310bc60c4c1098b9507861932109c3e504265bd20f9cbcb09ae08b41e4858303060d0438f41c5a416135a0c1d667196a2ee40e58b9482bf135c0af8b9503e62f2a0afcaab03a6135c0af871d07be0b0c30985ff0af61ae418b854b0e421edc278415f845a0962039c483077a0cd41c5401b858e006a011cfaf1f0a09e47d34021847a0d0c149401f8a920e5c1e896a2803708f42f280f1004600841df807306121eb41f0801b02d605b427783c1059a0dec1b8898505ae007a00dc0f1004617742f485e5036a08f4354863d26da006c0b484f50d01006e039802302f203c40da863d26da0efc3d683070bba17a42f2823d01ea03ec35485b709ea0964003801b00560a540f180271d620aa4733401b80360dec14c4073836a0efc31d80f1047a190c1b382fb0e1100862f485e5036a17742e7840d036a18ec0788709004617742f485e5036a08f403981850a6e18ec2db84ab0b9e18f42d1801b0096061c25183c107ca00840af812d09ea060c15e402187ca0f040da823d00e6061431d85370c7a16dc2d180230bba17a42f284ab0b9e006c0258187094603c41838299004213bc0b68183830e0dec2d581b909be007e00f83648043177400d8299030a18ec29b863d0b6e168c0c1802101e217a427481c50b6e0964af38782838b07042d540738bd203c411e804b0046108c18383bf0d3201d403985b700963ae40e2837329c90efe0da85e50bd217742e7840c804706d432b81b5047a17a42f285dd004618ec078840d0e120efc32182fb06cd0efe0da823d0bd217942ee8023081a18ec078870907ca160c31e86e1077e1a06839909b0d12425a321c65702b918ce0008a948b4304c407f816b036a033c4c481ff036a04c406780ff1312168483b8693213d1686346869120e90d962d084bf09520d941f14285850a00320acc2ef02b1185e88c845d223d17162258135116a0b8a23ac475017513d60df85e109ea16fe3328001177d16ce33783d687bb09640b84107829a0c02082c7030819032e1ee8367009a0b4416f800d0b660d1c18f82510c2e18cc2e28241019624dc08381048b670f741b382df001a1a3c09a802706f60162083c48f020d0f760b0816d057a0f7415b45098d960ffa1f3c68f00190f7616882df001a0f741a3831f04a25b5c12043dd8d1e04d2142c28507ce1a3c1ea430b85aa04d422e844a82a70b2c1ee8346829f0c2c0a9831b029e0b3a0a9c153029a0c32185c2cb000e054418544bb8da2087a0a0cf571f7605047fc417182e212ea1fcc3f905e212ee28480308543185c15084ba857b009c2d98169057a) (ReplayFast.packedGroup 6 0x155ca20825f102a19f48df8f430e11073604e82bd09d500a60178257039a10042ba80690052097c0cb86212422007440b8259025a1fac0b8817901c2037c07f84ef031e096c6318a2f007a1044084c651093d01a65c8800100d100a60178257080215d40ee825b2792205c3f581f903e21c2c01e8109082219440144109945e063c0178257080215d408441f9880200bc12b857503f21044517818f0213038408441f9880200bc12b857503ba096c9e488170fd6205427980290c9219d451386b90d7624ec01e41dd805e095c20085752c9a104416684f90876077498b91ae83bb118c04581d986e2009a0e6c02f04ae15c40cb8621033e038612b8401003a038411d825901be0ef44e540e1803a4f8411d409781fe00c2017c1970c4200bc127823b012e1004394837306f612f40138eed0bda0384034402f880200bc11d81bf803a04260cb8620805f00bc20081090a1636dc0f8402f812e100416a81bf03ae096c07f8171076e00c4180810d04be13bc163802f29ea15cc21d8815260207dc423950103aa0764240885c8213123c04b82d505b6073412f867d025a0f1c0b882470d0a03ec02d800d2d7e042412e41cd8802142c2e088171ea6205404b847d032e08b4310821727d208a408680df02e1025e0558027069218b403c83490156009c04b84ef080215cc0e6825b0b76206498b88210f9e3324232846704be10e420985b50a8601a429881fd0ad5073604b80ab004e0d2403c836d0802097c2dd862d03b9025e0cb820503f20dcc25e8621039a025c20082030476123c776926f005907e62008349040a096c28281fe83eb05a40ff41c18dd200f204bc097014207840948214837b0d2410340738b4e0784a9785b90f6614c4631837b048a06dc92a87750436172c36680730056173c12181f8832f0f141df84010716065c12781f5039a07842dc853107de1f3492c85bb0692081c2b581bd0516134c08e81c0878b095c05e8400877f08ec20083bf1c2207c21dfc40103b60f241c5870b007a50fc93885730ca2062c12d438b800210045c8856d071650fc11d438b80022e440fa9225080109160f081290489092e07f84c083eb0f0420080bd04ae07840cb8129049e092a0cbc0010ce1042e24e849b0bfa101ca6d40bd90760e2c2ba8001077e00f49088815102e48743f5921903e20f1412d84990216037c05e410b8ca21274a2a858104be13dc11d40bd807a484440a921d243207c41e2825b0ca2000440d8839102e1fac0cb807917d6063c0df81eb07a2097c0148411145e2e44085853b017a12f40fa823b06e21ae41f280270e120c3cb1543d189ee04b41ee43c58002065c03c8beb031e074c0f580ff076e0ee412f84ef058e13140138371097a042c9378b90877f20ec3858c5303e10ef60868170877302cc018812904b10ede1b6838d825a02ca1c5c0010a2e0c4c0a483c30ce10e2604e80ba870f0274273413f827e5c8205bc13f016d0e0e09f898086c304fc1b04379827e148a09ec13f027905ee09f858280b304fc02c403182f600c20bbc177006105e60bc8030858f0b1c01842bd857a00c2052c0a5006102be05780308137026c0184349869200c207fc0ff00610db628d803082c30584018416782ce00c20b6c16d006105960b2803082df05bc018416b82d600c2051c0a3006104b60968030825304a40184099813200c2095c12b0061047608e803081eb03d401840fb81f600c20b4c1690061025e04b8030849f093c01840a1814200c20b1c163006107e610181f886cb15b49b043638a4e0db20d7c571035d060e00e8182816f114c05b436188a614921a5c453085d0d062298434862f114c21840bb88ee02ea184c47101750bd623980ba85e3146405d42d788de02ea166c41f01750b1e28f80ba857b147405d40a5814a02ea154c46d01750a5623580ba852711a405d40af815e02ea054c0a90175026e04d80ba813f027c05d40a7814e02ea145c449017509de22380ba84d718cc1eb425b8afa00045c642578ab6000454e423b950a109a110c67900022a920f9c6c300022eea0d1c1a30c4507c63a7838883af16c400088d6839b0edc29f41bf8c06000446d415984d605620cbd2110aea074c3b641838002060c0cb81f30b4e53ec631818f00a60a3c2aa93f7001207340df86c2839b142c0eb96ac837f00046db82f5039a07c40df41f38306065c20641a798a20eca0cbc6d707c21c2c384803d196a19b40f982210462065c936926f27b202ea0cbc20b000213d435686b50d7e170412d88171ea64cbc11481a7032e0eba110ccb5007a0f8436b85b700021a0c2ab84ff04b600c408682210d7a515411d80df06c1088629385310b4a088493782770382078e0f188028477515406f855283e70f84293870b0ff610a426e82830a5d060e0c1840d29f6318c208818f051e0604320800923fa205c9ca81d781be20120c1c0010dae0f8465a838d0b82205c7a98363030507162dd818ba4da02ea0c0c0010b5a151a055c0ab006103662d4865f0a1102c60eb8180801302b413480550c1600649db91e3020602c41d4866918c60024b7586cd01b205d20a0c1410316051c0a68f8c83173c2c0a18f1c81b30ac41d48c632dd603640e2932c82eb17bc0ba40d988a6159c2b285930b6a1bd4286847707fe148c7408dbf07720b7c09f87191bc5)))) (q (q (ReplayFast.packedGroup 6 0x9c2f680310bf600d4000801f00be009c04b808300ee04a436d828306a201ec165839106d20d4c0cf82a50c960b749378a2f18ae0e4c21980bb014a1be203dc00100be025c01885fb004e0d0c1a8808306621b9c37686db00f6020405c83a107320cf41aa8347033e064435085f5054e1ac418f883f0726203405f86f88173017c013808b0002007c01a8097006217ec1a8808300ee04a436d82af05460ba425c84b7033e0e4c32580bb0df2315c052c16d058a37d204bc1eb06f9020e013803503d617b4140837c80bf007c01e80310bf6017c13e80fb026208f432482c300521b0437288570ed24b2c1b8807c80bf00c42fd801f00be000409486db03d60dc438083fb0d360f9412686ff01cd017e09480f50436017a03bc00102521b6c0b880fb008b21f4206403580f2007c01e80310bf6000401a802700ee04a4041816902de01140e980a5012e067c325926f145e16b462b84110b1616343098029042202e414a84e70432199205cc07903d602e43af81390cc9029601e8047014a187c11e820d0c920b0c3ab8029240e5182022c0310bf601dc094803500f2063c0228097806217ec0f581ed0eae3d4c92780290dfa0f7c0f381e50b85020e01a81ae80ef00d401381eb008701640894035806217ec00081eb006a0164021813b0cca01dc05484fd06c207fa03bc05900021b6c43e80768087000436d936f00520b6c1238143060250ec021876110fa487496b834c806b00c42fd80010db604a40518099006a05a407a8444806b000401885fb003e1b6c01a815f00be1b1c1f2807786e2036a02fc2c523625924097863d034900d600086db137621f401580db058a1f7a00fc70b000200c42fd872300520d3400f8079006a00040c7819f18c6192a00fc05f004e044c00080310bf60d3404181eb012e16b403b8009003d01de00080310bf61c8c01486c5042253ec325852b0856153c0348664803f1044072823d058a020c0f58001006217ec02f80270e4600a41fd841101ca0ee41a681290db6074c96b88bd10c2192c62a87b70b4e083400f86a705260a440f3807681cb000401885fb0e4600a41a6821101be074c96b88bd10be192c7a9961918c5025e07b80ff0c1e0e3c1dc4083800200c42fd81eb00b2044c01380830db621f427b86650a0607fc1bc865f05c1020e0f580590226009c02fc0310bf60dc41fd40358e7a4b5a018c03100f207ac116825903a2082c0898027006a02bc2bb924d03d608b412c811300020b6c01a83150f36474c013819b033a12fc139827b077500d60f5822d04b20b6c000803100f22a3432581d1041600d40ff810f02960544032822f06021dbc021815d1ea604fc2d2822b059a4eaa01ac1eb045a0964089802705b600040188079151a192c01a830101ca050c35582470b4a019402f827d04f604fc16b82f10a8a1c5c09e405f82260eec1c7841d089500d62778001006201e410580df02aa19941148761237e4da4a33810d03f900c60f5822d04b2074410582d505b600c40a3814d257d00c60f5822d04b2074401881eb045a096416a81d10002044c01a808305b60c543cc8737041613bc02f80df01fe05841148761237e519c0fe952a80bf0c040b8810d025a08bc332877108761fdc14484cf090203b201ac00105b60c543cd872f05aa082c04b86ab006213bc15e866508fa00d41809697124a08bc02f950c806b13bc06f81610452091c3b389e30fda00d48d44031841600c4a348178812f0b1c04b41fd878208b439983cf0cfa1d04014410f8002043c28786aa821f07ac11682590fa213bc24480430002043c2818664821f043c2428139027d07c6102805883bb080402c41d78c1212b400494fc836312b4219410785b6041c16a41878656061c26f41af8226009a0cbc2a305b5033e0678dea80cf019c05c411385b601341ba4111830e080c1a28dae809b01340cb811105a6044a088c197009a20b417e82f30221065e0cb82da809b0b6c14d834302ae06c402395670099055e1a181d72d2101361a1829b009a04bc1618156809b0a6c1a182db009a0a342e981af03ae06c60d882af06b1075e2eb85d304a906c683282a31e6506be16d829b2a72065e17182a50269044e08882db026a0bf434483c682231624085c271005101a604e82bd05e900be18480ad017500a60cb810b00d200a42008621005e007411d89cb021a142c27f825b04be043e2428386821700a42008621005e00740f580e184b207fa034c621005e00a4200801d03d60964034851303fd01a6310802f0052100400e823b1396043490888171ea6085c0f5825918b605da014c62100d20384017819d097a100400e823b005201e40d840e18802007411d802f0aea07ac27180e080d3042c01784010c42007411d81d12422206462a9285035e063c034926f0705042e27784010c4200bc00e823b1396043490888170fd615d40eb81dd03e206bc12181130222043c12f809d05e213b412d847b03fa03940c8819b021507c60ee802f0802188400e823b2422205c10b82c7057a096c12f870b007a0894118806883bb00bc2008621003a08ec04892e6819b03346f541cd825a07320dfc649049500be2008257005e07740df823b046a07c20eec1bf0476065c31081db06e60772121c66d0cfa5a5412f41fd8c42085c41441f9859a53ea0eec02f09b2) (q (ReplayFast.packedGroup 6 0x45e640878002121a03ec0d504461a241f4407b8ff2103203bc14f06f2002c03b840d0e060be41ec812e80ef053c137837906c2002c20687092e7a1b4c14982770359018e0a280b280c301640ff400b8016197c00b400b80c201dc00582d10cd2183a005c00100c6197c03b840500f6009c0fc86010b261664137800b0b521564098838f020218340e481750c220cca03dc077004e197c316807b01fe183c334813080f701ec013407780020184031840500ee07e403e80570ab101f616382d10c1e0dec16b807980b2041a03bc65f01b2018403b80ff02620dec07b82b502e20be414240778002101403180770ab20e3ca7d805680ef16a413f826f0016021a030c5a904de018403b800b00fa09fc03c826f010f05d40dd836080fb16a432f8061006a03bc03b828d0cd2196407f80270c5a01ee188834680f3197c07f812e80ef0a3c00082f1058e197c06c8601006a1b3c03b837b00b20b6c189872680ef16a432f806101de0a342e9867f050901a62df933f0441018e137800b051e0ca2007c0a7001d00c69db831701f604c2016c3e106c5007e05781ae803b00a4391803c801f027c0154001803e0dcc000801d00f90006007803d003e00b4000801d097e0f8c2b6820b03b65abc0d3936707820f3c2db810d005217fc161837b074d0076007803d005a06ac031801d001e00f400f802d000212fc3578e93136a15e49da85510ede01dc0148213196a17ec332820b045e1b740868349058e03fc059401d800201a4016856f001e00f474980950d7a01ec00e83e304161bc437985110062460c40b87eb1ea620540fb801f0a56021c03c8411082e105404b83b70d0602840d3943b27c2076c01481990a764d9c95482c32cf2045c08a86b30d6e19b49a28fb70c6e3ad2050c02d0ade003c01e8e9300d20004018807b2306205c3f58511010e025435e801f00f2104404b83b70d06105c00e83e3041620540fb91bf0a5602940ea80b126820d6c9544097807a02ac0508027050e044c161816f005206fcb1c4079800200b4007803d0ade3a4c03d9183102e1fac018851100d2021c04a801d07c6206498b881503ee46fc00f83650352066404b80a500f202ac06e8466814b1af437886f3076e1a0c21d83af1971025e016807b0002003c01e856f1d26460c40b87eb006214440348087012a1af440c93171ea6007ca1d8029058608f404b827d0142009c1db862d2b721a0a04bc37b050d025603d8511005a460c40b92070fd6003c01e841323ed021e06f80ff0d7a104c084403180f6007c00e817b0061020e1bd8026810313dc206407b803e0004016856f001e00f47498373097d01beb2f867d081901b60f09372801f1c2c007806986e6007a01ac58b0b3a0ffa007c02d0002003c0d5807a801f036c040806d003e00b400e918306ca05ec40a881708223d4c9278029006a01bc285812706920dec04183c100d2021c086800f04ee11d2007c06905860254183829900ea003c17a816d050d025633f85d501e2195414680fb0f49021e00e80011ba610240c9867281070b0c270874909760e9c2ef85e5025a19fc1914081805a000403dc07d097e0f8ca0e83b280df00b42b6800103025354361406d803e00c61bd81ae803f00b400f80010c4a16cc2b6803129aa068a018c70b0002007c01686250b66460c40a91bf006232ec01440318002007c0188623005a18942b6803d1d2612a433782590d921fec65a822109fe07fc1618283047a073c06f8629087e3812018c01f000200b4312856d29aa16ca016c01f000200b432986250b6601b401e8031046218a2036c02d0002007c31285b30ca6060c01493090e16188a016c001005a192c037870b00de0dcc26c85b70a6201dc196926f036e01ec1f0855d00da078a03dc001097e136401e842924de063c36d802924aa0c643a985850e1101de000803d02660034aad86ab09b201dc01483e10586087a03bc001097e13641bf821106321b04a328329109a0e943de879f073a5014332406f80020e5c03785fb01b61ecc99b803c80df0fec3d9840c80bf1c8c01440358cbe03fc3d2402d803a000401a8029030600b4226805f0dc6198a02fc183005a123c00083e10e164f7401e8cb50cee1a74a2a80df0586069201ac01d000200d401681cb089900d61bf8035007a1c2c631818f249e3d4c40b81c523fa0c9201ac37f006200d47a988170b7617048fe944109ea0c9433e81cc806b00c4927943b031e037c02f8035145d017e8df88150b761704a2084ef09ea0d241c6403580621b0436f8035001a58dc37286070ae6215ca7e92590b8251040e684f4806b1b7c00e800119761b62018c18300520eac2b9818a803f07ac00f801d04b206bc00f9211102e3d4c40a91bf003a00040188029042e4ffc113822901be00d402f827b19760f8a02fc57502621924b1c923f007900d600f81eb003a484440b8f53000200c410b92d5024900c600f81eb003a096490888171ea6060c018819f075a08ac06b81c68063007c0c1801d0aea0004226820b27c6067400f9211102e3d4c0f5801d04b200041b883e30466067cb7d80df1396056c08680c8803f07ac02f8059003e00f401a80310bf6000408382db06d60b542ed85cd010e051c09d89370cca11d42b484390dfa00a410886c1012a06042e2810105f601ba02fc03500be) (ReplayFast.packedGroup 6 0x2dc023806f06c1003e1548043001e14dc0ef807a809b0134032865d06421974142404d80ca1974098804d0022019432e855f008e01640bd806d01190136032827f009a009a032c0110c1e01dc0238081020e044c013809900ca0d74049840d014604f433e861881470b1406987df025e13641ec409980ee011c12382db02860c02040c37700ee011c04c803701020d8402280a70152045a04cc07706ee044c013827d008901de023805902f607842dc8011011a0f9427b8361013209bc26c870901fa14d42b582a902f616e402c81e109ee0f9408a80770bcd02660928046811b183c206404f820a0a12023c047011900de01b8366808f03fc14d804f008e0b1c09a82db060218ac347800d095a0c2c0b282470182042415a83ba811b009c089804f8132013c02382c7011a18b4013827b0016103204cc04f008e0b1c046862d004e05bc0b3801101460b4c04c870705620c0a016c02d07c252ba051c3e702a502360278047002205b40b3816f058e13bc247815306a6132c15c840b08b6115400180c100b61ce439a873b0fae1cbc8ef873f0f3a023409782530c92172408d82bf0c6e4d6a046c73f00b600ec06082d3050a0034179881f096e0a8c1fb808d062a04640ca83c92e3d013e023801102ce05bc0b682c706ce073c179809902a617b426582b90942013c205409982a61a24131407d8136009a03ac2e3032e0b5200fc169003d01560b48074808f123c07f80550cbe006403e8029013200241698137008e1034383867d0146100c1118267072a0c342fb83810186000c073839b0e7218b43eb80272c9a12348fc80ab13160e12051c08501460d1c18782b5004d028e3498451059e094406180e4813300641bb8605047a02cc0bb82c505ee0bcc00a8027040a0264051802b2322096203ec0ff058608f407f805505a600241d88b1b0cbe103c1ab4075835e0b04057405581fe0354260404f8182106a024c5e1041e16fa009c0190023004416b8009009e0624004804f0026004416b8049056e01540ac860702550156027801105ae002402482b705de0b0c009812b01220b640a0404f8026004416b800900aa01f41bc85b50cf60124a6c81b5047a03343038075009e14c408180bc8093012401340cd836a10dc11e407d801201540098011052608f4027807d1bd6469c1bc407d801201f205ec5ef019901f649b823c80eb181ca7e4055895a12bc17340498012004416b85ec802701240138013022501261b8801105ae002415b801301ee00dc19580f709be0dec3c3403787f208f2009c00902da04c400882c700aa1bbc37582bd047a191c1bb816705260b5c161870b06ce0bbc009802706f60a5c1b8825909f6464470340139b6a02440098259065e07ea009c1210ad608dc2d140118012004401b838f02da04c40678053002500de004838f070500460048011006e013c11e4037819e06d2018c3710271004e0988607006e318c1a540118022004c0678009026204ac03e4011802201240278009071e05c41c1812d2a550046136801101ba0024067802b071e02f40988031126e05ac1b38c5700ea0bcc2c584ed2a5504e619580f68023004409c40dd81ba014c09cc0cf001204e407a81308273033c09540dd80a6033c06e80090a5d037602980cf01ba04ae004838f0179037602980cf00120374257816b062e10cc21685d7084204acab081ae825717ac26f80f681bb014c06780d5801204c2067c6070361032e06e8086817b04c40da804f019d01f60b5836705e620b203cc131036a0a140b5806785e60d9a02ac16d0262181c0d940378866013c0d9401980fa0354349868b07a90026038812b0012006400482df002d006603c83b8801301c40338669056204e4033812b00e219a414d80cb00f204a4038812b00ce19a414d80cb00f20024206803d00aa0064134813b050a003409787070ca246440e18037058e0a4c09980a50e861be416480bc806f0154305803682770b4c0eb87ac8273096409a82db0d1e1a2400681d7078d04ae033860b024504760bd85b902be168a08ac17b0472179a038c0670fa50026005800880cf0dcc03393b70c16015413d8269004e045404f80b90aea026c038802906860ea42c686a5023a1e5c04b411d81fa186a038c27b004e026c0218070822b09ec013804304f6009c04d8067001209ec01e860b00aa4edc21981150ca204ac149806704f64edc02a801904d21be41d480f5023a37d44eb800c825709ec013830f0df609a418d84f5013a04ac4fa8eb8822b009c3a185e10ef6484204dc259022501c61ef86fd02521bfc0f385c280cf015413d80670c160452033c269003201541b981390276182c13d957b068601c412c882b058e03fc37d80b3013604fc033407184b2171c11c811d00e104fe11f85c280cf015400c856b00ce0a5209dc27b035d04e613d8127835e04961b98058823f18b488f4115822a0d0208bc043004d0456abd926e821f145c28185be80030004a92408580020212084c001023d03de000840481e300040d040ef8002125a076c001159103ae000890881d3000444f40e7800223c2072c00101d5037600083d281b700041da40d9800203a2001c0010005035e000869e819300045e240bf80022aa205cc0010a5102c60008bc8814b000429040a18002185204fc0010a01025e00084c6812b))) (q (ReplayFast.packedGroup 6 0x1c01680f501f6002c0b6816b02c2031423a80450ad200ac10a962101360762042c23d01ee001c00d84ef0016016e283801f8a22029a005c02d003e0c9a003c0d5014a002c065860700b6001c02ec50b0171001e052823d06e20dcc013809f00e254e4327839308ea0174045862d01ae001c6e382b280e30d9c0b5888680b70dc4093400b814a08f406f864900b6143c00580710fd615fc23d847d01ae02740f784ed019a040a038c0a50a1e20d434b806986220762005c0a50a1e002c3f588350d2a18b40ec400b814a143c6e7849f01421044bae800b00c1016e062805b014a017406b8507047a03ec07a80690fd6205ca7a80b880d302942838063047a037c3248dcf0afe028423d84b1037228ba02ec50708fa4f346e1857e80b7029406a805b01ae021423e80130afe1fa40fb947d021a0dc4007830680b7016c04e82bd094e0c2202dc2bd03dd010603480230a1e010402d81f12145016e0819170808301a4020805b047a192402e807105f20aec0a1849080e319b4011850f0d2e20f492c804680b7008c287805b004e010430482b505620b4c0658a57020e0c1c063830480d3010419f800501fe18e402ec33d0d120f6a02dc33d00820cfc188829b01aa1a2431682a5000a08f407f80090c72003c8794047805a47f405c4041807a010402d8817019e037c324833d0dd20cec206884d10ae1fbc19f868905561a4c1ed80270f2a1ff41bd892b0cfa01a2020c05b102e033c05280a7067a0cec023830f0b76010423f405ba40e19240e04047819e006e303801b018500e607980a4804700b40524005804617e402d82ab000a00cc34482d9004a0f34186801108c209843bb871504f20bcc26a403381820422002c05b0d12011c019816502de3fa4023803302ca016c01182ab0bf20b6414e80390212001417982a105c900ce023801100b6008c155868905b20224051803300ba117431787770e2a0bcc13a8ff480bb011c044824880670b6402d868900460aac02380110112028c2fc82f300663c0478b80390212001415040338bf218bc019877f0e6201c4047805d1f0d028e7909009201e3e442cb80ea8113016c01182ab05b20b4c08c40478112011c00c4089804a045c1fa40238c7e008c044805b0d120b641698025014643747d690d505e642c408d80db1fdd046e01280a30046045e0b181fe8147008c02d868905a605bc82d802302de18fc04482d320a60bcc011816f00b60b6416980a32096036c7cd40a385a6008c0b781651fc1008e02d868905a6008c051801100ce0dba051c05b0d120b4c01280a28047016c34482d3004a008c051c04721b9008e02d868905b20b4c00880a3022e0bcc79c80231e2a3cfc7828f3701b700ec1a780da804724e40118f851fd637c47f6402393c61cac39687150e6e036c01141178d1243647a28ff11f6200ec15789e32b26036a051c2d302ce0d9c17f905a80b70b4c18e82d9014600947df805b1e0e05bc7ce405b81460b640128fbf00223ef422e82ad1ca6016c7c481671f39028e051811702fe011c0094117814617e41698011022d04660b3802707f20ada08bc5ed0596054c22885970211028e2fc80a3018200040848331053618b41a4837c814700941208165063500963498025022e18fc051808908a1028e08b82d905a61a4c34384ef0146011c7e290c11ebe03ac00289da822f1a3400640ad870e03f2012c0a3015a1a3434985f708ae000c7e182d1217e13bc1758411064e02bc01382f3004902b616c86930bee115c16780038146124c01d841923b2000a044c0ad0c0e030a038c8f3021100b60f48059040a045c28b81e902f601640168103004e07842dc80070112009c19380bb00e215841459581053d045e0168027014e143c0f48059040a040c0b980bb064e0e4c0388424805b00b40f441038016040c008809d08e9045601e80a70146045438580ab2a16017a08ac0a3015236dc087c70b0155002e0058382820b002ca95410380160de2017c00b005d02b600580ac8203002c0d940ff8016069207ec00b09e903e6005818c81cf002c32040c580160312072c00b02650376005870c81ab002cab140d38016556a067c00b0ccd0336005815c8197002ca7e40c38016198205ec00b07f902de0058742814b002c05240ab801607ca054c00b0a8d029e00585e08147002c28785170bc1007636286bb0039023696b808c80c7002c4c7404d812e021c6db80b8808f0b64031400f872654e423a400b8016011c0078061009a0c4404140498e0e1032007c00f008e002c24785170a061454206810f0cfa0122031c2f900c50136005831a801f197c00b800b8016003c0134045851611d2005c047001600b61bd80588017011c026800b096a00b41b0840d0cfa20b2016c02d008e013425a82f105b60c4c3ff80b901ae5a54043402d809a040425a842d008a002e1b8800a805300b4014409986fe032a039c37f00e50086010802881270dfc10b4091894600a2046d729005102061bf809080f70e7c0144077978e00a2037d277005101b673b802880cb0874014400f80ca003c023804d00860c4425a842d0202129425980f900220b2c1b98089081a136423a85b70a661584145853d005604740c28206801f003c01e8065808e010c1b9800a801f013425a842d01f2011c36f800f009a1b7c14d8101008e) (q (ReplayFast.packedGroup 6 0x7c0168745004a0034392867521520102002c01f000d000e01080030002004c0028029002253ec00680370161004e02d801f049e004a001c02100b6000c0098001004200be0028011005253ec4ae4003804217ec001895d005e1d14014c083000a004401480230c5a446a010c3730002007c016870b004200d42fd4021800209bc1a4824f03c206f40be82450042172c36682770b9d00d639294270e8900b615e80048017002c01a85bf000200b43858094805b006401687c5001100d600d88210f9e0064004400f8e16068a005c0450002001400884ef001a53ec01d800b1b6e02c2005c0830002007c00282bd0b76206498b80230c5a3b4c245800f0c9219b421c8035001500ee00080050022007c15e94fb09920324014812d06f6009c01181131ff605b40b78fbd1eb200ec060807f00d5011600680bf000a13bc6db81a28077030407480d900763d6200accab0029010e0a480148083134400a400f8a82003a01fc0e3002900f6ba8801480730f2c00a403798b20052019c0d1002900c64dc8014805f22ac007402dacfe0052015d1bb001d00a6209800e804b11f40074023861e005200cc3c90029005e285800e80130fbc00a4005802a00b4014812d0046009c002801705be0ad40594005803200142728131036a05a40334005801e00a401180270a0e0064004837104de04b4111831b0d12001411e80fb02d2018c4d5836705fa3de2004c0190052009412c85fb002a16ec41087cf0a86020a001c003007a169c3d980f729f6318c004859b00a6018c05a4019801e0064014c003005200f2012c003004a009c01e8023005302740174025804a007c0578388804b003c283822d06f60382011c00f002a141c187811e803f00b400a401ba3fa003a00cc50703fd005600080150e16025a00ac6f7002a1b1405c801f010e026404991dc802b003c00c809f017247f440a801b003a01dc00a401b8036003a010c0bb002211d200cc01903d6096400fc00f0172142c37b950b00be103200cc00f0032006e37b80b90a16013200cc00f0172142c2ba85bd102a487400e808d002b28cc06b4013820a07fa007c0a5000604540078129001e004c05b81e1049e000c01e942b00da167c00c8015102a487496b810e8033003c00980b703c2093c03683c301ba000c01e87b300e603da00ac0a7017a54242dd84ef0159004e0538003007a003c41d805e801f029c0548003007a003cb2b810e801f003401680a9016e02ac6db84ef00b603f41a48388801b000c385803c800f0784127806e80071b7c000c0010006004400b4003800200f401c8003005a000403c8016800700f400080030ba609fc013830f001a194400780bd000e14c4072925b0fce161c05b82030402210c03a400f807a000c14180f704fe009c18786af0679000e0018539001e0d4402b957a801f000400685d10d1e130a001c03d0002000c003ca2f01e602f2001c001007a01441a8957b001a0a14328804f01ca01241bd807b107602da000c03d0c92034c020800104d2182416f82d301f2032c31d800709de000c007801300a20d44abd837b0e0a55ac04886c1081a1c241e092d30dc9004e0048a2f00260dec26696cd01621c2406483c123ad004e01380ef00260d0c0ab812305960fb41a3401381de004c07b83a1066e0d52009c0ef004e02f41988373099a074c009826508a20e841aa862d007d004e010810b041201941e092b912b9003e00486af01ee09ec1a88027061e1742001c0010c12032c169804101aa00f400780030141003e052800101f218ec00482d30c1209a4069803d017228bc02883512af60dec382809f2ad602442ba866a801704b42764003801209a429c86af000603dc013957b05020d0c005862d0985002e015800f06be0c1a003c0010c12002a000c0010082034c00384a106e203dc26d83352ad60e8a003c02701aa0054a9c85ec800702841b886af01ed000600180f7000219b41b983710026009c31680d5001e010c343800500e208f2001c04100021a24069831d06720cd41aa956b07410006020803d000e0b6408085f10c0e006407b80010046001401280030036447a001c029003e0c9c0578027061e3f04001911a8053141c19380af004e0c3c7e0849322350096052805d0445008e011850f06e60182000c03d0082001c16c81010be2181c00c80f70002008c012881b107201a46ee4025808e008a000c4ef003203dc16c8649000a1a54419883d03ee4964000802500370c3c0ec40019f8244a485e82f900023ffa00cc2d90c921abc00c84ef0036001434a8833107a07dc92c802509960d1c25083d5061e0be401982b8804b13bc05280b929ea16f415e854d2506035a00dc02d014228bc022810280331abc16c8019000a009401680a1145e01840ee8203006d006626d81370942044419a83a2800f08f4003801b005a00640148055026d00a60b6816b0bda009c1bd80310662061c389401b847a001c01e80410d5e029405080b90a160064517925b0b1e006c014816b008b0444101805909bd00a611e804b031e02e406285ed081a040c01380f502da05841bd852d013e00a493580868037010409b82ed02220cd41cd40198022181c005c0cb0031001e11e80f7000e021400d800b008a04dc01681f4808b00b40b6816b061500ae1b8837300f9002e00d823d01ee) (ReplayFast.packedGroup 3 0x2000c0068005012a00dc02f803f0bf50016002801b10421f3c01c8008800b000c000801b103231542ba8005004e0034928837101d90016000800d0046001c0058005003200e402f87248017003404a803d006600742fd4007801a020400280070d8a0252003c0030046003404a801f00620054078808b0059001600180170046010a001c0010006007c002802d044202fc005826b00be509c00740058002000c05f800b04d616ec40a921d001a068c96b805e8007002c000870b0002001c00180050bf616ec40a81f70e4a00ac0178744800f000c00285fb01ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37663 : (runProg 6 (evenMask 217) (s37663,get4 s37663 0) p37663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h46 h56 h64 h78 h87 h88 h91 h92 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s37663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R Z7139 u30 30),(R u1 Z3 1)⟩,⟨(R u92 Z603 92),(R Z4752 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u128 Z1667 128),Z5241,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2530 49),Z6138,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z155,(R Z4032 u112 112),(R (R Z7351 u16 16) u122 122),Z155⟩,⟨Z926,(R Z4878 u112 112),Z926,Z926⟩,⟨(R u45 Z1905 45),Z5376,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 Z2841 56),Z6372,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z292,(R Z4186 u78 78),(R (R Z7634 u30 30) u88 88),Z292⟩,⟨(R u87 Z1194 87),Z5010,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2058,Z5616,Z2058,Z2058⟩,⟨Z3237,Z6713,Z3237,Z3237⟩⟩,⟨⟨Z429,(R Z4534 u112 112),Z429,Z429⟩,⟨Z1477,(R Z5121 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2310 45),(R Z5810 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3496,(R Z6879 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R (R Z7186 u16 16) u122 122),(R u65 Z28 65)⟩,⟨(R u109 Z664 109),Z4775,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,(R Z5272 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2614 113),Z6218,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z178,Z4080,(R (R Z7389 u16 16) u116 116),Z178⟩,⟨Z993,(R Z4912 u78 78),Z993,Z993⟩,⟨Z1970,(R (R Z5438 u22 22) u112 112),Z1970,Z1970⟩,⟨(R u49 Z2902 49),Z6436,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z330,Z4246,(R Z7674 u88 88),Z330⟩,⟨Z1279,Z5035,Z1279,Z1279⟩,⟨(R (R Z2096 u112 112) u120 120),Z5710,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3325,Z6745,Z3325,Z3325⟩⟩,⟨⟨Z473,Z4567,Z473,Z473⟩,⟨Z1516,(R (R Z5152 u78 78) u112 112),Z1516,Z1516⟩,⟨(R u109 Z2327 109),Z5895,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3553,(R Z6926 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R (R Z7263 u30 30) u122 122),(R u1 Z45 1)⟩,⟨Z758,(R Z4805 u22 22),Z758,Z758⟩,⟨(R u43 Z1802 43),Z5296,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2718 113),(R Z6266 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4120,(R Z7431 u88 88),(R u1 Z195 1)⟩,⟨(R Z1067 u22 22),(R Z4932 u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1992,(R Z5472 u22 22),Z1992,Z1992⟩,⟨(R u45 Z3115 45),Z6504,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z354,(R (R Z4351 u22 22) u112 112),(R Z7770 u30 30),Z354⟩,⟨(R u92 Z1334 92),(R Z5065 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2199,(R Z5738 u112 112),Z2199,Z2199⟩,⟨Z3385,Z6787,Z3385,Z3385⟩⟩,⟨⟨Z505,Z4648,Z505,Z505⟩,⟨Z1572,(R Z5176 u78 78),Z1572,Z1572⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6002,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3595,(R (R Z6977 u88 88) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R (R Z7311 u16 16) u30 30),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4853,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z5325 u22 22),Z1858,Z1858⟩,⟨(R Z2781 u120 120),(R Z6314 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z256,(R Z4150 u78 78),(R (R Z7503 u30 30) u88 88),Z256⟩,⟨Z1141,(R Z4965 u22 22),Z1141,Z1141⟩,⟨Z2038,(R (R Z5502 u22 22) u112 112),Z2038,Z2038⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6590 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z383,Z4447,(R Z7791 u30 30),Z383⟩,⟨(R (R u27 Z1382 27) u28 28),(R Z5087 u78 78),(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u107 Z2232 107),Z5767,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3451,Z6833,Z3451,Z3451⟩⟩,⟨⟨(R u107 Z545 107),(R Z4708 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1613 87),Z5206,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2513 113),(R Z6066 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3654,(R Z7053 u16 16),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,Z7155,(R u1 Z12 1)⟩,⟨Z618,(R Z4758 u78 78),Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5258,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2555 113),Z6158,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z160,(R Z4050 u78 78),(R (R (R Z7365 u16 16) u30 30) u116 116),Z160⟩,⟨Z931,(R Z4889 u112 112),Z931,Z931⟩,⟨(R u109 Z1925 109),Z5384,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2847 56),(R Z6384 u116 116),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4204,(R (R Z7652 u30 30) u88 88),(R Z298 u78 78)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5014,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2062,Z5631,Z2062,Z2062⟩,⟨(R Z3263 u123 123),(R Z6722 u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z4548,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1488 u30 30),(R Z5138 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2314 109),(R Z5823 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3505,(R Z6889 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,Z7196,(R u65 Z32 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z4779 u112 112),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1774,Z5278,Z1774,Z1774⟩,⟨(R u56 Z2635 56),(R Z6236 u16 16),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z183,Z4084,(R Z7399 u88 88),Z183⟩,⟨Z1001,(R (R Z4916 u78 78) u112 112),Z1001,Z1001⟩,⟨Z1976,(R Z5455 u22 22),Z1976,Z1976⟩,⟨Z2953,(R (R Z6458 u30 30) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u87 Z334 87),(R Z4254 u22 22),(R (R Z7679 u88 88) u116 116),(R u87 Z334 87)⟩,⟨(R Z1302 u91 91),(R Z5042 u112 112),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2102,Z5716,Z2102,Z2102⟩,⟨Z3339,(R Z6764 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z477,(R Z4571 u112 112),Z477,Z477⟩,⟨Z1550,(R Z5158 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2363 109),Z5962,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3560,Z6935,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7281 u122 122),(R u65 Z65 65)⟩,⟨Z774,(R Z4812 u22 22),Z774,Z774⟩,⟨(R u107 Z1819 107),Z5302,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2734,(R (R Z6276 u16 16) u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z207 1),(R Z4128 u78 78),Z7438,(R u1 Z207 1)⟩,⟨Z1076,Z4941,Z1076,Z1076⟩,⟨Z1996,(R Z5480 u22 22),Z1996,Z1996⟩,⟨(R u45 Z3125 45),Z6518,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z360,(R Z4366 u22 22),(R Z7776 u30 30),Z360⟩,⟨Z1339,(R Z5071 u78 78),Z1339,Z1339⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z5746 u112 112),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3399,Z6795,Z3399,Z3399⟩⟩,⟨⟨Z509,Z4672,Z509,Z509⟩,⟨(R u27 Z1578 27),(R Z5182 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2495 49),(R Z6012 u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3616,(R Z7002 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3934,(R (R Z7323 u16 16) u30 30),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4859,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,(R Z5347 u112 112),Z1864,Z1864⟩,⟨Z2785,(R Z6330 u116 116),Z2785,Z2785⟩⟩,⟨⟨(R Z268 u22 22),(R Z4158 u78 78),(R Z7517 u116 116),(R Z268 u22 22)⟩,⟨(R Z1145 u88 88),Z4983,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2046,Z5600,Z2046,Z2046⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6618,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z390,Z4513,Z7820,Z390⟩,⟨(R u27 Z1386 27),(R (R Z5093 u22 22) u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2239 107),(R Z5774 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3456,(R Z6850 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R Z559 u91 91),Z4735,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1625,(R Z5212 u22 22),Z1625,Z1625⟩,⟨(R u113 Z2517 113),Z6092,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3671,(R Z7065 u16 16),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R Z7173 u16 16),(R u65 Z20 65)⟩,⟨(R u45 Z628 45),(R Z4762 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,Z5262,Z1731,Z1731⟩,⟨(R u49 Z2576 49),Z6178,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z165,(R Z4062 u22 22),(R Z7371 u16 16),Z165⟩,⟨Z936,(R Z4897 u112 112),Z936,Z936⟩,⟨Z1947,Z5407,Z1947,Z1947⟩,⟨(R u56 Z2856 56),(R Z6402 u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z305,Z4216,(R (R Z7656 u30 30) u88 88),Z305⟩,⟨(R u56 Z1220 56),Z5020,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2066 56),(R Z5638 u112 112),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u128 (R (R Z3314 u112 112) u120 120) 128),Z6727,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩,⟨⟨Z460,Z4557,Z460,Z460⟩,⟨Z1493,(R Z5142 u78 78),Z1493,Z1493⟩,⟨(R u109 Z2319 109),(R Z5831 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R (R Z7229 u30 30) u88 88),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4786,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1779,Z5284,Z1779,Z1779⟩,⟨(R u49 Z2682 49),(R (R Z6248 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z187,Z4097,Z7405,Z187⟩,⟨(R u92 Z1017 92),(R Z4922 u22 22),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1983,(R Z5462 u22 22),Z1983,Z1983⟩,⟨(R Z2970 u60 60),(R Z6470 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z341,(R Z4330 u22 22),(R Z7699 u30 30),Z341⟩,⟨Z1307,(R Z5050 u112 112),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5726,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3357,(R (R Z6770 u16 16) u30 30),Z3357,Z3357⟩⟩,⟨⟨Z484,Z4586,Z484,Z484⟩,⟨Z1558,(R Z5164 u78 78),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5976,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3570,Z6943,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R (R Z7298 u16 16) u30 30),(R u65 Z69 65)⟩,⟨Z809,Z4831,Z809,Z809⟩,⟨Z1833,(R Z5314 u22 22),Z1833,Z1833⟩,⟨(R u56 Z2748 56),(R (R Z6286 u16 16) u122 122),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4138 u78 78),(R (R Z7456 u30 30) u116 116),(R u65 Z227 65)⟩,⟨Z1127,(R Z4953 u22 22),Z1127,Z1127⟩,⟨Z2020,(R Z5488 u22 22),Z2020,Z2020⟩,⟨(R u109 Z3141 109),(R Z6570 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z369,Z4428,(R (R Z7780 u30 30) u122 122),Z369⟩,⟨(R u92 Z1347 92),(R Z5077 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2214 43),Z5755,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3417,(R Z6804 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u43 Z519 43),Z4688,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1585 27),(R Z5193 u22 22),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u49 Z2505 49),(R Z6022 u122 122),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,(R Z7006 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R (R Z7336 u16 16) u88 88),(R u65 Z127 65)⟩,⟨Z883,(R Z4863 u112 112),Z883,Z883⟩,⟨(R (R Z1884 u108 108) u116 116),Z5365,(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R u56 Z2792 56),Z6340,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4165 u78 78),(R Z7552 u116 116),(R Z272 u22 22)⟩,⟨(R u87 Z1186 87),Z4989,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,Z5606,Z2050,Z2050⟩,⟨(R u128 Z3199 128),(R Z6654 u116 116),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z400 u88 88),Z4520,(R (R Z7835 u116 116) u122 122),(R Z400 u88 88)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u43 Z2246 43),(R Z5782 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3464,Z6857,Z3464,Z3464⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4741,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5217 u22 22) u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2522,Z6110,Z2522,Z2522⟩,⟨Z3680,Z7079,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R (R Z7179 u16 16) u30 30),(R u65 Z24 65)⟩,⟨(R u109 Z657 109),Z4768,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z5268,Z1754,Z1754⟩,⟨(R u49 Z2587 49),(R Z6198 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z173,Z4072,(R Z7384 u16 16),Z173⟩,⟨(R Z986 u91 91),(R (R Z4906 u22 22) u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1964 u46 46),(R Z5432 u22 22),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6422,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z321 u23 23),Z4228,(R Z7667 u88 88),(R Z321 u23 23)⟩,⟨(R u27 Z1255 27),Z5029,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2076,(R Z5646 u112 112),Z2076,Z2076⟩,⟨Z3320,(R Z6736 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z466,Z4562,Z466,Z466⟩,⟨Z1499,(R Z5148 u78 78),Z1499,Z1499⟩,⟨(R u109 Z2323 109),(R Z5855 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3546,Z6911,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,Z7242,(R u1 Z41 1)⟩,⟨Z752,(R Z4794 u112 112),Z752,Z752⟩,⟨Z1784,Z5290,Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R (R Z6258 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z191,(R Z4102 u112 112),(R (R Z7425 u30 30) u88 88),Z191⟩,⟨Z1042,Z4928,Z1042,Z1042⟩,⟨Z1988,(R Z5466 u22 22),Z1988,Z1988⟩,⟨Z3105,(R Z6484 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z345 87),(R Z4344 u22 22),(R Z7707 u116 116),(R u87 Z345 87)⟩,⟨Z1327,(R Z5060 u78 78),Z1327,Z1327⟩,⟨Z2155,Z5732,Z2155,Z2155⟩,⟨Z3375,(R Z6781 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z495,Z4616,Z495,Z495⟩,⟨(R Z1568 u78 78),(R Z5170 u78 78),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5986,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3578,(R (R Z6973 u30 30) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R Z7303 u16 16),Z88⟩,⟨(R (R Z826 u78 78) u112 112),Z4837,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1850,(R Z5319 u22 22),Z1850,Z1850⟩,⟨Z2777,Z6298,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z237 65),(R Z4146 u78 78),Z7471,(R u65 Z237 65)⟩,⟨Z1131,(R Z4959 u22 22),Z1131,Z1131⟩,⟨Z2029,(R (R Z5494 u22 22) u112 112),Z2029,Z2029⟩,⟨(R u109 Z3150 109),(R Z6578 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z378 u16 16),Z4432,(R (R Z7785 u30 30) u122 122),(R Z378 u16 16)⟩,⟨(R u27 Z1372 27),(R Z5081 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2222 43),Z5761,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3434,(R Z6822 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u43 Z530 43),(R Z4702 u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1601,Z5199,Z1601,Z1601⟩,⟨(R u113 Z2509 113),Z6044,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3637,Z7024,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z4008,(R (R Z7340 u16 16) u88 88),Z141⟩,⟨(R Z908 u22 22),Z4870,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1889 u108 108) u116 116),Z5372,(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R u87 Z2831 87),(R Z6356 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z283,(R (R Z4170 u78 78) u112 112),(R (R Z7600 u30 30) u116 116),Z283⟩,⟨(R u87 Z1190 87),Z5004,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z5610,Z2054,Z2054⟩,⟨(R Z3232 u64 64),(R (R Z6682 u116 116) u122 122),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z404 u88 88),Z4530,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5117 u78 78),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2306 45),(R Z5797 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3489,Z6871,Z3489,Z3489⟩⟩,⟨⟨(R u92 Z594 92),(R Z4746 u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1657 92),Z5237,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2526 49),(R Z6124 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3686,(R Z7110 u88 88),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R (R Z7140 u30 30) u116 116),(R u1 Z4 1)⟩,⟨(R u92 Z605 92),(R (R Z4753 u22 22) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u128 (R u92 Z1670 92) 128),(R Z5242 u112 112),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u49 Z2531 49),(R Z6150 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z156,Z4044,(R (R Z7362 u16 16) u30 30),Z156⟩,⟨Z927,Z4883,Z927,Z927⟩,⟨Z1913,(R Z5377 u112 112),Z1913,Z1913⟩,⟨(R u56 Z2843 56),Z6374,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4188 u78 78),(R Z7635 u88 88),(R Z294 u78 78)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5011,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u56 Z2059 56),Z5619,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u128 Z3239 128),(R Z6715 u16 16),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4535 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1483,(R (R Z5122 u78 78) u112 112),Z1483,Z1483⟩,⟨(R u45 Z2311 45),Z5816,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3498,(R Z6885 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7190 u88 88),(R u65 Z29 65)⟩,⟨(R Z665 u78 78),Z4776,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1770,Z5275,Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z6222,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z179,Z4081,(R (R (R Z7390 u16 16) u116 116) u122 122),Z179⟩,⟨Z995,(R Z4913 u78 78),Z995,Z995⟩,⟨Z1972,(R Z5441 u22 22),Z1972,Z1972⟩,⟨(R u113 Z2937 113),Z6438,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z331,Z4248,(R Z7675 u88 88),Z331⟩,⟨Z1287,Z5036,Z1287,Z1287⟩,⟨(R (R Z2099 u112 112) u120 120),Z5711,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3327,(R Z6755 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z474,Z4568,Z474,Z474⟩,⟨Z1517,(R Z5155 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2328 109),Z5899,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3555,(R (R Z6927 u16 16) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3849,(R Z7267 u116 116),(R u65 Z62 65)⟩,⟨Z764,(R Z4807 u22 22),Z764,Z764⟩,⟨(R u43 Z1804 43),Z5297,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2719 113),(R Z6270 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4122 u78 78),(R (R Z7432 u88 88) u122 122),(R u1 Z200 1)⟩,⟨(R u87 Z1070 87),Z4935,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1993,(R Z5473 u22 22),Z1993,Z1993⟩,⟨(R u45 Z3117 45),Z6506,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z356,(R (R Z4352 u22 22) u112 112),(R (R Z7771 u30 30) u116 116),Z356⟩,⟨(R u92 Z1335 92),(R Z5066 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R (R Z2202 u108 108) u122 122),Z5741,(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨Z3388,(R Z6788 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z506 u78 78),Z4652,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1573 27),(R Z5177 u78 78),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2490 49),Z6006,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R Z6978 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R Z7314 u16 16),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4854 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z5326 u22 22),Z1859,Z1859⟩,⟨(R Z2782 u120 120),Z6318,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z258,(R Z4151 u78 78),(R Z7506 u88 88),Z258⟩,⟨(R Z1142 u88 88),Z4980,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,(R Z5508 u22 22),Z2041,Z2041⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6594 u30 30) u122 122),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z384,Z4448,(R (R Z7794 u30 30) u122 122),Z384⟩,⟨(R (R u27 Z1383 27) u28 28),(R (R Z5089 u22 22) u78 78),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u107 Z2234 107),Z5768,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3452,(R Z6834 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u107 Z547 107),Z4732,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1614,Z5207,Z1614,Z1614⟩,⟨(R u113 Z2514 113),Z6070,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3656,(R (R Z7056 u16 16) u88 88),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7159,(R u1 Z14 1)⟩,⟨(R u45 Z622 45),(R Z4759 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5259,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6170 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z161,(R Z4052 u78 78),(R (R Z7366 u16 16) u30 30),Z161⟩,⟨Z932,Z4892,Z932,Z932⟩,⟨(R u109 Z1931 109),Z5391,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2850 56),Z6386,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4210,(R (R Z7653 u30 30) u88 88),(R Z299 u78 78)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5015,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u56 Z2063 56),Z5632,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6723,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4552,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1489 u30 30),(R Z5139 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),Z5826,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3506,(R Z6892 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7206 u30 30),(R u65 Z34 65)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z4782,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1775,Z5279,Z1775,Z1775⟩,⟨(R u56 Z2640 56),(R Z6242 u16 16),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z184,Z4088,Z7400,Z184⟩,⟨Z1002,(R Z4919 u78 78),Z1002,Z1002⟩,⟨Z1979,(R Z5456 u22 22),Z1979,Z1979⟩,⟨Z2963,(R (R Z6460 u30 30) u88 88),Z2963,Z2963⟩⟩,⟨⟨Z335,(R Z4256 u22 22),(R Z7682 u88 88),Z335⟩,⟨(R Z1304 u91 91),Z5045,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5719,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3351,(R Z6765 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z478,(R Z4572 u112 112),Z478,Z478⟩,⟨Z1552,(R Z5159 u78 78),Z1552,Z1552⟩,⟨(R (R Z2381 u78 78) u112 112),Z5970,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3563,Z6939,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7293 u16 16),(R u65 Z66 65)⟩,⟨Z775,Z4827,Z775,Z775⟩,⟨(R u107 Z1827 107),(R Z5305 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2736 56),(R Z6278 u16 16),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4130 u22 22) u78 78),(R Z7439 u116 116),(R u65 Z221 65)⟩,⟨(R u87 Z1082 87),Z4942,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2008,(R Z5482 u22 22),Z2008,Z2008⟩,⟨(R u109 Z3134 109),Z6522,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z363,(R Z4367 u22 22),(R (R Z7777 u30 30) u116 116),Z363⟩,⟨Z1341,(R Z5072 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2210 43),Z5752,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3403,(R Z6797 u30 30),Z3403,Z3403⟩⟩,⟨⟨(R Z510 u78 78),(R Z4673 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1579 27),(R (R Z5185 u78 78) u112 112),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2497 49),Z6014,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3617,(R Z7003 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,(R (R Z7327 u16 16) u116 116),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4860,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,Z5350,Z1867,Z1867⟩,⟨(R Z2786 u120 120),(R Z6332 u116 116),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z269,(R Z4160 u78 78),(R Z7531 u30 30),Z269⟩,⟨Z1146,Z4984,Z1146,Z1146⟩,⟨Z2047,Z5601,Z2047,Z2047⟩,⟨(R u128 Z3186 128),(R Z6622 u122 122),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z392,Z4514,(R Z7828 u122 122),Z392⟩,⟨(R u92 Z1450 92),(R (R Z5094 u22 22) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z5777,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3458,(R (R Z6851 u30 30) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z565,(R Z4736 u22 22),Z565,Z565⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5213 u22 22),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2518 113),(R Z6096 u122 122),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3672,Z7068,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7175 u16 16),(R u65 Z21 65)⟩,⟨(R u45 Z631 45),(R (R Z4763 u78 78) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,(R Z5263 u112 112),Z1742,Z1742⟩,⟨(R u49 Z2577 49),Z6182,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z166,(R Z4064 u22 22),(R (R Z7378 u16 16) u116 116),Z166⟩,⟨(R Z959 u23 23),Z4903,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1956,(R Z5410 u112 112),Z1956,Z1956⟩,⟨(R u56 Z2859 56),(R Z6404 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z309,Z4220,(R (R Z7657 u30 30) u88 88),Z309⟩,⟨(R u56 Z1221 56),Z5023,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2067,Z5641,Z2067,Z2067⟩,⟨Z3317,(R Z6732 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z462,Z4558,Z462,Z462⟩,⟨Z1494,(R (R Z5143 u78 78) u112 112),Z1494,Z1494⟩,⟨(R u109 Z2320 109),Z5837,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3522,(R Z6901 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R Z7234 u88 88),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4788,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1780,Z5285,Z1780,Z1780⟩,⟨(R u49 Z2688 49),(R Z6250 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z188,Z4099,(R Z7406 u116 116),Z188⟩,⟨(R u92 Z1023 92),Z4924,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1984,(R Z5463 u22 22),Z1984,Z1984⟩,⟨(R u43 (R u27 Z3015 27) 43),(R (R Z6474 u88 88) u116 116),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4332 u22 22),(R (R Z7700 u30 30) u116 116),(R u87 Z342 87)⟩,⟨Z1315,Z5056,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5727 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3359,(R (R Z6774 u16 16) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z485,Z4588,Z485,Z485⟩,⟨Z1563,(R Z5165 u78 78),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5978,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3572,(R Z6950 u30 30),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7300 u16 16),(R u65 Z70 65)⟩,⟨Z811,Z4832,Z811,Z811⟩,⟨Z1837,(R Z5316 u22 22),Z1837,Z1837⟩,⟨Z2768,(R (R Z6288 u16 16) u122 122),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z231 65),(R Z4139 u78 78),(R (R Z7459 u30 30) u122 122),(R u65 Z231 65)⟩,⟨Z1128,(R Z4955 u22 22),Z1128,Z1128⟩,⟨Z2021,(R (R Z5489 u22 22) u112 112),Z2021,Z2021⟩,⟨(R u109 Z3143 109),(R Z6572 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z372,Z4429,(R (R Z7782 u30 30) u116 116),Z372⟩,⟨Z1350,(R Z5078 u78 78),Z1350,Z1350⟩,⟨(R u43 Z2216 43),(R Z5756 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3420,Z6812,Z3420,Z3420⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4690,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1588,Z5195,Z1588,Z1588⟩,⟨(R u113 Z2506 113),Z6032,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3632,(R (R Z7007 u30 30) u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R (R Z7337 u16 16) u88 88),(R u65 Z128 65)⟩,⟨(R Z904 u22 22),Z4866,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1885 u108 108),Z5367,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u56 Z2793 56),(R Z6342 u122 122),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4166 u78 78),(R Z7564 u122 122),(R Z273 u22 22)⟩,⟨(R u87 Z1187 87),Z4990,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,Z5607,Z2051,Z2051⟩,⟨(R u128 Z3200 128),Z6658,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z401,Z4524,Z7837,Z401⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5100 u22 22) u78 78),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u43 Z2247 43),Z5788,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3465,Z6863,Z3465,Z3465⟩⟩,⟨⟨(R Z589 u28 28),Z4743,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5220 u22 22),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),Z6112,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3682,(R Z7086 u30 30),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7182 u16 16),(R u65 Z25 65)⟩,⟨(R u109 Z659 109),Z4771,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,Z5269,Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z6202,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z174,Z4077,(R Z7385 u16 16),Z174⟩,⟨Z989,(R Z4908 u78 78),Z989,Z989⟩,⟨(R Z1965 u46 46),(R Z5433 u22 22),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6426,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z323 u23 23),Z4232,(R (R Z7668 u88 88) u116 116),(R Z323 u23 23)⟩,⟨(R u27 Z1258 27),Z5030,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2079,Z5652,Z2079,Z2079⟩,⟨Z3321,(R Z6739 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z470,Z4564,Z470,Z470⟩,⟨Z1513,(R Z5149 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2324 109),(R Z5856 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3547,(R Z6917 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R Z7257 u30 30),(R u1 Z42 1)⟩,⟨Z753,Z4797,Z753,Z753⟩,⟨(R u43 Z1789 43),Z5291,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),(R (R Z6260 u16 16) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z192,(R Z4103 u112 112),(R Z7428 u88 88),Z192⟩,⟨(R (R Z1063 u22 22) u23 23),Z4929,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1989,(R Z5467 u22 22),Z1989,Z1989⟩,⟨(R u45 Z3108 45),(R (R Z6486 u88 88) u122 122),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4348 u22 22),Z7708,(R u87 Z346 87)⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5062 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨Z2175,(R Z5733 u112 112),Z2175,Z2175⟩,⟨Z3378,Z6782,Z3378,Z3378⟩⟩,⟨⟨Z499,Z4624,Z499,Z499⟩,⟨(R Z1569 u78 78),(R Z5171 u78 78),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z5994 u30 30),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3579,(R Z6974 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R Z7304 u16 16),(R u1 Z89 1)⟩,⟨(R (R Z827 u78 78) u112 112),Z4849,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1852,(R Z5320 u22 22),Z1852,Z1852⟩,⟨Z2778,Z6300,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),(R Z4147 u78 78),(R Z7474 u116 116),(R u65 Z239 65)⟩,⟨Z1138,(R Z4960 u22 22),Z1138,Z1138⟩,⟨Z2032,(R Z5497 u22 22),Z2032,Z2032⟩,⟨(R u109 Z3151 109),(R (R Z6582 u30 30) u116 116),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z379 u16 16),Z4444,(R (R Z7787 u30 30) u116 116),(R Z379 u16 16)⟩,⟨(R u27 Z1373 27),(R Z5082 u78 78),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u43 Z2223 43),Z5762,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3436,(R Z6823 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4703 u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u87 Z1606 87),Z5200,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2510 113),Z6050,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R Z7025 u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z149,Z4012,(R (R (R Z7341 u16 16) u88 88) u122 122),Z149⟩,⟨Z920,(R Z4871 u112 112),Z920,Z920⟩,⟨Z1890,Z5373,Z1890,Z1890⟩,⟨(R u87 Z2832 87),Z6358,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z285,(R (R Z4172 u78 78) u112 112),Z7619,Z285⟩,⟨(R u87 Z1191 87),Z5005,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2055 56),Z5611,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z3234 u64 64),Z6690,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z405 u88 88),Z4531,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5118 u78 78),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2307 45),(R Z5802 u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3491,(R Z6872 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u92 Z597 92),Z4749,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5238,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u49 Z2527 49),Z6126,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3688,(R Z7111 u88 88),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R Z7141 u30 30),(R u1 Z8 1)⟩,⟨(R u92 Z608 92),(R Z4755 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1678,Z5245,Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R Z6152 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z158,Z4046,(R (R Z7363 u16 16) u30 30),Z158⟩,⟨Z929,(R Z4884 u112 112),Z929,Z929⟩,⟨(R u109 Z1918 109),Z5380,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2844 56),Z6378,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4192,(R Z7639 u88 88),(R Z295 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5012,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2060,Z5626,Z2060,Z2060⟩,⟨(R u128 Z3241 128),Z6716,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4536 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1484,(R Z5125 u78 78),Z1484,Z1484⟩,⟨(R (R u45 Z2312 45) u46 46),Z5817,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3500,Z6886,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R Z7193 u30 30),(R u65 Z30 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4777,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1771,Z5276,Z1771,Z1771⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z6226 u122 122),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z180,Z4082,(R Z7392 u16 16),Z180⟩,⟨Z996,(R Z4914 u78 78),Z996,Z996⟩,⟨Z1973,(R Z5442 u22 22),Z1973,Z1973⟩,⟨(R (R Z2942 u122 122) u123 123),Z6440,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R u87 Z332 87),Z4250,(R (R Z7676 u88 88) u122 122),(R u87 Z332 87)⟩,⟨Z1299,(R Z5037 u112 112),Z1299,Z1299⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z5712 u112 112),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z3328,Z6758,Z3328,Z3328⟩⟩,⟨⟨Z475,(R Z4569 u112 112),Z475,Z475⟩,⟨Z1518,(R Z5156 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2360 109),Z5923,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3557,(R Z6928 u16 16),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7274,(R u65 Z63 65)⟩,⟨Z772,(R (R Z4808 u22 22) u112 112),Z772,Z772⟩,⟨(R u107 Z1815 107),(R Z5298 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2720 113),(R Z6272 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4124 u78 78),(R Z7435 u30 30),(R u1 Z201 1)⟩,⟨(R u87 Z1071 87),Z4936,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1994,(R (R Z5476 u22 22) u112 112),Z1994,Z1994⟩,⟨(R u45 Z3121 45),Z6510,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z357,(R Z4362 u22 22),(R Z7773 u30 30),Z357⟩,⟨(R u92 Z1336 92),(R Z5067 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2203 u108 108),Z5742,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3392,Z6790,Z3392,Z3392⟩⟩,⟨⟨(R Z507 u78 78),(R Z4656 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1575,(R (R Z5178 u78 78) u112 112),Z1575,Z1575⟩,⟨(R u49 Z2491 49),Z6008,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3614,(R Z6979 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R (R Z7315 u16 16) u116 116),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4857,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,Z5341,Z1862,Z1862⟩,⟨(R Z2783 u120 120),Z6320,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z262,(R Z4152 u78 78),(R (R Z7507 u88 88) u116 116),Z262⟩,⟨(R Z1143 u88 88),Z4981,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2043,Z5598,Z2043,Z2043⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6610 u116 116),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z386,(R Z4452 u112 112),(R (R Z7810 u116 116) u122 122),Z386⟩,⟨(R (R u27 Z1384 27) u28 28),(R (R Z5091 u22 22) u78 78),(R (R u27 Z1384 27) u28 28),(R (R u27 Z1384 27) u28 28)⟩,⟨(R u107 Z2235 107),(R Z5769 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3454,Z6835,Z3454,Z3454⟩⟩,⟨⟨(R u107 Z551 107),(R Z4733 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1618 87),(R Z5209 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),Z6072,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3660,(R (R Z7059 u16 16) u30 30),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7160,(R u1 Z18 1)⟩,⟨(R u45 Z625 45),(R Z4760 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5260,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z6172 u16 16),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z162,Z4054,(R (R Z7367 u16 16) u30 30),Z162⟩,⟨Z933,Z4893,Z933,Z933⟩,⟨Z1939,Z5396,Z1939,Z1939⟩,⟨(R u56 Z2852 56),Z6390,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z300,Z4212,(R (R Z7654 u30 30) u88 88),Z300⟩,⟨Z1218,(R Z5016 u112 112),Z1218,Z1218⟩,⟨Z2064,(R Z5633 u112 112),Z2064,Z2064⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6724,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z455,Z4554,Z455,Z455⟩,⟨(R Z1490 u30 30),(R Z5140 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),Z5827,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z7221,Z35⟩,⟨Z724,Z4783,Z724,Z724⟩,⟨Z1776,(R Z5280 u112 112),Z1776,Z1776⟩,⟨(R u56 Z2647 56),(R Z6244 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z185,Z4092,(R Z7402 u30 30),Z185⟩,⟨Z1005,(R Z4920 u78 78),Z1005,Z1005⟩,⟨Z1981,(R Z5458 u22 22),Z1981,Z1981⟩,⟨Z2964,(R Z6462 u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u87 Z336 87),Z4274,(R (R Z7683 u88 88) u122 122),(R u87 Z336 87)⟩,⟨Z1305,Z5046,Z1305,Z1305⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5723,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3352,(R (R Z6767 u16 16) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z480,Z4582,Z480,Z480⟩,⟨Z1554,(R (R Z5160 u78 78) u112 112),Z1554,Z1554⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5972,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3564,Z6940,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R (R Z7295 u16 16) u88 88),(R u65 Z67 65)⟩,⟨Z776,Z4828,Z776,Z776⟩,⟨(R u107 Z1828 107),(R Z5306 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2745 56),(R Z6280 u16 16),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4132 u22 22) u78 78),(R Z7453 u30 30),(R u65 Z225 65)⟩,⟨Z1093,Z4945,Z1093,Z1093⟩,⟨Z2017,(R (R Z5483 u22 22) u112 112),Z2017,Z2017⟩,⟨(R u109 Z3137 109),(R Z6526 u122 122),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z365,(R Z4368 u22 22),(R Z7778 u30 30),Z365⟩,⟨(R u92 Z1344 92),(R (R Z5073 u22 22) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2212 43),Z5753,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3412,Z6800,Z3412,Z3412⟩⟩,⟨⟨(R Z511 u78 78),(R Z4675 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1582,(R (R Z5186 u78 78) u112 112),Z1582,Z1582⟩,⟨(R u49 Z2499 49),Z6016,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3618,(R (R Z7004 u30 30) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3978 u78 78),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4861,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1870,Z5351,Z1870,Z1870⟩,⟨Z2787,Z6334,Z2787,Z2787⟩⟩,⟨⟨(R Z270 u22 22),(R Z4162 u78 78),(R (R Z7534 u30 30) u116 116),(R Z270 u22 22)⟩,⟨(R Z1147 u88 88),Z4985,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2048,Z5602,Z2048,Z2048⟩,⟨(R u128 Z3188 128),(R Z6624 u122 122),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z394,Z4515,(R Z7833 u116 116),Z394⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5095 u22 22) u78 78),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u43 Z2243 43),Z5778,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3460,(R Z6852 u30 30),Z3460,Z3460⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4738,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5214 u22 22),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),Z6102,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3675,Z7075,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R (R Z7176 u16 16) u88 88),(R u65 Z22 65)⟩,⟨(R u45 Z633 45),(R Z4766 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1745,Z5266,Z1745,Z1745⟩,⟨(R u49 Z2578 49),(R Z6186 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z167,Z4069,(R Z7379 u16 16),Z167⟩,⟨(R u87 Z968 87),(R Z4904 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1959,(R Z5411 u112 112),Z1959,Z1959⟩,⟨(R (R u56 Z2861 56) u64 64),Z6406,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z315,Z4224,(R (R (R Z7658 u30 30) u88 88) u122 122),Z315⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5024 u112 112),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u56 Z2068 56),Z5642,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3318,Z6733,Z3318,Z3318⟩⟩,⟨⟨Z463,Z4559,Z463,Z463⟩,⟨Z1497,(R Z5146 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2321 109),(R Z5838 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3524,Z6902,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R (R Z7236 u88 88) u122 122),(R u1 Z39 1)⟩,⟨(R Z749 u16 16),Z4789,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,Z5286,Z1781,Z1781⟩,⟨(R u49 Z2694 49),(R Z6252 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z189,Z4100,Z7417,Z189⟩,⟨(R u92 Z1029 92),Z4926,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1985,(R Z5464 u22 22),Z1985,Z1985⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z6476 u88 88) u116 116),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4338 u22 22),(R Z7702 u30 30),(R u87 Z343 87)⟩,⟨Z1316,(R Z5057 u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5730,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3372,(R Z6775 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z488,Z4596,Z488,Z488⟩,⟨(R Z1566 u78 78),(R Z5166 u78 78),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5980,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3574,Z6955,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R Z7301 u16 16),(R u65 Z71 65)⟩,⟨Z820,(R Z4833 u112 112),Z820,Z820⟩,⟨Z1841,(R Z5317 u22 22),Z1841,Z1841⟩,⟨Z2769,Z6294,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),(R Z4140 u78 78),Z7468,(R u65 Z232 65)⟩,⟨Z1129,(R Z4956 u22 22),Z1129,Z1129⟩,⟨Z2023,(R Z5492 u22 22),Z2023,Z2023⟩,⟨(R u109 Z3145 109),(R Z6574 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z375 u16 16),Z4430,(R Z7783 u30 30),(R Z375 u16 16)⟩,⟨(R Z1358 u122 122),(R Z5079 u78 78),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u43 Z2219 43),Z5759,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3432,(R (R Z6820 u30 30) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u43 Z525 43),Z4692,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u27 Z1591 27),Z5197,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2507 113),(R Z6038 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,Z7010,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3992 u22 22),(R (R (R Z7338 u16 16) u88 88) u116 116),(R u65 Z130 65)⟩,⟨(R Z905 u22 22),Z4867,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1887 u108 108) u116 116),(R Z5368 u112 112),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R u56 Z2795 56),Z6350,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z276,(R Z4167 u78 78),(R (R Z7569 u30 30) u88 88),Z276⟩,⟨(R u87 Z1188 87),Z5002,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2052 56),Z5608,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z3209 u122 122),(R Z6674 u116 116),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z402 u88 88),Z4528,(R Z7843 u116 116),(R Z402 u88 88)⟩,⟨(R u92 Z1456 92),(R (R Z5101 u22 22) u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2249 43),Z5789,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3467,(R Z6869 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4744,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5221 u22 22),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),Z6114,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3683,Z7088,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R (R Z7183 u16 16) u116 116),(R u65 Z26 65)⟩,⟨(R u109 Z660 109),Z4773,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,Z5270,Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z6204,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z175,Z4078,(R (R Z7386 u16 16) u122 122),Z175⟩,⟨Z990,(R Z4910 u78 78),Z990,Z990⟩,⟨(R Z1967 u46 46),(R Z5436 u22 22),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2893,(R Z6430 u116 116),Z2893,Z2893⟩⟩,⟨⟨Z328,(R Z4234 u112 112),(R Z7669 u88 88),Z328⟩,⟨(R u27 Z1266 27),(R Z5031 u112 112),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2082,Z5708,Z2082,Z2082⟩,⟨Z3322,Z6740,Z3322,Z3322⟩⟩,⟨⟨Z471,Z4565,Z471,Z471⟩,⟨Z1514,(R Z5150 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2325 109),Z5862,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3550,(R (R Z6920 u16 16) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R Z7259 u30 30),(R u1 Z43 1)⟩,⟨Z755,(R Z4800 u22 22),Z755,Z755⟩,⟨(R u43 Z1793 43),Z5292,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2713 113),(R Z6262 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z193,(R Z4104 u112 112),(R (R Z7429 u88 88) u116 116),Z193⟩,⟨(R (R Z1064 u22 22) u23 23),Z4930,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1990,(R (R Z5468 u22 22) u112 112),Z1990,Z1990⟩,⟨(R u45 Z3111 45),(R Z6497 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z348,(R (R Z4349 u22 22) u112 112),Z7714,Z348⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5063 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R Z2177 u46 46),Z5736,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3380,(R Z6784 u30 30),Z3380,Z3380⟩⟩,⟨⟨Z500,(R Z4632 u112 112),Z500,Z500⟩,⟨(R Z1570 u78 78),(R Z5172 u78 78),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5998,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3589,(R Z6975 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R (R Z7305 u16 16) u122 122),(R u1 Z91 1)⟩,⟨(R Z828 u112 112),Z4851,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1853,(R Z5321 u22 22),Z1853,Z1853⟩,⟨Z2779,(R Z6304 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z244,(R Z4148 u78 78),Z7476,Z244⟩,⟨Z1139,(R (R Z4961 u22 22) u112 112),Z1139,Z1139⟩,⟨Z2034,(R Z5498 u22 22),Z2034,Z2034⟩,⟨Z3153,(R Z6586 u30 30),Z3153,Z3153⟩⟩,⟨⟨Z380,Z4445,(R (R Z7788 u30 30) u116 116),Z380⟩,⟨(R u27 Z1374 27),(R (R Z5083 u78 78) u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u43 Z2224 43),(R Z5763 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3437,(R (R Z6824 u88 88) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4704 u112 112),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1608,Z5202,Z1608,Z1608⟩,⟨(R u113 Z2511 113),Z6052,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R Z7027 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z150,Z4020,(R (R Z7344 u16 16) u30 30),Z150⟩,⟨Z921,Z4876,Z921,Z921⟩,⟨(R u45 Z1892 45),Z5374,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u87 Z2833 87),(R Z6366 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z286,(R Z4182 u78 78),(R Z7621 u122 122),Z286⟩,⟨(R u87 Z1192 87),Z5006,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2056,(R Z5612 u112 112),Z2056,Z2056⟩,⟨(R Z3235 u64 64),(R Z6694 u122 122),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z406,Z4532,Z406,Z406⟩,⟨(R u92 (R Z1460 u91 91) 92),(R Z5119 u78 78),(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R u45 Z2308 45),Z5806,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3493,(R Z6874 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u92 Z599 92),Z4750,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1663 92),Z5239,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2528 49),(R Z6134 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3708,(R Z7112 u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R (R Z7143 u30 30) u122 122),(R u1 Z11 1)⟩,⟨(R Z613 u108 108),(R Z4757 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5246,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),Z6154,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z159,Z4048,(R (R Z7364 u16 16) u30 30),Z159⟩,⟨Z930,Z4887,Z930,Z930⟩,⟨(R u109 Z1924 109),Z5381,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2846 56),(R Z6382 u116 116),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4196 u22 22),(R (R Z7641 u88 88) u122 122),(R Z297 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5013,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u56 Z2061 56),(R Z5627 u112 112),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u128 Z3246 128),(R Z6719 u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4546,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1487 u30 30),(R Z5126 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2313 109),(R Z5818 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,Z7195,(R u65 Z31 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4778,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1772,Z5277,Z1772,Z1772⟩,⟨(R u56 Z2634 56),(R Z6234 u16 16),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z182,Z4083,(R (R Z7393 u16 16) u122 122),Z182⟩,⟨Z999,(R Z4915 u78 78),Z999,Z999⟩,⟨Z1975,(R Z5454 u22 22),Z1975,Z1975⟩,⟨Z2952,(R Z6442 u122 122),Z2952,Z2952⟩⟩,⟨⟨Z333,Z4252,(R (R Z7678 u88 88) u116 116),Z333⟩,⟨(R Z1301 u91 91),Z5040,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R (R Z2101 u112 112) u120 120),Z5715,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3337,Z6760,Z3337,Z3337⟩⟩,⟨⟨Z476,(R Z4570 u112 112),Z476,Z476⟩,⟨Z1547,(R Z5157 u78 78),Z1547,Z1547⟩,⟨(R u109 Z2361 109),Z5943,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3559,Z6932,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7278 u116 116),(R u65 Z64 65)⟩,⟨Z773,(R Z4811 u22 22),Z773,Z773⟩,⟨(R u107 Z1818 107),Z5301,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2726 113),(R (R Z6274 u16 16) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4126 u78 78),Z7437,(R u1 Z206 1)⟩,⟨(R u87 Z1072 87),(R Z4937 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1995,(R Z5479 u22 22),Z1995,Z1995⟩,⟨(R u45 Z3124 45),(R Z6514 u116 116),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z359,(R Z4364 u22 22),(R (R Z7774 u30 30) u122 122),Z359⟩,⟨Z1338,(R (R Z5068 u78 78) u112 112),Z1338,Z1338⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z5745 u112 112),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3395,(R Z6794 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z508 u78 78),Z4668,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1576,(R Z5181 u78 78),Z1576,Z1576⟩,⟨(R u49 Z2492 49),(R Z6010 u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3615,Z6988,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R Z7316 u16 16),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4858,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,Z5342,Z1863,Z1863⟩,⟨(R Z2784 u120 120),Z6326,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z265,(R Z4156 u78 78),(R Z7508 u88 88),Z265⟩,⟨(R Z1144 u88 88),Z4982,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2044,Z5599,Z2044,Z2044⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6612 u116 116),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z388,Z4468,(R Z7813 u122 122),Z388⟩,⟨(R (R u27 Z1385 27) u28 28),(R (R Z5092 u22 22) u78 78),(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u107 Z2237 107),Z5772,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3455,(R Z6849 u30 30),Z3455,Z3455⟩⟩,⟨⟨(R u107 Z556 107),Z4734,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1621 u91 91),(R Z5211 u22 22),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2516 113),(R Z6082 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3665,(R Z7062 u16 16),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R Z7164 u116 116),(R u65 Z19 65)⟩,⟨(R u45 Z627 45),(R Z4761 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5261,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,Z6174,Z2575,Z2575⟩⟩,⟨⟨Z164,Z4056,(R (R (R Z7368 u16 16) u30 30) u122 122),Z164⟩,⟨Z934,(R Z4896 u112 112),Z934,Z934⟩,⟨Z1943,(R Z5403 u112 112),Z1943,Z1943⟩,⟨(R u56 Z2853 56),(R Z6394 u122 122),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z302,Z4214,(R (R (R Z7655 u30 30) u88 88) u116 116),Z302⟩,⟨(R u56 Z1219 56),Z5019,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2065 56),Z5636,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6725,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨(R Z1491 u30 30),(R Z5141 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2317 109),(R Z5830 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3519,Z6895,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R Z7227 u88 88),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),(R Z4784 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1778,Z5283,Z1778,Z1778⟩,⟨(R Z2652 u60 60),(R (R Z6246 u16 16) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z186,Z4096,Z7404,Z186⟩,⟨Z1008,Z4921,Z1008,Z1008⟩,⟨Z1982,(R (R Z5459 u22 22) u112 112),Z1982,Z1982⟩,⟨Z2965,(R Z6466 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u87 Z340 87),(R Z4328 u22 22),(R Z7697 u30 30),(R u87 Z340 87)⟩,⟨(R Z1306 u91 91),(R Z5049 u112 112),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5724,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3353,(R Z6768 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z483,Z4584,Z483,Z483⟩,⟨Z1556,(R Z5163 u78 78),Z1556,Z1556⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5974,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3566,(R Z6941 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R Z7296 u16 16),(R u65 Z68 65)⟩,⟨Z808,Z4830,Z808,Z808⟩,⟨(R u107 Z1830 107),Z5312,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2746 56),(R Z6282 u16 16),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4137 u78 78),(R Z7455 u30 30),(R u65 Z226 65)⟩,⟨Z1126,(R Z4947 u112 112),Z1126,Z1126⟩,⟨Z2018,(R Z5486 u22 22),Z2018,Z2018⟩,⟨(R u109 Z3139 109),(R Z6569 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z366,Z4426,(R Z7779 u30 30),Z366⟩,⟨(R u92 Z1345 92),(R Z5075 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2213 43),Z5754,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3415,(R Z6801 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z512,(R Z4676 u112 112),Z512,Z512⟩,⟨(R u27 Z1584 27),(R Z5192 u78 78),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u49 Z2500 49),Z6018,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3619,(R Z7005 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3980 u78 78),(R (R Z7335 u16 16) u88 88),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4862,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,Z5363,Z1876,Z1876⟩,⟨(R u56 Z2789 56),Z6338,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4164 u78 78),(R Z7535 u30 30),(R Z271 u22 22)⟩,⟨(R u87 Z1185 87),(R Z4986 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,(R Z5603 u112 112),Z2049,Z2049⟩,⟨(R u128 Z3198 128),Z6638,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z397,Z4516,(R Z7834 u116 116),Z397⟩,⟨(R u92 Z1453 92),(R (R Z5096 u22 22) u78 78),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2244 43),(R Z5781 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3462,(R Z6853 u30 30),Z3462,Z3462⟩⟩,⟨⟨(R Z587 u16 16),Z4740,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5216 u22 22),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6108 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3677,Z7076,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7177 u16 16),(R u65 Z23 65)⟩,⟨(R u45 Z634 45),(R Z4767 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1746,Z5267,Z1746,Z1746⟩,⟨(R u49 Z2579 49),Z6190,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z172,Z4071,(R (R Z7383 u16 16) u116 116),Z172⟩,⟨(R u87 Z969 87),(R Z4905 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1962,Z5417,Z1962,Z1962⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6414 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z318,Z4226,(R (R Z7665 u88 88) u122 122),Z318⟩,⟨Z1254,Z5028,Z1254,Z1254⟩,⟨(R u56 Z2069 56),(R Z5645 u112 112),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3319,Z6734,Z3319,Z3319⟩⟩,⟨⟨Z465,Z4560,Z465,Z465⟩,⟨Z1498,(R Z5147 u78 78),Z1498,Z1498⟩,⟨(R u109 Z2322 109),(R Z5845 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3525,Z6910,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z7239 u30 30),(R u1 Z40 1)⟩,⟨Z751,Z4793,Z751,Z751⟩,⟨Z1782,(R Z5287 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2700 49),(R (R Z6257 u16 16) u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z190,(R Z4101 u112 112),(R Z7423 u88 88),Z190⟩,⟨(R (R Z1038 u88 88) u116 116),Z4927,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1986,(R Z5465 u22 22),Z1986,Z1986⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z6478 u88 88),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z344,(R Z4340 u22 22),(R (R Z7703 u30 30) u122 122),Z344⟩,⟨Z1317,(R (R Z5058 u22 22) u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5731,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3373,Z6779,Z3373,Z3373⟩⟩,⟨⟨Z489,Z4600,Z489,Z489⟩,⟨Z1567,(R (R Z5167 u78 78) u112 112),Z1567,Z1567⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5984 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3575,(R Z6969 u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3878,(R (R Z7302 u16 16) u116 116),Z87⟩,⟨(R (R Z825 u78 78) u112 112),Z4836,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1849,(R Z5318 u22 22),Z1849,Z1849⟩,⟨Z2770,Z6296,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),(R Z4145 u78 78),(R Z7469 u116 116),(R u65 Z233 65)⟩,⟨Z1130,(R Z4958 u22 22),Z1130,Z1130⟩,⟨Z2028,(R Z5493 u22 22),Z2028,Z2028⟩,⟨(R u109 Z3147 109),(R Z6577 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z377 u16 16),Z4431,(R Z7784 u30 30),(R Z377 u16 16)⟩,⟨(R u27 Z1371 27),(R Z5080 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2221 43),Z5760,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3433,(R Z6821 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4701 u112 112),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u87 Z1600 87),Z5198,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2508 113),(R Z6040 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,Z7018,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,Z4006,(R (R Z7339 u16 16) u88 88),Z139⟩,⟨(R Z906 u22 22),Z4868,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1888 u108 108) u116 116),Z5371,(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R u87 Z2828 87),Z6352,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z277,(R Z4168 u78 78),(R Z7599 u30 30),Z277⟩,⟨(R u87 Z1189 87),Z5003,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,Z5609,Z2053,Z2053⟩,⟨Z3211,(R Z6678 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z403 u88 88),Z4529,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u124 (R u92 Z1457 92) 124),(R Z5116 u78 78),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u43 Z2251 43),(R Z5791 u112 112),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3488,Z6870,Z3488,Z3488⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4745,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1652 92),Z5236,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2525 49),Z6118,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3684,(R (R Z7109 u30 30) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7184 u16 16),(R u65 Z27 65)⟩,⟨(R u109 Z663 109),Z4774,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,Z5271,Z1768,Z1768⟩,⟨(R u113 Z2613 113),(R Z6214 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z176,Z4079,(R (R Z7388 u16 16) u116 116),Z176⟩,⟨Z992,(R Z4911 u78 78),Z992,Z992⟩,⟨(R Z1969 u46 46),(R Z5437 u22 22),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u49 Z2898 49),Z6434,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4236 u112 112),(R (R Z7673 u88 88) u116 116),(R u87 Z329 87)⟩,⟨(R u27 Z1267 27),Z5034,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2088,Z5709,Z2088,Z2088⟩,⟨Z3324,Z6742,Z3324,Z3324⟩⟩,⟨⟨Z472,Z4566,Z472,Z472⟩,⟨Z1515,(R Z5151 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2326 109),(R Z5868 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3551,(R (R Z6923 u16 16) u30 30),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R (R Z7260 u30 30) u116 116),(R u1 Z44 1)⟩,⟨Z756,(R Z4803 u22 22),Z756,Z756⟩,⟨(R u43 Z1801 43),(R Z5293 u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2714 113),(R Z6264 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z4116,(R Z7430 u88 88),Z194⟩,⟨(R (R Z1065 u22 22) u23 23),Z4931,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1991,(R Z5471 u22 22),Z1991,Z1991⟩,⟨(R u45 Z3113 45),(R Z6498 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z353,(R (R Z4350 u22 22) u112 112),(R Z7721 u122 122),Z353⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5064 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R Z2178 u46 46),Z5737,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3382,Z6786,Z3382,Z3382⟩⟩,⟨⟨Z501,Z4644,Z501,Z501⟩,⟨(R Z1571 u78 78),(R (R Z5173 u78 78) u112 112),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6000,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3591,(R Z6976 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R (R Z7308 u16 16) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z829 u78 78) u112 112),Z4852,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1856,(R (R Z5322 u22 22) u112 112),Z1856,Z1856⟩,⟨Z2780,Z6306,Z2780,Z2780⟩⟩,⟨⟨Z247,(R Z4149 u78 78),(R Z7477 u122 122),Z247⟩,⟨Z1140,(R Z4964 u22 22),Z1140,Z1140⟩,⟨Z2035,(R (R Z5501 u22 22) u112 112),Z2035,Z2035⟩,⟨Z3158,(R Z6588 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z381,Z4446,(R (R (R Z7789 u30 30) u116 116) u122 122),Z381⟩,⟨(R (R u27 Z1381 27) u28 28),(R Z5086 u78 78),(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,⟨(R u43 Z2225 43),Z5766,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3439,(R Z6826 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u107 Z542 107),(R Z4706 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1612 87),(R Z5203 u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2512 113),(R Z6056 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3653,(R Z7032 u122 122),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z151,Z4024,(R Z7347 u16 16),Z151⟩,⟨Z922,Z4877,Z922,Z922⟩,⟨(R u45 Z1904 45),Z5375,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2834 u120 120),Z6370,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z289,(R Z4184 u78 78),(R Z7623 u116 116),Z289⟩,⟨(R u87 Z1193 87),(R Z5007 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2057 56),Z5615,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z3236 u64 64),(R Z6702 u122 122),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4533 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1466,(R Z5120 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R Z5809 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3495,(R (R Z6876 u116 116) u122 122),Z3495,Z3495⟩⟩,⟨⟨Z602,(R Z4751 u78 78),Z602,Z602⟩,⟨(R u128 (R u92 Z1664 92) 128),Z5240,(R u128 (R u92 Z1664 92) 128),(R u128 (R u92 Z1664 92) 128)⟩,⟨(R u49 Z2529 49),(R Z6136 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3710,(R (R Z7113 u88 88) u116 116),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37663 ok37663)
