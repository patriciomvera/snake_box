import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s17866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303753916520) (lf 57349) (lf 57349)) (node (lf 8120639513) (lf 945863679390810148) (lf 8120639513) (lf 8120639513)) (lf 14967070935) (lf 3440993)) (node (node (lf 113260302041231) (lf 5460875833932270125068) (lf 113260302041231) (lf 113260302041231)) (node (lf 46734412128261) (lf 1098993765584617522) (lf 46734412128261) (lf 46734412128261)) (lf 17047617710) (lf 9297870665461944008728)) (node (node (lf 7969822190145161576584) (lf 945833992576598030) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 13893197967) (lf 17114816759) (lf 1144016571208810536)) (node (node (lf 19998818348) (lf 1125981278890934292) (lf 19998818348) (lf 19998818348)) (lf 1108007568553951382) (lf 3227941) (lf 1107974028952256532))) (node (node (node (lf 1543626759) (lf 7453124191697502322696) (lf 1543626759) (lf 1543626759)) (node (lf 4094074909) (lf 1126015363751493668) (lf 4094074909) (lf 4094074909)) (lf 1827025) (lf 3424633)) (node (node (lf 7674638256168252850312) (lf 7231799293808627335180) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 5839052807) (lf 9076707919149887209540) (lf 5839052807) (lf 5839052807)) (lf 1675407239156768820) (lf 837764099160244252)) (node (node (lf 1302559) (lf 945833992576876558) (lf 1302559) (lf 1302559)) (lf 1522266157846528083) (lf 3260675) (lf 981896881435787340)) (node (node (lf 855780697969049742) (lf 1107967979624366102) (lf 855780697969049742) (lf 855780697969049742)) (lf 1794139) (lf 3457327) (lf 111061479538724))) (node (node (node (lf 110512261177481) (lf 675614715594063880) (lf 110512261177481) (lf 110512261177481)) (node (lf 8523341871) (lf 9002893904764476096550) (lf 8523341871) (lf 8523341871)) (lf 1876165) (lf 3539325)) (node (node (lf 10182836931263069331460) (lf 76972793675788) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 181425459003467) (lf 135247849914438) (lf 181425459003467) (lf 181425459003467)) (lf 8523800631) (lf 7379454321087469649950)) (node (node (lf 270353) (lf 9002686729286012026900) (lf 270353) (lf 270353)) (lf 64327135043605) (lf 3211535) (lf 88519813414920)) (node (node (lf 33538661834789) (lf 7748515298953851863062) (lf 33538661834789) (lf 33538661834789)) (lf 1126021967399051474) (lf 3473729) (lf 134151224066098))) (node (node (node (lf 112160656195725) (lf 882780300735184904) (lf 112160656195725) (lf 112160656195725)) (node (lf 1564857) (lf 107759119401010) (lf 1564857) (lf 1564857)) (lf 16175112397) (lf 5829873772398985314328)) (node (node (lf 47832447049751) (lf 945832894541742092) (lf 47832447049751) (lf 47832447049751)) (lf 112713566560397) (lf 69827377979483) (lf 1080966175754420254)) (node (node (lf 10846928735012546469894) (lf 909808493555761172) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9003002018649834291348) (lf 3473689) (lf 141296640262156)) (node (node (lf 30239992635415) (lf 1098960780235964438) (lf 30239992635415) (lf 30239992635415)) (lf 14832853197) (lf 3457357) (lf 137447141326881)))) (node (node (node (node (lf 2483101701) (lf 5460866824533992112136) (lf 2483101701) (lf 2483101701)) (node (lf 16711622839) (lf 111055641034788) (lf 16711622839) (lf 16711622839)) (lf 14967038159) (lf 3539297)) (node (node (lf 1187857) (lf 9076437672385918910476) (lf 1187857) (lf 1187857)) (node (lf 117111747322053) (lf 135247849914418) (lf 117111747322053) (lf 117111747322053)) (lf 1974481) (lf 7527046284777389129752)) (node (node (lf 18925436956) (lf 747675610448707598) (lf 18925436956) (lf 18925436956)) (lf 5436465169) (lf 1056893) (lf 981886985025830958)) (node (node (lf 3288703013) (lf 945837292588253204) (lf 3288703013) (lf 3288703013)) (lf 5973385241) (lf 3260711) (lf 882794047717539862))) (node (node (node (lf 4764917767) (lf 9224011622776840503304) (lf 4764917767) (lf 4764917767)) (node (lf 8389107741) (lf 1108019656671526948) (lf 8389107741) (lf 8389107741)) (lf 1810641) (lf 3187075)) (node (node (lf 1728663) (lf 9224047653772882788364) (lf 1728663) (lf 1728663)) (node (lf 40136939708425) (lf 1098986069003403332) (lf 40136939708425) (lf 40136939708425)) (lf 134706483601589) (lf 7822230220953321111580)) (node (node (lf 4228112399) (lf 1125977980356050958) (lf 4228112399) (lf 4228112399)) (lf 14698586323) (lf 3326211) (lf 1080983769819512922)) (node (node (lf 3288670225) (lf 747680006213517334) (lf 3288670225) (lf 3288670225)) (lf 8255152219) (lf 3227955) (lf 135250735710244))) (node (node (node (lf 109962438246537) (lf 74771488604168) (lf 109962438246537) (lf 109962438246537)) (node (lf 12819292319) (lf 91266445000742) (lf 12819292319) (lf 12819292319)) (lf 860199) (lf 3539327)) (node (node (lf 12147957909) (lf 882782499758440460) (lf 12147957909) (lf 12147957909)) (node (lf 119860593524939) (lf 1126035154961088582) (lf 119860593524939) (lf 119860593524939)) (lf 1144050661371822294) (lf 837765198806106142)) (node (node (lf 1319057) (lf 945837291111481364) (lf 1319057) (lf 1319057)) (lf 121510330785989) (lf 3457297) (lf 141296371826696)) (node (node (lf 64324987297813) (lf 945838390623387670) (lf 64324987297813) (lf 64324987297813)) (lf 1810525) (lf 3178821) (lf 909834887673495620))) (node (node (node (lf 1171471) (lf 945830694041993224) (lf 1171471) (lf 1171471)) (node (lf 1548473) (lf 111055641034802) (lf 1548473) (lf 1548473)) (lf 15369609389) (lf 6346391613663047041048)) (node (node (lf 10256777044238889312262) (lf 1125976880844701708) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 14027432077) (lf 1144052860663513274) (lf 7527172388865490616350)) (node (node (lf 12215189671) (lf 1107966880112853012) (lf 12215189671) (lf 12215189671)) (lf 65426781003847) (lf 3244315) (lf 78070023462926)) (node (node (lf 93694038668630720082395158) (lf 91264163037220) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832803997) (lf 3227987) (lf 1157540566511796298)))) (node (node (node (node (lf 4630618117) (lf 7453115184498247565320) (lf 4630618117) (lf 4630618117)) (node (lf 16711622825) (lf 135247849635876) (lf 16711622825) (lf 16711622825)) (lf 778321) (lf 3506545)) (node (node (lf 44531361882121) (lf 6124985642184786214924) (lf 44531361882121) (lf 44531361882121)) (node (lf 125358554284229) (lf 909834881834991684) (lf 125358554284229) (lf 125358554284229)) (lf 16443662547) (lf 981886983549435928)) (node (node (lf 4093878293) (lf 945833992576712718) (lf 4093878293) (lf 4093878293)) (lf 7583965201) (lf 2105597) (lf 7822347327737772490804)) (node (node (lf 103365905588364) (lf 1125981278891212820) (lf 103365905588364) (lf 103365905588364)) (lf 16711885015) (lf 3260715) (lf 1107974029086474262))) (node (node (node (lf 40133852209159) (lf 7231790284410349322248) (lf 40133852209159) (lf 40133852209159)) (node (lf 12684992669) (lf 909818389160411174) (lf 12684992669) (lf 12684992669)) (lf 2105561) (lf 3309947)) (node (node (lf 29139004497941) (lf 76972793561100) (lf 29139004497941) (lf 29139004497941)) (node (lf 114912455598217) (lf 1098989367538040902) (lf 114912455598217) (lf 114912455598217)) (lf 136905641074869) (lf 927843788289327132)) (node (node (lf 855771900802154638) (lf 1098956382189453326) (lf 855771900802154638) (lf 855771900802154638)) (lf 48933972369477) (lf 3482023) (lf 1117024661466447984)) (node (node (lf 11879686313) (lf 82468070113302) (lf 11879686313) (lf 11879686313)) (lf 8255135827) (lf 3391797) (lf 107762944606258))) (node (node (node (lf 42333143965709) (lf 882780298319118344) (lf 42333143965709) (lf 42333143965709)) (node (lf 516157) (lf 909818391173873702) (lf 516157) (lf 516157)) (lf 8121098345) (lf 7822122127965194256400)) (node (node (lf 954862087519273109) (lf 945832893065248780) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1679437) (lf 1126010965705162826) (lf 1679437) (lf 1679437)) (lf 1144050111280234678) (lf 7822230222052832739358)) (node (node (lf 1315079681179164676) (lf 1125981278890655764) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 119311307415701) (lf 3277077) (lf 88520081571852)) (node (node (lf 1098981675520925844) (lf 1125982378402562070) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 6241869853) (lf 3211591) (lf 111061479538758))) (node (node (node (lf 43432789794823) (lf 9002920909869565952008) (lf 43432789794823) (lf 43432789794823)) (node (lf 1515681) (lf 135247849635890) (lf 1515681) (lf 1515681)) (lf 131956697825452) (lf 7379409281792660979736)) (node (node (lf 963870386419859607) (lf 9076464695083194810382) (lf 963870386419859607) (lf 963870386419859607)) (lf 8117504253868195217548) (lf 14020102025499227619420) (lf 9298059819944828796958)) (node (node (lf 57727112224777) (lf 7748515297854340235284) (lf 57727112224777) (lf 57727112224777)) (lf 65426780905495) (lf 3391773) (lf 141296774479886)) (node (node (lf 135801968320663) (lf 107756703334436) (lf 135801968320663) (lf 135801968320663)) (lf 6376087631) (lf 3391829) (lf 1157559258209747018)))) (node (node (node (node (lf 1006706695) (lf 5534662808028219293704) (lf 1006706695) (lf 1006706695)) (node (lf 137451705696443) (lf 1107996566926999588) (lf 137451705696443) (lf 137451705696443)) (lf 1056857) (lf 3309941)) (node (node (lf 82209907429036952849055752) (lf 7748299120674179547148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4899528711) (lf 1107993268392083524) (lf 4899528711) (lf 4899528711)) (lf 2007157) (lf 7379409283991684235292)) (node (node (lf 85837127663781805736230924) (lf 882783596988366862) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14027448465) (lf 3195139) (lf 981894682412531784)) (node (node (lf 11142112670088899641358) (lf 82468069998614) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14564368537) (lf 3457325) (lf 107762944606244))) (node (node (node (lf 22541666230281) (lf 9002677715489687502856) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228309039) (lf 1125991174495420454) (lf 4228309039) (lf 4228309039)) (lf 9445732885817342951584) (lf 3416479)) (node (node (lf 29139004465157) (lf 882782497342373900) (lf 29139004465157) (lf 29139004465157)) (node (lf 972891882211803272) (lf 1098993765584617542) (lf 972891882211803272) (lf 972891882211803272)) (lf 9298262528114529304756) (lf 1116994972639232028)) (node (node (lf 1318945) (lf 7231799298206673846292) (lf 1318945) (lf 1318945)) (lf 51132995624981) (lf 3211529) (lf 1144050657277231224)) (node (node (lf 168228903354419) (lf 1098960780235522070) (lf 168228903354419) (lf 168228903354419)) (lf 138003676356811) (lf 3350935) (lf 111061479538738))) (node (node (node (lf 9887797121270329483268) (lf 1098953083654127624) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 466993) (lf 1125991174495862822) (lf 466993) (lf 466993)) (lf 7047028777) (lf 7895918111459421437968)) (node (node (lf 47830836387863) (lf 1125976880844423180) (lf 47830836387863) (lf 47830836387863)) (node (lf 12249052440094493409292) (lf 9224471030620763357266) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1153058410315284664) (lf 927843788423544862)) (node (node (lf 2751782919) (lf 9002758786880050085908) (lf 2751782919) (lf 2751782919)) (lf 8117540287063797563540) (lf 3277079) (lf 88520081850380)) (node (node (lf 1499191) (lf 9224281846451064619030) (lf 1499191) (lf 1499191)) (lf 8389369933) (lf 3244363) (lf 134151224066118))) (node (node (node (lf 9961593097067841052678) (lf 9076743914961557405704) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 9445588753034933305504) (lf 1098989367538040882) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 17114734767) (lf 7895918115857467949080)) (node (node (lf 84628054252200188107210760) (lf 7748308128972945932302) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14027448523) (lf 9445872513900345000124) (lf 981886984623177768)) (node (node (lf 828759099802173576) (lf 945837291111759892) (lf 828759099802173576) (lf 828759099802173576)) (lf 1108007568621101266) (lf 3522845) (lf 882794047583322132)) (node (node (lf 3825655861) (lf 6979731492) (lf 3825655861) (lf 3825655861)) (lf 8523604055) (lf 3539287) (lf 1157562556744679498))))) (node (node (node (node (node (lf 17314136068) (lf 141304022384744) (lf 17314136068) (lf 17314136068)) (node (lf 12416639157) (lf 107759119400996) (lf 12416639157) (lf 12416639157)) (lf 14967070927) (lf 3473761)) (node (node (lf 113261375783055) (lf 639588115316588556) (lf 113261375783055) (lf 113261375783055)) (node (lf 1459208065542299652) (lf 1108000964973576242) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 17047339182) (lf 9371657641756916432920)) (node (node (lf 6107160605) (lf 78072305188878) (lf 6107160605) (lf 6107160605)) (lf 14966972559) (lf 9445881521099733975230) (lf 9150666016837537234984)) (node (node (lf 2441260) (lf 7748542319452104507412) (lf 2441260) (lf 2441260)) (lf 1777753) (lf 3260709) (lf 1125988427461771284))) (node (node (node (lf 2617368583) (lf 7748272096877392019464) (lf 2617368583) (lf 2617368583)) (node (lf 8389107765) (lf 134148204068900) (lf 8389107765) (lf 8389107765)) (lf 2105567) (lf 3449251)) (node (node (lf 7674638256168252833928) (lf 7748308127873434304524) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12027664488512367419398) (lf 9224281871739832057924) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1675405039931916340) (lf 7822194192156302082076)) (node (node (lf 2080563215) (lf 78072305467406) (lf 2080563215) (lf 2080563215)) (lf 185823237144659) (lf 3285391) (lf 981897980947415118)) (node (node (lf 3288719405) (lf 1125982378402283542) (lf 3288719405) (lf 3288719405)) (lf 51133398278219) (lf 3522863) (lf 10805379108))) (node (node (node (lf 110512261243017) (lf 747672307484622856) (lf 110512261243017) (lf 110512261243017)) (node (lf 8523341855) (lf 9224254833649393369126) (lf 8523341855) (lf 8523341855)) (lf 16443547845) (lf 3359103)) (node (node (lf 10182981059645284720644) (lf 1107962482066341900) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 181425459019851) (lf 137447141605446) (lf 181425459019851) (lf 181425459019851)) (lf 69826975031351) (lf 837764099294461982)) (node (node (lf 1319071) (lf 747678904554389524) (lf 1319071) (lf 1319071)) (lf 102762974726248130400632852) (lf 3244303) (lf 141296371548168)) (node (node (lf 29140480991253) (lf 882787997316579350) (lf 29140480991253) (lf 29140480991253)) (lf 1126021967399051466) (lf 3506497) (lf 107762944622660))) (node (node (node (lf 112161729937549) (lf 9002893888271801679880) (lf 112161729937549) (lf 112161729937549)) (node (lf 1564849) (lf 1098986069003108402) (lf 1564849) (lf 1564849)) (lf 16980517069) (lf 6346382606463792283672)) (node (node (lf 47832446984199) (lf 9224317869750525509644) (lf 47832446984199) (lf 47832446984199)) (lf 121509793849485) (lf 207816020156506) (lf 1116994972773449758)) (node (node (lf 100617059377319) (lf 945837291111596052) (lf 100617059377319) (lf 100617059377319)) (lf 1761367) (lf 3490073) (lf 1098966829160628236)) (node (node (lf 65424633258023) (lf 1125982378402840598) (lf 65424633258023) (lf 65424633258023)) (lf 14832853149) (lf 3490125) (lf 137449758998598)))) (node (node (node (node (lf 4630585349) (lf 630578717038575624) (lf 4630585349) (lf 4630585349)) (node (lf 12416622761) (lf 115454224416804) (lf 12416622761) (lf 12416622761)) (lf 17114587343) (lf 3285391)) (node (node (lf 9346855575561) (lf 9224011624975863758860) (lf 9346855575561) (lf 9346855575561)) (node (lf 125907840344261) (lf 137447141605426) (lf 125907840344261) (lf 125907840344261)) (lf 1974449) (lf 837765198403452952)) (node (node (lf 18925436958) (lf 9076545759876487626766) (lf 18925436958) (lf 18925436958)) (lf 5436448841) (lf 1056889) (lf 954865387664212020)) (node (node (lf 4094009381) (lf 9002956945263654748180) (lf 4094009381) (lf 4094009381)) (lf 5973286937) (lf 3162411) (lf 88520752939030))) (node (node (node (lf 4765048839) (lf 666607514057605128) (lf 4765048839) (lf 4765048839)) (node (lf 12685107373) (lf 1126035154961088548) (lf 12685107373) (lf 12685107373)) (lf 2105565) (lf 3219847)) (node (node (lf 14094090388) (lf 747674506507878412) (lf 14094090388) (lf 14094090388)) (node (lf 57729259986953) (lf 9076897070334237114436) (lf 57729259986953) (lf 57729259986953)) (lf 139104933028053) (lf 837769596718465052)) (node (node (lf 6375596047) (lf 909805197034340366) (lf 6375596047) (lf 6375596047)) (lf 14698602707) (lf 3350935) (lf 1117012566838542426)) (node (node (lf 7583703057) (lf 747680008495218710) (lf 7583703057) (lf 7583703057)) (lf 52232909905995) (lf 3277107) (lf 91270270205990))) (node (node (node (lf 109962438312073) (lf 1098953083654012936) (lf 109962438312073) (lf 109962438312073)) (node (lf 17114325175) (lf 1098969576328708134) (lf 17114325175) (lf 17114325175)) (lf 974919) (lf 6346364587667236257808)) (node (node (lf 14295441557) (lf 9076680866765797359628) (lf 14295441557) (lf 14295441557)) (node (lf 13826097355) (lf 945866979402203210) (lf 13826097355) (lf 13826097355)) (lf 1144050661371822262) (lf 7379481342685233922078)) (node (node (lf 29140078338053) (lf 81370840072212) (lf 29140078338053) (lf 29140078338053)) (lf 134704470319301) (lf 3490065) (lf 725157614727577612)) (node (node (lf 93091568025198314593222676) (lf 82470351978518) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241869909) (lf 3260741) (lf 141300398358596))) (node (node (node (lf 25840603766799) (lf 1098953083654291464) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548465) (lf 115454224416818) (lf 1548465) (lf 1548465)) (lf 16980222125) (lf 6420178589958019465240)) (node (node (lf 10256777044239291965446) (lf 666610812592488462) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 14832738501) (lf 1135045111048782010) (lf 7822320294045380313118)) (node (node (lf 12215238823) (lf 1125981278890770452) (lf 12215238823) (lf 12215238823)) (lf 47834326425623) (lf 3277083) (lf 88520216068110)) (node (node (lf 93696104730989123407757334) (lf 91266444738596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832738461) (lf 3277139) (lf 111061479784522)))) (node (node (node (node (lf 2483200005) (lf 7748263089678137262088) (lf 2483200005) (lf 2483200005)) (node (lf 12752224443) (lf 137447141326884) (lf 12752224443) (lf 12752224443)) (lf 761945) (lf 3539313)) (node (node (lf 44533509398537) (lf 666609714020384780) (lf 44533509398537) (lf 44533509398537)) (node (lf 125358554316997) (lf 945863679390826564) (lf 125358554316997) (lf 125358554316997)) (lf 16846348531) (lf 8043744270026546003992)) (node (node (lf 6241361941) (lf 78072305303566) (lf 6241361941) (lf 6241361941)) (lf 14027448525) (lf 2105593) (lf 8855392017465150701620)) (node (node (lf 1433647) (lf 747680004066017302) (lf 1433647) (lf 1433647)) (lf 14564384921) (lf 3309867) (lf 91270269943844))) (node (node (node (lf 13745036271621) (lf 666607516339306504) (lf 13745036271621) (lf 13745036271621)) (node (lf 16980091053) (lf 945847186716246054) (lf 16980091053) (lf 16980091053)) (lf 1777825) (lf 3342715)) (node (node (lf 46731190542357) (lf 747674508655378444) (lf 46731190542357) (lf 46731190542357)) (node (lf 119310502109321) (lf 1107996566926999622) (lf 119310502109321) (lf 119310502109321)) (lf 139104664461525) (lf 954865386053599260)) (node (node (lf 999887088878010510) (lf 1107963581578412046) (lf 999887088878010510) (lf 999887088878010510)) (lf 48933972369429) (lf 3514795) (lf 1135039059975962736)) (node (node (lf 11879653521) (lf 909809593067388950) (lf 11879653521) (lf 11879653521)) (lf 8255135819) (lf 3424565) (lf 4698030113))) (node (node (node (lf 42334217707533) (lf 74771488718856) (lf 42334217707533) (lf 42334217707533)) (node (lf 516153) (lf 945847188192903206) (lf 516153) (lf 516153)) (lf 7584161865) (lf 6346391609265000529936)) (node (node (lf 1237015) (lf 76972793839628) (lf 1237015) (lf 1237015)) (node (lf 44535388921925) (lf 1098993765584797778) (lf 44535388921925) (lf 44535388921925)) (lf 66528440393833) (lf 837769596852682782)) (node (node (lf 1315079681447600132) (lf 7231871355800711905300) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 134705007206597) (lf 3293461) (lf 747686058225090572)) (node (node (lf 134152768102548) (lf 7748542320551616135190) (lf 134152768102548) (lf 134152768102548)) (lf 6241820749) (lf 3293511) (lf 115459526115398))) (node (node (node (lf 43433863536647) (lf 9076707886164538376200) (lf 43433863536647) (lf 43433863536647)) (node (lf 2105529) (lf 137447141326898) (lf 2105529) (lf 2105529)) (lf 138554572898476) (lf 7526983234382605828120)) (node (node (lf 1253401) (lf 9224038647673139658766) (lf 1253401) (lf 1253401)) (lf 1695823) (lf 14020102025499227422780) (lf 7896125284738862252062)) (node (node (lf 101716168335497) (lf 882786897804951572) (lf 101716168335497) (lf 101716168335497)) (lf 103367511432038939215052822) (lf 3440925) (lf 1107974028549603342)) (node (node (lf 855785096552431766) (lf 4698030116) (lf 855785096552431766) (lf 855785096552431766)) (lf 8523604059) (lf 3539285) (lf 1107996569813041226)))) (node (node (node (node (lf 1543577607) (lf 639585916293333000) (lf 1543577607) (lf 1543577607)) (node (lf 16778756283) (lf 1126010965704917028) (lf 16778756283) (lf 16778756283)) (lf 106390194915959185433296928) (lf 3342709)) (node (node (lf 79724190736521) (lf 666609717644263436) (lf 79724190736521) (lf 79724190736521)) (node (lf 5839118407) (lf 1126007667170000964) (lf 5839118407) (lf 5839118407)) (lf 68727597867061) (lf 7526983236581629083676)) (node (node (lf 121506572181645) (lf 882783599270068238) (lf 121506572181645) (lf 121506572181645)) (lf 14027399313) (lf 3219847) (lf 1080973874214862920)) (node (node (lf 105015105872015) (lf 909809593067274262) (lf 105015105872015) (lf 105015105872015)) (lf 16711885001) (lf 3506477) (lf 4697915425))) (node (node (node (lf 40133852274697) (lf 9224038644374604775432) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228309023) (lf 882796791127900198) (lf 4228309023) (lf 4228309023)) (lf 1990885) (lf 3441021)) (node (node (lf 46731190509573) (lf 76970511974412) (lf 46731190509573) (lf 46731190509573)) (node (lf 1663051) (lf 1108000964973576262) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 1135009371148746780)) (node (node (lf 270367) (lf 675621312663830548) (lf 270367) (lf 270367)) (lf 64327135158341) (lf 3178765) (lf 725162012505718792)) (node (node (lf 20535738419) (lf 1107967979624480790) (lf 20535738419) (lf 20535738419)) (lf 138003407855819) (lf 3375425) (lf 141300800766002))) (node (node (node (lf 9887797121271134789636) (lf 882780298453483528) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1056825) (lf 107756837699634) (lf 1056825) (lf 1056825)) (lf 66528037642313) (lf 837764098354937872)) (node (node (lf 30238247673863) (lf 7748542315054057996300) (lf 30238247673863) (lf 30238247673863)) (node (lf 114912724082885) (lf 9224480037820018114642) (lf 114912724082885) (lf 114912724082885)) (lf 1153058410315055288) (lf 954865386187816990)) (node (node (lf 3691372583) (lf 9224119715764967358484) (lf 3691372583) (lf 3691372583)) (lf 9003002018649834406036) (lf 3293463) (lf 141296639983628)) (node (node (lf 31339772796951) (lf 945838392099880982) (lf 31339772796951) (lf 31339772796951)) (lf 6241755165) (lf 3260747) (lf 141303619682374))) (node (node (node (lf 9961593105864873598982) (lf 9224317867551502254088) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1613893) (lf 1107996566926999602) (lf 1613893) (lf 1613893)) (lf 16174932143) (lf 8043492068447412797464)) (node (node (lf 84628054252200188107194376) (lf 675618016410648590) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 114912858300559) (lf 2089087) (lf 1080966176425508904)) (node (node (lf 101166882300040) (lf 81370840350740) (lf 101166882300040) (lf 101166882300040)) (lf 9076798002144061571222) (lf 3359007) (lf 88520618721300)) (node (node (lf 3825655833) (lf 135247849472036) (lf 3825655833) (lf 3825655833)) (lf 6376054815) (lf 3318163) (lf 1108000967859552338))))) (node (node (node (node (node (lf 872488965) (lf 1108019659557224564) (lf 872488965) (lf 872488965)) (node (lf 12416639145) (lf 1107993268392067108) (lf 12416639145) (lf 12416639145)) (lf 17114587355) (lf 3490145)) (node (node (lf 927837191354318991) (lf 639588117598289932) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1459212463588810756) (lf 1126015363751493682) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1657395039200477232) (lf 6420223625954293252120)) (node (node (lf 18924945436) (lf 1098956382188896270) (lf 18924945436) (lf 18924945436)) (lf 999913480378728590) (lf 2105473) (lf 918836590108311596)) (node (node (lf 2441262) (lf 909808495569223700) (lf 2441262) (lf 2441262)) (lf 5973401685) (lf 3309861) (lf 88520752660502))) (node (node (node (lf 4764852231) (lf 639585920856735752) (lf 4764852231) (lf 4764852231)) (node (lf 4094009373) (lf 135247849914404) (lf 4094009373) (lf 4094009373)) (lf 1826977) (lf 3506553)) (node (node (lf 1237141) (lf 675616916899020812) (lf 1237141) (lf 1237141)) (node (lf 1646665) (lf 945863680867319876) (lf 1646665) (lf 1646665)) (lf 1675407238955171892) (lf 837765198671888412)) (node (node (lf 4228112407) (lf 1098956382189174798) (lf 4228112407) (lf 4228112407)) (lf 185823505580115) (lf 3293443) (lf 981901279482298452)) (node (node (lf 3288719377) (lf 747680004871340054) (lf 3288719377) (lf 3288719377)) (lf 6241869907) (lf 3162419) (lf 17247830052))) (node (node (node (lf 92369178460297) (lf 74770146426888) (lf 92369178460297) (lf 92369178460297)) (node (lf 12819325087) (lf 909818389160575014) (lf 12819325087) (lf 12819325087)) (lf 974953) (lf 3383707)) (node (node (lf 10182981059645553156100) (lf 882782497476739084) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 120410416455883) (lf 1108019656671526982) (lf 120410416455883) (lf 120410416455883)) (lf 7986667575) (lf 7379472335485979164702)) (node (node (lf 1319069) (lf 81367216193556) (lf 1319069) (lf 1319069)) (lf 102762974726248130400518164) (lf 3293455) (lf 909815644542287880)) (node (node (lf 64324987412517) (lf 9002893895968383074326) (lf 64324987412517) (lf 64324987412517)) (lf 1126020867820241098) (lf 3522881) (lf 107760797139012))) (node (node (node (lf 112161730035853) (lf 9224254817156718952456) (lf 112161730035853) (lf 112161730035853)) (node (lf 1564833) (lf 1107993268392067122) (lf 1564833) (lf 1564833)) (lf 16980517037) (lf 837755302798655512)) (node (node (lf 10256632915856673923078) (lf 1098955282677825548) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 13758980237) (lf 207816154374234) (lf 1135009371282964510)) (node (node (lf 100067236446375) (lf 81370840186900) (lf 100067236446375) (lf 100067236446375)) (lf 48934106587159) (lf 3522841) (lf 1107974028415385612)) (node (node (lf 65424633258007) (lf 91262820859940) (lf 65424633258007) (lf 65424633258007)) (lf 14832804045) (lf 3162451) (lf 137447611514950)))) (node (node (node (node (lf 1409392645) (lf 630578717978099720) (lf 1409392645) (lf 1409392645)) (node (lf 16711622837) (lf 6979895332) (lf 16711622837) (lf 16711622837)) (lf 14966972575) (lf 3457393)) (node (node (lf 26939175854089) (lf 5534689831825006821388) (lf 26939175854089) (lf 26939175854089)) (node (lf 116561924391109) (lf 1126034055449444402) (lf 116561924391109) (lf 116561924391109)) (lf 16577896691) (lf 837768496938385432)) (node (node (lf 1286173) (lf 882783596854001678) (lf 1286173) (lf 1286173)) (lf 5436448785) (lf 1056881) (lf 963872586918969396)) (node (node (lf 3020201997) (lf 1098959680724336660) (lf 3020201997) (lf 3020201997)) (lf 8120901657) (lf 3195179) (lf 88520753217558))) (node (node (node (lf 1122313) (lf 6124985639985762959368) (lf 1122313) (lf 1122313)) (node (lf 12685058205) (lf 882796790993535014) (lf 12685058205) (lf 12685058205)) (lf 1810593) (lf 3244411)) (node (node (lf 1220629) (lf 882782497342259212) (lf 1220629) (lf 1220629)) (node (lf 57729259970569) (lf 945866977925742662) (lf 57729259970569) (lf 57729259970569)) (lf 139104933028021) (lf 900822190525055004)) (node (node (lf 6375858207) (lf 945833994053369870) (lf 6375858207) (lf 6375858207)) (lf 1089990970954121427) (lf 3416479) (lf 1135026965348057178)) (node (node (lf 11879702697) (lf 9224119716864478986262) (lf 11879702697) (lf 11879702697)) (lf 67626072694859) (lf 3309875) (lf 1157536166049300518))) (node (node (node (lf 1155085) (lf 747672309632122888) (lf 1155085) (lf 1155085)) (node (lf 12819226783) (lf 1107976775717666854) (lf 12819226783) (lf 12819226783)) (lf 974887) (lf 5829873768000938803216)) (node (node (lf 14295474325) (lf 9224254819355742208012) (lf 14295474325) (lf 14295474325)) (node (lf 14631403723) (lf 1098989367538286666) (lf 14631403723) (lf 14631403723)) (lf 1117028513516011702) (lf 837768497341038622)) (node (node (lf 1315079681447624741) (lf 1098959680723779604) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 117112149942421) (lf 3522833) (lf 725160913262510092)) (node (node (lf 103366442524820) (lf 1098960780235685910) (lf 103366442524820) (lf 103366442524820)) (lf 6241869901) (lf 3293509) (lf 1098986072023400516))) (node (node (node (lf 43432789811215) (lf 1125974681821167624) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548449) (lf 6979895346) (lf 1548449) (lf 1548449)) (lf 138554573095116) (lf 6641539518842936737816)) (node (node (lf 12282224791) (lf 666610814874189838) (lf 12282224791) (lf 12282224791)) (lf 121509793800333) (lf 1144052310303523002) (lf 7896107270340352737310)) (node (node (lf 1384489) (lf 882786895523250196) (lf 1384489) (lf 1384489)) (lf 65426781003799) (lf 3293467) (lf 78073983189006)) (node (node (lf 101717107859607) (lf 1098969576328445988) (lf 101717107859607) (lf 101717107859607)) (lf 16980353181) (lf 3293523) (lf 141300801011786)))) (node (node (node (node (lf 4630683653) (lf 9002641686692668473352) (lf 4630683653) (lf 4630683653)) (node (lf 137451705696443) (lf 945866977925742628) (lf 137451705696443) (lf 137451705696443)) (lf 761937) (lf 3178869)) (node (node (lf 82209907429036952849072140) (lf 7231790286609372577804) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 5302198343) (lf 107759119417412) (lf 5302198343) (lf 5302198343)) (lf 16577880275) (lf 6346391615862070296604)) (node (node (lf 4093878285) (lf 1098956382189010958) (lf 4093878285) (lf 4093878285)) (lf 14027448521) (lf 2105585) (lf 9150548929844295155764)) (node (node (lf 3154436111) (lf 82466727821334) (lf 3154436111) (lf 3154436111)) (lf 14564368585) (lf 3326251) (lf 10804936740))) (node (node (node (lf 22541129293829) (lf 7453151213295266594824) (lf 22541129293829) (lf 22541129293829)) (node (lf 16980091037) (lf 91266444836902) (lf 16980091037) (lf 16980091037)) (lf 2105553) (lf 3375485)) (node (node (lf 29138736029701) (lf 747674510937079820) (lf 29138736029701) (lf 29138736029701)) (node (lf 118761216090308) (lf 1126010965704917062) (lf 118761216090308) (lf 118761216090308)) (lf 139104664330421) (lf 981886983817871388)) (node (node (lf 999903581619609750) (lf 675621310382129172) (lf 999903581619609750) (lf 999903581619609750)) (lf 51132995625029) (lf 3547567) (lf 1144046259230720112)) (node (node (lf 16174686377) (lf 945838390623223830) (lf 16174686377) (lf 16174686377)) (lf 121510733439179) (lf 3359031) (lf 10805100594))) (node (node (node (lf 42334217805837) (lf 909801896485994504) (lf 42334217805837) (lf 42334217805837)) (node (lf 499769) (lf 1098969576328986662) (lf 499769) (lf 499769)) (lf 8121032777) (lf 837756401773428752)) (node (node (lf 17044108140551) (lf 1098955282677547020) (lf 17044108140551) (lf 17044108140551)) (node (lf 42336231399437) (lf 1108000964973756498) (lf 42336231399437) (lf 42336231399437)) (lf 113643749955258445950812216) (lf 900822190659272734)) (node (node (lf 1368103) (lf 747678906701889556) (lf 1368103) (lf 1368103)) (lf 121510330671253) (lf 3326229) (lf 88520081686540)) (node (node (lf 134153036538004) (lf 909809595080851478) (lf 134153036538004) (lf 134153036538004)) (lf 8389369941) (lf 3457353) (lf 10805379142))) (node (node (node (lf 43433863667727) (lf 9224281838754483224584) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450145) (lf 945866977925742642) (lf 1450145) (lf 1450145)) (lf 138553767592108) (lf 7600770210677578252312)) (node (node (lf 13745439023113) (lf 675618012786769934) (lf 13745439023113) (lf 13745439023113)) (lf 44535523139599) (lf 14020102025498824769596) (lf 8043744273325080887326)) (node (node (lf 828759099802173576) (lf 9076680871163843870740) (lf 828759099802173576) (lf 828759099802173576)) (lf 135804250415315) (lf 3473693) (lf 88520618442772)) (node (node (lf 1107989974287311014) (lf 111055640870948) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6376087583) (lf 3359063) (lf 1157560357721391178)))) (node (node (node (node (lf 2617319431) (lf 639585917232857096) (lf 2617319431) (lf 2617319431)) (node (lf 16778772667) (lf 115455700910116) (lf 16778772667) (lf 16778772667)) (lf 1827037) (lf 3252619)) (node (node (lf 114908697059469) (lf 9224038646573628030988) (lf 114908697059469) (lf 114908697059469)) (node (lf 47834057990151) (lf 7748542345840383574084) (lf 47834057990151) (lf 47834057990151)) (lf 66528305913909) (lf 837761900136955932)) (node (node (lf 990895282853224596) (lf 9002893891570336563214) (lf 990895282853224596) (lf 990895282853224596)) (lf 1728595) (lf 3227907) (lf 1117002671233892424)) (node (node (lf 12819226791) (lf 82470351699990) (lf 12819226791) (lf 12819226791)) (lf 14564270233) (lf 3408175) (lf 10805100580))) (node (node (node (lf 40134926016521) (lf 675614713312362504) (lf 40134926016521) (lf 40134926016521)) (node (lf 8523341879) (lf 7453367402570055188518) (lf 8523341879) (lf 8523341879)) (lf 1982692) (lf 3473789)) (node (node (lf 46732801187861) (lf 909804095509250060) (lf 46732801187861) (lf 46732801187861)) (node (lf 50033081294923) (lf 1126015363751493702) (lf 50033081294923) (lf 50033081294923)) (lf 69827109511255) (lf 1144016570403504156)) (node (node (lf 270365) (lf 7453160227091591118868) (lf 270365) (lf 270365)) (lf 46734814781461) (lf 3244301) (lf 882794046778015752)) (node (node (lf 20535754803) (lf 1125982378402398230) (lf 20535754803) (lf 20535754803)) (lf 9224371956933029675210) (lf 3408193) (lf 115459526115378))) (node (node (node (lf 112711552966797) (lf 7453367386077380771848) (lf 112711552966797) (lf 112711552966797)) (node (lf 96718788214909369626001440) (lf 909834881834975282) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 66528037642281) (lf 954865385248292880)) (node (node (lf 47832447000599) (lf 909804097522712588) (lf 47832447000599) (lf 47832447000599)) (node (lf 121509793849541) (lf 1108019656671527016) (lf 121509793849541) (lf 121509793849541)) (lf 1153058410180837560) (lf 963872585442574366)) (node (node (lf 3154436103) (lf 882786895388885012) (lf 3154436103) (lf 3154436103)) (lf 9002984002601856041108) (lf 3408153) (lf 909815644810723340)) (node (node (lf 31339772698647) (lf 9002956946363166375958) (lf 31339772698647) (lf 31339772698647)) (lf 8389369885) (lf 3293515) (lf 135250735710278))) (node (node (node (lf 113811198713999) (lf 9076897037348888281096) (lf 113811198713999) (lf 113811198713999)) (node (lf 46734412161093) (lf 1126010965704917042) (lf 46734412161093) (lf 46734412161093)) (lf 17114456239) (lf 8855148807692109463576)) (node (node (lf 6789122479188201341064) (lf 882783596853886990) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 14966972619) (lf 14093889002893577273406) (lf 1116994973444538408)) (node (node (lf 19998818348) (lf 1098959680724058132) (lf 19998818348) (lf 19998818348)) (lf 1108004270019068054) (lf 3490079) (lf 909815645347594260)) (node (node (lf 3825639449) (lf 137447141163044) (lf 3825639449) (lf 3825639449)) (lf 8523604047) (lf 3375457) (lf 1126015366369067090))))) (node (node (node (node (node (lf 1409359877) (lf 5239505895649074839560) (lf 1409359877) (lf 1409359877)) (node (lf 12416639129) (lf 1126007667169984548) (lf 12416639129) (lf 12416639129)) (lf 14967070879) (lf 3514795)) (node (node (lf 113261375897743) (lf 639588119879991308) (lf 113261375897743) (lf 113261375897743)) (node (lf 1459212463857246212) (lf 134148204068914) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 13577380161131920359472) (lf 7600815246673852039192)) (node (node (lf 155037179559964) (lf 747675608167006222) (lf 155037179559964) (lf 155037179559964)) (lf 5436465229) (lf 1056895) (lf 981886984891613228)) (node (node (lf 1417261) (lf 9076707892761608142868) (lf 1417261) (lf 1417261)) (lf 5973401673) (lf 3326245) (lf 88520752775190))) (node (node (node (lf 2617434119) (lf 9002650693891923230728) (lf 2617434119) (lf 2617434119)) (node (lf 8389107757) (lf 137447141605412) (lf 8389107757) (lf 8389107757)) (lf 1810649) (lf 3539321)) (node (node (lf 1728661) (lf 9002686724887965515788) (lf 1728661) (lf 1728661)) (node (lf 57729259987013) (lf 9224317900536851087428) (lf 57729259987013) (lf 57729259987013)) (lf 139104664576213) (lf 837768497206820892)) (node (node (lf 6375596055) (lf 1107963581578133518) (lf 6375596055) (lf 6375596055)) (lf 185823505596499) (lf 3318163) (lf 981902378993926230)) (node (node (lf 3288702993) (lf 7231871356900223533078) (lf 3288702993) (lf 3288702993)) (lf 6241869899) (lf 3195187) (lf 134151224066084))) (node (node (node (lf 109961364504713) (lf 882780298319003656) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819292335) (lf 945847186716409894) (lf 12819292335) (lf 12819292335)) (lf 860231) (lf 3408255)) (node (node (lf 10537345173) (lf 7748515293456293724172) (lf 10537345173) (lf 10537345173)) (node (lf 119860593524939) (lf 1126034055449444422) (lf 119860593524939) (lf 119860593524939)) (lf 140204444672183) (lf 7527046288075924013086)) (node (node (lf 1319065) (lf 81368558370836) (lf 1319065) (lf 1319065)) (lf 119311307530437) (lf 3440913) (lf 88519813693448)) (node (node (lf 64324987412501) (lf 909809593067552790) (lf 64324987412501) (lf 64324987412501)) (lf 1126021967331868874) (lf 3547567) (lf 141300398080068))) (node (node (node (lf 918828892453732493) (lf 909801896486158344) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2105535) (lf 1126007667169984562) (lf 2105535) (lf 2105535)) (lf 16174915757) (lf 6198817661073102192664)) (node (node (lf 10256777031044749778950) (lf 1107962482066784268) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 14027432133) (lf 139105067229403) (lf 1144016570537721886)) (node (node (lf 11678318759) (lf 1098959680723894292) (lf 11678318759) (lf 11678318759)) (lf 52232641470535) (lf 3195163) (lf 882794047180668942)) (node (node (lf 34638307581975) (lf 882796790993436708) (lf 34638307581975) (lf 34638307581975)) (lf 16980353237) (lf 3195219) (lf 141304022384710)))) (node (node (node (node (lf 2483134469) (lf 7231754255613330292744) (lf 2483134469) (lf 2483134469)) (node (lf 12416524441) (lf 134148203790372) (lf 12416524441) (lf 12416524441)) (lf 17114587295) (lf 3482023)) (node (node (lf 44531361898505) (lf 666609713080860684) (lf 44531361898505) (lf 44531361898505)) (node (lf 125358017413317) (lf 1126035154961088562) (lf 125358017413317) (lf 125358017413317)) (lf 16846332147) (lf 927843788020891672)) (node (node (lf 1946329101) (lf 78070023602190) (lf 1946329101) (lf 1946329101)) (lf 5436416017) (lf 2105599) (lf 981886985428484148)) (node (node (lf 11068316686594672459788) (lf 1107966880113295380) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 14564384969) (lf 3244331) (lf 1098966829831716886))) (node (node (node (lf 13745036271623) (lf 666607514997129224) (lf 13745036271623) (lf 13745036271623)) (node (lf 16980091061) (lf 91264163135526) (lf 16980091061) (lf 16980091061)) (lf 1777873) (lf 3277179)) (node (node (lf 15944596496389) (lf 76970511859724) (lf 15944596496389) (lf 15944596496389)) (node (lf 99135754527527676485877768) (lf 111057654333510) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905641205973) (lf 918836589034569756)) (node (node (lf 86441664369572614550765582) (lf 9002956941965119864846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1744981) (lf 3449251) (lf 1144034164602814554)) (node (node (lf 11879702673) (lf 882787994900512790) (lf 11879702673) (lf 11879702673)) (lf 6107586635) (lf 3326259) (lf 141298385092646))) (node (node (node (lf 24740957921293) (lf 9224119709167897591816) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325151) (lf 1125991174495584294) (lf 17114325151) (lf 17114325151)) (lf 581671) (lf 837755302261784592)) (node (node (lf 99516339658901) (lf 909804095509413900) (lf 99516339658901) (lf 99516339658901)) (node (lf 14631420107) (lf 1107996566927245386) (lf 14631420107) (lf 14631420107)) (lf 1144050661371592886) (lf 7379508364282998194206)) (node (node (lf 1315075283132653572) (lf 1107966880112738324) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 134704738771141) (lf 3178773) (lf 725162012774154252)) (node (node (lf 134153036562613) (lf 1107967979624644630) (lf 134153036562613) (lf 134153036562613)) (lf 8389369947) (lf 3342661) (lf 1126007669787672644))) (node (node (node (lf 43433863553039) (lf 7748542312855034740744) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105533) (lf 134148203790386) (lf 2105533) (lf 2105533)) (lf 138554573095084) (lf 837756402310299672)) (node (node (lf 14429905047) (lf 666610817155891214) (lf 14429905047) (lf 14429905047)) (lf 13758931085) (lf 2072701) (lf 9150485867354883948574)) (node (node (lf 57727112241189) (lf 7453367392674450538516) (lf 57727112241189) (lf 57727112241189)) (lf 65427317907479) (lf 3326235) (lf 945844441963970574)) (node (node (lf 135802505322663) (lf 1125991174495322148) (lf 135802505322663) (lf 135802505322663)) (lf 1826911) (lf 3342675) (lf 1098989370558283850)))) (node (node (node (node (lf 4630814725) (lf 5460875831733246869512) (lf 4630814725) (lf 4630814725)) (node (lf 137451705696443) (lf 111057654333476) (lf 137451705696443) (lf 137451705696443)) (lf 1056861) (lf 3277173)) (node (node (lf 82209907429036952849072136) (lf 666609715362562060) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 5839069255) (lf 1098986069003124804) (lf 5839069255) (lf 5839069255)) (lf 16846315731) (lf 837756402578735132)) (node (node (lf 6241361933) (lf 1107963581577969678) (lf 6241361933) (lf 6241361933)) (lf 16174948559) (lf 3162371) (lf 981886985562701878)) (node (node (lf 4228243471) (lf 882787994900398102) (lf 4228243471) (lf 4228243471)) (lf 16711885013) (lf 3391789) (lf 8657453092))) (node (node (node (lf 40133315338245) (lf 7748299118475156291592) (lf 40133315338245) (lf 40133315338245)) (node (lf 1564735) (lf 1107976775717503014) (lf 1564735) (lf 1564735)) (lf 1712289) (lf 3391869)) (node (node (lf 46732801155093) (lf 9076545758776975998988) (lf 46732801155093) (lf 46732801155093)) (node (lf 118761216090248) (lf 115455700910150) (lf 118761216090248) (lf 118761216090248)) (lf 9298276040563618513108) (lf 1080966175620202524)) (node (node (lf 999903581619609742) (lf 675621311321653268) (lf 999903581619609742) (lf 999903581619609742)) (lf 64327672045651) (lf 3178761) (lf 1135043458022473848)) (node (node (lf 168228903354419) (lf 82470351814678) (lf 168228903354419) (lf 168228903354419)) (lf 122610245066955) (lf 3473719) (lf 17247551538))) (node (node (node (lf 9887652997286160605188) (lf 74773770420232) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 499761) (lf 1107976775717945382) (lf 499761) (lf 499761)) (lf 8121032745) (lf 7526983229984559317008)) (node (node (lf 30238650343447) (lf 1107962482066505740) (lf 30238650343447) (lf 30238650343447)) (node (lf 12249052440094493458444) (lf 1126015363751673938) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 113643749955258445145505848) (lf 918836589168787486)) (node (node (lf 3154452519) (lf 747678908983590932) (lf 3154452519) (lf 3154452519)) (lf 134704470204565) (lf 3211543) (lf 882794047046451212)) (node (node (lf 1098981675520925844) (lf 9076707893861119770646) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 6241820701) (lf 3162443) (lf 17247830086))) (node (node (node (lf 9961448981879765196806) (lf 9002956938666584981512) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 2105521) (lf 111057654333490) (lf 2105521) (lf 2105521)) (lf 17114734799) (lf 7822131139562495524888)) (node (node (lf 84628054252200188107210772) (lf 675618014128947214) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 43435743043599) (lf 16980599029) (lf 900822191330361384)) (node (node (lf 101166882300070) (lf 909808493555925012) (lf 101166882300070) (lf 101166882300070)) (lf 135804116164759) (lf 3490077) (lf 88520618557460)) (node (node (lf 1107989974287310998) (lf 115454224252964) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6376054863) (lf 3408215) (lf 1126010968322555978)))) (node (node (node (node (lf 4764803079) (lf 7231763262812585050120) (lf 4764803079) (lf 4764803079)) (node (lf 4094074925) (lf 1098993765584617508) (lf 4094074925) (lf 4094074925)) (lf 1827033) (lf 3408249)) (node (node (lf 114908697043081) (lf 675616913275142156) (lf 114908697043081) (lf 114908697043081)) (node (lf 5302181895) (lf 909834883848290372) (lf 5302181895) (lf 5302181895)) (lf 68727329169461) (lf 6641602571436743295004)) (node (node (lf 990895282853224588) (lf 909805195021041678) (lf 990895282853224588) (lf 990895282853224588)) (lf 50033618231379) (lf 3252619) (lf 954875283671515212)) (node (node (lf 11745419407) (lf 1098960780235407382) (lf 11745419407) (lf 11745419407)) (lf 16711884953) (lf 3440943) (lf 17247551524))) (node (node (node (lf 79791760533807327459983364) (lf 7231799291609604079624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243487) (lf 882796793409601574) (lf 4228243487) (lf 4228243487)) (lf 2007269) (lf 3506557)) (node (node (lf 46732801122309) (lf 945832893065084940) (lf 46732801122309) (lf 46732801122309)) (node (lf 181424653697099) (lf 134148204068934) (lf 181424653697099) (lf 181424653697099)) (lf 8523800663) (lf 837761900271173662)) (node (node (lf 270361) (lf 675621314945531924) (lf 270361) (lf 270361)) (lf 64327135158293) (lf 3293453) (lf 1157532865501102088)) (node (node (lf 1482805) (lf 882787995034877974) (lf 1482805) (lf 1482805)) (lf 999920078253867210) (lf 3440961) (lf 17247830066))) (node (node (node (lf 94568470151309) (lf 7748515291257270468616) (lf 94568470151309) (lf 94568470151309)) (node (lf 1564861) (lf 945863679390810162) (lf 1564861) (lf 1564861)) (lf 66527500509225) (lf 981886983012565008)) (node (node (lf 47830836371463) (lf 9224281840953506480140) (lf 47830836371463) (lf 47830836371463)) (lf 13758980293) (lf 2056315) (lf 981886983952089118)) (node (node (lf 3691307015) (lf 81368558485524) (lf 3691307015) (lf 3691307015)) (lf 9003002017000365523092) (lf 3424537) (lf 88520082128908)) (node (node (lf 34638307680279) (lf 9224317875248083648534) (lf 34638307680279) (lf 34638307680279)) (lf 14832853205) (lf 3342667) (lf 141303753916486))) (node (node (node (lf 95668115996815) (lf 9224470989938833129480) (lf 95668115996815) (lf 95668115996815)) (node (lf 46734143692805) (lf 115455700910130) (lf 46734143692805) (lf 46734143692805)) (lf 17047617742) (lf 9150296712871999160344)) (node (node (lf 7969822190145161576596) (lf 78070023487502) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 122609439694991) (lf 14093889002893308837950) (lf 1135009371954053160)) (node (node (lf 19998818348) (lf 1107966880113016852) (lf 19998818348) (lf 19998818348)) (lf 1108007568621101206) (lf 3178789) (lf 1098966829697499156)) (node (node (lf 8120639541) (lf 107756837699620) (lf 8120639541) (lf 8120639541)) (lf 8523603999) (lf 3408225) (lf 141303619682408))))))
set_option maxRecDepth 524288 in
private def p17866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106c2a4c55f0c461802298c5310a9115ee322857a8ae31f6c22387fe8ad31104149456781f614dc08c455d8a5e0ab42ae4565875a13222aec2a90fad153614383e987d2054229ac5350a99155e14183e9029d14de2b886390ab914ce298860c8a5f1d0c39f82a70e9114b630785d4890f06ac18884868a0b088c27a440b8c7218da1f4c58507c317ec2e643d98a6a15921e4c5150a2211b21cfc3270733000c2f5860b0a410e4e28a850f08fd0e3e0c28ae10bd10e0e314853686df048c36f42c583922b9213cc3ad064909ae22c8284844f1a8411386ba806f00dc08c42378a1e1202116c3e9023905d620d81750689072e20d858d03fe17f20dac1ad02c605e208ec145023906c6247843c81930c5420180fd019210e4162818f872a0a4a07ec3df07c20a4a067c5bd04b9032e000836b0545032618a8304811f125c1e1408d8a6a1822037c52f0c4100de20d85710c7217fa01ac0350066048c01b806901a61afa01bc02d0012002c0038141011e023401a8033006e048c06480cf01fa032c03741758bfe04ce31c85f0823f14cc302841a82370ecc28d406f824600cc01680090016001c0a0808f011a00d401b80c9019e03f40378069005a00cc01b80d30cc208b4365406f805a0024002800b000e0504047808d006a00cc01b81230192033c07e86670cc219b40ba806f04d6051408e827907d60fb40d886730d0219a4111811a80df048c019802d0012002c0038141011e023401a80370192033c07e866704d601ba08dc3d9031e0b642cd86070bc501be0a0808d0066048c064802d001200140058007011e00d401b80cf01fa19b40ba8661028a19c433380d3011209e40d881b5035a19a433e866b043e143403786750266046c08f83c907d20fb433b8681093e063c27a85990c1e18f208dc1450236072a099c50d043e00041f7840b08121a0c33c8241026607e4261825d0b1a16ec0ffc6450c85072e18a866d08720e0c1c7839b072a19e433f867703fe029c24e836f00c60f2c33d82c5077d05d600380090002141428785110a261a0c340867f0446126c0ff81cb0b6214b42de825d047a04ce08280e50ace04c6315855681fb00b4004800b000e0504047808d006a00cc01b81230192033c0698069028604c40998249049a103407e868500de1a1a07ec263005a05ac0ba40cf81a601a40a380fd0df60e0c20f842708620e641ce839f072604cc36086ed0dd61bbc34c850b019e1b3c24e81ff0ad20dbc1e983d50dd21bc411a8279023e08dc02e86c5043e072c12e85b10c7216f21b7c50b068a17c429685ff0c3e106c1b784d48ad306c40d686c50cd6087c0e585b10a5a16f40cb825c848b0c94103c10b02c317a4080c61d0ad103260b0810d0246034c01b8033006a023c0a08069000e002c002800902020324130868f040e199c338820b0cda088458d888e840f083c10381691155032609180d3006e00cc01a8141000e0014004802d048a16cc0644b1d863a02aa58dc0d1115a0a2433983db023215d429885e105b1032609180d300d2032433386cb04d709ac0bd40c9828e0322080c12301a600dc019803500d2001c0028009005a1afc044810d00be05040348245020216ce13280c90197199c131817a819303f437d80cb01920e7411086ce8197051c07e86fb0192032c1ce839f0d9e1bac37781ff07ae127408c81cb0ae6188c2d94b19892610f2122c0690286091409846bf84c209a434782130d7d08ae21f843c82031a3c365822b02012c5e0a380fc8d1f050c098468b85120ae2122c26500d204cc122824d083e103437d868f00de1a2a365c2130d9604c4080c66f02021b5235fc6bf041e19ba365c143028e19ba335c6cb020219aa2ecc3270bb2155a578c60b0b21148e2b585230b2206123cbcaf103051bf6220843c8203051c1ce81008df7051c080462d8b1e17a22fac5fb0c61162611485888b2f18742a144ff8a0213421fec50707fa13fa2c6c50709fd162628483dd04ba04642de85418c7215c228dc10b0ad6148c2ed82c283cf17a40eec61d0c5905860918033006a00040ca816103c207740be858d0a3615042ab807b01ce0a6c0f344178c8a17d20f3c00913e5077601a8033024606540b081e703ba07840468141000e00141128417023215c429685bd04ba00243cb4417824600cc01a819502c207740f38225001200140a0808d082e09742de852d0b2e063a0b0c00102c203942c485598c16156237bc5150a261bf437b845b0df507ce24a81f28ba717ec2e94af595ea0b0a58ac5270309147628e8002962706540c24b1195e615a2295c52b0b29149e2c985258006149c2924b0f85862bc40c24b0d8c5615022e8c5d10bb318ac2f3458f8c3a176228fc58f029e147c2c045878a56161a580c5150a222c02585c2e105252c262e485e495cf000c57381528a9f18a42a74b07821e0422582c1bb06ee0c922f6c5fb0bd92c0e30585ea96030b7c23644c9864e06f41bbc5ed0bf616b20f9c5130a1e09cc13384c909960ddc0f94aff821e003406241e383c606f257ec5a50aff18a42bf4afb838a06ea29dc6290a752be630585aa95ef0b0457ac0030bb22bce30e851c95e3164c577c5fb0bb9172631485c895db026c0414aeb82a22ba60018ae78afe18a428b4ae58026054a571c62b0ba12b8630e858e95bf09dc139816302ed) (ReplayFast.packedGroup 6 0xf2611b81930a2a14441c9852b079110ae0e48150877b2bbc16041f383e60a0c11b843508461f5c1c98305033e113c3d7426f802e155a0f9c571050610d4218842b084618ac33a860509d216ec3fc87f102fe16c413783bd092a1bf415a417f850608dc289850f02fe1fa424a81f302c7058c265417f846e064c28a85130a22143c33884cb099e10ec1b1846f030e05fc2c985910bda2be419181bb093e127439b4671850608dc0b184490f5916ee2b88675046e064c59585150a26144428784cb087611bc236818705a208dc0c981810b262bbc2dd82be84df1454338871a84cf08dc289850f04de099c10a849315be132a33ac4470f6d18ae246822a8b770bcc1c9447f850608dc0c985150a22143c222847f07921fd4295c46f05e60b440c3852b057d16c62dd85150a2614442d884e10e661cdc22e86fe8b6319d42d8845d0df116c6289872a8ae3111422387de85070a0c13782670b621f5c401844b0ae220022d8c26f04ce111422387df0fce15c610984e8850715c42d885150a261444287828308e611b40c3843b0e62111422387df0f3e132c00b81d90c561eda398c5130a1e1f5c3d2844b002e200426581d90c561efa141c5b1046e064c28a850f05a20b9414187d70ec211fc18080110ee2009458a428389be1454289826f04ce111c3ad8011042a06142c983e10506115422987308b632c043e384470f9515c62d885708b2b16540c245b18a22145421f846d05ca16c259dc0ed02692ce61798aec966f102c2e04b35875a0c9a30ac18d0afe1852599c2e505952c062208b00835f06bc05146c183261b02067c40b019d2cc60ec8168965f149c0c14b2d83262cae0ec867e965304d40434b27921a0aa440e47db889a1f6a592c3a1064914ae29585de964717d40b54b218016006c28e4b1f837a2c6e57c85209623058c28f468583ca1a12579c1e503792bc62228ab68b031604570818295cb07142d5c1830b5606ea4a9c32f107b1bbc14347ff88860d2c14947db8896111452447498026254a3a1c6ef05051cfe00d80070a4118b6161862d06491ce619f83228e6b2be40dd471d875e1afa2a2c5450b251c161cc83228e030a4c19783248a5714ac0c046fb80121af22bec57d04b91bde1798121010d1bc60e281b88ddf172400146ed801a1492375c4d309451ba600c85248dcf14942d681b88d9f14642ef82be8a5b08140fb42af8a5a0aba176c2ed05251b2e41e800b132d1b160b88009029d1b060ec816a8d7f0b0c31686028d7b006c29246998bda1612343c19f02cd1a160e180130c51147e0b58169032605b428f46838c52054c0ec858102d62b84335c193030118e61d786030bd2132457081d9030a064c0b5451f8a3e0602307c33d0c1d18ae0e286298372188657e81528c3b060430bc16d0326059a30ac00f029d17c624785f08c1f0054191860b96120a1a304c3af058606f4303c5af0bbd180e1d783268bf714cc2fe45c786ae110c1494037827a00da259c30f0965152609f85488b7304f43104589871218e22aec13d0b111436284866a8a0b142c28244fd827a157226bc50b09ad046609e811889ab141c27e41418a16135204cc141013102560a0809481f704fc07d40f7827e03da07cc13f01f113d628484f489e3142427844f38a1213ca242c50d0909168e2e385a28af3171c2bc457d8c0e15f228cc5b90a3116be2dc85ae8adf16e42b745558b7215522b6c5fb0ad9156e2fd855a8aa717ec2a9453f8bf614fa2f0c60f0bc1168630785a08c03182c30b456b8c1615aa2a8c60b0aa114f630e853c8a7318ac29c45ff8c52185220dc609083517f6301841a8b87180420d45c18bfe106a294c5fd083509762e1825c8a2f170412e40038a2e000a28cc52900050f5628c8002812f050404b412f827604ba111c22307a918de0a08636890f143424340a38292028a050c149014104d60a1813481ff051c07f44dd8a26137226dc51309b5136628984d8826f050c09b45038a1e140a27cc51109f117160de85ab0305023612e841b011a1712340c25d0b8e171233fc1bd0cfb06142d5caf10b5519ee04d80628cf3026c03f45f583b206f22eec4e50bea1772290c521000513a6288850f09d119de0e2814c8a8b17ec2a2462f8c1618ba338c5130ce21bda33ac5150e5119ce1d982c28ce3117438e466d89ca079c19345958b2a13942dc86328cb71c1435080510cb5150e091802100f6000c5798542896700ec0d3804f0b99129e25384b3087919ae11484f28cd31104147459b8836166c0974667828201441ed81188cc304f4112804f02310f5628483d5093e13d2322c1c50392257a321c003162204122a4c201071a106c2a480f689d3124c274463d85c2018231cc0b307ae159a2a5c6070a9518de0d583110129188e09e82290c430f742ae84f50c7e15de30385768c1b123421e460584de099c10945f1888610f22f5c6bd0e5e040c37345bb8b76144c287873908ba1c022d8c27704de06442d845e3827e0f74058855c8acf04fc2b345d5805a05ea2dfc25d01f216fc2afc6230abd08de28a82368b9b04fc07d80990b7b157c31185468b771454287826f04ce16ea2dac6450b6916ee10987348ac7181c2b145b38a2a143c0cf84808abb08a408c450589361412297c55d0a5e1f1c15587ca8b631454288843f08dd166e2bd85fc8b33)) (q (ReplayFast.packedGroup 6 0x11e439687210bd60f7427a830d07fe2cda104c43304e213740fec43f0fad07ee01b81110292197c0a3869102861b7c09c814504b607ec10081fd0d561cac38784c70bd60ffc10484ad09621cb439283dd071202cc27a85b90c7e013c028811f0e0e1c8418884670e5108260a3869104021cac0fd86ab0866082201bc1470d2210cc24c803703f6080435582090e5500de136842d0932088439684f9028e1a442198037015a02cc392836106b6094622080f7892e10f201bc1490cbe00dc38381a70222051c348813901ee1064209838d0cc21cac2bb87e704b903de0a4865f006e1c1c02781a7028e1a44219843709661c6407b841507b60f5c2e687210e4a00b434540f78292197c0a38691006e1c1c02781a7093204440a186df086604e433085670ae615dc01c855f0df203dc26a81250e56142c12e42218292197c01b8707009e069c0a3869102861b7c1ee82590e560e341008221015a1574092825084430964395849b0e1e12641104259893210cc13884dc806f126408881490cbe051c34881430dbe10cc138826d041a1cb428483dd04aa09640d5872909ba119c395872109360e3418680510e1e075c0568119006e15cc093855f01ed0956106872d0292197c0a186df04aa1ca42338721061a01442428531012a01ac0368636890b052432f820d0e5a095439484670e42014408881470d2209c413685750cce178c05681d10e1d095628481490cbe051c34881430dbe10cc13881390f6e1374395420d8222052432f81470d22119423587290e4201441ed820d0aea0464056822101621c3a110c27104da0742106c1490cbe0c440d581158a661212088c25504ae089408a8221022208a4383870f0e5a119439484f10292197c18881470d2210cc2e68389071a1c94106872a89e3052432f81470d2209c413a802d007205ec37c44ab89ea0c3459b4343884a0994306850283ff118c37240b7862217ec24340918cca13ac24c8149028604e40a281470c9e1a5c38b83f50bd6141c0ff84ab095a034435986a707960e240fe80b70f060ecc1d8877d06861fc42f981330e9a0f642e0809101f507fe0a181450d2e090c1fa847f0dca0f3c27881ff0c691f5e30687d68e2f1094132862b0a051c2e219827104da10b405680b3016207441ad870a8da72bfc2a780028d57050c0a287170da6040c3554801856a011a3fcc301059d1fd60d584848fe30b9416646ff86021bfa3f6c52703011f1e1ec85350f8d1fa6121823f0bd611e438446378e4611ec3844563805a00e40da86f8825b04b418881ab011a097408981170a96158c31b812301ed04b60d5812c8f6f06ac1c6820104521fa4096c12d0256049c12e854b0ac61eda3f4c22907ba0c440d5838d0402023420d8129024a14d431b810f0a911f9e0a186df028a090c11d85eb098e1c5a3efc5630a960e2c3e547d7886609c426d44c7886609c426384da8f9700ec18787c781f6043c04c45d58baa03ea3dfc02d056d1eee0a481430caa06ac37046b98286051437181030d7111fe0a1814508fd19be0a481430caa0c4418486e108ee1b62332c143028a051c33281030cdd1ede31b810f01ed09de2858201071a09dc26b457d81ae07ec2be812e8dcb050c0a284e108ff11fc372473986d21ce23d7c015017a0a1a33ac675126913a61f184e886a706340a7420d841a12c426e434f869e0d4c10d47ad85be0b323d2c1f10b650006000812301c91e7e24984ec82ff05fc0c242078d760ec410347978202042a3b8c2cd06260b3a275c48f09ee13aa3b0c7350a411d6e2ef82c285930b841644737867a0c92399c18d15fe054c2a8858283cf0c940f384e28e6310e420182cc8e37111c3af470386da132237fc1490286020236ec149028e0112310c1c3077718840dd4253838606ea128c25104a60eec08c46cf838606da35fc0b1036d082e15682a70e81080e105820302d100c62a983e10a4a030c01882848d770ec41934675824623aa2dec02505ee1b3a1c0c201071a03e42de809686fb0e0420f837c836b08140da414184020502338c27f064518b61d883248c0b0c8c58482848b870c04165440f86d60c8a127c5550b9d04de127840f026d16ee1d6862c8adf15bc2ef45b3833e05aa265ca6d055229821c8c4cb09a20e4426e45b1875a1afa2b8c2a70509155e1b4871c8a8b103420784828a6f0d04142452f8a2a0a1a295c5ef0645145658483248a270b4403045118812086a287c09b0cf60184274c2310239082610484dc89ab084426e443985be0b2a1ddc53701ed08761dd82cc81930bbc147407d80fa032210dc07d0871075610d825f0439074e0ea826903a5127e15282a2893b0e8417982ce88ff040c35d43e9802e0fa414241ff83fe1352237c09b008d114e0c98b22886b064c33f443183c206e2211c3e105090f262bf81508727004c2154283875e0c9213bc06f0b8509ce19d828484cf2be40dc42378f2e0b020f9c3b1099105fe2a2807a81bb1b7436980dd0cdd058e17082ca80fb0a0c03e87ed03e608dc28a85130a1e111422a845308b211240bf87f50e06058c3d6417f88760a0c03e87ed03e61454289845508a6116423f8703091a099c3dd817f0fe105de00b828680fb07cc1e484410a5e0e4c0f982a5050608dc21a842304ee09cc182807d086205dc0244431850610d421185b30609) (ReplayFast.packedGroup 6 0x111c48440b5801a1cca059c13f04ed01ae189806a8163003c1a9409985be1cc2019c38d0065025e24984fe812b0f7427e409388820322048c00b055a0a12046c20f01fd01b6223890280d710a42178315051e0a34221835a80770f1c20e83c4807307c40b54037872e1372019c20109ad00be048850b006e05240a18139028a19941c6820100d6126421f84eb0072040c1e88655068617ac1f9802f00760c3c0968033023e095c0d3863f09ea1b0c232847e805f00dc0a1814500d610fc275803902060d0c2f583f3029219541e88499012219941c6850b027200bc186811f0c4a0232017c0370072040c0a1814500d610fc27583430bd60fcc0a4865507a21264048866504020e3428586d7005e00cc23386c3044a013c2b380b10d9a162421e84a90db500ce0a181490caa04e437087bb062204aa017c1430dae1b540a48655071a10cc21b802d006600bc3a180930572187c14481330db602cc1a2403980d613ac01b8665029205143278095007600cc01786ad00720f341e583a90d5e1d0c03686b2807300dc0a181450d2e0524327866500d610fc27583430bd6090c1fa8499012208041c6850b027200e404986250c4e047c340830d06221abc35b846708c6089a049c38d011b12ec0a04039828a052432780370cca025401c869d02861a5c035843f09d60d0c2f5824307ea02441c6850b027206ac0d381a501261adc35086a50a52047c23285b50c7e11fc282808c812b050c0a2806b087e13ac1a185eb006e1a5c1fa81490c9e1264048866504020e342858139012a025c35b809904ae069c350846708ca1abc255847e8133051409c86650292193c0a1869707ea025c35b824302220c3406e81ff0d5d025e0d58311022102560a181450d2e01ac21f84eb068617ac12180370292193c33280910a1604e41e783cd07960e9c1d483a503f611fc35786b30fee1ff435b846b096a0b7c05381ab0d421a9c3e78783043e02d414380950b9e035428c406b828a00dc06781030cca02641e683cb0d6602dc01b8099019e040c0a283cd0d5e0f2c35981490c9e01ac35b8311035602443328201071a025c09180f9022a158205bc145016e1aba04bc149028a193c18881ab04020e34219842d012e151c2a5855f0c2203ec24380ad08b60d8414486ac816f05240a2864f086610dc016803b0d161ab204cc149028a00dc06781030c9e01ac35b83f5012219941c6850b0272114405b408d828a00dc08181490c9e0244332820104e209d40168033005e05e40da852502aa1aac2d680d7037607a2035c149028a00dc06781030c9e0fd4048866504020e342858143027207ec035869d022e106c2fe811f0a6a0f642f0863f03ae1a840d380990d5e118c0d4847f044e138404685eb047e11e435241d783f605143328201071a09c4136827508ca11fc28286a703ae02b42ea4099829205143278433086e069c029809905b200b401d827b05721ab20d4c1fb028a119c231822709e611fa08bc037019e040c0a281490c9e024433282010a16050c18683090d5e1ac423386a108ee069c2f5824303ea0372035c037020607ec0a481450c9e0fd4048866504020e3428581430272045c18683090d5e1ac4231847f0352138403541a9820605140a4864f027219941fa81fb022e0c34357846308fe119c11380390352037427981250c76157c07c41fb828a0f3c1e6847f08c61aba08bc03903520446088841b0a6a025a06ec149028a193c09c8415061a1abc2338463044e11fc340864109e5033e0a181490caa033c3dd81a7034a1b0c36484670dae0c3423c80dc819f00dc0a181450d2e0f440a4865501221994100850b0272045c2f581f501ba0c3418883090dae1b8436c846708c611ec361847f0d9208942798241019d037601b8143028a17ac0fa83f30d2e0f440488665071a142c219842504e204e4136842d04ca051c08f863f0a1a11fc27c879f09da125c385854901a607dc1bd80dc83eb09b421684df09f21b92096c03b061e04ae3e3841a822f00dc0a181450d2e0f44048866504020e34285812b0286051434b81490caa10cc09c84370cde106c29a83d90f8e1f2c08b412b828600dc332809108220fc436c84770dc2050c0a2869702921954100838d086610dc3fa86110c261f7c3e381178f7e1b52048c037086609c40a1809102061b8c26e8091006e040c0a181fd0dc5024601b843304e21ae404884dc806f051401b86b48223048c095859901f102561c682010b7d01b614487ce80d711dc2f5403784e205240a18139028a09940a386df0d22197c08881fb04121cac285838d041a10fc27583430bd6090c1ff812d0e5200dc391847b0e1218ac0d2806b0a2e15f42d086ab033205540fa40378272050c36f81490cbe051c34882090e56142c1c681fb02220514106843f09d60d0c2f58243025a1ca41ff8037061201b404a81a70e0e119439683dd023e18fc27a40958a2e02342988117012908360a3869104121cac1c6850b03f604440a4865f02861b7c09c820d0e5206ac188812d0252049411f823b07021c242b186aa841b050c36f81450fd20824395850b03f600dc08881490cbe04e40a2820d0d0209543208707009e1d8c03384630e5a08861ee84f4841b051c34882090e560e3428580370222052432f81430dbe04e40a281a7034a1c1c384820d08ce))) (q (q (ReplayFast.packedGroup 6 0x16b40dd42958b26060a10fc0250a4900d6223844f006a0a5421883ef08860b84166841107420094213833f043e27e40e38b04884f288c52a80130a4a109a1f7c295006a10c4223841d07de119621f8aa88863110422380a512e5109e54382a314450c3e2278447147d00d601a80ad16390a8e00981c304b108160098a02806b111c01a41a582d608140b34035806a104203dc08900f100d6227829516660b9417980350882270a01ac2cd07420094026836b064e179c5718b0d02620a8c0918431084e01ec03c80eb01ce28d401a830f034a076c1c585cc88c7048c213441b8836259a228c30111f50a5620882e5059a0a5400a83a10e6e17bc1ccc0250a310a561cc829508a1117e4a280a5132911462238375929602944ce429587320b9416582f3059a0e84208836b004a0a541ba439988220b942288025002e0b341d083990e6d1146228843f002e0b9416683a10822009422385190bde0c9419d845b931a02944f0443186d610c222cc4471469114600b82e5059a10441b583a1086300941cf442f82d22cb40b34429893a0e7a14bc1bf02a10a5614b8295054e00941e3894b014a267409184270bce19c41ea4427961a04c421341fb8a3207ea213c07b0d8203aa210c9b7014a25921bdc01f06f50c3619d830c883f0dac264417b82ce05ac102817a883b1104501441b814a26e2182c33b060910660238045054a05b4137441580520e7a209c1f102d1031e0638060882310fc1f9405d80c60184118805c87e70ba41f94407888e2a921fac44714c10fce1f980b3088224621f9c44101660b621f8c5af0c650fbe172821e87d70b941e0c09b059a0f0428743e58d320e4a1f1c007055214da1efc44710c10e062238a9e851700a41b581b4811b0e0420e8421083e143c046828b0569023604d808c87b7111c56543d9888e270a1e8c447127d03261d780c8879f111c4c243cd875e0cfc06443cb888e26721e4c44712950f1e227844713d50f161b5871c811b11bc046804881ff03fc02243c187c601821d4c09b0702101c04043a786da1aea1d2c009002620c210fc33f00260b341d0821f06490e5e0cf8aec871b0cec19e897c8123024400d86ee83fb0f840fe438181362bb40408377849a04d2190c301061b0b3c16583a105a214ba174c30116650b8e1d7839906410b66223891a80bb047402e83e3059903fe58b80ff073a012215cc05f00c60fac08e420d95f616942d4857f15c2054430b818482f309dc0bc40b3816602dc171820c841f05140a4805e827305b409c420d841a083a113c0290a49083e0df820f044e23fc4928921123e248c13b85e5050509de00b8276844f083c06781bf088e24ac144835c841f06fc3f883a1041e23fc49289211246005c15c8324841f089c0528b3305ca06fc0368017019e111c47d840f0bca0c3410742278fe20e8417281bf044e23fc4928921124623b400b82d8844f01b411380ce85c7029c0e941e986ee0c8a059c1e90165027e174809f00c508361af80cf0676083a0f4c381014e02940f4835f05c6083400b833b038a23e41c4c0290ec10e06107834104a90dee154874286eb0c9c2e882a286bf249419d89208627147c0ec85c485c7244419d891484b705ac296816684970cac1ba82cd05c60b3c3b88510833b06740b5824b090505ce0b9816883ff1c3436680d90d1902ce05980a703fd05960ec816483ff083c0ff825506ba07240dd81c9002e16b42d2855307c215fc12d80c3050a054449180f3054a05b4025831286bb243c1a9c44712250d160a8826784ce160a1a1c319124e111449143198896111c4994313888e0aa441243118ee6112c3b542578b0e16bc12b430d8afe17fc0a88153094a05b40c384ef02ce11ec2394309838a095a182c51505090b6639b82b98bca09de2bf85c90bfe0544142845f094502ce0598921019f111c49640b383fe02cc067820f04ee247c487828d838a0a261d78b0484ef005c223891303ea09ae2d68afa84bb0ebc16042598b0a16b412bc25902a1033e0ff8017014a083c3f883a104ae248c19285e50afe1724142890f08b2033a12bc017088e23ec104c02906d60e7a0fac3e10bda07d2059c0b703fe09ec099825704aa083c0e480b30412243c491825b0b4a06ea059c1c9002e02cc47b892304b616942f280030646038c0dc890e84b7005c2bf85c904d60e4a059c1c9002e111c0fd88fb0b0e0dac1628187016509660b68b31037108260e4844b03f6161c2d7839302da05a40ec81f1041102ce0fd8555018a0434061844b0c1e0c8c16883db0bca019c2e485ff050a128c14a830b01661c441f783190609095e0ff82e50fe20e84113c20f044e0956476844711dd089e00b8737043f17942a7857f01ad083e492820d888e24c206bc1c901ad08260dc891683ff01b447f41fd82220a1a0fdc0150bde173c0fac323052e0a120f4c905067624020ebc3df07ca0b320dac5190bde180a0d5c3af058506a60d4844d088a24220d4c90b089224ca0d3c57f02f3169457d4141875e2bda09fc1c5086104e61e485a482670d7c213835c819f07140a840b7816e033c483412d96362bea095c16f054e0fa205bc44f016d047e1e0802e822f071408ac3b1160904461d080dc81f700a41b5870481bb0b4416640d7818a0b14032c10d030e0192067c449124503261cc8324816f) (ReplayFast.packedGroup 6 0x150a063c09b018e11ba125c96f014e2a720dac447036a108c22883750682092c0fdc01503f511460da84230052114400a81c70ec111460da83d1036a00d450b836b0c720f1a211c43f1445092e50e80a9133906d60da824b08a2108c22384f48847005c1a0812d15f616b414c842289eb13f4054843f13c1114612581c3002e0e22141c4470505092e0da801708a213d405380a5049513d627a812d004a00ac225844704aa24fc4c787a512ad13d621f84f501522502258c4b1014e02944e944b1930602a449e4451888e00a40da8017025a13f40538294836b005c2638035036a111c228833b038a0a2423dc985014a275214ec29d0c0506d600b802906d6111c0968035036a0a0a213c44707a3252c0538a1c879717b412c43c989760f3214ac43f13190a0e21f8acc849f0cec14141f595fe093c143404b888e237201ac04b09d607d4053804b006a0f2c14a83c9001a12c21e5c1f50152012c01483ca852b07d4053804b0a4a111c2d6843f144601dc4a541f5809607d4213405b824611ea025c04b07a2016c05484e080b700d40fa804b07a214440c6800f052a134426b810f0b0a14fc2b6805b05a20b3427fc3a1160d13464da80a512c50f4614a804b03ea00d40e284d101520f440e2850d15f6169422088a1114a13c61a0827689a30a540e284f107a3003c0c68153834e054a14ac04b052a0f44054843f13710f460fa8477052b012c01a829507a202a405384d10a2a1276007818d0c410f4627f8295809607d400b8295031a127405480a70776070c1e8449d831a005c1dd81c3088e127227ac43f131512764ed80a513110a5602581f5006a142a025c1f5006a00a424e8295009613d428f81c90a5b14b4053844112b914b62208a5e89eb110445c404b852a127401481f5006a012c27a851f014e072423e404b802e146429285210b9e16142a888bf014e224c1a083e3039210ac0618285101a05b4079804a8a0b110428244ab887e2a1a24ec029006a0a5424e81c50956147e007851e893b0a54014849c8a3f06345734295852a145e2238464852b145c00b8227031a0a5228bc035088e10fc47244f183ea00d427845159272110c4a04511917e02a444f450d8a1a228c05288988a1b02a4053888c8a17111c47080a91149141621f8a62873b0e7415a440d881a04d2281c57f08cd1196220846489ff07d42238ad308862a92025c2a5009513f621f8ad289eb07d423b44f1888e2382276c9970886267a268c8a7088622820fac4d103ea11041fa44eb888e27e226fc447118113460fa84d1014a137c270c447136d137e0fa8035087e111c4608a8700220cec07d44d7831a0b1226ac33d0676106a268c1f5006a111c4b288c1001a131e19e81fb897607ea259c1c90da507d625981f5083b111c20e44b5844e0a52259c4b303ea004422384c7096a02944ce836b00520e7c1ea83a1059e0bcc0148447078e0c042318902898f12b425dc2a10532181225ac33d129512ce0fa80350963111c45844ad907a146416885ef164a0b320fac03503ea005c00784ab888e110446444a9888e226a24dc1c5093306341dd447f95fa06ea228c43f08b507d601a844f088e07d4052847f0bda087c292822705420c9c1d08451059d11fe2c985ad030606140de818d032607640b588b483eb111c227803503ea17b410f852505420c9c1d082cf059a0b440fa853f08fe06342e2805b03b2043c28f895688ff0c0444342058c3a02c20fac43f0b2616140fa818d030202c40a9819302da07140b38a5483eb226c15188b480f70cec2b8405d867607d201ac441006a01741fa4035806a029c03d805d088e08144b9403580ba00d420343c1821615b42d6407b888e017421f807b0152029c55489731386071c1c4407b80ba00d45524077838e06ea02ec07700f6029c23f844700ba01ec05380a900ee10fc4b28913150e26dc1a080290a3220f42e782d107c60f0442b405d80f6029c03b805d08ff005423ec44712c9017603d8077087e111c01283d5161a029c054849912ca26dc1a08123107a0b4402e407b806a01dc23b405d85960174179807a88ef111c53f43a987520b3a06ec10b020a0e8406e87ae8497111c4ed40778822126c0538477095601dc00a824b089e250a125c0a700d202a433a824b0b5a15b4254424b8152029c49a8775087606f457981d9129e05ac12584d108fa2cca03bc0a9014e12ac01285250b5a01dc0de81bb038e250c0f0893480ef009428e81010a4a16b42c983d5161a01a40de81bb03b2071c0b58675032604140be847f00ed12ae012849c88ef126c05380a9004a10fc21d847709561e9c4cf821f024614742d6810115e6042c51483a104960b3419682d112a512ae05380a9087e12ac01285250b5a06f40dd81c3128207844ac44ab814e009421f85250546111c4c6449b887e00d424d80a5095a12ac01a84268957005c0e2821f04b212aa256c025143e277400b81230a3a0404254c10b094b0e843f8449b806a10fc24d802509521292255c447089e294a254c1c707de005410f44a59292127600b812c8937111c5694499888e2a1a243c44712ad1216227844714a911fe044810d030e017a23dc37101d511e600b8015128511de00b8015129911ce16880d688d7111c50144678026070c0a8445388962b52218c4530309109e2238a1c87df)) (q (ReplayFast.packedGroup 6 0x164c0c28643032605ac0ec86bf01c9037601080a7009200cc504894713e6048c00a81670a4a14742e785ad020203740dd40db824605fa06bc0c700660124505409f85aa07d2024c309014e083406d803312be035c06d820d00660c24053895f0682191400b827b0042006c4878853016a22ec04d80490b0a154c1f080c502ee04342894049858a10ac0c3816d013e01241ce804481af0d0400b8033096620f4292800311760b442c2854f01ad0c26063820d006629aa106c20d01b50a562c385af0611083600b820d004e04b2106c1c5002e031c0198295014e08344aa834102f22922106c017038a083214ac1c50066083452342598326061206dc0db006611ca06dc3c901b6078401380a7002e14942d684490d9e0a520dbc1c3037610bc2d2816d0a05036e1e480a7002e034c01983f3036e115c22e84d1038609641898187031a10fc492886b11aa023404d867b05e6017c16882bf021a175c2ed85df0a9e2be428c80db018106de0db83c887e7029c00b8033036e11740e1843f15620fcc24c88d4836f029c00b80330042000c290857f15f211740e1846702da06dc0ec816909a310fc525445d887e25f2151c5250545115e21f8abe8793031c019813e8503112455b42598df605c42c28466827f10fc55c40c7827e031c140413f87920cec0638259006604fc0138457051a28d209fc3c90676005c06380330a4a000c2d6813e88af28bc071c33b002e071413b85a50bca038c00143c9818e10fc01984aa850300cc1ba413f827e09dc22481c5145d04fe536813f1491031e063825905020f2412785ef0b5e00cc47f89f30bea16ca1e4c0c7087e00cc507428184b2048c14083af04890a060918259075e00841e48281083b0b042b7810a879309641d781b9883a1482063c25908ae0f2422e801b0042005c18e80d30066093c2f285ef0afe17242d78287050a0c2416882d5054a02ac4878853018e22ea071c32301c606e222ec0170191115e19d83c9802e10fc12c803314de2afc1d783c90c72038c06f83c1878206f206dc0db03711046091810a81a30434068435d85ca035a190c14704da051413881cf01a10a9e251845d0e25096601982a704b2005c0088a09082222ba12cc2a7006609645048a69006610fc558833b155e0c360e2817884b3134421f8321061a0d74268843f06420c3401983cd00660e5c0e285850b5a186412c84a302a204fc22b8a4889a300cc19d843f14de283c55f83c9004e292c1f984ad91aa0fa60c68312879300cc29284490b2616b42188a4a854f0a9c019801700222824457843f0fe2048c50783a106760912153c02100660a9c5048a69087e2ac455780030676071413b42a7879200cc19d843f157e0a9c1f4438d887e0e32255ca4b08922afa22ac455094511ce21f8a6e88df1124536446588922aba1aec30106b90c860198321124904462f7883d02221cda231c44514e110a604d8060884316842ba441d8ad6042a123c2470341106e1f085ed063f0c7c1434259872e09621f4c44914950f3618088fe86eb0dd450643c9804212b21cbc3e10bda0e4e0bb831f82220c92153c123004212b41ea851d054e0c7c3cb4375889227a2153c0210852118a0b3c0210a3104d64d780a512b901ee2238420806b151409a40338a16059c01a8033087e13f4268807b088204ae4d780a914bd01ee23281c900260d04153812b050a0fa42e785cb02da0e6430086eb00f602a451989110f4a2a0a03dc9a50d0e23d201ac167006600d403d850508820f3452e407b806600d400b8375087e01ec2238375067a00cc1e484aa80f70cf400b89b314ee29e4153807b0392172c09583e9160628c40b6873902d207c453d4375806600d4279843f0836108403d85cb1606093a0b3c41d072e11bc01480330a0a14b4009844114c2000c2bf839302da05bc516816703260dd4343890c88df0e5c014846f088e005c01984ab068212cc2908003107a23042a8857f08e511be019846e8a230cfc192450d802a0d0441e450b806613aa27ec9b901522a0227ac2f707321d6a279c9b3014a2582237c44714fe029c4b24397805200cc1b5841d08de1c742f782f305ee14641ae800f0012113c22388c110ae0e5c51a43cd935e02a40528a5f12ba004c1e682a1053e1c72268ca7f015226da232c4d10152029c49b441d806600d40dac44714ed00ce0da803308390f6650080a9132d03a6168867a806711040748033036a0f64054840681d3110423280e9067e070c0da8035088e0a2454f44658882119405281b50943111c4b94465888206d401983d888b710fc4e2445188a202a4052897088a327040538938886b111c4d543378c060a6c1614283888e116a019c441036a00cc187424b887e2902019c0330026089c1514033806606d42238441154a029c4b94033806606d4223845108c903a60da8516806700a40198013025a0a0a019c1b5006a00cc220824a806700d40da803309e901be0c986f680670dac1418afb0b5a17b435d85a7026200a427e80eb02460494223843515f6169c098802906d603a42d685ed081e0cdc2d285ff0afe07140b3816d0cee062c0c4867f02aa112c0cc859f0b3a01bc205803309e6128227ec1d902d6064c33e8afa89eb113c2208a3c850700d4141446f86d6180a228c36b0c0617bc2d78afa88470c0c09a437585ee) (ReplayFast.packedGroup 6 0x5e419d81b1095505e60f48ac081bb037403d413f888e2a2a071c1ef033605aa065c62b1421017602e826a80f7038c065807b027e07ec0bc413f81c6032c03d813f002a111c215413f842e07d407180cb00f60e3429284bb067a04fa111c3690645085e07180cb00f6113c263830883eb07d403d80cb01c6111c0db842a83eb038c065807b089e0c2419e81c3024b12ec3b040e380f6032c4e880a513020cf45398a1303860a2405a8b05156a129446c40cb80f607d44fe8217024a07d4071836b00f60e3431c85d30bda103c193827f0742032c17982cf1435085e071807b089e111c52c412581c601ec2238a8b01c600a403d844707a204920fac0e300f6012400b80fb0676111c09281f5151a18342258a8e83eb00a41e84125824a027c52c41e788922b0a071c07b142601ec5398ac301c61114563862b1591070619d8295024d068e25d80c8824f173c2f78392824b113c51c407b824a068c09381c100f6077e00a845e80f70ec40fa812700f507061d8801703ea0ec402481c1064a1aec26a83690c1a0a9a0e0c017076217a42f7810115c2077428c81090306138c14c818d0a12085c311412787620c74069836b005202ac35d80ad0bd204040ee810909c60f742258126834704940e081df0346079c19e841683cf112c0f380490c1a07f20f3c41706760a0a0d1c1a30249077e00b81c1024a077c1c641c1824a0ec40d181c103ce00540fac33d0e6e12642f741e7888e07d20efc5ed0a4a076e15086ba8383113c09241a387620c74069836b005202ac19384c9073e02b42f481db03be00440808ae103ba04240c2818309c6068c2ae413980221462092c12503ce257c05289b108de28bc09c833b14de0656315815b94e211145364139876218b412285e90242048c2c7890f033e021c17983010ce629a2092c1e702b605540ca8139071a04944cc80a50c5625fc222897a824b0ec42f68325066a1aec2b6810b02120c2c091812501c209dc33f85c5034608940cc81198842046209cc3b1002e04e4217838d038205b42b685ed0a4a042408583250d760c2c1fd833506620f241b985f90bee15e42058119044602c4271862f0b050f2626284bf07e206f20cac3b1032a0e342f6832506270cec5074195802e0c4c4be80a5079227320adc1e70946056c27e8999076227a404f81e10022002c33f81bd032606542d6856d021622bc42488ff024219e20adc4ab067618b42f485ef15c216bc0c281bd02b627a2251c1e7002e0c4c25184d109fb02944aa844d0c5625fa268c4d11352113431589ce89a3005c1d88287013e18ac52644a392fa02944e6809f14950a1e0f2870283cf0ec40248015067a1cdc2f485e50b92079c143412787621aec103866d0bd217bc092812702022b8428c858d0212060c0088647044a150408c41fb867a07ea24cc4bb0a31079e1688ae103ce060c277818708e911ce1d883af1569119e1d88ab488bb112c51b40a1836602821f8c3f109c9115e1a086ea88630b9423a442b93c602944c844238892289220bc62d022317b41c640c7867a005401180c702210fce19e801505960b3c16883a10c161cda1f7c3bf005d04e6217813903750fae00586bc87c315b420843d18a4a0e3204fc027013d0f261c6856d0bda0c2c292439d8df60e362d6859308610e2e1d68b0e86df105c1b943138676045a182c15b0379035e01180d6842f0ec4182411f84ca10b41368217023d04560e38114861b07c4055426784ce119a185c3b10d76037c08542018042048c1008520861326b4052895a85af0ec40dcc021024606e2162c943014a264a153c969014a26ea13bc0110a4908364c380a513ad08062ac80ea83fb253c05289a083eb255c05289aa83d30db40f48af283db085c017417f83aa0dba0bcc9bd014a25aa0b9c48d097104fe4d180a512a104ce1d982c0817b02f40dd40dd96320126019804901ba03e409980a512be11741c6897b061a251a099c0330092037407c89b1087e272c4cc89cd002e0cec0e28167027d03e607c80a5015225e207cc9c9014e24ea06ec03301ba29b401980dd009226c40548a6b067a0054056827b08e610fc4f9813303a6072413b85e50e6e093c1d08a69059a0e5c16884610c320a9c2a640dd809200cc07c80a901ba115c1a081c7156e0a24018416783762c140fe85ac81bb03e4054803302ce070c06e833d027e0e5c1f7413f82f20a2421f8ab081bb070c06e813e82cf03e405480490066282c0b382bb087e00c45074167867a00cc504843f0512044e0e38a0e81f3012401989cb009200cc21f8999139a070c06ec34102f103160f68172806300541a081c7037616b42d2855307c200c42ff8aff0186031414282870946044c1c5830b040203e416b85e10ac1035e2938b12818f008c28c409183c21b9a046c44912f501260488049018e023422483d0813f078458f4091811a02440f08015004e2c7a048c08d009211244fc408d809200cc06b80a7128e037406b80a70092034c019801513d227cc0b388ff087e28345078341038e024404f8849115e11140cf85b301360234508807f03de108a06ec0d7014e0124019894701ba035c00a80a7009200cc0bf89f311fe10fc5068a0f0682071c04881bb109216b41f5855315fe22ba0bfc0490066282206ec0dd01ad059e091802101cb14842ac85250b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x51411a8067010a1d7203dc43f00f502160a4814500ce09b413282150e9609dc0424215808a09b413282770371009e0138149028a08d40338045028e1d743d0818d0656035415d40278292051411a8067008a009c13f875305aa08540c6879284ff09fc022802100521daa1b9c5c30e950dc61d981b885770aec32540858292050c28c8b150bbe064c16182f301090cae0a48143028a1b1c34a80510ca508560228143028e060c34486c7042a164a189c18d0b0202c215dc145028e198c028868884e3011401380290f55032e28c80ca842b035429241ff831a2b920e8c37104da099410a802f04e20a6408f80a706560ca40e8837303fe1f043aa877706820aec38f41ff808a050c0a3831303fe1dfc0e28774862701140a18147062607fa1b9c26d04e2047c05381d104ca0854017832b008a050c0a387b10f9a1de40e381fe86e3047c1afc43f092210f215dc149028a197402886b2808b03c4022878f0f1618ac15d4181831a06020a6c0530d45011607887870f0a0714022847f029a05440c3800f041e1d3a022c0f10f0a05240a3816d008a1cec0b8878c86bb03c43b381b90f110a560068294867f1d64007879c863f1dec0878758852b14842b58b0684cf0b441de40f181e205240a280a9052a099c31e87b1011f05240a2820f011e0182133c0f10152099c3d880f100621ef2133c0f10eaa02a4133818d0f29099e078879501e21d541368275032202940788271028a09b43bb81cd021e1a7c0e4831f0f8103c605480f0824b070c133410385be19a2078c0f1020600cc19a40f1824a040c21984250286051c1bc80f103b202941ac81bd04da09942d685ed04ee0cfa1acc44b0ff50cfe193832506d2201419f8780866b2c6408f4125863e047c2168433014a0d640818033091e09c419884db02490cc60198b1882071f4c01881030f860c7e2f8811e820702943bd87d302060c4e0e381c30f4d09de1d08276820709b413881d1085a10cc1ad8103067e1f62081c143028a1aa436881031609047e212811e86171fbc3be850d0f910c261b583710ff50aee2258790854f1f7422287d4854314e41ea423785a208da11ac26d04ea064411a829982920514030429780322ba43624295884a10b41df826a846b08d413a826d03220bbc2198149086e051c14a88010e790a5614a823504ea09b40c882ef0f32002411a818704da09d40c882ef0f12006c5974295884a09b4216827504ca064417280a904260fba141c1b90e9d08d6047827504da0642105c20b0e8e0aa43ea408f811e0b441728234811f11a4047427f8292050c0cf807e811f10f415d8425085a09ac0478425085a0efa135c26d04ca09da11ac1870f4208d413587a084ef084c017426b8e8a1f44154826f02e21faa11ac149028e1062119c35106aa086a115c5690569089613084db0c56137210bc21708ce2ab210bc3af07662af208ac33f0229080610083af07622a8a100caa707662a720fec5d901d507ee03f840d010507be2d18648818703d400380c283d311c4236823307ce13e208ec2350239078616a82c083bf0b8414740cb8676032a0e0caaf088a2aca0d1ca0d088a284202cc48f045500f601e8058806b067c1808035010d066e52484451499059e2248ac0824b13dc25b40fb85ee0f1206ec44b143102460138090819717bc2e7831e80f713dc23a4031806203ec03d8049024a03ec018816701ba032c0d181fb09e5059e00b81de824f0da429540dd806201ec0248b1902b5032e06581fb019601ec01880fb0092117c06e81258362135206ec0170932049a065c03113e603ec01880c7067a005403d8049024e032c0d88a6e8197161c2aa84d706ba22ea063c9b1014a257a02ec44b088e239a018c05d03f6032c063803100ba28241d781110e6d032e02e81fb018e00c402e833d141227a414481c7089a032c50740c780ba07ec01880c713d2017419e801508360e32063c03100ba0fcc06383cc806304940b3805d002a070c06e80fb00f6066c024803103622ac2092c12500b9066e1d7817987961cda0b3c05d02ce04960e1833d002a04920b3c05d0386037419e807b009205e4226816682f30a24522416785122c6455940dd80ba070c19e801502cd017606e844b01ba03ec03d804902f2005c21e849300ba066a0bccb1903f9037607d80dd02df2664052894681bb03ec06e81ef00f601240b781f5089a07a40d8838d03c217b4127416f802e03ec03d804902de07a40e081b103c105be07d801701ba07bc03d804903c616b42d283970afe0cbc19d81e1091e13dc0bc84b902de0a5a0f7c1ef139d07d64e380a512ed07be052897e83d326a4052895483c32734052897c82f3272c052897a81f7037407d833b02f201ec024819b8896111c21e848f15b903ee07d8179088e27e40bc840f0bda0e340bc819b01ba112c2278a36833705e420784470bde16bc03d804915e606f40f08b1914ad03ee0bc801701f505e6024807b1632056c03d804901ba05e400b8a1103620c4c0f4417980f601240bc819b067606c4507419b82f203740f48a1082f3037403d8049063a06c40bc833b158a0db40f2828704020e841d7835f0ff22ac20bcc04900f605e406e819b036207a456281c503820a24559419b949a0db40f2828704020e841d789070ff229120bcc46f0892055403d80491632) (ReplayFast.packedGroup 6 0x1c520cec049006600e4135409785e6025c0c9803504ee01cc03a819d04e909ae2228a98833b05ac0ec81a5009200cc0a6826b01a62a4c0ce848303ee140454d83b1078109ae0248033137e029405e8270829b012401989fe817b004c1514097829a02f404b85e902020124019826b006a104413b4097833a00d413b804900660a1c1b1836d1532025c16783a102ff148c2084097806a09dc069804900662a4404b8a9b075a1a3c01d817e812f025c0ec867f04e90a1e0248033064e09ae1d082cf04d502f60a6804900660a1c4df8a91014a0b3c13882750742061403e859102222be405e8324850f053413a83af009200cc03e8185137e04442c880a5064a2be405e8270829b01240a64035809200cc01a89fe84ff0bcc11a403584ea09bc0198049147600d42d9868703b205b4092415187ca144201ac271014a05440248033152204ac22480351475054613f8271014a012401983af137e04ac1438a99087e2a5c0e2844903fe054451d88c510b6038c0cf8082850b112451d4283801220fa13fc271014e01240198a9284ef0124019891882a3054437d858484eb01240198a5a84e30124019896c84df1124095426d824201fa135c3af1521030e39f8551018504ae0248033152901de095807708a1090e1da8044848307140a8417184922cea0a8c171001205420a2c2410289016e014805a81eb006c07a422580160dea10ac39b044904be121812e8023005c00840a1802e0a12020c31b0082028207ac01501ea0852132c44f112109360b5824d0d1d08d60cf808680fb01f40c2412f87fe04ba119c11314de19144f9407b889222da027c07b009d044e08981c3038a25f2089c113128d08c61b78528831f0b7c220818f0205026622082df08720264149828f062a009a114c4790e92279a041c09b03f500f6003803c810302041bb808280f705c403d422187f2072e28381ca843b0b6c022421b8132013417d8438806b00d4180819c80c70184274806284330bec1654215854200fa109c3ad160908461d78aef0bda0cda08dc1230235083e22588728417111c42b405180ce014423a41ef82460dac10341ed8fe22ccc20182e5020611040358569072a03f402241e1838a003c0c6862883a30b7c2e141919416071455c414d888e2a4a0a4cac3088a2b220a3c501090105162c681ef0331050e1a48568827308a4110411f8cf608c4030411d887211043d68047020500460058011101503c6272818509f6064c24140d587360c5402240c189960aac1568a5a811f063400787ec810b060c03ec5930ada042203dc07b03860724543407b931a07144b24053806610f2028c3ed0239013e02788451096071c415404f809e21640e4882e809f07140e18838804f009c119404d804e0d3a023c02700f90116013821a806f133410884af006d00be221860c804f1094136842d04ca013c01383c303d9009e027807b008e009c0228149028a09b4132863d009a1f743b280290a3a040402880a70f02086427f802e80a3013c08f404d804e05140a4863d009e011c02280f104ca112c3f1804d0a3211342f787ab006a023c05383a70fa501360138145029218f43ac8047008a050c0108271009a1dac36e879d00fe0634588404f80a61bfc04280d5008a02140918027028a0524029863d00f610cc078842506fe011c0a187dd0eca013c06080a70612196402882df0de5021603d831080a7014c04240d5808e011401085250b5a112c57987b48183011c3b287730f02043c0274085804e03040538045027200a403d808506960cbc2258765100a011c3c084b30f510306042832f00f610cc078842506fe011c0228143085a051c1df80c10fba1f4c3e8836d05c60ebc34980d50de9030603d8045061200a4023852116060c8c1ac4085808a01ec21980f1084a0dfc04280c1008e04e40a687f305161fea0a6c44b027301ec15340c1892e0cb2047c047063e013c3b54085884a10b40138251077d01ee0138441066a015624a843c809b0114014801b0e81011e029804d001e011c3af404d8f46011e223833e807b03d439f85510181009e03d879d008a015401382e5008e05b4026875900220b440c686dd0e82006c59087430a7a00f2023c04d0eb2011401382d10292051c058818d0b0a09bc1f582a5008e1d0203dc055004e0b94026807b00221c6a03dc0450052009c02682d10e86013421b8433056a082c0a48147008d01562168437004e0bc4047804d80f601343ab8053846a083a026c053085a10dc013804d05e21bfc1ae4053801e1e62013c235004d013e02280210a4215ac0294027804e0a643ab8149028a09b4132804f0426196a027c027031a1e62013c0270022005c14c8750804f0114136827500aa013401381230322013a03dc3a104d5009e0e88027043a01ec2e1876e80f7009c022807b06d6170c3b5407b804e0b341d08055008a05240a184150ed60c9c2f48ae100fe064c0c0879c80ab009c047837301e209ac1d08282809f013c195405382460412027c14902860514029869b009e195a029c1490286051402a80530c99009e0e8823500f608d40428027042a04e4219842d06c205240a2877d0fde0c2c0878341029a194209cc1390bbe09b4132827703c108561908027010a04e42e7832f042a05dc16a87ef025a1ee210ac83d05aa1e82042c0270292)) (q (ReplayFast.packedGroup 6 0x53604385b303b20cdc0a689f314120eb4190414d810e16cc0ec833703aa021c01d83b10b66076418b80a502990c5e04385b303b20c3418b806f06550cde4fe806f14350cd60078013112d01960c18065021105c600780131139021e0cf85b30602021c2a28170863f2af42238ad686271a1c0b685b3066a076418988db117e0ecc0de831f07190cd618988e2865b08442d6432b865a27ea171c38d003e149211fc44b1195062e18988ba82330ec40348155071a0f042e282370ada17b411f818b03120424316819907ae04620c0c00f05c606042c9429b837a16a457082e311be0a1446c414d866a0cac0a682f30c121c741b58994829b1c8c14d814c866b28244fa841f13350cb62ab836905e60532195c32113e50c5e18b8a08864f111c229415d82ba284a129c407152508be2258a8284072af411389de81cb111c07288c0839b003c1f4419d94ea274c1ce886e82f329d424e88da8273070c0098178825f2bc455d41158e3a067417984fb0905037e009806903860e3408a82530e1e15b42f685250b52080c0e6822f0212042c19381dd0e5a04e406f84e50c6a15ec0974321837a16b418fc5a915de2b840ee831b858603c617980f0841f2bbc1c6418195de17b4292829d0ce500d60c08035037a16b4292801f041d0a16108838c806b00d453d828510a90c5e4fa8a1b14320da40f943158c562b62188c44b15b50c2e2258447159d0c262238a2683af06340eb41fd80520dac0fe4305803603220b2c947000e212202dc1e500b502ee05d862c820f064c0b2406188820bbc052809b020e01820f6c59101721cd204cc09903d90af6197862c82bf0cbc585415d889628aa082c0fd023901e61d0829480cf0b4428e81010b2e048c0dc8105057a0434033807881e7003c079408f801e023a039c5bb04f201cc1c7415782ae057c0ae867e85f7029c17d42ff85fe070c18242b59542111454f4169856a05a4004801310110c160e389ec85ff250c0e2895885f70bec00b8015129d0bee502801312e90a0e14186ca85bb281c004886480170b7400b800b10890b764f8800910a109de13b881b002e207a13bc009001623f2134c2691036004c40b42698012001c4754005800a00240078806800b206c002888282ff0ecc0bf4261837a16b42b683b3082108b61d983c08393113421141ad85e619ca0b3c1c909e101260d6804881fb110407e4143889e059a095c2dd02850046008812a827704ec2cd4061852608b403040ff813603fc130826903f609dc15c42f980020152037c3af0cfe182403783c084cf0a240dd832f0b5a099c14942f18b4216da173c18d0b550b8e0c6818285ab113c23742cf94d6088e05489b08303004c004883482b317b411140f381e6023e2928585011d055e2928b150b5a0c120a9c1c502a5047e00b800f118d023e0478157016103ce0ae8159023e0602068c1bf01e60342135c26b15290b2e168870082830ebc27a40c981920cbc14982d102810b1e24986fc8503251c00a89fe83bf113c1404047808e077a15dc03113fd0ad60b4880b000e223a006c8af001a251a158c7f105ca018a156c01707490aae2258a648433113c1554161864a0584084409785c2086404b42ab82ce0a9e0008b1882cf11340b340fd813203f2152c01d10b50a8e2248a9485430d2403b4299800203da147c2ef0cf50a1e0718082850b007c1b4839e84fb006400483d084ef061c335427583ca008437342718bba0b0a137c4950df9098e177856884b3071419d8b04849705640af83448487070c3b04241831a003c5974237831a171210ec2ef0a1d01de16382f900ed086e18b8438808b0bec022420585de233a0fbc347028d075e0878084839f0d2417641af80020a42051c9b10246243a040c081014606bc1318b2883670b7410e41a78802102416341a585ce0ac4334419d876219b20b4c00d001e0014415414d87621aec33685e909f62b8412c8482828f0edc121413d9286003c448412b8256003c0028846825722b4004880e823f18542c541078136047a07ec2df031e1eb414980fd04360d6a075c3ad07920eb42b284c10cd901ee075844500f503ae45a844d11cd039e1b580ea818704ec09e8106807b006c168801715ce030c01e818704fa043407a80678112019a072c18d000614742bf8ae104090126131804881b7069c120405f80be01840c38236815f007c0158842812f000458581df02c6075c1ca804585fe011203bc2fd008901260d981fa806f00d454283b314e900d61d783b114f900ce0b581a502f6098c0fb4001888209bc0248077049600d413b8033014e01dc13882750152012421d809709da008409180e501b6156c2b68411020a0e84057800101ce07640f2836302d2281401b832c81b70e3413a4097806609d401a827700ee029c13880a90092116c01080bc80ef00cc13a80a704e200d413b807700420534009812c80ef00cc13a80a704e202a418e803504ee012403b85a915c22c4c4d381b707b100ce0958097009200cc1424097809200cc04b89bf014a09c413a8049006606dc4ff4097828e064c04b803504ee008406d414784ea00cc0248a93033a26fc0b581a5012e073c01a827702d607640198049024618241e08a9107420ec41668a9b08c2051a0e7c9bf152607dc54c837d04be0db421f89ff152e13640e781c509a6) (ReplayFast.packedGroup 6 0xe8c1d5832302ee02841698387046217f422282ae808302f401089d1015a070c00984410d0605240c3818d0826236417780930082014200cc01904fa21a200cc12f016600bc0db80db0032045406d83ad007607540214019875a04c400c86e915ea164c31880f0826320cc1e88021014a2102097c0b304fa21b206dc27d10cd00be06d835f005d0486221834b161500be06d802f0002011c306826b006204ba083c979006225b206dc02f01b6029c08981070375036e017809901b62bec083c5ad0b5215b4570806585ca1fc41d0806481b7048455c402f805e0734469402f816604c40e6844511ae00bc17c88d0805f073422288d7005e041c46280db0c5612b2017c02f11aa2bec2d682df0bda0af42b4413191b2003c0c68131157a054c1af8ac6826323640988031153504c60c6800f0776054c0e18ac713020b7c2e340b3816604c414c8a6a826302cc09881338062296a098c0b314da110458c8462818b0c941aa83a100ed02ce02c80b302620a645058a0f141203144ff8111049d031622081328167016406281451242125c49281ff110a1bf40598918828b03144928131123e04fe0e281ff075e0a244428259065e04d61318918818b04c402c80c500022c6407b812e818b00c409a838d15de17b406680c4826b000409a40c5875e0e341f080c481b7071419d82570b9e186c22a80a0818b2a5454b89bf01b6111442d8a99018a124c28081f1072101c60858071058504d658c81c0826304c447f8001026a011c07b8118826b000458c8927110a063409a8921014e02a4476868511ed04d618e8105023104c6098800102672c640d14131800206c409880011632011c09a800101ee04cc00b8a92826b00c41354131823a04c4083813380022c6407b8a9303222ae455d8ab704ae09d430d845701f104c60838031152e126c4624107802e003c46240b1831a16142c985ad016205f40de816d020d032e5308857150e006406540478002058c17080470599049600b801312d904860188a96823324840188918822b005c004885a81df029c0db897681db0ecc0eb40e980660be400540e7802e003c450403d807a0892070c017001e2332019c00b053200ca03fc44b088e2892019c03302b60134019c0e1001602a4073838d15de03a40cf85b304b600cc0ec82490b8a08d403f818d05e6026c33988d881d3039c070800b071a2bbc05480a7033e16cc12d803303b209242e2823500fe0634179809b0ce605c411388a881cf03842d981d9037a16b42d48aef15c207740ae83b30635038604380e081c70b9433d40e18616070206fc00f00122042035c01700d503760078009102500d60098009106d002e01a800100162c6409780350002002c58c8326806b00040058b19006a056c0008b19009900d600580350d0e05b42d981d900b2021c01880dd00de06f45488ab10b4a07140f0857f068a233c33b800905de061c33d886681bb01bc50440358002002c58c868702da16cc0ec8087006200d414281bd0b4e16b457181310bda0ad4073812508f6111410640358002002c58c85b303b2021c01a40d995de17b4066c00104ba0ebc165406b8012217a026c44b088e2a22024c0170012217201ac06f01b9002e2d981d9010e01240058035009a2af45568a6b037a16b42d48aef15c2077410b831a809b1a1c0b685b303b2021c0268477037a16b41298017024a2bbc2928227053e19cc258404d8b6607645428aa7002e0c443d282030b5a1bc418a4035810e00d2024c00b0002021c01a819f0d0e0c4c0268a6b00d6029402482ef052605ec041c0cd085101ae2d9830d045d01360058087006a16cc0ec831300d606f41c685c50b5215b4577818715c20134052808301ab0ecc09982d100c9020e147819c809b2bbc2d980ab01da08d41798673009a2ab2035c00b063d01a617785c6809b260c00981790a4a018400f886e806b002c51089f7142a16cc0ec81bd045a16b40908aef035a08d2005c087006201a401a814d00162a6c3e28a5b15220eb41c6806f082e15b457785ed0216042416082c30c060fec11d83d7060e038201bc0e90581002e0188201007607540cf85b30e12076401b8a5d14ce060445c804d015a04d41b5828b0e3a2ce4005404d80620c341554037850a2a8c08c80ad01bd00d604380350d0e05b42d981d9033e0534239803b03aa00dc037804d136203644298a6d088a29c40718083031501362d981d900de29cc0ea868702da067c00080d3014a1e9407680c7022a29c411a81d702a20bcc0358303117629bc138804d05da12f40d780d50e5500de2398ab5008629a201ac5b303b2067c0a680870076075401a8037027e03bc2238145014a07d44db41458b660c342258a8881df03bc05680a509e60dac1048727001e00241be88bd050e2152077c0ab061a03bc53d83690e4d00d62d981d900d205540de85a915c2077401a83b103e6060c0c284e506d20d9c0c48144806b16cc0ec81bd0b4e2b8c09885ad0bda039c037829b13b2018405287a5006907d61b585b103ea07f20a5c14b0275039e2d981d906d600a4073840f02420cbc11a81af05e6127a0fac12104fd036600080090609010e0008417071a0cbc2b68aef0bda06bc149810b0d760b44099820503ea1bec06c88670d22010c217420583ae081209dc00104cd038607083850275))) (q (q (ReplayFast.packedGroup 6 0x4c00b8003003200b418e803f000211441c6855b087a016c24a82fa807f0694028402d80220064016803f009a1fc41d08013002e111c4b980a50082270a026c013001e005c0708895023e07bc05280e6807f011c00c8003002200b400781a50206063c16f822b065e111c470841711d100b600c83310022005c00c802d007e000421e80590fe2139c218844b030e2b94555403f801e005c11f402d8022003c00c804700b9004600882f9005a0c6400c4011802200b400c8031019d0046016801105b20062016c02d00ea006417c804c805b01d400c802d006211da016c01900ea0fd4008c019005a0d4c0168019007e00b400c8011008e0094072402d805a01d4220805506850146081818f05be08ac0a382a0805b006403a80cf005a0a1400c404f95de17b4292829d035500b603a8019005a00be0238072805b01d400c80cf00ea0064039800305be15a4197818f034a006420b802d005e013c1aa80270bda01dc05883b9111500be440802f02b202c2016c417038602d412b81270059013e16f8569065e0312024c3f5003100fe2208055009900d61b585b0805f23cc16388f0805b222c1538888800b110458c830a8007001400180090416006200fc4910df9000e00c8005000618ac0264003800a00641a98003000a0064016801f0732177c2e7820b036a00bc01a8a67151a0f8c053896a806b125c029402d803e000c00280190732177c128844b04de2a3c0178a7a803f000c00280190023111c53b814114fd000e00280190022000c40e801f0a3a2b840c180350059000e0088005003204741058025043e164c00180358a4215ac0324003843e16141cc85cf004a00b414b8ae7029e0304530804f118202841978002805b06344608001088a01544614011800a006408e802d103a24544888b27121a007c008402d800a047400c802d08ed000e001853b0706022c0c6851f00ae034401f402d888e032a008c6ef04e5001600c802d00120044002826904ee00d4410804900d2209a024cafb0b5a098c108834d104500d608e8276802300b400480130032004403e8035012a029c3ff883505a20bdc10782be806b00d40358285009100d60288009002601a441a8285006901f6004801707be01f40048013001e11040518afb0b5a2bbc05982ef0ad20d3441a802f01ee20ea059c0a702d1028e40a8043107101f6004801700a201f4035804910c60cb457d407d88820bbc2b4832f00fa2c64051887710de21ec57d8607005d028e05182f7051216ec0e2887e814721d408b887080fb01f4225887880fb112c439828d10f9014606e828501bd00460048013001e0044028807d012b029c156407d814e048440440518022005c02c811d055a01ac16e81ef00a100460048017023a004415688630fe22bec1d085ad0ada1044028c0a5050500b603a8019005a01f41e8801f10460a14410402d80ea006403e805100ea006402c83d1003e00b4411838d0bda076a028c0750032014403ec3d10052007c054881880a301f4028801f104e208c0a98259031a0e843f8880680a301f413d812d00a101f6171811d103d01d600c821f071901ce223892a80a32474018892e805f0bdc339402d804a007c4144019803227cc0598a1311fe00b401780ad02de01041d880a7141500be4a3802f14120ecc19081d902d6064c0c281ed00f900ee0bf86c104c100be1408047001900b600c88ff13e602cc509879b07a200844cc802d128e02a450583b1005e282431c832100e60764199833902d6064c1c5859507ee0bd411e84c3039500be00c811d057500b600c88ff13e60f4401080a51331006600c80b3121e00bc5348a73005a014452d80170075014600c80b3005e29a453983b300a200b41a680a901461074168856880a30064017890f005a02cc4af801314d229cc01dc371044500be01680a70032243c016831d12be004c0178003023a0d7c52d8a6f02ce29b2017c021059d00b60598019005a00bc5398a6b14d200ec0ea80a5075a243c3d989b1014605fc20e8207048a146c36f819706ca0db41e982f5026e0884397402f805a00645358019026602cc00c8a73076200bc00788bb014a0b84051800105260cbc122402f921e02b416b80c6805b00644af80b314d629cc1d881d5005a00ec0ca81d304661c3a016c3b103ae22ec018804714b5006600c80a70059006600c81b711d900b6059801912522484017891f075a00b43b4876d027e105c1c6856d15de17b4085810905820b0c59a83fb07ae0c1c1c2803102e900be49081cd110a000408c815f082d00b60e182e7160a2214197833d0269006600c802f01de0144053802c80e30ecc1c6856d15de04240858673025201d40c2867f0b2a164426083fd0c5e191c2718541012900b61d9802d00260e342b68411015224ea028c0b3036e2604053801880870d34131402d8766014200cc019005e02cc0218aad036e25e40528217005a2722021c019005e02cc0db804301d60eb420b838d0c7215b457783850216042406182c300ea04a41eb82f504421652016c0b300760754016405187a20e342b68aef00e1010e4bb80a5042e271c020c3e1071900b606982610246076412686de8033006401780b3005a260410b838d0ada029420889d0805b070c0098ab5157a1f943f0802d017a00840208a9b067a095c09c85ef0b9e) (ReplayFast.packedGroup 6 0x12c0e380070712005a009c023000a004c00a80030552001c00b8029001e22ac0878b1501ea190c0c9808904d9005600182a9000e005c01480a701a6003c58a84b501ea064c0c380890572097c0fd4013800a279a004c019008d000e4f9800113d2003c07b80030b66284c50481d907660c82002c005000200540114005800a28bc22e82f90045001601180a700360084002803900b90016002804900120ba405b4009800a01240538017001212940dc4009804a08a2002c01b014e005c00480b705ee0014009811b0532256a002c017096a00142de4009814e00040138229002600240e7821d1059009e00d80a7025a146429285210096177c2c9856b003e035402c895b1486070c053895b0a4a164c00b80d315d605b407f803d109d0086011801b014e00ac4aa401b814e005c0008021003600a4426805b05ce22cc04d82b1009200dc07b8a4e8047077c0058040801b02b400f800d089e044a006c0ad0392008c007802f058e113c504800d142600dc0b240238122005a00ac055002900760098156802f008c00e80170152077a011c027002e02a4020801d8046007422780270076012401a80450b26010a022c027002e029457785ed009e03341144043875e113c0138017014a060c021814b0451010e0c18189030a113c0138141009e02dc2d6806f0376112c0fc823903320bc40f54035806a007201dc01d089e00c4013805100ca005a011c01d089e00c40138023001e07444f340238046007201ac027089e1162011c44f004e012400b8031014a00044f282c5001e279c1d7813b05fe17c44f7802300be032408780af006700dc4554023804602e405f8160804706ec09d85ad0076286a00ec031004e005c05280a900a6019c034801d020e27fc0218a91024a00ac07680d7006a231401b8118803b01a4033802700a6005c0528033014a007450483af008a04ec508862b0465007603181c300560b9c011801d00c2233a034c067004e014c0188017014a291451d8955075e04ec0e189e880cf009c01880170152019c0828a3a80cf009c0298017014a023401880a5015201944ff81250386090c06b82e70b5600d408c88c5030e038a032c0a90209018e16a80a500660ebc0e1813a804f005c054800a802f018c01389bf00c60194018899901f2005c0e18067036e26a2033c24b0ec1019627089b080230044055402780c600644d4801101560004226802680c70064227843480bf0424080856b0bd2176c066404d93d2017c0268a4680bf110402a819a809b017c026804a80bf27a4177844104c601a42538475145e016c0c385aa809b098c19787db0dfa2934249804d145d0176121824104c9016e4aa81c3145d015e223844b14ad014e16a8a2e80a30c3c51d404d838a293c18e809904260122025c4851495012652884471489008601080b68007021c001402b8026090a011c02b0045011e51a8447145d01160f180d90b59010e10c8a9a8083291c2238a528073004c09e403781360ecc02f810d021202142b581870bb600da017c0a7000200e405487f90602170c19483b705b600ba01fc301075100ee1d8856d0bda02ec084402f805e020201ccb0b068e04ac1708045059207dc04e8062806b00ac1524033889e0232017c29305220acc0d9402780aa273a00ec02b003a219a011c023123d004610c80a7002211040aa802f05be063c07e81030ad2171c0f4821b004e069c17e8077091610140a18483048e068410a84ce805f077c0198035005e112422780f311a500d6220809304c60bbc034835103d2122404182b6806700bc01a8069088218340194035805e00d42278449157e29b40ff88d2806b113c232844f04c60cbc0aa81e704f202dc2f48ae1162500ce0aa81a900460554047807a805f11242278a0c801b0cd40064025812e011a00cc0e90005005601980028017002c001401188820bac1aa8292801f000c1ba8003078d00160c380668007006400184eb000a000c0368018800b001403a8015000600642138031000b0064001846b00060014008800f00320c242238a17015200ec4ce400f8022001400c8003004a111c03f8a17143a289c01c82f7001d00962238a17143a267451382f70069004600c8003005e011c01280a7002100be00c8003000a011c012802f014a0042017c44702222674513802d14390046223838d11621bb44a540058032000c002400f83260e2a002c441163201fa001c019000a000c1a940058006004400c8005002e0b62002c0030022004c00280a704a90016002800300320a1406740058006004400c802f001e111c44340038022005c0018049000a000c0088013003200fc021847c800b00640028003008211dc00c800301f6111c05289b6808300640088013000611f201fc0190006004400784de800b000c008800f0032137c02381b48007006400880050006029c00980170941000e00c8003000a004401f82510086004c007844700e2264201fc005002200640538013001e12a2001c005000600440098019007e010c1e7403f8022003c0258018800b001400180110026003c00c803f07b6111c0388ad6807f00641428005000600440098019088e2b444c280a503de2752016c36b0d75001600c8011000600140168017050a101a016c01707010016001801908822c64002844b088e0a1456a40038022)) (q (ReplayFast.packedGroup 3 0x4001831d0016001c0188a3b009a22cc11b80048013001c0008003063a002c4f4400780060c7400b80d30022000400180310545000600c844f000600c41878003063a005c06980ab000a000422380571632296401683b10bd217bc0ee85af09c606ec27781bf000e012c57d83c6800f0d5c0b9400585aa0022001c00305aa000c01180a7000a0234001801d000a005c0018023014e251c0068281013d001622780038032008c0028003000e029c2434007802e008c0028003005200040038843001e03dc4f7400f801e005c0698013009200fc3fc80791155004e00783b3052a00ca003c009004600140098003003e) (ReplayFast.packedGroup 1 0x12001c001831d001600040188a3b009a22cc37e8005002e063400681e5149a1234572804a801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17866 : (runProg 6 (evenMask 217) (s17866,get4 s17866 0) p17866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h13 h21 h29 h50 h51 h57 h67 h73 h77 h82 h85 h89 h99 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s17866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6668 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1432 32),(R Z7524 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2428 112),Z3760⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z6884,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1730,(R Z7715 u89 89),Z1730,Z1730⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4935⟩,⟨⟨Z616,(R Z7088 u82 82),Z616,Z616⟩,(R u119 Z2019 119),(R u119 Z3248 119),(R Z5372 u29 29)⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7264 u99 99),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R Z2241 u99 99),Z3491,Z6226⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6740,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1531 32),(R Z7551 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2474 112),Z3860⟩,⟨⟨Z404,Z6922,Z404,Z404⟩,⟨(R u51 Z1785 51),Z7746,(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R (R Z2968 u50 50) u57 57),(R Z5091 u29 29)⟩,⟨⟨Z724,(R Z7138 u99 99),Z724,Z724⟩,(R (R Z2105 u9 9) u33 33),Z3323,(R Z5720 u29 29)⟩,⟨⟨(R Z1195 u85 85),(R Z7318 u82 82),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2295,Z3540,(R Z6370 u82 82)⟩⟩,⟨⟨⟨Z186,(R Z6770 u99 99),Z186,Z186⟩,⟨(R u32 Z1581 32),Z7594,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u118 (R u113 Z2554 113) 118),Z3879⟩,⟨⟨(R Z480 u9 9),(R (R Z6986 u89 89) u116 116),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7785 u99 99) u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u51 Z3017 51),Z5198⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7185,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2156,Z3384,(R Z5994 u99 99)⟩,⟨⟨Z1312,Z7355,Z1312,Z1312⟩,(R Z2344 u77 77),Z3617,(R Z6522 u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6842 u116 116),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1644 96),(R (R Z7691 u89 89) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 Z2772 118),Z4904⟩,⟨⟨Z531,(R Z7016 u116 116),Z531,Z531⟩,Z1957,Z3108,(R Z5264 u29 29)⟩,⟨⟨(R Z957 u17 17),(R Z7240 u89 89),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2188,Z3436,(R Z6080 u116 116)⟩,⟨⟨Z1374,(R Z7385 u116 116),Z1374,Z1374⟩,(R u112 Z2376 112),Z3675,(R Z6597 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6714,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1446 96),(R (R Z7531 u82 82) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2432 112),Z3764⟩,⟨⟨Z353,Z6899,Z353,Z353⟩,⟨Z1749,(R (R Z7721 u89 89) u116 116),Z1749,Z1749⟩,(R u119 (R u118 Z2869 118) 119),Z4957⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R Z7101 u116 116),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29)⟩,(R u48 Z2039 48),(R u48 (R u32 Z3280 32) 48),(R Z5537 u29 29)⟩,⟨⟨(R u21 Z1096 21),(R Z7272 u116 116),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u48 Z2255 48),Z3503,Z6254⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6747,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1535 32),(R Z7564 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2478 112),Z3866⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z6931,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨Z1822,(R Z7756 u116 116),Z1822,Z1822⟩,Z2982,Z5120⟩,⟨⟨(R u13 Z738 13),(R Z7144 u99 99),(R u13 Z738 13),(R u13 Z738 13)⟩,(R u73 Z2116 73),Z3327,(R Z5743 u29 29)⟩,⟨⟨(R u32 Z1218 32),(R Z7323 u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u13 Z2305 13),Z3557,(R Z6394 u82 82)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6797 u82 82) u99 99),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1604 96),(R (R Z7599 u99 99) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u51 (R u49 Z2579 49) 51),Z3886⟩,⟨⟨(R u73 Z488 73),(R Z6995 u116 116),(R u73 Z488 73),(R u73 Z488 73)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7796 u99 99),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R Z3046 u115 115),(R Z5224 u29 29)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7208 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2167,Z3395,(R Z6008 u116 116)⟩,⟨⟨Z1327,(R Z7363 u99 99),Z1327,Z1327⟩,Z2348,Z3632,Z6538⟩⟩,⟨⟨⟨Z300,(R Z6849 u99 99),Z300,Z300⟩,⟨(R u96 Z1648 96),(R (R Z7697 u89 89) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 Z2779 118),Z4922⟩,⟨⟨(R Z536 u9 9),(R Z7026 u116 116),(R Z536 u9 9),(R Z536 u9 9)⟩,(R u118 Z1966 118),(R Z3153 u117 117),Z5268⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7246 u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2203,Z3445,(R Z6133 u99 99)⟩,⟨⟨Z1381,(R (R Z7492 u82 82) u99 99),Z1381,Z1381⟩,(R u112 Z2387 112),Z3701,Z6604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6723,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1457 96),(R (R Z7537 u82 82) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2458 48),Z3831⟩,⟨⟨Z366,Z6904,Z366,Z366⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7733 u99 99),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2927 113),(R Z5007 u29 29)⟩,⟨⟨(R u13 Z677 13),(R Z7121 u89 89),(R u13 Z677 13),(R u13 Z677 13)⟩,(R u48 Z2050 48),(R u112 (R u96 Z3306 96) 112),Z5625⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7282 u116 116),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u112 Z2274 112),Z3522,Z6286⟩⟩,⟨⟨⟨Z150,Z6754,Z150,Z150⟩,⟨(R u96 Z1559 96),(R Z7580 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2482 112),Z3871⟩,⟨⟨Z471,(R (R Z6953 u82 82) u116 116),Z471,Z471⟩,⟨Z1857,(R Z7773 u99 99),Z1857,Z1857⟩,Z2988,(R Z5140 u29 29)⟩,⟨⟨(R Z771 u77 77),(R Z7160 u116 116),(R Z771 u77 77),(R Z771 u77 77)⟩,Z2138,Z3335,(R Z5747 u29 29)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7344 u89 89) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u13 Z2314 13),Z3564,(R Z6494 u89 89)⟩⟩,⟨⟨⟨Z262,(R Z6829 u89 89),Z262,Z262⟩,⟨(R u32 Z1627 32),(R Z7606 u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u51 Z2633 51),Z4761⟩,⟨⟨(R Z511 u66 66),(R Z7002 u99 99),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1924,(R Z7807 u116 116),Z1924,Z1924⟩,(R Z3051 u115 115),Z5240⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7214 u82 82),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2177,Z3417,(R Z6046 u82 82)⟩,⟨⟨(R Z1356 u89 89),(R Z7369 u99 99),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u48 Z2352 48),Z3644,(R Z6570 u99 99)⟩⟩,⟨⟨⟨Z318,Z6860,Z318,Z318⟩,⟨(R u96 Z1653 96),(R (R Z7703 u89 89) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 (R Z2783 u117 117) 118),Z4927⟩,⟨⟨(R Z563 u67 67),Z7051,(R Z563 u67 67),(R Z563 u67 67)⟩,Z1972,(R Z3179 u54 54),Z5275⟩,⟨⟨Z1005,Z7250,Z1005,Z1005⟩,Z2209,Z3452,(R Z6148 u116 116)⟩,⟨⟨Z1406,(R (R Z7512 u82 82) u89 89),Z1406,Z1406⟩,(R u48 Z2403 48),Z3708,Z6620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6732,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z7544 u82 82),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u48 Z2466 48),Z3848⟩,⟨⟨Z379,Z6910,Z379,Z379⟩,⟨(R u51 Z1775 51),(R Z7739 u99 99),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2946,Z5063⟩,⟨⟨Z697,(R Z7128 u99 99),Z697,Z697⟩,(R u112 Z2065 112),Z3319,(R Z5712 u29 29)⟩,⟨⟨(R Z1173 u55 55),(R (R Z7311 u82 82) u99 99),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u112 Z2281 112),Z3531,(R Z6362 u82 82)⟩⟩,⟨⟨⟨Z158,Z6761,Z158,Z158⟩,⟨(R u32 Z1577 32),(R Z7587 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2487 112),Z3875⟩,⟨⟨Z476,(R Z6982 u89 89),Z476,Z476⟩,⟨(R Z1870 u116 116),(R Z7779 u99 99),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2997,(R Z5145 u29 29)⟩,⟨⟨Z777,Z7178,Z777,Z777⟩,Z2143,Z3352,(R Z5751 u29 29)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7350 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2335,Z3613,(R Z6502 u89 89)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6836 u89 89),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1636 32),(R Z7622 u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u51 Z2638 51),Z4778⟩,⟨⟨Z519,(R Z7008 u99 99),Z519,Z519⟩,⟨(R Z1950 u54 54),Z7831,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z3100 u116 116),(R Z5260 u29 29)⟩,⟨⟨(R u51 Z946 51),Z7224,(R u51 Z946 51),(R u51 Z946 51)⟩,Z2184,Z3427,(R Z6066 u99 99)⟩,⟨⟨Z1360,Z7376,Z1360,Z1360⟩,(R u48 Z2362 48),Z3665,(R Z6590 u99 99)⟩⟩,⟨⟨⟨(R Z322 u5 5),Z6867,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1658 96),(R Z7709 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u119 Z2822 119),Z4931⟩,⟨⟨Z590,Z7061,Z590,Z590⟩,(R u119 Z2006 119),Z3207,(R Z5368 u29 29)⟩,⟨⟨(R Z1040 u116 116),(R Z7258 u99 99),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2236 u99 99),Z3458,Z6194⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2407 48),Z3724,Z6628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R Z6672 u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1440 96),(R (R Z7525 u82 82) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2429 112),Z3761⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z6887 u82 82),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7716 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4936⟩,⟨⟨(R u13 Z622 13),(R (R Z7089 u82 82) u116 116),(R u13 Z622 13),(R u13 Z622 13)⟩,(R u119 Z2023 119),Z3260,Z5412⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z7265,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,Z2242,Z3493,Z6230⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1532 32),(R (R Z7554 u82 82) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2475 112),Z3861⟩,⟨⟨Z405,Z6925,Z405,Z405⟩,⟨(R Z1787 u33 33),Z7747,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R (R Z2970 u50 50) u57 57),Z5095⟩,⟨⟨(R u13 Z735 13),(R (R Z7139 u99 99) u116 116),(R u13 Z735 13),(R u13 Z735 13)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3324,(R Z5727 u29 29)⟩,⟨⟨(R u32 Z1203 32),(R Z7319 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2300,Z3543,(R (R Z6378 u82 82) u116 116)⟩⟩,⟨⟨⟨Z187,(R Z6793 u82 82),Z187,Z187⟩,⟨(R u32 Z1582 32),Z7596,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2556 113),Z3880⟩,⟨⟨(R Z483 u9 9),(R Z6990 u89 89),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7786 u99 99) u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3018,(R Z5211 u29 29)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7202 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2159,Z3385,(R Z5996 u99 99)⟩,⟨⟨Z1315,(R Z7356 u116 116),Z1315,Z1315⟩,(R Z2345 u77 77),Z3618,(R Z6534 u99 99)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6845,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1645 96),(R Z7694 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 Z2774 118),Z4906⟩,⟨⟨Z532,Z7021,Z532,Z532⟩,Z1959,(R (R (R Z3130 u29 29) u53 53) u57 57),(R Z5265 u29 29)⟩,⟨⟨Z967,(R Z7241 u89 89),Z967,Z967⟩,Z2189,Z3437,Z6090⟩,⟨⟨Z1375,(R Z7387 u116 116),Z1375,Z1375⟩,(R u112 Z2378 112),Z3677,(R Z6598 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6717 u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1450 96),(R (R Z7532 u82 82) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2435 112),Z3823⟩,⟨⟨Z354,Z6900,Z354,Z354⟩,⟨Z1750,(R (R Z7722 u89 89) u116 116),Z1750,Z1750⟩,(R u119 (R u118 Z2870 118) 119),(R Z4968 u29 29)⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),Z7105,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29)⟩,(R u48 Z2041 48),(R u48 (R u32 Z3283 32) 48),(R Z5601 u29 29)⟩,⟨⟨(R u21 Z1100 21),Z7275,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u48 Z2260 48),Z3517,(R Z6258 u99 99)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6750 u82 82),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1547 96),(R Z7566 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2479 112),Z3868⟩,⟨⟨(R (R (R u73 Z455 73) u77 77) u89 89),(R Z6946 u82 82),(R (R (R u73 Z455 73) u77 77) u89 89),(R (R (R u73 Z455 73) u77 77) u89 89)⟩,⟨Z1828,Z7766,Z1828,Z1828⟩,Z2984,(R Z5127 u29 29)⟩,⟨⟨(R u13 Z739 13),(R Z7146 u116 116),(R u13 Z739 13),(R u13 Z739 13)⟩,(R u73 Z2122 73),Z3328,(R Z5744 u29 29)⟩,⟨⟨(R u32 Z1221 32),(R Z7326 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2306,Z3559,(R Z6414 u99 99)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6803 u82 82),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1605 96),(R Z7602 u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u51 (R u49 Z2589 49) 51),Z4736⟩,⟨⟨(R u73 Z489 73),Z6999,(R u73 Z489 73),(R u73 Z489 73)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7797 u116 116),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R Z3047 u115 115),Z5225⟩,⟨⟨Z900,(R (R Z7209 u82 82) u116 116),Z900,Z900⟩,Z2170,Z3397,Z6030⟩,⟨⟨Z1333,(R (R Z7364 u99 99) u116 116),Z1333,Z1333⟩,(R u48 Z2349 48),Z3637,(R Z6548 u116 116)⟩⟩,⟨⟨⟨Z308,(R Z6853 u99 99),Z308,Z308⟩,⟨(R u96 Z1649 96),(R (R Z7698 u89 89) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 Z2780 118),Z4923⟩,⟨⟨(R Z538 u9 9),(R Z7039 u82 82),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u118 Z1967 118),(R Z3156 u117 117),Z5270⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7247 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2204,Z3446,(R Z6134 u99 99)⟩,⟨⟨Z1385,(R (R Z7495 u82 82) u116 116),Z1385,Z1385⟩,(R u112 Z2389 112),Z3703,(R Z6606 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7538 u82 82) u99 99),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u48 Z2461 48),Z3832⟩,⟨⟨Z372,(R Z6906 u89 89),Z372,Z372⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7734 u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 Z2930 113),Z5042⟩,⟨⟨(R u13 Z678 13),(R (R Z7122 u89 89) u116 116),(R u13 Z678 13),(R u13 Z678 13)⟩,(R u112 Z2058 112),(R u112 (R u96 Z3309 96) 112),Z5634⟩,⟨⟨Z1148,(R Z7307 u82 82),Z1148,Z1148⟩,(R u112 Z2275 112),Z3524,(R Z6350 u82 82)⟩⟩,⟨⟨⟨Z152,(R Z6755 u99 99),Z152,Z152⟩,⟨(R u96 Z1560 96),(R Z7581 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2483 112),Z3872⟩,⟨⟨Z472,(R Z6962 u99 99),Z472,Z472⟩,⟨Z1859,(R Z7774 u99 99),Z1859,Z1859⟩,Z2989,(R Z5141 u29 29)⟩,⟨⟨(R Z772 u77 77),(R Z7161 u116 116),(R Z772 u77 77),(R Z772 u77 77)⟩,Z2140,Z3337,(R Z5748 u29 29)⟩,⟨⟨(R u96 Z1244 96),(R Z7345 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u13 Z2315 13),Z3566,(R (R Z6497 u89 89) u99 99)⟩⟩,⟨⟨⟨Z263,(R (R Z6830 u89 89) u99 99),Z263,Z263⟩,⟨(R u32 Z1628 32),(R Z7612 u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u51 Z2634 51),Z4769⟩,⟨⟨Z512,(R (R Z7003 u99 99) u116 116),Z512,Z512⟩,⟨Z1925,(R Z7820 u116 116),Z1925,Z1925⟩,Z3054,(R Z5247 u29 29)⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7217,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2179,Z3418,Z6050⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z7370,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u48 Z2359 48),Z3649,(R Z6574 u99 99)⟩⟩,⟨⟨⟨Z319,Z6861,Z319,Z319⟩,⟨(R u96 Z1654 96),(R (R Z7704 u89 89) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 (R Z2784 u117 117) 118),Z4928⟩,⟨⟨Z565,Z7052,Z565,Z565⟩,Z1977,(R Z3182 u54 54),Z5279⟩,⟨⟨Z1023,(R Z7251 u116 116),Z1023,Z1023⟩,Z2214,Z3454,Z6162⟩,⟨⟨(R Z1407 u89 89),(R (R (R Z7513 u82 82) u89 89) u99 99),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2404 48),Z3715,Z6622⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6734 u82 82),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7545 u82 82),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u48 Z2471 48),Z3849⟩,⟨⟨Z380,(R Z6911 u116 116),Z380,Z380⟩,⟨(R u51 Z1782 51),(R Z7740 u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,Z2959,Z5064⟩,⟨⟨Z715,(R Z7131 u116 116),Z715,Z715⟩,(R u112 Z2074 112),Z3320,(R Z5713 u29 29)⟩,⟨⟨Z1191,(R Z7312 u82 82),Z1191,Z1191⟩,(R u112 Z2285 112),Z3533,(R (R Z6365 u82 82) u99 99)⟩⟩,⟨⟨⟨Z159,Z6763,Z159,Z159⟩,⟨(R u32 Z1578 32),(R Z7588 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2508 113),Z3876⟩,⟨⟨Z477,(R (R Z6983 u89 89) u99 99),Z477,Z477⟩,⟨Z1871,(R Z7780 u99 99),Z1871,Z1871⟩,(R u51 Z3004 51),(R Z5146 u29 29)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7179 u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2144,Z3372,Z5966⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z7351 u89 89),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,Z2338,Z3614,(R Z6504 u89 89)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6839 u99 99),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1638 32),(R (R Z7688 u89 89) u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2645,(R Z4802 u29 29)⟩,⟨⟨Z520,Z7009,Z520,Z520⟩,⟨Z1951,Z7832,Z1951,Z1951⟩,(R Z3103 u116 116),(R Z5261 u29 29)⟩,⟨⟨(R u51 Z954 51),Z7226,(R u51 Z954 51),(R u51 Z954 51)⟩,Z2185,Z3428,(R Z6068 u99 99)⟩,⟨⟨Z1363,(R Z7377 u116 116),Z1363,Z1363⟩,(R u48 Z2363 48),Z3666,(R Z6592 u99 99)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z6868,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1712,(R Z7710 u89 89),Z1712,Z1712⟩,(R u119 Z2823 119),Z4932⟩,⟨⟨Z591,(R Z7062 u116 116),Z591,Z591⟩,Z2007,Z3211,(R Z5369 u29 29)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R Z7259 u99 99) u116 116),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,Z2238,Z3460,(R Z6198 u99 99)⟩,⟨⟨(R u32 Z1419 32),(R (R Z7520 u82 82) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2408 48),Z3756,Z6646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z6702,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1444 96),(R Z7529 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2430 112),Z3762⟩,⟨⟨(R Z351 u67 67),(R Z6892 u99 99),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7717 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z2864 u54 54) u55 55),Z4938⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R Z7092 u82 82),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29)⟩,(R Z2025 u99 99),Z3264,(R Z5455 u29 29)⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R Z7266 u116 116),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,(R u48 Z2243 48),Z3495,(R Z6238 u82 82)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6742 u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1533 32),(R (R Z7555 u82 82) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2476 112),Z3863⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z6926 u116 116),(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,⟨Z1818,(R Z7748 u116 116),Z1818,Z1818⟩,(R (R Z2971 u50 50) u57 57),(R Z5104 u29 29)⟩,⟨⟨(R u13 Z736 13),(R Z7142 u99 99),(R u13 Z736 13),(R u13 Z736 13)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3325,(R Z5733 u29 29)⟩,⟨⟨(R u32 Z1209 32),(R Z7321 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u13 Z2302 13),Z3553,(R (R Z6380 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6795 u82 82) u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1601 96),(R Z7597 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u51 (R u49 Z2577 49) 51),Z3881⟩,⟨⟨(R Z484 u9 9),(R Z6992 u99 99),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1899,(R Z7794 u99 99),Z1899,Z1899⟩,(R u51 Z3019 51),Z5212⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7204 u82 82) u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2162,Z3388,Z5998⟩,⟨⟨Z1316,Z7359,Z1316,Z1316⟩,(R Z2346 u77 77),Z3619,(R Z6535 u99 99)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6847,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1646 96),(R Z7695 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u118 Z2775 118),(R Z4910 u29 29)⟩,⟨⟨(R Z533 u9 9),(R Z7024 u116 116),(R Z533 u9 9),(R Z533 u9 9)⟩,(R u118 Z1960 118),(R (R (R Z3131 u29 29) u53 53) u57 57),(R Z5266 u29 29)⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7242 u89 89) u116 116),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z2193,Z3439,Z6094⟩,⟨⟨Z1376,(R (R Z7490 u82 82) u89 89),Z1376,Z1376⟩,(R u112 Z2385 112),Z3697,(R Z6599 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6720 u89 89),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1452 96),(R (R (R Z7533 u82 82) u99 99) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2436 112),Z3829⟩,⟨⟨Z359,Z6901,Z359,Z359⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7731 u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u113 Z2921 113),(R Z4980 u29 29)⟩,⟨⟨Z671,(R Z7118 u89 89),Z671,Z671⟩,(R u48 Z2045 48),(R u48 (R u32 Z3284 32) 48),(R Z5602 u29 29)⟩,⟨⟨(R u21 Z1101 21),(R Z7280 u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2261 48),Z3519,(R Z6270 u116 116)⟩⟩,⟨⟨⟨Z141,Z6751,Z141,Z141⟩,⟨(R u96 Z1557 96),(R Z7578 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2480 112),Z3869⟩,⟨⟨Z459,(R Z6949 u82 82),Z459,Z459⟩,⟨Z1834,(R Z7769 u99 99),Z1834,Z1834⟩,Z2985,(R Z5138 u29 29)⟩,⟨⟨(R u13 Z740 13),(R Z7152 u116 116),(R u13 Z740 13),(R u13 Z740 13)⟩,(R Z2130 u97 97),Z3331,(R Z5745 u29 29)⟩,⟨⟨(R u96 Z1232 96),Z7331,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2312,Z3560,Z6420⟩⟩,⟨⟨⟨Z247,(R Z6809 u99 99),Z247,Z247⟩,⟨(R u96 Z1606 96),(R Z7603 u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u51 (R u49 Z2590 49) 51),Z4751⟩,⟨⟨(R u73 Z492 73),Z7000,(R u73 Z492 73),(R u73 Z492 73)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7805 u116 116),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R Z3049 u115 115),(R Z5236 u29 29)⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7212 u82 82),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2171,Z3399,Z6034⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7367 u99 99),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2350 48),Z3639,Z6558⟩⟩,⟨⟨⟨Z309,(R Z6855 u99 99),Z309,Z309⟩,⟨(R u96 Z1650 96),(R (R (R Z7699 u89 89) u99 99) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 (R Z2781 u117 117) 118),Z4924⟩,⟨⟨(R u73 Z550 73),(R Z7044 u99 99),(R u73 Z550 73),(R u73 Z550 73)⟩,Z1968,(R Z3157 u117 117),Z5271⟩,⟨⟨Z989,(R Z7248 u99 99),Z989,Z989⟩,Z2205,Z3447,(R Z6135 u99 99)⟩,⟨⟨Z1394,(R Z7498 u82 82),Z1394,Z1394⟩,(R u112 Z2390 112),Z3704,(R Z6608 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6728,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7539 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2462 48),Z3842⟩,⟨⟨Z377,Z6907,Z377,Z377⟩,⟨(R u51 Z1771 51),(R (R Z7735 u99 99) u116 116),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u113 Z2933 113),Z5058⟩,⟨⟨(R u13 Z679 13),(R Z7125 u89 89),(R u13 Z679 13),(R u13 Z679 13)⟩,(R u112 Z2061 112),(R u112 (R u96 Z3310 96) 112),Z5640⟩,⟨⟨(R u21 Z1160 21),(R (R Z7309 u82 82) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u112 Z2279 112),Z3525,(R (R Z6358 u82 82) u89 89)⟩⟩,⟨⟨⟨Z153,Z6756,Z153,Z153⟩,⟨(R u96 Z1561 96),(R (R Z7582 u89 89) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2484 112),Z3873⟩,⟨⟨Z473,(R Z6965 u116 116),Z473,Z473⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z7775 u99 99),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,Z2991,(R Z5143 u29 29)⟩,⟨⟨(R Z773 u77 77),(R Z7174 u82 82),(R Z773 u77 77),(R Z773 u77 77)⟩,Z2141,Z3339,(R Z5749 u29 29)⟩,⟨⟨(R u96 Z1245 96),(R Z7346 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2326,Z3572,(R (R Z6498 u89 89) u99 99)⟩⟩,⟨⟨⟨Z267,(R Z6831 u89 89),Z267,Z267⟩,⟨(R u32 Z1632 32),(R Z7620 u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u51 Z2636 51),(R Z4773 u29 29)⟩,⟨⟨Z517,(R Z7006 u99 99),Z517,Z517⟩,⟨Z1931,(R Z7821 u116 116),Z1931,Z1931⟩,Z3075,(R Z5258 u29 29)⟩,⟨⟨Z936,(R Z7218 u99 99),Z936,Z936⟩,Z2180,Z3420,(R Z6058 u89 89)⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z7371 u116 116),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u48 Z2360 48),Z3656,(R (R Z6578 u99 99) u116 116)⟩⟩,⟨⟨⟨Z320,Z6862,Z320,Z320⟩,⟨(R u96 Z1655 96),(R Z7705 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 (R Z2785 u117 117) 118),Z4929⟩,⟨⟨Z567,(R Z7057 u89 89),Z567,Z567⟩,Z1981,(R Z3184 u54 54),Z5298⟩,⟨⟨(R Z1036 u82 82),Z7255,(R Z1036 u82 82),(R Z1036 u82 82)⟩,Z2218,Z3455,(R Z6178 u82 82)⟩,⟨⟨(R Z1408 u89 89),(R (R Z7514 u82 82) u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2405 48),Z3716,Z6624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6737 u89 89),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z7546 u82 82) u116 116),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u112 Z2472 112),Z3854⟩,⟨⟨Z383,Z6916,Z383,Z383⟩,⟨Z1783,Z7741,Z1783,Z1783⟩,Z2962,(R Z5077 u29 29)⟩,⟨⟨(R Z720 u77 77),Z7134,(R Z720 u77 77),(R Z720 u77 77)⟩,Z2083,Z3321,(R Z5714 u29 29)⟩,⟨⟨(R u119 Z1192 119),(R (R Z7314 u82 82) u116 116),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u112 Z2286 112),Z3538,(R (R Z6366 u82 82) u99 99)⟩⟩,⟨⟨⟨Z160,(R Z6765 u82 82),Z160,Z160⟩,⟨(R u32 Z1579 32),Z7589,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z3877⟩,⟨⟨Z478,(R Z6984 u89 89),Z478,Z478⟩,⟨Z1873,(R Z7781 u99 99),Z1873,Z1873⟩,Z3005,(R Z5147 u29 29)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7180,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2145,Z3375,Z5990⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R Z7352 u89 89),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,Z2342,Z3615,(R Z6506 u89 89)⟩⟩,⟨⟨⟨Z293,Z6840,Z293,Z293⟩,⟨(R u32 Z1642 32),(R Z7689 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2646,(R Z4852 u29 29)⟩,⟨⟨Z522,(R Z7010 u116 116),Z522,Z522⟩,⟨Z1955,(R Z7840 u116 116),Z1955,Z1955⟩,(R Z3104 u116 116),(R Z5262 u29 29)⟩,⟨⟨(R u51 Z955 51),(R Z7238 u89 89),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2186,Z3433,Z6070⟩,⟨⟨Z1368,Z7380,Z1368,Z1368⟩,(R u48 Z2364 48),Z3668,(R Z6594 u99 99)⟩⟩,⟨⟨⟨Z336,Z6881,Z336,Z336⟩,⟨Z1723,(R Z7711 u89 89),Z1723,Z1723⟩,(R u119 Z2833 119),Z4933⟩,⟨⟨Z612,(R Z7085 u82 82),Z612,Z612⟩,(R u119 Z2017 119),(R Z3235 u55 55),(R Z5370 u29 29)⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R Z7262 u99 99),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,(R Z2239 u99 99),Z3465,Z6202⟩,⟨⟨(R u32 Z1425 32),(R (R Z7521 u82 82) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2409 48),Z3758,Z6650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z6713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1445 96),(R Z7530 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2431 112),Z3763⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z6895 u116 116),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7720 u89 89) u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R Z2866 u54 54),Z4944⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),(R Z7098 u99 99),(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,(R u48 Z2032 48),(R u48 (R u32 Z3274 32) 48),(R Z5459 u29 29)⟩,⟨⟨Z1095,Z7270,Z1095,Z1095⟩,(R u48 Z2247 48),Z3496,(R Z6250 u89 89)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6745,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1534 32),(R (R Z7556 u82 82) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2477 112),Z3864⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z6929,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,⟨Z1821,Z7753,Z1821,Z1821⟩,Z2978,(R Z5116 u29 29)⟩,⟨⟨(R u13 Z737 13),(R Z7143 u99 99),(R u13 Z737 13),(R u13 Z737 13)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3326,(R Z5738 u29 29)⟩,⟨⟨(R u32 Z1215 32),Z7322,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u13 Z2304 13),Z3555,(R Z6390 u82 82)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6796 u82 82),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1603 96),(R Z7598 u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u51 (R u49 Z2578 49) 51),Z3882⟩,⟨⟨(R u73 Z486 73),Z6994,(R u73 Z486 73),(R u73 Z486 73)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7795 u99 99),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3032,Z5213⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7206 u82 82) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2164,Z3394,(R Z6006 u116 116)⟩,⟨⟨Z1317,(R Z7362 u99 99),Z1317,Z1317⟩,(R Z2347 u77 77),Z3620,(R Z6536 u99 99)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6848 u99 99),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1647 96),(R Z7696 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 Z2776 118),Z4921⟩,⟨⟨(R Z534 u9 9),(R Z7025 u116 116),(R Z534 u9 9),(R Z534 u9 9)⟩,(R u118 Z1962 118),Z3137,(R Z5267 u29 29)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7245 u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2200,Z3443,Z6130⟩,⟨⟨Z1377,(R Z7491 u82 82),Z1377,Z1377⟩,(R u112 Z2386 112),Z3699,(R Z6600 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6721,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1456 96),(R (R Z7536 u82 82) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2437 112),Z3830⟩,⟨⟨Z360,(R Z6903 u82 82),Z360,Z360⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7732 u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u113 Z2924 113),(R Z5004 u29 29)⟩,⟨⟨(R u13 Z676 13),(R (R Z7119 u89 89) u99 99),(R u13 Z676 13),(R u13 Z676 13)⟩,(R u48 Z2048 48),(R u112 (R u96 Z3300 96) 112),(R Z5603 u29 29)⟩,⟨⟨(R Z1121 u54 54),(R Z7281 u116 116),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R u112 Z2273 112),Z3521,Z6282⟩⟩,⟨⟨⟨Z146,(R Z6753 u89 89),Z146,Z146⟩,⟨(R u96 Z1558 96),(R (R Z7579 u89 89) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2481 112),Z3870⟩,⟨⟨Z470,(R (R Z6950 u82 82) u99 99),Z470,Z470⟩,⟨Z1843,(R (R Z7770 u99 99) u116 116),Z1843,Z1843⟩,Z2986,(R Z5139 u29 29)⟩,⟨⟨Z749,Z7155,Z749,Z749⟩,Z2136,Z3333,(R Z5746 u29 29)⟩,⟨⟨(R u96 Z1235 96),(R Z7343 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u13 Z2313 13),Z3561,(R Z6428 u116 116)⟩⟩,⟨⟨⟨Z261,Z6817,Z261,Z261⟩,⟨(R u96 Z1608 96),(R Z7604 u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u51 (R u49 Z2591 49) 51),(R Z4757 u29 29)⟩,⟨⟨Z497,(R Z7001 u99 99),Z497,Z497⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7806 u116 116),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R Z3050 u115 115),Z5237⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7213 u82 82),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2176,Z3412,Z6038⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7368 u99 99),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2351 48),Z3641,Z6566⟩⟩,⟨⟨⟨Z310,Z6856,Z310,Z310⟩,⟨(R u96 Z1651 96),(R (R Z7702 u89 89) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 (R Z2782 u117 117) 118),(R Z4926 u29 29)⟩,⟨⟨(R u73 Z554 73),(R Z7047 u116 116),(R u73 Z554 73),(R u73 Z554 73)⟩,(R u118 Z1969 118),Z3158,Z5274⟩,⟨⟨Z993,Z7249,Z993,Z993⟩,Z2208,Z3449,Z6142⟩,⟨⟨Z1404,(R Z7500 u82 82),Z1404,Z1404⟩,Z2401,Z3706,Z6618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6731,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z7540 u82 82) u116 116),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u48 Z2463 48),Z3847⟩,⟨⟨Z378,(R Z6908 u99 99),Z378,Z378⟩,⟨(R u51 Z1773 51),(R Z7738 u99 99),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u113 Z2936 113),(R Z5062 u29 29)⟩,⟨⟨(R u13 Z680 13),(R Z7126 u89 89),(R u13 Z680 13),(R u13 Z680 13)⟩,(R u112 Z2064 112),Z3317,(R Z5658 u29 29)⟩,⟨⟨(R u21 Z1162 21),(R Z7310 u82 82),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u112 Z2280 112),Z3528,(R (R Z6359 u82 82) u89 89)⟩⟩,⟨⟨⟨Z154,Z6757,Z154,Z154⟩,⟨Z1572,(R Z7586 u89 89),Z1572,Z1572⟩,(R u112 Z2485 112),Z3874⟩,⟨⟨Z475,Z6969,Z475,Z475⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z7776 u99 99) u116 116),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,Z2993,(R Z5144 u29 29)⟩,⟨⟨(R Z774 u77 77),(R Z7177 u89 89),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2142,Z3351,(R Z5750 u29 29)⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R Z7347 u89 89) u116 116),(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,Z2332,Z3577,(R (R Z6500 u89 89) u99 99)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6833 u89 89) u116 116),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1633 32),(R Z7621 u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u51 Z2637 51),Z4775⟩,⟨⟨Z518,(R Z7007 u99 99),Z518,Z518⟩,⟨(R Z1948 u54 54),(R Z7822 u116 116),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3077,(R Z5259 u29 29)⟩,⟨⟨(R u51 Z943 51),(R Z7221 u116 116),(R u51 Z943 51),(R u51 Z943 51)⟩,Z2182,Z3424,Z6062⟩,⟨⟨(R Z1359 u82 82),Z7375,(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u48 Z2361 48),Z3661,(R (R Z6580 u99 99) u116 116)⟩⟩,⟨⟨⟨(R Z321 u5 5),Z6866,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1656 96),(R (R Z7706 u89 89) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 Z2821 119),Z4930⟩,⟨⟨Z588,(R Z7059 u99 99),Z588,Z588⟩,Z1990,(R u118 Z3189 118),(R Z5363 u29 29)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z7257 u99 99),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,Z2231,Z3456,(R Z6190 u89 89)⟩,⟨⟨(R Z1409 u89 89),(R (R Z7515 u82 82) u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2406 48),Z3718,Z6626⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z6738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1530 32),(R Z7549 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2473 112),Z3859⟩,⟨⟨Z392,(R Z6921 u89 89),Z392,Z392⟩,⟨(R u51 Z1784 51),(R Z7742 u116 116),(R u51 Z1784 51),(R u51 Z1784 51)⟩,Z2965,Z5089⟩,⟨⟨(R Z721 u77 77),(R Z7137 u99 99),(R Z721 u77 77),(R Z721 u77 77)⟩,Z2084,Z3322,(R Z5718 u29 29)⟩,⟨⟨(R u119 Z1193 119),(R Z7317 u82 82),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u112 Z2287 112),Z3539,(R (R Z6368 u82 82) u99 99)⟩⟩,⟨⟨⟨Z163,Z6769,Z163,Z163⟩,⟨(R u32 Z1580 32),(R Z7591 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u118 (R u113 Z2553 113) 118),Z3878⟩,⟨⟨Z479,(R Z6985 u89 89),Z479,Z479⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7784 u99 99) u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u51 Z3016 51),(R Z5197 u29 29)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7182 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2146,Z3378,Z5992⟩,⟨⟨Z1307,(R Z7353 u99 99),Z1307,Z1307⟩,(R Z2343 u77 77),Z3616,(R (R Z6512 u89 89) u116 116)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6841,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1643 96),(R Z7690 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2648,(R Z4854 u29 29)⟩,⟨⟨Z530,Z7015,Z530,Z530⟩,(R u118 Z1956 118),Z3105,(R Z5263 u29 29)⟩,⟨⟨(R u51 Z956 51),(R (R Z7239 u89 89) u99 99),(R u51 Z956 51),(R u51 Z956 51)⟩,Z2187,Z3434,(R Z6078 u116 116)⟩,⟨⟨Z1372,Z7382,Z1372,Z1372⟩,(R u112 Z2375 112),Z3670,(R Z6596 u99 99)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6882,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1727,(R (R Z7712 u89 89) u116 116),Z1727,Z1727⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4934⟩,⟨⟨Z614,(R (R Z7086 u82 82) u99 99),Z614,Z614⟩,Z2018,(R Z3236 u55 55),(R Z5371 u29 29)⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R Z7263 u99 99),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,(R Z2240 u99 99),Z3488,Z6222⟩,⟨⟨(R u32 Z1426 32),(R (R Z7522 u82 82) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2411 48),Z3759,(R Z6664 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17866 ok17866)
