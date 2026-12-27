import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s41201 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1056895) (lf 1071934784021889038) (lf 286731)) (node (lf 1319069) (lf 900815587817930787) (lf 134154512400466) (lf 1319069)) (node (lf 113263121064130) (lf 9150548923247225389096) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980353181) (lf 141302814277652) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552835723) (lf 3277083) (lf 84665750994964) (lf 112711552835723)) (node (lf 61026184060943) (lf 6715326490739862650896) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523106831) (lf 9298239976024551850036) (lf 44535523106831) (lf 44535523106831)) (node (lf 1621361843598065704) (lf 13288611910) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 14161207443) (lf 3293515) (lf 134150485868566) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 7526983236581629083676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8043744303020015894674) (lf 8855419050058031251528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 1044950573076250706) (lf 16443662547) (lf 16443662547))) (node (node (lf 102814874558611) (lf 3195259) (lf 8781596019677272358938) (lf 102814874558611)) (node (lf 12685058205) (lf 6862972508620426952734) (lf 12685058205) (lf 12685058205)) (node (lf 8120901705) (lf 909815644542287880) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 137448081276936) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1188972293469110281) (lf 3293443) (lf 7748380186566983991310) (lf 1188972293469110281)) (node (lf 125356406571176) (lf 918844280247222307) (lf 137455329034356) (lf 125356406571176)) (node (lf 119310502125705) (lf 7527172396562072010796) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587351) (lf 909815645481811990) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3457321) (lf 15570108436) (lf 1171471)) (node (lf 1071961176731410574) (lf 7600959357463881646096) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 9298140897932261146678) (lf 122609439695047) (lf 122609439695047)) (node (lf 137454927306954) (lf 15972810785) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 47832447049751) (lf 3539291) (lf 9224281846451064619030) (lf 47832447049751)) (node (lf 8120639543) (lf 9371720694350722990108) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 9298140910026889052236) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028069) (lf 141303753916524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1286173) (lf 3473791) (lf 130853024677926) (lf 1286173)) (node (lf 12819325103) (lf 9150422816960100646942) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195859) (lf 10805673996) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578857179) (lf 639588116256112652) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 900812294652502148) (lf 3178765) (lf 1044913185855258638) (lf 900812294652502148)) (node (lf 26940786663433) (lf 981897981551394894) (lf 1071984262045827122) (lf 26940786663433)) (node (lf 1486237360290619402) (lf 9372080991117006307372) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1827025) (lf 17248239642) (lf 1827025) (lf 1827025))) (node (node (lf 96216999387275) (lf 3522869) (lf 1071967769371164692) (lf 96216999387275)) (node (lf 16174686383) (lf 8043492068447412797464) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 8043708259921224646714) (lf 5436465225) (lf 5436465225)) (node (lf 1648379043718479918) (lf 141301337702450) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 963870386017198226) (lf 3211625) (lf 8781397861293667696666) (lf 963870386017198226)) (node (lf 16711622809) (lf 7527109337371195686940) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 9298276022413756923988) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827109511223) (lf 78074452492296) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615939724) (lf 981891930814890000) (lf 945847188461338662) (lf 8117414157133615939724)) (node (lf 1564857) (lf 8043744273325080887326) (lf 1564857) (lf 1564857)) (node (lf 122610245066955) (lf 693632410155433998) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672658419772) (lf 747674511205515276) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 909811796654784651) (lf 3277077) (lf 9076842997451894620174) (lf 909811796654784651)) (node (lf 128104447402121) (lf 1135039060579942512) (lf 9224471026222716846154) (lf 128104447402121)) (node (lf 5167996941) (lf 9372080992216517935150) (lf 5167996941) (lf 5167996941)) (node (lf 1876163) (lf 17248337958) (lf 1876163) (lf 1876163))) (node (node (lf 82209907356971112272592904) (lf 3227973) (lf 693636813235109910) (lf 82209907356971112272592904)) (node (lf 11363464596172608782356) (lf 9371783742546483036184) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027399313) (lf 9372026955618059157562) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 1071965573770756166) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3506545) (lf 945840589646479386) (lf 32437673631771)) (node (lf 1548349) (lf 9371864809538799108124) (lf 1548349) (lf 1548349)) (node (lf 135804116164759) (lf 9372081032898448162936) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050661371822262) (lf 693629112761401352) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 87421577519247) (lf 900827138461597726) (lf 127556637229126) (lf 87421577519247)) (node (lf 1663171) (lf 7600959370658021179432) (lf 1663171) (lf 1663171)) (node (lf 8389369947) (lf 1098966829294845966) (lf 8389369947) (lf 8389369947)) (node (lf 69826975227999) (lf 1125976880844259340) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1597573) (lf 2105599) (lf 8559964868217642598414) (lf 1597573)) (node (lf 417827) (lf 963877534318641198) (lf 130857453863016) (lf 417827)) (node (lf 5436416071) (lf 9372026945722454507560) (lf 5436416071) (lf 5436416071)) (node (lf 6376087583) (lf 141303619682324) (lf 6376087583) (lf 6376087583))) (node (node (lf 112710479126669) (lf 3440925) (lf 1071941381091704852) (lf 112710479126669)) (node (lf 11142328842871013425166) (lf 8043492064049366286352) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 61028197556239) (lf 9297996782744185028662) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905372803273) (lf 13557047370) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46731190542357) (lf 3162451) (lf 909809593067388950) (lf 46731190542357)) (node (lf 135802505322663) (lf 8043492070646436053020) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 9372026963314640552008) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1071972170840522834) (lf 2007157) (lf 2007157))) (node (node (lf 120409073885339) (lf 3309947) (lf 9076843004048964386842) (lf 120409073885339)) (node (lf 16980091037) (lf 8855220868584682405918) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 1157552656710696968) (lf 14564384969) (lf 14564384969)) (node (lf 9445854496202495295672) (lf 1044909887320375304) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 84122371432581) (lf 3416479) (lf 9076545759876487626766) (lf 84122371432581)) (node (lf 1368103) (lf 1080973869248479267) (lf 1044943972181000242) (lf 1368103)) (node (lf 972891882211819656) (lf 7896125292435443646508) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114587295) (lf 1157552657650221078) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603766799) (lf 3391789) (lf 16509747220) (lf 25840603766799)) (node (lf 3288719401) (lf 9298239956233342550032) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 9372080996614564446262) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 16375881844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1252047979033116695) (lf 3440993) (lf 9002956946363166375958) (lf 1252047979033116695)) (node (lf 3825541145) (lf 8855220867485170778140) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854716114) (lf 9372026965513663807564) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641074869) (lf 1126030759531855982) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537051025421) (lf 702640709056036880) (lf 909818389160411174) (lf 33537051025421)) (node (lf 12819292319) (lf 7600959365160463040542) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694859) (lf 945844441829752844) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134010) (lf 76969169551372) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1812045835) (lf 3162383) (lf 8560181040999756775438) (lf 1812045835)) (node (lf 57727649128457) (lf 981901280086278228) (lf 909835983628353606) (lf 57727649128457)) (node (lf 129207314784459) (lf 8043618181331607306286) (lf 129207314784459) (lf 129207314784459)) (node (lf 1810641) (lf 1157540563290570778) (lf 1810641) (lf 1810641))) (node (node (lf 113810124955787) (lf 3359035) (lf 1071984262045827092) (lf 113810124955787)) (node (lf 11879653521) (lf 7600842268271616311320) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 8043735281518988918842) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 17247862834) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13745439023113) (lf 3178861) (lf 10335174682) (lf 13745439023113)) (node (lf 67624059232283) (lf 8043618171436002656284) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215151126) (lf 9371927891819419615318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684415537923153974) (lf 675614712372822024) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 34636696870935) (lf 918817891967852568) (lf 9224317884044176670758) (lf 34636696870935)) (node (lf 1548473) (lf 9371927861033094037534) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 1157516373229092878) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 115458116829196) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 42333143932939) (lf 3211543) (lf 747680004065902612) (lf 42333143932939)) (node (lf 15637881001) (lf 1144052856904466556) (lf 1098993765584830546) (lf 15637881001)) (node (lf 7315496973) (lf 9297978767246163886132) (lf 7315496973) (lf 7315496973)) (node (lf 133056612303042) (lf 1157540564095877158) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 79724190736521) (lf 3162439) (lf 91269531746326) (lf 79724190736521)) (node (lf 16443220149) (lf 8855355973274968883224) (lf 16443220149) (lf 16443220149)) (node (lf 185823237144659) (lf 8855355999663247949896) (lf 185823237144659) (lf 185823237144659)) (node (lf 111225898279995991730552880) (lf 1157562556476244038) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738724379) (lf 3211639) (lf 1098962979258777626) (lf 50031738724379)) (node (lf 8389107771) (lf 8043744272225569259548) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 141300800765985) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 9002704737087451774984) (lf 2039929) (lf 2039929))) (node (node (lf 122606218043535) (lf 981891931754414110) (lf 135253218738246) (lf 122606218043535)) (node (lf 21743894600) (lf 8855337967672552390696) (lf 21743894600) (lf 21743894600)) (node (lf 8389369933) (lf 1125988427059118094) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 9076689873965052117004) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 106662426919044) (lf 3162371) (lf 84671925010446) (lf 106662426919044)) (node (lf 12148088965) (lf 963877534855512118) (lf 15972810860) (lf 12148088965)) (node (lf 57729259986953) (lf 9297942734051098345516) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604047) (lf 747686058896179222) (lf 8523604047) (lf 8523604047))) (node (node (lf 112711552835717) (lf 3490079) (lf 945847186716147732) (lf 112711552835717)) (node (lf 131403519221927) (lf 7379481334988652527632) (lf 131403519221927) (lf 131403519221927)) (node (lf 100948774286038799349235726) (lf 7896125297933001785398) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117024664621449416) (lf 14093918290) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1243039678521868309) (lf 3293523) (lf 1071939182068645910) (lf 1243039678521868309)) (node (lf 1107989974287311014) (lf 9371657643955939688476) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5704933397) (lf 8855365009061525962828) (lf 5704933397) (lf 5704933397)) (node (lf 68727329169461) (lf 141302814310504) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073868947) (lf 3416479) (lf 9076870025646728658970) (lf 120409073868947)) (node (lf 8523341883) (lf 7600878300367170224158) (lf 8523341883) (lf 8523341883)) (node (lf 16711885013) (lf 1125988426656464904) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 7453376393276635529224) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 110512261111941) (lf 3547567) (lf 115458251046926) (lf 110512261111941)) (node (lf 1324087979945549858) (lf 1144024269602144328) (lf 1044946171204288562) (lf 1324087979945549858)) (node (lf 1044953874766045320) (lf 9298077842039919706156) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 761945) (lf 1157555956185153558) (lf 761945) (lf 761945))) (node (node (lf 43432789794827) (lf 3506479) (lf 115454224252948) (lf 43432789794827)) (node (lf 3288702993) (lf 6862891440528599253016) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 8855337977568157040698) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639378441399271468) (lf 16509837430) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 100615985504407) (lf 3539297) (lf 9224416954439885979670) (lf 100615985504407)) (node (lf 12416639145) (lf 8043591149838238384156) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 1157562559563251828) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663781805736280076) (lf 783705503086960656) (lf 8781541983078813581350) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 9298077834343338311710) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357961290) (lf 1157555955514064908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372076526007534436538) (lf 8781325796003048243212) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 5033385995) (lf 3408145) (lf 8560199055398266290190) (lf 5033385995)) (node (lf 10920940896786848227336) (lf 1135023662652096547) (lf 8781695123058330501190) (lf 10920940896786848227336)) (node (lf 120410416439435) (lf 7600959373956556062766) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105561) (lf 1157555956453589018) (lf 2105561) (lf 2105561))) (node (node (lf 927828394321764490) (lf 3408193) (lf 134148204101652) (lf 927828394321764490)) (node (lf 1378131176279400482) (lf 7896026202248525037592) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027448525) (lf 9298122885732774887482) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485231) (lf 909835987185123398) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252200188107194376) (lf 3244399) (lf 127553684439066) (lf 84628054252200188107194376)) (node (lf 67623924949019) (lf 9371783744745506291740) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415303) (lf 9372081014206750490710) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 909801896485748744) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431771) (lf 1116976278524944408) (lf 15570108466) (lf 52231030431771)) (node (lf 1515697) (lf 7527046293573482151976) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675210) (lf 891801246435426318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 134149814779916) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 42334217805837) (lf 3326231) (lf 945838390622994452) (lf 42334217805837)) (node (lf 59927477723149) (lf 7526956208386795044880) (lf 1108016358136594540) (lf 59927477723149)) (node (lf 120960239378634) (lf 7527172400960118521908) (lf 120960239378634) (lf 120960239378634)) (node (lf 1908841) (lf 1157560355305472038) (lf 1908841) (lf 1908841))) (node (node (lf 97316510998665) (lf 3293511) (lf 9076545764274534137878) (lf 97316510998665)) (node (lf 65424767508503) (lf 9372080980121890029592) (lf 65424767508503) (lf 65424767508503)) (node (lf 133605092925651) (lf 8855365006862502707272) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507191877809) (lf 111061479817290) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738707979) (lf 3375481) (lf 8560181047596826542106) (lf 50031738707979)) (node (lf 4094009373) (lf 9371927859933582409756) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 725157614459142152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 108860778528776) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104910) (lf 954870334661230632) (lf 13556875338) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 8855355982071061905448) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853197) (lf 141298384551956) (lf 14832853197) (lf 14832853197)) (node (lf 140204578824383) (lf 9076897039547911536652) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1122313) (lf 3227907) (lf 91268994875406) (lf 1122313)) (node (lf 15369412781) (lf 900827140340645946) (lf 134156391448686) (lf 15369412781)) (node (lf 99135754527527676485877768) (lf 7527109346167288709164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967070927) (lf 17248206870) (lf 14967070927) (lf 14967070927))) (node (node (lf 7527046280383705464964) (lf 3260711) (lf 409620) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 9371765723749927010320) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 7896134305132256542774) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664621220008) (lf 17248878696) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1237015) (lf 3424599) (lf 8560199059796312801302) (lf 1237015)) (node (lf 1107989974220062870) (lf 7379472334386467536924) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852499029) (lf 9298113888429124780108) (lf 7852499029) (lf 7852499029)) (node (lf 1675407238955171892) (lf 1157562558757945448) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 8043618172539944263826) (lf 3359103) (lf 111061815083046) (lf 8043618172539944263826)) (node (lf 4228243487) (lf 7600896314765679738910) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 141296639574028) (lf 16711884953) (lf 16711884953)) (node (lf 13946306041455445753914) (lf 8781695088973470040072) (lf 13946306041455445753914) (lf 13946306041455445753914)))) (node (node (node (lf 110512261243017) (lf 3293449) (lf 134149948997646) (lf 110512261243017)) (node (lf 11678318759) (lf 1117004865827602467) (lf 115455969345586) (lf 11678318759)) (node (lf 50033081278475) (lf 8855419034664868462636) (lf 50033081278475) (lf 50033081278475)) (node (lf 729121) (lf 1125988427595989014) (lf 729121) (lf 729121))) (node (node (lf 9961593097067841052682) (lf 3309875) (lf 134148203626516) (lf 9961593097067841052682)) (node (lf 7583703057) (lf 6862900447727854010392) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 8855355991966666555450) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 16778272890) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782145171) (lf 3260771) (lf 747682203894595610) (lf 118209782145171)) (node (lf 12416622745) (lf 7896026204447548293148) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 9372026966613175435342) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298262528114529304756) (lf 76974940848136) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 121508719730829) (lf 918813493921341456) (lf 8781559997477323096102) (lf 121508719730829)) (node (lf 1056831) (lf 8855364983772758523934) (lf 1056831) (lf 1056831)) (node (lf 138003542139091) (lf 88520215658510) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019293) (lf 693631315676971020) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13624254603) (lf 3522833) (lf 945833994321805326) (lf 13624254603)) (node (lf 15637749927) (lf 1135024762163740707) (lf 9002956974950468698186) (lf 15637749927)) (node (lf 8634058123378647646346) (lf 9298140893534214635566) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9445732885817342951584) (lf 1157560354500165658) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1187857) (lf 3522881) (lf 84672461881366) (lf 1187857)) (node (lf 64325255864371) (lf 7379535382582227583000) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432137) (lf 9298140900131284402234) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374702) (lf 1044943976006484038) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 972878685320454294) (lf 3408241) (lf 135250265948186) (lf 972878685320454294)) (node (lf 1126004373065261210) (lf 7896125283639350624284) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068499) (lf 9372081016405773746266) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310421687) (lf 5682272789415183171592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86441664234464075638292494) (lf 1080949679992365084) (lf 16509747250) (lf 86441664234464075638292494)) (node (lf 2105521) (lf 8043618178033072422952) (lf 2105521) (lf 2105521)) (node (lf 9224362949183415074970) (lf 1157552657113350158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69827243728991) (lf 909804095509250060) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 9887797121271134789642) (lf 3490073) (lf 1098960780235292692) (lf 9887797121271134789642)) (node (lf 12684992653) (lf 7379400270195359711248) (lf 12684992653) (lf 12684992653)) (node (lf 120960038027404) (lf 9298077846437966217268) (lf 120960038027404) (lf 120960038027404)) (node (lf 66527500509225) (lf 1056818) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252850316) (lf 3162443) (lf 115458787917846) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 6641539521041959993372) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953375891) (lf 9150539933640156676168) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445818464106941382832) (lf 1157559258209747018) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10404369013426501148682) (lf 3473785) (lf 909811794372542490) (lf 10404369013426501148682)) (node (lf 12685107373) (lf 6862963501421172195358) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 17248092168) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 9127690248) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270365) (lf 954870334929666092) (lf 137452510462026) (lf 270365)) (node (lf 179226167279687) (lf 9150512894450206359592) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980353237) (lf 2105364) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 891790796242714638) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 17314365450) (lf 1056893) (lf 5682272792713718054926) (lf 17314365450)) (node (lf 1319065) (lf 927837185984806947) (lf 135254024044626) (lf 1319065)) (node (lf 117661167575234) (lf 8855419032465845207080) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376087639) (lf 10805411860) (lf 6376087639) (lf 6376087639))) (node (node (lf 86321394720901) (lf 3326235) (lf 909811792090447892) (lf 86321394720901)) (node (lf 61027123585063) (lf 6862900443329807499280) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197556295) (lf 9372026952319524274228) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899593) (lf 17248600134) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161240211) (lf 3342667) (lf 135249997512726) (lf 14161240211)) (node (lf 101717107859607) (lf 7600770212876601507868) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 9298140907827865796680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846348531) (lf 1157552661676752978) (lf 16846348531) (lf 16846348531))) (node (node (lf 120407060603027) (lf 3219847) (lf 9002956948562189631514) (lf 120407060603027)) (node (lf 16980091061) (lf 7379481342685233922078) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 945844441561317384) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 891787497708077064) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1188989885655154697) (lf 3318163) (lf 747675610717143054) (lf 1188989885655154697)) (node (lf 125355869667460) (lf 927851479636181027) (lf 137455463252086) (lf 125355869667460)) (node (lf 128106595147913) (lf 9371846803936382615596) (lf 128106595147913) (lf 128106595147913)) (node (lf 14967038111) (lf 945844442500841494) (lf 14967038111) (lf 14967038111))) (node (node (lf 17043571204107) (lf 3506473) (lf 884756) (lf 17043571204107)) (node (lf 8781505959783715618958) (lf 9298077826646756917264) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 9372026953419035902006) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 15973228654) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252030385236410391) (lf 3318163) (lf 8560235088593331830806) (lf 1252030385236410391)) (node (lf 3825639465) (lf 6715398554930970476572) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206611) (lf 9371927886321861476428) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 137449758998636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15944730714125) (lf 3506559) (lf 134151559610406) (lf 15944730714125)) (node (lf 12819325087) (lf 9297996769550045495326) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905947) (lf 17248124940) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791643) (lf 8559928838321111941132) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 900812294652559497) (lf 3195149) (lf 78072573739022) (lf 900812294652559497)) (node (lf 57727649128487) (lf 1080977167783411747) (lf 1099005860212703282) (lf 57727649128487)) (node (lf 120410416455883) (lf 7600878309163263246382) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105567) (lf 88521021210650) (lf 2105567) (lf 2105567))) (node (node (lf 113809185431691) (lf 3359031) (lf 1098989367538040852) (lf 113809185431691)) (node (lf 11879686313) (lf 7379454317788934766616) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 8855364999165921312826) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740299874350) (lf 127554154201138) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 963870386419859607) (lf 3228009) (lf 9002758790178584969242) (lf 963870386419859607)) (node (lf 1531963) (lf 7600896313666168111132) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 9372081013107238862932) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440148023) (lf 639585917232857096) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224588) (lf 1080943082922598416) (lf 8781596026274342125606) (lf 990895282853224588)) (node (lf 1564849) (lf 8855419026968287068190) (lf 1564849) (lf 1564849)) (node (lf 138003676356819) (lf 693632416597884942) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658288700) (lf 9395650572) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1155085) (lf 3293461) (lf 9224416950041839468558) (lf 1155085)) (node (lf 11879653513) (lf 1144046255204073507) (lf 9224480033421971603530) (lf 11879653513)) (node (lf 59928551710733) (lf 7527091336166825705524) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990891) (lf 141298384650278) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849072140) (lf 3260741) (lf 8781343815899115896854) (lf 82209907429036952849072140)) (node (lf 11363716799950966136882) (lf 7527172385566955733016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948497) (lf 9298276008120105762874) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 1098987171535028294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50029859676187) (lf 3539313) (lf 1044919782925025306) (lf 50029859676187)) (node (lf 4094124085) (lf 8043708243428550230044) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 88520216551438) (lf 135804653068487) (lf 135804653068487)) (node (lf 1117028513516011702) (lf 7305604282303086018568) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 105014032031895) (lf 918821190502735902) (lf 13288439878) (lf 105014032031895)) (node (lf 1728707) (lf 7822320299542938452008) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 1157559254183215118) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227967) (lf 7453376395475658784780) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1204363) (lf 2105597) (lf 9076473702282449567758) (lf 1204363)) (node (lf 12148121769) (lf 1080959575597105187) (lf 134155988795496) (lf 12148121769)) (node (lf 5973286983) (lf 9372062974519473537064) (lf 5973286983) (lf 5973286983)) (node (lf 6376054863) (lf 141303753916436) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552868493) (lf 3490077) (lf 1098962979258581012) (lf 112711552868493)) (node (lf 11142328850567662002190) (lf 7379472327789397770256) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61029271330887) (lf 9371783759039157452854) (lf 61029271330887) (lf 61029271330887)) (node (lf 136905372803241) (lf 17248632906) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46732801155093) (lf 3195219) (lf 945838390623223830) (lf 46732801155093)) (node (lf 135802505322647) (lf 8855148809891132719132) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385299) (lf 9298276015816687157320) (lf 5973385299) (lf 5973385299)) (node (lf 68727597867093) (lf 1157559258746617938) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008776339) (lf 3342715) (lf 1098962979259252762) (lf 102815008776339)) (node (lf 4228341815) (lf 7822230222052832739358) (lf 4228341815) (lf 4228341815)) (node (lf 16711885015) (lf 141296371859464) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 74774038855688) (lf 2056315) (lf 2056315)))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 9529868302) (lf 92918464454789)) (node (lf 30239724216359) (lf 1080973874818842696) (lf 1098987168514752562) (lf 30239724216359)) (node (lf 1044949476249747592) (lf 8043699245025388494892) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 778333) (lf 88520753250326) (lf 778333) (lf 778333))) (node (node (lf 43432789811215) (lf 3457325) (lf 16778215444) (lf 43432789811215)) (node (lf 3288719377) (lf 9372026932528314974224) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 7527172404258653405242) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639378441600868428) (lf 17248977012) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 87421443301523) (lf 3473761) (lf 8781695096670051434518) (lf 87421443301523)) (node (lf 8120639529) (lf 9371729701549977747484) (lf 8120639529) (lf 8120639529)) (node (lf 134154915848402) (lf 9298276018015710412876) (lf 134154915848402) (lf 134154915848402)) (node (lf 139104664461525) (lf 1157562559160598638) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51129237069837) (lf 711647908310794256) (lf 7453376409769309945894) (lf 51129237069837)) (node (lf 17114325175) (lf 8043681222930297585694) (lf 17114325175) (lf 17114325175)) (node (lf 50033349713947) (lf 1157540562351046668) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501002938) (lf 891789696731086860) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 5033271307) (lf 3211535) (lf 9002902898769591320590) (lf 5033271307)) (node (lf 57728185999369) (lf 1080980466318344227) (lf 9002920943954426413126) (lf 57728185999369)) (node (lf 120410282221707) (lf 8855274920576303972398) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105565) (lf 1157552657918656538) (lf 2105565) (lf 2105565))) (node (node (lf 113811198697611) (lf 3506491) (lf 1099005860212703252) (lf 113811198697611)) (node (lf 16174686377) (lf 7379508360984463310872) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 8855392020763685584954) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 141303619682354) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759301653) (lf 3195245) (lf 108861986488346) (lf 31337759301653)) (node (lf 34638576115739) (lf 8855274910680699322396) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441748167) (lf 9150666042126304673878) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684412239320891446) (lf 693629111150739464) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52228882915351) (lf 954870333587488792) (lf 13288128562) (lf 52228882915351)) (node (lf 1548465) (lf 9298239963929923944478) (lf 1548465) (lf 1548465)) (node (lf 120410684874907) (lf 9529729038) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 127552744914956) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 24740957921293) (lf 3227927) (lf 10066509844) (lf 24740957921293)) (node (lf 15637749897) (lf 5756068777307456864272) (lf 1108000964973789266) (lf 15637749897)) (node (lf 100344827939109294114947084) (lf 9371765743541136310324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443580645) (lf 141298385125414) (lf 16443580645) (lf 16443580645))) (node (node (lf 97316511015053) (lf 3211591) (lf 7305658333195195957270) (lf 97316511015053)) (node (lf 134153036562613) (lf 9298077831044803428376) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823505580115) (lf 9150503904843137646664) (lf 185823505580115) (lf 185823505580115)) (node (lf 111225898279994892218925104) (lf 945866983227408458) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 32437673615371) (lf 3252619) (lf 1107970178647736346) (lf 32437673615371)) (node (lf 4094074925) (lf 8855419025868775440412) (lf 4094074925) (lf 4094074925)) (node (lf 8191327264458147414166) (lf 17247862817) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 9076491713382424199176) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7010483411371519295630) (lf 1080950779503992862) (lf 137452242026566) (lf 7010483411371519295630)) (node (lf 21743960136) (lf 9298059825442386935848) (lf 21743960136) (lf 21743960136)) (node (lf 6241755165) (lf 1157562552718147598) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 9076707888363561631756) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 9463472261) (lf 3187075) (lf 8559982882616152113166) (lf 9463472261)) (node (lf 15369412777) (lf 1080963973643681827) (lf 16375513196) (lf 15369412777)) (node (lf 7047094345) (lf 9371729710346070769708) (lf 7047094345) (lf 7047094345)) (node (lf 6375989279) (lf 1157516373765963798) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552966797) (lf 3522847) (lf 1071947978161569812) (lf 112711552966797)) (node (lf 105015105872015) (lf 8855220860888101011472) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 8855355989767643299894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621449384) (lf 17248698450) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10182981059645553180693) (lf 3342675) (lf 1107967979624480790) (lf 10182981059645553180693)) (node (lf 1107989974287310998) (lf 6862945485923151052828) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158293) (lf 9298086866831360507980) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407239156768852) (lf 1157555961688080488) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120409073868939) (lf 3473789) (lf 9224470999834437779482) (lf 120409073868939)) (node (lf 4228309039) (lf 7896026205547059920926) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 1157562552315494408) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 7748542312855034740744) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 127552879132686) (lf 92919001391241)) (node (lf 1324087980348203042) (lf 963882483530252364) (lf 111057922768946) (lf 1324087980348203042)) (node (lf 1663051) (lf 9371864818334892130348) (lf 1663051) (lf 1663051)) (node (lf 761937) (lf 1098966829831716886) (lf 761937) (lf 761937))) (node (node (lf 43433863536651) (lf 3162419) (lf 127550328553492) (lf 43433863536651)) (node (lf 7583703085) (lf 7379400274593406222360) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 9298059835337991585850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 17248993398) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 3162467) (lf 9076870023447705403414) (lf 118209782161559)) (node (lf 12416639129) (lf 9371756723147742019612) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 9371927887421373104206) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513076) (lf 1126035157578367094) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663781805736230924) (lf 810727101253836816) (lf 9002902911963730853926) (lf 85837127663781805736230924)) (node (lf 9371806279240076607646) (lf 9371864810638310735902) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 104576584825608357357961242) (lf 1157559254048997388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 84671790792716) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9814001127880497659915) (lf 3440913) (lf 9002920913168100835342) (lf 9814001127880497659915)) (node (lf 11879653543) (lf 981902379597906006) (lf 9003056051943247773766) (lf 11879653543)) (node (lf 8634058124478226456770) (lf 9298077843139431333934) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1777825) (lf 1157559254988521498) (lf 1777825) (lf 1777825))) (node (node (lf 927837190414786698) (lf 3440961) (lf 1108019656671526932) (lf 927837190414786698)) (node (lf 1378133375302656034) (lf 8855256894083166552088) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448521) (lf 9371909862027747311674) (lf 14027448521) (lf 14027448521)) (node (lf 131407411798191) (lf 1157536168196784198) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 101715094462601) (lf 3285391) (lf 10335649818) (lf 101715094462601)) (node (lf 11585104751533025091610) (lf 7527172387765978988572) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 119311441649815) (lf 9150666044325327929434) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672183) (lf 1044909887320129544) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 34636696838159) (lf 878288799225069596) (lf 884786) (lf 34636696838159)) (node (lf 1515681) (lf 8855256902879259574312) (lf 1515681) (lf 1515681)) (node (lf 8191345281055680184474) (lf 909815644944941070) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 135249326424076) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 9887652997286160605194) (lf 3408153) (lf 1044917583901540372) (lf 9887652997286160605194)) (node (lf 11068532865974057410572) (lf 7600743184681767469072) (lf 9224480053213180903534) (lf 11068532865974057410572)) (node (lf 990906280989769868) (lf 8855337974269622157364) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528037642313) (lf 1125991177113255974) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697043081) (lf 3342663) (lf 10066739222) (lf 114908697043081)) (node (lf 34638307680295) (lf 6198817663272125448220) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211795902611) (lf 9150512912042392404040) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804368) (lf 141300801044554) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10404224882845128286218) (lf 3408249) (lf 891797395863027738) (lf 10404224882845128286218)) (node (lf 8389107757) (lf 9372026939125384740892) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 141296371138568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 111059801817096) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843072142) (lf 1080956277062172707) (lf 130855440597066) (lf 8191210140627843072142)) (node (lf 1468220762757857351) (lf 9298077839840896450600) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353243) (lf 270356) (lf 16980353243) (lf 16980353243)) (node (lf 140204310388959) (lf 693632409685622798) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 22541666230281) (lf 3252619) (lf 747675606824828942) (lf 22541666230281)) (node (lf 15369347205) (lf 954870335869190202) (lf 135255903092846) (lf 15369347205)) (node (lf 128107132035271) (lf 8043618180232095678508) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587355) (lf 88520752775190) (lf 17114587355) (lf 17114587355))) (node (node (lf 7527046286980976582794) (lf 3309863) (lf 13288128532) (lf 7527046286980976582794)) (node (lf 855780697969049742) (lf 8043618164838932889616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967751) (lf 9371873831031705026614) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 884769) (lf 16846282987) (lf 16846282987))) (node (node (lf 30238650343447) (lf 3539287) (lf 8781559988681230073878) (lf 30238650343447)) (node (lf 1515577) (lf 7527046286976412385308) (lf 1515577) (lf 1515577)) (node (lf 6241820693) (lf 8855401037858544992332) (lf 6241820693) (lf 6241820693)) (node (lf 139104664576213) (lf 141303216980076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8043618172539944263818) (lf 3383707) (lf 115459861659686) (lf 8043618172539944263818)) (node (lf 8523341871) (lf 7896044219945569435678) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 725162012774154252) (lf 1794139) (lf 1794139)) (node (lf 1702428837122097210) (lf 9076842994153359736840) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 756688309946753156) (lf 3326217) (lf 135249460641806) (lf 756688309946753156)) (node (lf 12215189671) (lf 1135019264605519907) (lf 1071972167417741362) (lf 12215189671)) (node (lf 1486237360290627659) (lf 9298140892434703007788) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 106390194915959185433296928) (lf 10335035418) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9961593105863934074890) (lf 3326259) (lf 137447141163028) (lf 9961593105863934074890)) (node (lf 11879702701) (lf 7379409281792660979736) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 9150503897146556252218) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 17249026170) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782210711) (lf 3309923) (lf 7453232287984164061210) (lf 118209782210711)) (node (lf 16711622837) (lf 8043600157037493141532) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 9372081009808703979598) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040562678857908) (lf 630578717978099720) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 846764701413228684) (lf 927820693310300176) (lf 9002920926362240368678) (lf 846764701413228684)) (node (lf 466993) (lf 9371873817837565493278) (lf 466993) (lf 466993)) (node (lf 121510733439131) (lf 141296773791758) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 9002704739286475030540) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10403045515) (lf 3178773) (lf 8781596013080202592270) (lf 10403045515)) (node (lf 97318121824393) (lf 1135026961187029027) (lf 8781695125257353756746) (lf 97318121824393)) (node (lf 8634058124478159274122) (lf 9371927869829187059758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2900002) (lf 1157562553523453978) (lf 2900002) (lf 2900002))) (node (node (lf 9346855575561) (lf 3547567) (lf 693636809342795798) (lf 9346855575561)) (node (lf 33538661834773) (lf 7822257240352062128152) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948557) (lf 9371927876426256826426) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913600174) (lf 1157552660871446598) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7969822190145161576584) (lf 3441009) (lf 137449289236506) (lf 7969822190145161576584)) (node (lf 1126004373065261210) (lf 8043699236229295472668) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631447) (lf 9298276037806919712880) (lf 122609976631447) (lf 122609976631447)) (node (lf 135805995245751) (lf 82472499068936) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572614550798358) (lf 1134992876326117404) (lf 16778215474) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 8855274917277769089064) (lf 2105505) (lf 2105505)) (node (lf 9224371956382669815962) (lf 88520216379406) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69827243728959) (lf 1044912086343630860) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 95117487743115) (lf 3522841) (lf 1125982378402168852) (lf 95117487743115)) (node (lf 103365905588364) (lf 8043483056850111528976) (lf 103365905588364) (lf 103365905588364)) (node (lf 120960239378572) (lf 9371864822732938641460) (lf 120960239378572) (lf 120960239378572)) (node (lf 1621361844068098120) (lf 2105394) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7674638256168252850312) (lf 3195211) (lf 127553416003606) (lf 7674638256168252850312)) (node (lf 65424633258007) (lf 6715326497336932417564) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605092909203) (lf 9298113886230101524552) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011328954544) (lf 1107996569813041226) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 87421711769747) (lf 3506553) (lf 9002920919765170602010) (lf 87421711769747)) (node (lf 12685107357) (lf 7527046288075924013086) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 88519813251080) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554745) (lf 130851011411976) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270361) (lf 963864884028997667) (lf 127557442535506) (lf 270361)) (node (lf 179226167328839) (lf 9150539916047970631720) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832803997) (lf 10804936724) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 909805195020632078) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 1138821) (lf 1056889) (lf 6124994650483552600078) (lf 1138821)) (node (lf 1319057) (lf 927848737299611694) (lf 137453047332946) (lf 1319057)) (node (lf 117661570228418) (lf 9150566937645734903848) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087631) (lf 17247862804) (lf 6376087631) (lf 6376087631))) (node (node (lf 112709673787525) (lf 3375389) (lf 945840589646282772) (lf 112709673787525)) (node (lf 61026049777679) (lf 7379409277394614468624) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 9372080995515052818484) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835899561) (lf 13556596769) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 115459056910483) (lf 3391821) (lf 137449020801046) (lf 115459056910483)) (node (lf 135802102669479) (lf 7822131141761518780444) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206032956583854226) (lf 9371927884122838220872) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 115459526328402) (lf 16577880275) (lf 16577880275))) (node (node (lf 102814874558603) (lf 3244411) (lf 1044919783193903130) (lf 102814874558603)) (node (lf 12684992669) (lf 7600842271570151194654) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 945830697196208136) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 909801896485994504) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1188989886728896521) (lf 3326211) (lf 8781397854696597929998) (lf 1188989886728896521)) (node (lf 125356406538372) (lf 963880277192015907) (lf 909835981346619442) (lf 125356406538372)) (node (lf 128107132035209) (lf 7600977387255553949740) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114587343) (lf 1157540563022135318) (lf 17114587343) (lf 17114587343))) (node (node (lf 25839664226315) (lf 3522857) (lf 15972810772) (lf 25839664226315)) (node (lf 1071961176664227982) (lf 9371864802941729341456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 9298276005921082507318) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 17248927854) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047977422454807) (lf 3375457) (lf 945838392368316438) (lf 1252047977422454807)) (node (lf 3825639449) (lf 6862972507520915324956) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716114) (lf 9150666036628746534988) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104933028021) (lf 141304022384748) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537051025429) (lf 3539327) (lf 135251071254566) (lf 33537051025429)) (node (lf 17114325179) (lf 9371783745845017919518) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 1157533965281181708) (lf 52232909840411) (lf 52232909840411)) (node (lf 138004481663163) (lf 693631310173995020) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1138699) (lf 3244301) (lf 1071934784022134798) (lf 1138699)) (node (lf 31338833174537) (lf 1135020364117164067) (lf 134148204101682) (lf 31338833174537)) (node (lf 129206509478091) (lf 9371765740242601426990) (lf 129206509478091) (lf 129206509478091)) (node (lf 1826977) (lf 1157536165243994138) (lf 1826977) (lf 1826977))) (node (node (lf 113810124972175) (lf 3506487) (lf 1126010965704917012) (lf 113810124972175)) (node (lf 11879686289) (lf 7527028270378879615000) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 9298086856935755857978) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735787) (lf 127552006717490) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870386419851410) (lf 3309929) (lf 9076545766473557393434) (lf 963870386419851410)) (node (lf 33539064487963) (lf 7822257242551085383708) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426780905495) (lf 8855419057754612645974) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 7305550239107557474312) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 1134986279256350736) (lf 9002956955159259398182) (lf 1302559)) (node (lf 1564833) (lf 9150566932148176764958) (lf 1564833) (lf 1564833)) (node (lf 122610245066907) (lf 1157509776159227918) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672121417788) (lf 108861046964236) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 15944059559947) (lf 3326229) (lf 9224470993237368012814) (lf 15944059559947)) (node (lf 15637815465) (lf 1144046259834699888) (lf 1044950569519480914) (lf 15637815465)) (node (lf 7315529805) (lf 7896026217641687826484) (lf 7315529805) (lf 7315529805)) (node (lf 1925315) (lf 909818394999078950) (lf 1925315) (lf 1925315))) (node (node (lf 82209907429036952849072136) (lf 3293509) (lf 9002704744784033169430) (lf 82209907429036952849072136)) (node (lf 11363716799950966136852) (lf 8855337958876459368472) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1728595) (lf 9372080998813587701818) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 1157560357452955718) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 32437539397643) (lf 3178869) (lf 84669643505690) (lf 32437539397643)) (node (lf 4094124077) (lf 8043735265026314502172) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 10805583892) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371592886) (lf 8559982879317617229832) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 105014032031887) (lf 927828389891694622) (lf 130855172161606) (lf 105014032031887)) (node (lf 5704884297) (lf 7896107275837910876200) (lf 5704884297) (lf 5704884297)) (node (lf 8389369941) (lf 1107974028549603342) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 8560181039900245147660) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1597579) (lf 2105593) (lf 9224047654872394416142) (lf 1597579)) (node (lf 11611218053) (lf 900818886352863267) (lf 135255500439656) (lf 11611218053)) (node (lf 7047028807) (lf 9372080988917983051816) (lf 7047028807) (lf 7047028807)) (node (lf 8523604055) (lf 141304022384660) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049477) (lf 3359007) (lf 11140382740) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 7527046280379342618640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104501263) (lf 9371846809433940754486) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789159081) (lf 14093533217) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3227987) (lf 1044917583901769750) (lf 46732801187861)) (node (lf 135801968320663) (lf 9150296715071022415900) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820755) (lf 9372062992111659581512) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867061) (lf 1157560358258262098) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194820755) (lf 3375485) (lf 1107970178648211482) (lf 120407194820755)) (node (lf 4228341807) (lf 8043591150937750011934) (lf 4228341807) (lf 4228341807)) (node (lf 14564384921) (lf 1157559253780561928) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979483) (lf 1071931485487251464) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 108861181181966) (lf 110510650499205)) (node (lf 10846928735012546469922) (lf 1117002666804314147) (lf 1107994367903711282) (lf 10846928735012546469922)) (node (lf 1044953874296258696) (lf 8855355984270085161004) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 778329) (lf 141297311383574) (lf 778329) (lf 778329))) (node (node (lf 43433863553039) (lf 3359023) (lf 108856349179924) (lf 43433863553039)) (node (lf 7583703087) (lf 9372080975723843518480) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 7600959380553625829434) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600868396) (lf 16509747233) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 100615582834835) (lf 3490145) (lf 9003056025554968707094) (lf 100615582834835)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 134155184283858) (lf 9372062994310682837068) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664461493) (lf 1157560360539963508) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51129237020685) (lf 756683904920084496) (lf 7748524314949199642662) (lf 51129237020685)) (node (lf 12819226783) (lf 8043699237328807100446) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694811) (lf 1157552656979132428) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034554964132026) (lf 1098955282677137420) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1812062219) (lf 3244303) (lf 9224263827654508593166) (lf 1812062219)) (node (lf 10920724719606218145800) (lf 1117009263874179107) (lf 9076707920249398837318) (lf 10920724719606218145800)) (node (lf 129206375243915) (lf 9297996778346138517550) (lf 129206375243915) (lf 129206375243915)) (node (lf 1810593) (lf 141297579819034) (lf 1810593) (lf 1810593))) (node (node (lf 113811198828687) (lf 3350935) (lf 1108013059601661972) (lf 113811198828687)) (node (lf 16174686353) (lf 7527082313574408159256) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 8043744288718243676218) (lf 5436416017) (lf 5436416017)) (node (lf 132507191861423) (lf 141303753916466) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107210772) (lf 3244397) (lf 111061009776666) (lf 84628054252200188107210772)) (node (lf 67624193450035) (lf 9150422815860589019164) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804250415315) (lf 9372026971011221946454) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537855774774) (lf 9126969352) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696870927) (lf 963877532842246168) (lf 13556596786) (lf 34636696870927)) (node (lf 1548449) (lf 9372026940224896368670) (lf 1548449) (lf 1548449)) (node (lf 138003407855771) (lf 10805690382) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 9396125708) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 42333143965709) (lf 3277079) (lf 82466727706644) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 5829855753602429288464) (lf 1071984262045859944) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 8043618184630142189620) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908965) (lf 1071947981584711718) (lf 1908965) (lf 1908965))) (node (node (lf 114908697059469) (lf 3227975) (lf 7748380190965030502422) (lf 114908697059469)) (node (lf 1499191) (lf 9371864807339775852568) (lf 1499191) (lf 1499191)) (node (lf 185823505596499) (lf 9298077857433082495048) (lf 185823505596499) (lf 185823505596499)) (node (lf 132507192074449) (lf 1044946175029739594) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50029859659787) (lf 3277175) (lf 1125984577425653786) (lf 50029859659787)) (node (lf 4094074909) (lf 9150566931048665137180) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571222) (lf 141303619682337) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393817) (lf 91268592222216) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8191075032088930599054) (lf 918826688060915747) (lf 115462277578826) (lf 8191075032088930599054)) (node (lf 21743960140) (lf 9371846801737359360040) (lf 21743960140) (lf 21743960140)) (node (lf 8389369885) (lf 88521021014036) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 9002956940865608237068) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1122437) (lf 3195139) (lf 693632415188598798) (lf 1122437)) (node (lf 15369314437) (lf 1144014369366392867) (lf 16509747308) (lf 15369314437)) (node (lf 7047159881) (lf 7527091331768779194412) (lf 7047159881) (lf 7047159881)) (node (lf 8523603999) (lf 10066599958) (lf 8523603999) (lf 8523603999))) (node (node (lf 6346382602072256233604) (lf 3162407) (lf 1098969576328445972) (lf 6346382602072256233604)) (node (lf 131404458746023) (lf 7600878292670588829712) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300615) (lf 9298077847537477845046) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080992018976014504) (lf 15570108449) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1243039680132481045) (lf 3391829) (lf 891795196839772182) (lf 1243039680132481045)) (node (lf 1107986675685179542) (lf 8043537106642709839900) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7852466261) (lf 8855392030659290234956) (lf 7852466261) (lf 7852466261)) (node (lf 1675407239156768820) (lf 1157559260223012968) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 6862900449933387776138) (lf 3506557) (lf 11140481062) (lf 6862900449933387776138)) (node (lf 4228309023) (lf 8043600158137004769310) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 725157614727577612) (lf 16711885001) (lf 16711885001)) (node (lf 1702429936701104218) (lf 8560199052099731406856) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 110511187435657) (lf 3178761) (lf 9530343438) (lf 110511187435657)) (node (lf 100617059377319) (lf 981896874993221667) (lf 1098989367538040882) (lf 100617059377319)) (node (lf 43435877294091) (lf 9371873825534146887724) (lf 43435877294091) (lf 43435877294091)) (node (lf 729169) (lf 1157559254720086038) (lf 729169) (lf 729169))) (node (node (lf 43433863667727) (lf 3195187) (lf 7248166932) (lf 43433863667727)) (node (lf 3288670225) (lf 7526974227183351070744) (lf 3288670225) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 9371846811632964010042) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826572574799) (lf 16778215457) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488019) (lf 3195235) (lf 9224443976037650251798) (lf 100615985488019)) (node (lf 16711622839) (lf 6863008536317934354460) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 9150666037728258162766) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618382004) (lf 1157562559697469558) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 103914386186381) (lf 900799095143424016) (lf 9076689888258703278118) (lf 103914386186381)) (node (lf 516153) (lf 7896134291938117009438) (lf 516153) (lf 516153)) (node (lf 104576584825608357357895706) (lf 1107974028415385612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 693631311784656908) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9597722763) (lf 3457297) (lf 9076707889463073259534) (lf 9597722763)) (node (lf 12416524455) (lf 1080981565829988387) (lf 9224471024023693590598) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 9298086850338686091310) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105553) (lf 1107974029354909722) (lf 2105553) (lf 2105553))) (node (node (lf 927837191354318991) (lf 3473729) (lf 1126035154961088532) (lf 927837191354318991)) (node (lf 1378133375436873762) (lf 9150404799263056248856) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948559) (lf 8855419042361449857082) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 945864784204152902) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 828750302635278472) (lf 3309935) (lf 130852219371546) (lf 828750302635278472)) (node (lf 104466222637210) (lf 8043681221830785957916) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415255) (lf 9298239996915272777818) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775308983) (lf 1071931485487005704) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882882575) (lf 878304192388087836) (lf 15972810802) (lf 52228882882575)) (node (lf 2105529) (lf 9371765736944066543656) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675162) (lf 945844441963970574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 137448349712396) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9887797112474236461066) (lf 3424537) (lf 82470620020756) (lf 9887797112474236461066)) (node (lf 11068532865974057410572) (lf 5829873768000938803216) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114362968260748) (lf 7822338320538517733428) (lf 114362968260748) (lf 114362968260748)) (node (lf 66528037642281) (lf 409633) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6493974569610265067656) (lf 3490121) (lf 108861718052886) (lf 6493974569610265067656)) (node (lf 34638307680279) (lf 6346391615862070296604) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410819158163) (lf 9371873840927309676616) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731804336) (lf 1071967772794011722) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10404368998033204142090) (lf 3424633) (lf 7748542322750639390746) (lf 10404368998033204142090)) (node (lf 8389107741) (lf 9372080982320913285148) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 9127075848) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955257345633878072) (lf 115457848393736) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1318945) (lf 900814488306286627) (lf 134153975529546) (lf 1318945)) (node (lf 1468220762757857351) (lf 9371864816135868874792) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 1318932) (lf 14832853149) (lf 14832853149)) (node (lf 140204310388927) (lf 747675606019375118) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 40133852274697) (lf 3260675) (lf 7305658328797149446158) (lf 40133852274697)) (node (lf 15369412741) (lf 981891933633462330) (lf 137454926381166) (lf 15369412741)) (node (lf 114912455614601) (lf 8855274919476792344620) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967070879) (lf 141297310908438) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046286980775231620) (lf 3326247) (lf 13556596756) (lf 7527046286980775231620)) (node (lf 1071961176731410598) (lf 9371783738148436525072) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 9371900852629469298742) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 1319020) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836387863) (lf 3359067) (lf 9002920917566147346454) (lf 47830836387863)) (node (lf 3825655861) (lf 8043555121041219354652) (lf 3825655861) (lf 3825655861)) (node (lf 7852433429) (lf 9298122895628379537484) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576181) (lf 141303619682412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8043618171440365453450) (lf 3408255) (lf 127554489745446) (lf 8043618171440365453450)) (node (lf 8523341855) (lf 8043618172535514284062) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978131) (lf 1157509776025010188) (lf 67626206978131) (lf 67626206978131)) (node (lf 1702429936633724986) (lf 9224416946743304585224) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 900803498022609028) (lf 3358987) (lf 137448483930126) (lf 900803498022609028)) (node (lf 12215238823) (lf 1144026468625399884) (lf 1098993765584617522) (lf 12215238823)) (node (lf 1486230763086635018) (lf 9371927868729675431980) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1827037) (lf 10805788698) (lf 1827037) (lf 1827037))) (node (node (lf 9961593105864873607183) (lf 3391797) (lf 909835981346619412) (lf 9961593105864873607183)) (node (lf 11879702697) (lf 7600770210677578252312) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 9298077849736501100602) (lf 1712209) (lf 1712209)) (node (lf 1648386740367253582) (lf 108862456250418) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 819742003801809042) (lf 3342691) (lf 7748380193164053757978) (lf 819742003801809042)) (node (lf 12416524441) (lf 9371765730346996776988) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 9298239993616737894484) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 7453115184498247565320) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 954842291477176336) (lf 9076707902657212792870) (lf 990879889489084556)) (node (lf 96718788214909369626001440) (lf 8043735266125826129950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 725162012908371982) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 9076491715581447454732) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13624270987) (lf 3195157) (lf 1044913186124136462) (lf 13624270987)) (node (lf 128104984289447) (lf 1117024657037197347) (lf 9003056054142271029322) (lf 128104984289447)) (node (lf 1679437) (lf 9298239972726016966702) (lf 1679437) (lf 1679437)) (node (lf 1925349) (lf 11140382753) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398537) (lf 3178821) (lf 7453178242589612261398) (lf 44533509398537)) (node (lf 64325524299827) (lf 8043618169236979400728) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 9150666026733141884986) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788145326) (lf 108862456561734) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 972878685320454280) (lf 3457393) (lf 891797393312727066) (lf 972878685320454280)) (node (lf 137451571470490) (lf 8855355975473992138780) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804116164807) (lf 9372063014101892137072) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 7305586267904576503816) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798350) (lf 783713199668355102) (lf 111063962566726) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 9150422822457658785832) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 1071945231530573838) (lf 6241869909) (lf 6241869909)) (node (lf 69827243663455) (lf 76973062111244) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 112709673787531) (lf 3195163) (lf 747682203089190932) (lf 112709673787531)) (node (lf 1433647) (lf 9371648630159615164432) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8855392017465150701620) (lf 1695823) (lf 1695823)) (node (lf 1621361844068098088) (lf 13288128545) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7674638256168252833928) (lf 3244363) (lf 10067214358) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 6862900449926877265948) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361344659) (lf 8855401035659521736776) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896691) (lf 1157560357721391178) (lf 16577896691) (lf 16577896691))) (node (node (lf 102815008792731) (lf 3539321) (lf 8560235090792355086362) (lf 102815008792731)) (node (lf 16980091067) (lf 8043555122140730982430) (lf 16980091067) (lf 16980091067)) (node (lf 8120901717) (lf 891801246032773128) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456441) (lf 134149546344456) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270353) (lf 1080958476085461027) (lf 14093746258) (lf 270353)) (node (lf 118211393167559) (lf 9298113868637915480104) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353229) (lf 111061479538708) (lf 16980353229) (lf 16980353229)) (node (lf 9445881518900173848766) (lf 1044913185855012878) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 1204357) (lf 1056881) (lf 82472901722126) (lf 1204357)) (node (lf 319523) (lf 954870335063883822) (lf 15570141288) (lf 319523)) (node (lf 1646665) (lf 9298239969427482083368) (lf 1646665) (lf 1646665)) (node (lf 8523604059) (lf 130852689133588) (lf 8523604059) (lf 8523604059))) (node (node (lf 95118293082253) (lf 3391773) (lf 1044919782924828692) (lf 95118293082253)) (node (lf 61027123585039) (lf 7526983229984559317008) (lf 61027123585039) (lf 61027123585039)) (node (lf 61029271330891) (lf 8043618185729653817398) (lf 61029271330891) (lf 61029271330891)) (node (lf 128108474212521) (lf 13557309514) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004497941) (lf 3359055) (lf 891795194289471510) (lf 29139004497941)) (node (lf 105015642742935) (lf 7895918118056491204636) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929206034056095482002) (lf 9298239987019668127816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 141301337915474) (lf 16846315731) (lf 16846315731))) (node (node (lf 120407060603019) (lf 3277179) (lf 8781695098869074690074) (lf 120407060603019)) (node (lf 16980091053) (lf 8043564129339985739806) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 1044923633363648520) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302006923448) (lf 945830694041829384) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1188989886728962057) (lf 3350935) (lf 9002758783581515202574) (lf 1188989886728962057)) (node (lf 125356406571140) (lf 963880284506996808) (lf 945864778902454322) (lf 125356406571140)) (node (lf 1044953874766045382) (lf 7822338316140471222316) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 14966972575) (lf 1044923634303172630) (lf 14966972575) (lf 14966972575))) (node (node (lf 43431850270731) (lf 3375405) (lf 16375513108) (lf 43431850270731)) (node (lf 3288719405) (lf 7822347307946563190800) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 9372062982216054931510) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722466349) (lf 16375513121) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1252047979033067543) (lf 3408225) (lf 8781596017478249103382) (lf 1252047979033067543)) (node (lf 8120639541) (lf 8043564128240474112028) (lf 8120639541) (lf 8120639541)) (node (lf 120960776315090) (lf 9298239989218691383372) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905641205973) (lf 1157559260625666158) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 51129237069845) (lf 684626310546522128) (lf 137450094542886) (lf 51129237069845)) (node (lf 12819292335) (lf 7527172388865490616350) (lf 12819292335) (lf 12819292335)) (node (lf 67626341195803) (lf 909815644810723340) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501134042) (lf 9395404812) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 1006739467) (lf 3326221) (lf 7748524301755060109326) (lf 1006739467)) (node (lf 57727112241161) (lf 963886881576763476) (lf 8560199086184591867974) (lf 57727112241161)) (node (lf 113813212455051) (lf 7600896323561772761134) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810649) (lf 945844442769276954) (lf 1810649) (lf 1810649))) (node (node (lf 113811198713999) (lf 3522871) (lf 115455969345556) (lf 113811198713999)) (node (lf 16174686381) (lf 7527046284777389129752) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 9371873833230728282170) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 141302814277682) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1253401) (lf 3342697) (lf 9224119719063502241818) (lf 1253401)) (node (lf 67624059232307) (lf 7896044218846057807900) (lf 67624059232307) (lf 67624059232307)) (node (lf 103366625961301253300994070) (lf 9298140915524447191126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1684415537923154006) (lf 8559928836122088685576) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 17044242358287) (lf 756688302966595608) (lf 9076743931454231822374) (lf 17044242358287)) (node (lf 2105535) (lf 9298140884738121613342) (lf 2105535) (lf 2105535)) (node (lf 138003676356811) (lf 747686058359308302) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792886373586534460) (lf 111060070252556) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 42332338626571) (lf 3162391) (lf 693636807732150292) (lf 42332338626571)) (node (lf 12416524425) (lf 1135043453861691427) (lf 8781695129655400267858) (lf 12416524425)) (node (lf 7315628109) (lf 8855256909476329340980) (lf 7315628109) (lf 7315628109)) (node (lf 1990851) (lf 945847192018108454) (lf 1990851) (lf 1990851))) (node (node (lf 82209907429036952849055752) (lf 3342661) (lf 9076491721079005593622) (lf 82209907429036952849055752)) (node (lf 16443187381) (lf 7822338305145354944536) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157846528083) (lf 7600977402648716738632) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279995991998988336) (lf 1126008769299300422) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50029725442059) (lf 3277173) (lf 1071941381091901466) (lf 50029725442059)) (node (lf 4094124061) (lf 9371900838335818137628) (lf 4094124061) (lf 4094124061)) (node (lf 135804116066455) (lf 1319041) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280234678) (lf 693629116653715464) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 105014031999119) (lf 963877533244899358) (lf 134153707094086) (lf 105014031999119)) (node (lf 178126521466952) (lf 8043681228427855724584) (lf 178126521466952) (lf 178126521466952)) (node (lf 6241820701) (lf 1157560353694859278) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 9002902897670079692812) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597587) (lf 2105585) (lf 6125012664882062114830) (lf 1597587)) (node (lf 15369347241) (lf 1080962874132037667) (lf 137454523727976) (lf 15369347241)) (node (lf 4899528713) (lf 8855220876281263800364) (lf 4899528713) (lf 4899528713)) (node (lf 6376054815) (lf 1157509776696098838) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093893) (lf 3473695) (lf 909818389160312852) (lf 112710479093893)) (node (lf 97318524477583) (lf 9371720687753653223440) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 7822338321638029361206) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835670185) (lf 14094180434) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1243022086335823893) (lf 3277139) (lf 82470620250134) (lf 1243022086335823893)) (node (lf 855785096552431766) (lf 9297870667660967264284) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 7852433491) (lf 9372081006510169096264) (lf 7852433491) (lf 7852433491)) (node (lf 66528305913909) (lf 1157562557281550418) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073901723) (lf 3391869) (lf 9003083049351756234778) (lf 120409073901723)) (node (lf 4228341791) (lf 6863008537417445982238) (lf 4228341791) (lf 4228341791)) (node (lf 14564368585) (lf 1107974028146950152) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979451) (lf 1098953083654127624) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 111060204470286) (lf 110511187370117)) (node (lf 1324083581899038754) (lf 1135017065582231587) (lf 945866977925742642) (lf 1324083581899038754)) (node (lf 8560262142083443769480) (lf 9150503889449974857772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 778321) (lf 1071945232067444758) (lf 778321) (lf 778321))) (node (node (lf 25840603750411) (lf 3457327) (lf 111055640870932) (lf 25840603750411)) (node (lf 3288703017) (lf 5829873772398985314328) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491791) (lf 8043681238323460374586) (lf 131406606491791) (lf 131406606491791)) (node (lf 1639371844329504812) (lf 16510099574) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118207768879251) (lf 3514795) (lf 9076843001849941131286) (lf 118207768879251)) (node (lf 12416639157) (lf 7822230220953321111580) (lf 12416639157) (lf 12416639157)) (node (lf 134155184308437) (lf 9372081008709192351820) (lf 134155184308437) (lf 134155184308437)) (node (lf 139104664330421) (lf 1126034058066739316) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280084) (lf 774698303698001936) (lf 891803992932794406) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 8855355976573503766558) (lf 17114325167) (lf 17114325167)) (node (lf 67626072629275) (lf 141296640294924) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 82472767504396) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 5033287691) (lf 3375377) (lf 7748542316153569624078) (lf 5033287691)) (node (lf 89464347826477860678582280) (lf 1117009268907638868) (lf 9224281872839343685702) (lf 89464347826477860678582280)) (node (lf 129207314800843) (lf 9371783754641110941742) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777873) (lf 1071945232335880218) (lf 1777873) (lf 1777873))) (node (node (lf 783713206245908618) (lf 3375425) (lf 1126027458379579412) (lf 783713206245908618)) (node (lf 32439284441139) (lf 7822230218754297856024) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 8855401027962940342330) (lf 7583965201) (lf 7583965201)) (node (lf 140203773485263) (lf 141304022384690) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252200188107210760) (lf 3211631) (lf 115459056353306) (lf 84628054252200188107210760)) (node (lf 67624193450011) (lf 9297996768450533867548) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748119) (lf 9298276023513268551766) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538391) (lf 74770146295816) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 52228882915343) (lf 1080947480969109528) (lf 14093533234) (lf 52228882915343)) (node (lf 2105533) (lf 9372080983420424912926) (lf 2105533) (lf 2105533)) (node (lf 138003407790235) (lf 17248141326) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975676) (lf 130851279847436) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 42334217707533) (lf 3293463) (lf 909809593067159572) (lf 42334217707533)) (node (lf 1417261) (lf 6715299469142098378768) (lf 1099009158747635820) (lf 1417261)) (node (lf 121509793849485) (lf 8855274923874838855732) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007269) (lf 1157559255793827878) (lf 2007269) (lf 2007269))) (node (node (lf 114908697059465) (lf 3260743) (lf 8781397859094644441110) (lf 114908697059465)) (node (lf 31339772796951) (lf 9372026936926361485336) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410953392339) (lf 9371864833728054919240) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074417) (lf 1157552661139882058) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738740763) (lf 3309943) (lf 7453376403172240179226) (lf 50031738740763)) (node (lf 8389107765) (lf 9298140883638609985564) (lf 8389107765) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 137449759055994) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440393785) (lf 9127215112) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140627843104918) (lf 954855485616750627) (lf 127556905664586) (lf 8191210140627843104918)) (node (lf 1630279) (lf 7822338313941447966760) (lf 1630279) (lf 1630279)) (node (lf 14832853205) (lf 91270269943828) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889919) (lf 9076743917160580661260) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1155205) (lf 3219847) (lf 9224065669270903930894) (lf 1155205)) (node (lf 12148121733) (lf 1144021519950659638) (lf 16778215532) (lf 12148121733)) (node (lf 7047028745) (lf 9371765739143089799212) (lf 7047028745) (lf 7047028745)) (node (lf 14967070935) (lf 10805755926) (lf 14967070935) (lf 14967070935))) (node (node (lf 7526974222789667537028) (lf 3211559) (lf 1125991174495322132) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 7896026197850478526480) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 9371864823832450269238) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117020815994978472) (lf 15570575464) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1243039680132513813) (lf 3359063) (lf 7748542320551616135190) (lf 1243039680132513813)) (node (lf 9076653869361651826838) (lf 6862963500321660567580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385237) (lf 9150539935839179931724) (lf 5973385237) (lf 5973385237)) (node (lf 1675405039931916340) (lf 1126027460996972648) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8043492070650799079562) (lf 3539325) (lf 108862791794726) (lf 8043492070650799079562)) (node (lf 8523341879) (lf 9371765731446508404766) (lf 8523341879) (lf 8523341879)) (node (lf 14564270233) (lf 1157503178955145228) (lf 14564270233) (lf 14564270233)) (node (lf 1702429936701104186) (lf 8781596009781667708936) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 110512261177481) (lf 3211529) (lf 130851414065166) (lf 110512261177481)) (node (lf 100067236446375) (lf 1080976068271767587) (lf 1044950569250865202) (lf 100067236446375)) (node (lf 50032947060747) (lf 9371900847131911159852) (lf 50032947060747) (lf 50032947060747)) (node (lf 1056857) (lf 1157560354231730198) (lf 1056857) (lf 1056857))) (node (node (lf 9961448981879765196810) (lf 3277107) (lf 130849266090004) (lf 9961448981879765196810)) (node (lf 7583703081) (lf 8043483061248158040088) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 8043699252721969889338) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 16778535034) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532435) (lf 3228003) (lf 91269800181786) (lf 118208171532435)) (node (lf 12416622761) (lf 7527091322972686172188) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 9298239990318203011150) (lf 52232641470535) (lf 52232641470535)) (node (lf 9150688575524852891828) (lf 5239505895649074839560) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 121506572230797) (lf 900827137522073616) (lf 7748542329347709157414) (lf 121506572230797)) (node (lf 516145) (lf 8043708244528061857822) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 1157562552583929868) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084797) (lf 7305604284502109274124) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 10403029131) (lf 3490065) (lf 8560235084195285319694) (lf 10403029131)) (node (lf 11342766217) (lf 1117010363385823267) (lf 8560235117180634153034) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 8855419035764380090414) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1712289) (lf 1107970179386490906) (lf 1712289) (lf 1712289))) (node (node (lf 927837191354310794) (lf 3506497) (lf 6125012669280108625942) (lf 927837191354310794)) (node (lf 1482805) (lf 9371765728147973521432) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 9150566947541339553850) (lf 14027448465) (lf 14027448465)) (node (lf 1144046262788374734) (lf 1157540566243360838) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 972865490711134344) (lf 3375473) (lf 134150754304026) (lf 972865490711134344)) (node (lf 137451705696443) (lf 7822338307344378200092) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976631495) (lf 9372026973210245202010) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421719) (lf 1107960283042840584) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 52231030431767) (lf 981891931620196380) (lf 16375513138) (lf 52231030431767)) (node (lf 1450145) (lf 7379535391378320605224) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029609626) (lf 1044923633766301710) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243729007) (lf 891789696731332620) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9887797121270329483274) (lf 3473689) (lf 1071939182068416532) (lf 9887797121270329483274)) (node (lf 11879686285) (lf 6862891436130552741904) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989769868) (lf 8855355988668131672116) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129453998121) (lf 1318962) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674566190327676371080) (lf 3539273) (lf 111060741341206) (lf 7674566190327676371080)) (node (lf 30239992635415) (lf 6420178592157042720796) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605361377491) (lf 8855392028460266979400) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731607728) (lf 1157555959674814538) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10404369013426366930954) (lf 3449251) (lf 8560199061995336056858) (lf 10404369013426366930954)) (node (lf 12685107381) (lf 8043537107742221467678) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 10805641224) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554793) (lf 127552476479496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270367) (lf 927836086473162787) (lf 135253487173706) (lf 270367)) (node (lf 179225630408775) (lf 8855364989270316662824) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832804045) (lf 1056788) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 9529622542) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 40134926082057) (lf 3285391) (lf 7453232281387094294542) (lf 40134926082057)) (node (lf 98967590600836) (lf 1135009369000722467) (lf 135256305746036) (lf 98967590600836)) (node (lf 128107668906183) (lf 9297996777246626889772) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967038159) (lf 1157533965952270358) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980976582788) (lf 3424553) (lf 14093533204) (lf 7527046286980976582788)) (node (lf 1071953480082833550) (lf 7527172381168909221904) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405666967695) (lf 9371909859828724056118) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250187) (lf 2105452) (lf 16846250187) (lf 16846250187))) (node (node (lf 47832447000599) (lf 3490139) (lf 9076707893861119770646) (lf 47832447000599)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 8855419052257054507084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 135250735710316) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8043618172539877081226) (lf 3441023) (lf 11140956198) (lf 8043618172539877081226)) (node (lf 12819325111) (lf 8855274911780210950174) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978075) (lf 9395511308) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 78074720927756) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 900812294115631236) (lf 3391755) (lf 945833992576712718) (lf 900812294115631236)) (node (lf 1384489) (lf 963883583041880142) (lf 127550597431346) (lf 1384489)) (node (lf 1486237360156401674) (lf 9372026947921477763116) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1827033) (lf 10335821850) (lf 1827033) (lf 1827033))) (node (node (lf 9961593105864873598986) (lf 3424565) (lf 1098987168514752532) (lf 9961593105864873598986)) (node (lf 11879702673) (lf 7822131139562495524888) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 9371864826031473524794) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740367253550) (lf 115459526115378) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 963857191877664914) (lf 3178857) (lf 747682207786909722) (lf 963857191877664914)) (node (lf 16711622825) (lf 7379535384781250838556) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 9372026969911710318676) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 5682236760618164142088) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224602) (lf 963877532305375248) (lf 9224281855247157641254) (lf 990895282853224602)) (node (lf 1564861) (lf 8855392005370522796062) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 1157507577135939598) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 91268860657676) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13624369291) (lf 3227925) (lf 8781695092272004923406) (lf 13624369291)) (node (lf 128105521160359) (lf 1135039055815114787) (lf 9076897073632771997770) (lf 128105521160359)) (node (lf 7315497035) (lf 9372026949020989390894) (lf 7315497035) (lf 7315497035)) (node (lf 1990885) (lf 11141390374) (lf 1990885) (lf 1990885))) (node (node (lf 82208726765350394861289480) (lf 3195205) (lf 8559982887014198624278) (lf 82208726765350394861289480)) (node (lf 64324987412501) (lf 8855274908481676066840) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 9298239979323086733370) (lf 16174948553) (lf 16174948553)) (node (lf 1144045712696787118) (lf 141300532609094) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1269787) (lf 3482023) (lf 909811792090644506) (lf 1269787)) (node (lf 137451705688218) (lf 9298077833243826683932) (lf 137451705688218) (lf 137451705688218)) (node (lf 118211661586583) (lf 9372081028500401651824) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371822294) (lf 84671522357256) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 86441664369572614550765582) (lf 900806791724818462) (lf 115462009143366) (lf 86441664369572614550765582)) (node (lf 1630403) (lf 7527172394363048755240) (lf 1630403) (lf 1630403)) (node (lf 6241869901) (lf 1157555955648282638) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663423) (lf 1098955282677383180) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 95118293049483) (lf 3244315) (lf 10334978068) (lf 95118293049483)) (node (lf 61026184060967) (lf 6346391609265000529936) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806795) (lf 8855419039062914973748) (lf 61028331806795) (lf 61028331806795)) (node (lf 1621357445551554600) (lf 13288874054) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10403111059) (lf 3260747) (lf 130851950936086) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 7379409283991684235292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206034056162730178) (lf 9150548940839411433544) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 1157562556744679498) (lf 16846332147) (lf 16846332147))) (node (node (lf 120407194837147) (lf 3187075) (lf 945840591391571994) (lf 120407194837147)) (node (lf 12685058221) (lf 9371720695450234617886) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 1157533965012746248) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238745) (lf 135249057988616) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319071) (lf 1135001672419213347) (lf 130855977467986) (lf 1319071)) (node (lf 963883583378350274) (lf 8855401018067335692328) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832738461) (lf 141301337702420) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 78072573493262) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p41201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c654870b0ffe1dd44ba882b10a6203c65186e50d46325c3528c170caa192c9cd847b272b018c0458a9903fa4e52372c809101a329c4078ca3101632a43ff8d8b1e22108c9cd86e512b620ac4ba93a1273e3274385857d0ee94e7e404880d194e362c9d08f1108463b7c2038509273e15e49d3c3f9274b0fac9d1d2a311d14e86195832d17aa00e456b539f9b163c442118809101e328c9cd86e512b620ac4ba880d194e1ffc328864b0eea4e76384852e8dcb20244078ca30ffe195432586430dd61b9426484c3099e1acc64b8c9b153211ec07484b8a7370adc15c8bd5006e2a629ccc65107b60f540ae539182be20244068ca7101e328c4058ca90ffe1954328864b07b60f3c29781bf0e122cf43ba9391034625d435286a31056305c64b885308f6022c54c939785724e5626780e6a7270ae426786eaa7230dd42f687750f8e25cc9c7c991131d4dfe4058809101a329c9bf8ca8a71b4e2454c801b2717057456b53898caa0f6c1ec808b01f9239649188e498d7082c63553878d223c529c2c7010cd14e0e9c18f0a90f720c443d53838a2238229c0c03100214dfe384870b258a3272705ce0b0ed638029bec6731d314dee0b487911cb54de69888972a6ef0fa49bac65b11ba25fc49953738c960f6c1e781c2a6e30f3c1e38c6906b14dbe3838356a6db013c21e536b80b6067a9b4c357033d243e276881d8006243c4a9881ca6cf07840cb52f98caa19440098430912b225441ac97f1069227644e92f907f14d962af8404a6c7040c9b0c05b00214d7e40486250cb12c7e9af836906ca2c7a9afcb1706e62d3a202c3df08094d7626c8428a67f190c404933ea6b70f1c32181f0a6b306140c08010a6af015c04c5355840206fa9a9c8010bba1e4c9a8c63b0fce2664492534f8402060c0df534d87c615aa9a5c2bb04f5066e2c785288333066c00581988df7203c26f86faa693203c37d534791a20ef29a2c6e30d812ea628085030e0e175a5c1cba9015a02ac5c14ba9975202a46285335a66a0ef29a1c6fd0ec14d061ef8010a67f12cc25c869d0db14cf63508668a59320c44984869a59221a299dc82b12e94ce631d88871322249a48ac991122924b6417892d0c754cde31f84b2a66b233c4ccc99b13314cce4c18868a6630b941de88bd13222342997c5950f0d4cb60bc890d10ff25ac43f532b8c8e10c2994c4e502094c9e3478788917f1a7c238488983660b944448977117d4c96381866882ab080c0aa41eb83fe07aa6f8c58f09b210c26f7cdef1be20f72991ce7b1cee0f72730ce5f1cc20f72990c39f06a94c7e6fa8df907b94c762fb852e82b7080c2cb815aa63723f4486531991da4c5e4b5884ca62b1fb43b348c993362322989c69b0cd10ffe1ef83fe8fd720043f553119322221a987c8070dd20ef44ae895f11a925664c88958a61b25ac4c2530b8cde19a2984c00d0809245e4cd8916a60f266c483494992fe2522982c897045d24d649a865aa6072264436c95310d9314e407880b101234ec35b8d36981f202c6078c52a6030a146e752ff87b20f1c34e829c97bb1954325801117b7004c23d4bd7901e20345ee8bd70ce62f6a652c705194923c649188f0a5fb206443f4d4b901e20346a54827904e227297dc89d07f64be641388f2902f205c47583fa90fb071c0bc80bf10fa212e4c1884aa5ef157c0a2528f890a4a7a45bc207251d207e45b881f25eb20740014d4b8cee19e46a552f38d364bc640788090dad4bbe1fd92ed89da4a764758983121523f64b588fc98d3202c40483cf078e4a7463483550f594bae02492e987da4b9e46e88131023204400152e591ba25fc45952bd840e4af2971c50f1d5531a66348e7aa5c34a8c484529780924a5a96fc3d5079e0baa42dc97f10b505de02481a302ed08ce1038232a5bb1c3438582d325b74b4427552d99246244249cc9390cb54b5e32d84eb127324e4966c953121d31a696692d70dfe1c0c7498eab25b208a41e383d50622081c2cd8c69103e4aea634c80d101622dc48782d118d213aa44bc65b112e260c49a52d985f23aca96bd29d1016202496552d586aa1ea2969c4ed05aa4b464888923117108ce1428232a59f143c79652cda53a202c404870725974aac3d452c9930622d2963c20705f24ace32d92b305a93296406880907aa0f1c3af87610ac20c3a634c70f0e223292633c10b1c11318e407880b18c6319c3518c68a58b1944325852ea587068c08b52c185a222d440b889704614afe17b8e36a57b0be416a52bb9272196a420c97f10814ae693e88fca56f0b7c95ac65b05a64ace49c92b192a622da40cc96b10314abe07492ad80aa034a94fd2870881303e407880b253e303a955c3cf078e0d52480c92312014aa622f843e903710fc47e881b254f20640015287a50e23f2952c8f9254725fc46e52a1901a20242ae875ea53f203c40586a70d523172946c23318234a3444b4c0f98221a8c607529d8d3e3a2c94e8e409047196c49d882190462084001529d80a24a6e10392998cb624ec4118821040e000a94bc1a300f14a56009866525270154008529187f64a3e475928d902e205640a8002a51724d4944c98311d54a1e40d9285926e196a941c6650cc64a062af8506a4ff1a9c3548d54a4fb25ac49b527b9306225a93cc207046549de10482d0a4eb195432883fd084d) (q (ReplayFast.packedGroup 6 0x31ec10582731865074e40481d900722bb401b8aa5101a34b44058d2f0e1a074a0ecc809101a34b44058d2f07aa0f3c0ec87090e1a0bac63d41d997aa005c031880d101234b44058d2f0caa19441ed83d907aa0b8c55280fb00aa07645b0809d0bda0dd41058c7b064e18ac0838c6a8c5707e444441d98caa0f641ed80fb01422f540318809101634bc4078d290ffe194432583d5079e021c61982b30d4a0dcc6b58d8b04ea229c4558833105a22344c9815d1c0a06fc3e38aed0292057c3158e2d03b207845d942e397aa005c32583db079e0364171820b013e0264172c057037d0b8e404865107b60f5463d8c6b03a720344048d2d064e202c697836f101e34a415c81fd17aa005c51e87ff0c960f6c1ea83cf078e16140e9810716c206fc02b82e5105222f44c782e319460ef4469882b12ea1dc439e9359002232fc07f82cf0626075a651c809101634bc3ff8ca3176605f40bf8cbf1a460d342f087c29947202451e838f26b232fa172c80d101234b4193880b1a5e0dbc4078d29057207f451e87ff11a20ef49ac8011197e05ec1c78bb283a720344048d2d0b0a0c9c4058d2f06de203c69484cf057207f45ea80630ffe190c1ed83c705ca22f4414885110e62344071814d077a028408c81d303e62eca5eac3d9079e09ec404880d1a5a203c6948bd50ce633bc33a8bf51cd62a944058d2f0c960f6c1e78c330d4a36bc0358ca29cd719541ed83d9006e03f2651c1c316c1327e406880f0d252f5665188090cda2034407864b07b60f3c0e18b610d26202464f8c7b1946202c697880f1a5219541ed83d9041608441358c3301fa2f545524d7f8cda203c40682590d25327e651866d101a2024696880b1a5e203c1ea83c705ae1c3464f8f1d0e663b2437e86931e4209646538e6a993f20244058d2f101e34a41ec83cf193d329e18882f903ad328e1e783d91012203c694880b1a5e3c4464fc6a504f630ca64ed37507d924ce499865a993715e43ba4c978cb64ae421e4c8d910e2644439495d905a2572635c15d15d9305e018843097ab068413786a500d6027c6d74b97901e203434980390d212cf61358698966720344048760953335fc2068d888e77040c00847358e76197c39a4a17821604245994a15802e004246ec0130021150e1ec83d504da121e00a801088d71954325847a83af075c962848683af203c40681d70a861c24404880f1946203465381d7191a19cc2c0880b195219543258f110d4a1a8c60b8c9708f6018c045809315322cf450a846a890f202c4048ca9101a329c64e870b101e328c0eb8c8d0ce6195432583e5192e11ec0318a1711ba121c78e4a178c961954404880b1952203c65181d7191a0f9464b847b00c6203465386731e22121e3528c170116024c54c8b3d090e2856195832718d62f5246ec80f101a150e335869083af20244068ca7101e328c4058ca90caa19440eb80190a86325c35188dd193a1c2c78e84310cd61cc43808f070a22381246ec1d70032194432a84291012203c651880b1952150c64b86a30c960f6c1ea8e0502ba149c56b81491c5a04042af81408a87075c00c880f101a1954328864b0a8623742188693120b19ac29748dd9012203c651854317aa075c00c880b195219441ed83d511ba1a949c68c1691bb202c4048ca9101a329c64e870b101e328c2a18bd50cea11747888f1d0cd623722a1c1d70032195432885430ce210c2372c0ff0021150e2a1937f1e3a117478886870dca23762038809142a2034405873b05ae3b2416888b31027204c46e83e88dcb150c788868726fe3c740eb80191012285c32a86510c960f6c1ea935d08e238140ae852715ae1c040a486691c5a11149b2454383ae0064404880f1946202c65486550ca2192c35293ab182e4e2454c847b0862018c0498671167a121c64e8543273a11aa2a1c1d7003220244068ca70ca20f6c1ea8585271511ae405880919520dd42f6880f1946133c15c81fd101a329c3ff83db08d5121e405880919520dd42f6880f1946133c15c81fd101a329c3ff83db0e1615f4235c77512e625d4414882b110e214c49481b101c618ec0af81cf01424d6c5cb41d78caa19443728671086220244078ca3101a329c372867517aa19c44058ca90ffe4e6c9d08039006e2b5c54c81fb0b0a133c0eb8c970bd21a8c9c8806301ce2144429885510ae20a4415882d105e241443a892b12c211ac0a7863b0dce121c64d9275193e1d942a18f20a72320244078ca3101632a43518daf00da4e420ebc809101e328c4068ca70dca19d45ea8037153200e456b93a12736195432581d708f54e469b98b3c97bb017c00841d79012203c65184cf101a329c2c281fb101632a403180e710a2214c42a8829105620b444388a910ea2354495814f03ae2cf40498c1704e71a941b9827283af0464405880919521ffc32183db078e17b41ba863b03620ef40eb815f03de2e5a372c809101a329c4078ca3101632a450b86550ca2192c37286a50d46305c64b93ab273e11c423d805900c6022c0498a99167a07f415c85ed06ea4e544288829110e06c40d993910a4e15e42c28c9f15ae13cc5ee9398a75720244068ca70ca20f6c1ea832d27424e2a9cfc809101a329c64e880b19521c2c4078ca30dca1a9460b939f1b123634335873b2753082c349539f901220346538c9d0afa) (ReplayFast.packedGroup 6 0xc4c09a8a149667230c404880f14ca2ccc50a48bd901a202c328864b117a149c39a4b339012203c1e3864307b615e403e830d03de057c39e880d1aba04ac577832d0b0a07ec031880b1abe1ffc453810316e622f42f683750e1206c49bc87708af32024407812b15de20342bc87610dfa1c1445ec80b1012203c6af880d1aba194432583d5079e0bac29488bc8af3075c4618809101e29942bc8a14942f2dcc2f68107197e32340a6498f91a60ef22bcc809101a203c6ae86510c860f6c1e385790e86353409b856d020607ba461c3db00aa34a22bcc809101e04ac57786510c8615e407f81031c6e15b46f545798c860f6c1e3857903dd229e32583db079e05ec0df4579823201f41148809101a203c6ae812b15de0cb42c2880b1abe1ffc32583db079e0f1c45381bf0e122dcc3b885ed06ea25c44b988331052230c4c783010f860e2c9d6407d901e2024532880d1aba005c2bc807d002203fc50b8bcd026a04dc0eb8d4d0eca1d0c72c8e711d9a31a49b88f3506a2338250bc80b1012203c6af83cf0af2005c532807d002203fc32583db037e2dcc1ba812b15de229c3848119101a3574196858503f61ffc1ec83d5078e285c414887311a225cc0a787750ee20064338873d04da0c4460481d704923b2a50bc80b1012203c6af83cf0af2005c532807d002203fc32583db037e2dcc1ba85ed02562bbc4538709020207ec03187ff0c86221c4c781b10f86058c3c585d51aad01f6407880907b60f641e3805500ae372414d935b18be2f340548aab00fa01ec0e98a3d1d3d229e4058809101e357c4068d5d0ca2192c1ed83d5079e040407f82eb0a5206fc6418d3f142e1c347044579802e2024407812b15de29941ea83cf1c324b746e48011114e0bac407880d10162024328864307aa0f1c3378579061e1cc40eb811f1a9a13cc599856c914f203c406880b1012320c453866f0af21cca453c80b1012203c6af880d1aba1c344534579901e2024328864307aa0f1c37e8701062e15b42bc4deb823e353245ecd3f117a320a6e4c80b1012203c6af864b0c860f3c1e3805500ae01646e48c6906b6175c6f58ce10f22355a96ece191012203c0958aef0c860f6c1ea83c7014207cc5e6811b061e075a531c80f1012195499f86dc918f07ec0a880e7105f21d44bb88528af3353408f81d685cb19b4348412ba72a0b9408c880f1012298c4058d5f101a35743ff812b273204bc096810101fe2f345b98d4d03ae1d942bc874306420e5472c8f0d1d9a058c0b092dd19c21dc49b8897d060220c446342e5a7364e5408c8063101e202453283db079e0f1c008805500ae0164172935b16e62f349ce93ab03ae04cc6a6860f2742202c404880f1abe0dd42f681f90ffe0f3c1e381b1110a222c419882f111a26540ed87c3071e4eb63c5835b19c14eae4058809101e357c1ba85ed03f21ffc3258643072a4eac0d88885111620cc417888d132a076c3e186090f16175c6ab53ab9012203c1e783c7274305841aa8ce0a73f266c461539d9012203c4058d5f101a35741ea83cf0e121c341758c82a73719441ed83d5002605729ccc64b07b60f3c9ca80ff037d0b9632583db079e0b929cac3db07aa19440ac4d398caa192c69c805908e14ce699c81b09a73203c40486550c960f6c1ec83cf08e6112c02e805f088e355c07c81c126b634e45558b73179a02ac0b18dc4a72325ec9c6c92f10f14e2e741840d1d314e2602e80109d970e541de4cbf86ea06ca453cecb1cde0f541e38e35061e229a635c80f101231ac3398cbe98d7203c4048c6b1a1118ae33a862aa70f18ec071882d12554dfe95c8924a58321d44bb8928905b20b442a52bf9062248295cc99b11193bf60a88c8d03653b263a688b512d3260c4b44e2d86a24aca6b5c25719450b46104880d1016202437e875f0ec21ccc29882ed05ae13a496882d099df20344048cee9a5b19bc3994d2980ae4d6a691c80d10120f541e3830f06221bf4677c5670ebd2ece10392c096c301ec0084a999532105c5b04a3d901e202c4048a3d1766357a65fc6791811328e337822498f7117c77e4c6b8cea2fb2633c80b101220346b0880f1abe195432884311a1e19cc00e8d88986715ac3af4bf5901a202c4048d610e8635425eac80b1012190c1e383db03e62f3c4068d610ffe195432884271bb23b6c7148d0f03aa102c31d8775267624a25d9c6a7188128f6407880914792d862078eda95db203c4068699101235745778c091a1219e400f8d88954b3b3495f8e70947b1a8c3548c3e92b3203c40686550ca210a434848bd8e1a319a455c80f101a098434948a785ee075a444c83110b1214638681071c111f1e3528e9e8c57006c6c442e3838e37620e9c809101a34b44058d2f101e34a45ea801703a62fd433a82e31866088c352866d1e210fce1f984cba516196a171c80d101234b44078d2903a62fd433a8e99101a0b8c10c880f03a61a4a171c80d101234b44078d2903a62fd433a8bd5002e202c6978c7b044a1c340ecc66f0cda3c520e9cbd500c620244068d2d101634bc4078d290ffe074c67784cb0ce60764619820b041e31ec386938704e7203440586510c961ccc39a87010a4d076615986a506e609d437589591151074e5ea80631012202c697880f1a52076400c8037154a07f415c84cf01ce214441488a903a6))) (q (ReplayFast.packedGroup 6 0x29a43ff83db0c860f1c7008a7d0eea04244bd8d43125e21e40a78119035a004c1718011020613d40f78e4b1ab2058c5e742e390162024461805700aa2f3c1718e4a835b22844058809101a358454e8585065a00645ba81f90e121ffc3ba897b125e21e40a7811914fa380453486550ca2112c4188dad084e3b6c08181ad1a1e10245ea805b04ae150a450c80b101220346b08709153a0cb42c287ff0eea25e44af88a1003201f460682b704a12fd6234847b1a5d2a7600c880b10122dd40fc8709101a358403e87ff07b6195432883d515e2056454e8427006a00e42258aad181a018c15c84cf0cea0cac0738a7d10ae157c4978d5112f6326a54ec809101620346b08a9d00f929f640588090ca2192c2938a7d1a852f36195832d181a00e45784b678cde0b5c1394a658626299239dc0570e752a769be8d0e94fb38042888f0294cb2a7465448338dfa1d0e33586688923202c404880d1ac2194432183d5078e15b41898d5103ae1d0c0908e3688972f34248844b07be202432a864b07b60f641e781c3106603fc23581d314ca29f407c80fd03c200444048a7d00522d9c5e4c55f027d299653281d290670f3c32583db03862f34419846b07b60f3c32581c303a628f46d78b67947a3c1c70288090ca2192c293851116ce01c461b4833979a1244225864307b60f1c081846b03a628f46d784611de6172c0cb883303e52a76405880917ea2a746a84b718dfa2d462938730962307ec1968585029a4e443ba488b925e222a577c6fd0cd12b8610b8272953b047c71b4491a556124250aca1516e22d440b78b10942b2f245d2816319b5241e72886e31c9520c66d68e4b03463802248c64b079e0f6c0e0844b07be203440586550c860f6424888310baa1c0433787330e6213d40088015042e11ac07e8a8e9063124432583cf07b6070422583df101a202c40486550c860f6437f87a90cba1a7c39885d308ee09ec27784f5151e100c008802d01f91246248880b10121bfc3d544918c960f3c1ed81c1101219541ec83c710622c8466d849101f24d6c54e8ba502c636746e2806d015602a40e98cc716560a842518aee892320245908cdb0c960f3c1ed81c11062112c328864307aa0f1c2488e5b106639142d48e49182605640f78e0f15c22e9408d811d03ae2854669483387be195432584a508f61152248c0a11012202c67283750bda336c38483ef00fa1ffc32183db078e058c5d281ef182630d478787c30b56168c4c68eff106612944838cc70986124261ac5ad1b56068c6ff4c1387be040438092809643390475d83511cf520c6405880916ea2dc45a887911d75112e1ec83cf04f6112a414c8311125112e225805d0caa192c23b81d3147a3bcc226c4611b5d112e32583cf07b620a40e0865507b20f1c07c8bcd00c22a3c2258447089a4bc41508e9f0c960f3c1ed81c100fa202c4048c1316ea1a945904c1387b64d6c32a83d901f201f4405880918261a945568c611a7601ac0568d96982701f44048c3518262dfc61e86b902c63942547c1d3147a2a3a5e4c16902c22f225e6c3d9079e09ea595c8091656202c4048c6118b64dec6274b7382d2396a414c6550c960f6c1ec83cf110e016c07c81c31052074c547c80907b20f3c6d7827b14fb2dcc53e8071151d2dce036806f164120a6325805f10512bbe32588298caa11ca03ec80f1012192c1ed83cf00fa20a40e18b7294cb28f46d74a17879e0f1c1ab497389de149a45ec75b0cd120a603e86550c9611ec0e9807d07b20f3c41488bd1b5d20a603e880f10120f641e78071105122f613d8a3c910f195432583d9079e017c13d8477147a074a414c27b187d15e602d86e4825719bc139407d901620244078d5f101a3574031812b15de07ec2c2832d00fa320c4148a171052005c404880f0af22f340958aef03f6299432583db079e06fc0af805726b2221c0088ce1131a060c1c788331aae223430481da910f202c404880f1abe20346ae807d19061c341b7801714ca1ffc02b9359002233840c18d570bc21e443e14829901620244078d5f101a357403e8c830e1a005c2bc8bcd02562bbc196858500c629943ff83d5078e046408d81d706261cf43b889731052221c65f8b731a12015c0088103117932fe0fd85ed020e32fa684c64b07b60f3c0df4c5f9c961dac72c4c099c16382213ac47103a501f603e8d7f04e92aae4af88a08e3f04e4202427584ea2aac404880f002e01f44068d5d02562bbc196858500c6202c6af8a650caa194432583d9078e10c42138019007603a411c92df0cde088c03d8087054200445b985ed06ea2bb40848d3f0e3e149c33484f30da61012576c1fb1df92aae00b812b00822bb250ac55d062509d603e83d5079e0bac6bf825704161c2413a48d3901a20249a148d18e021cc2454c0ff1057015c0084275901620244078d5f187e0dcc00b8579179a01f44068d5d02562bbc196858503f6018c53287ff0caa19441ea83c70862342454c84010806285411a8c5f07320a9c1de88d111a620a441588a912ea09d43b88a3d0e7a074c1898d390272004250ac80b1012203c6af83730af22f3403e880d1aba04ac577832d0b0a07ec3ff81d7047a046c1ca8a1515560ac400e8b33877a053c469887592ee21d250ac65507b60f6406380fa8af3230c407880914ca0f541e385791666) (q (ReplayFast.packedGroup 6 0xf3c018801901d20044556849103fa0ae426780e516ea213c0df9359114e060c4cd815f19ca2f3c6ac888d071e18240ee403180620f541e7880910161944325852f1a8620346b086331012202c1ed83d50ca2057457880310c9614bc6a1801714d20f3c6c68e09021205245ba8e35115206fa31ac80b10124dcc2488b7489871c0c3d444918062202c40486510c960f541e7852f1a86130c08684908987202c40480310ca2192c2978d43101a35841ea83cf0c66382220cc6550c960f641e7827b08ee2a3a127c89d046107566f18dd90ed6379a0cdc32b04a102260448031101620244068d6100fa0f6c32a83d903362ab407d81d51a1e19cc45041d58062202c404880d1ac201f421180370c6a303433a8f1483370224018880b101220346b0807d07b6194432583cf033600540ea81c316ea093c211852f0c6a350c78a8e091b66043433a806b190a30341058c40849f202c40483cf0c960f6c0cd801503aa070c5ba801900fa133c06c808907de20346b08a690ffe19441ea8d0f007a00fc339858102b209ac418841901fe23d4008892f110e25849c941d5803201f426782b903fa02241f7880b101220346b0806301ce216442a88db12be24c447b887703aa343c33985810831075600c80890062202c404880d1ac201f43ff83db0ca2192c32183c7084614bc6a1857d049e18d46f18f150cea146c606863b00722bc4261832d03aa053a31ac80b101220346b080310ca2192c2978d4307aa0f3c319424f9c12302428782b71bfd066e018880b101220346b086510c960f541e7824f002e066c704852f1a8618ce387849185d63212172c529056f1c14950419b901620241728d0f07b60f54328815d15e200c4325819b056d0b96404880b07b60f54328815d15e200c400e8d8d118635ca127c80910160f6c1ea865102ba2bc4018864b079e070c12782b7947a2dd2044c80910161954044880f101a19442148d0f05ca2a62127cd991ae6036c6dd419b8062202c4048a6907b6194432583d5079e05740df8af100ae0044081819b05d6350c0858c848113202c404880d1ac201f432a8651011219c433984271a1d02264058809101a35844ad8bcd12b60adc4ba86331012202c0448aad03fa0064127892f10ae039c248896311b62294128826b18191246031807d101620243ff86550c962fd4375424f9012202c0448aad12b625d431982b7003220346b0807d0ffe228c4b086e90d6612441148261181a0cac127408992b60adc00c880b101220346b083db0caa0f6407c8037006a3034578832b03f6161404486351a861b94620808716ea04240a88879125e228c12846e59012202c697803100fa1a9c78e88c31c0918d601892c48113202c404880d1ac2161403180310ca2192c045808918822dd41b886e50212179c5764633803200c44058809101a358403e83db0caa194432583d90c6a18cc26784c9155a34bc07c8037006a022c0448063181a2bc46208b7506560dc45768a3d82121b924bac95b0caa194421342b780fa202c40482b70572303401b8aac92b700c4450c8a11e2a3804461c03110162024328864b0a3a1b92248c6550c860f641e384909143203c4068b3c8dcb14bc6a1449189720a8c40588091a7601f463086b91016202469d880f18c21b740568dde889724bc42b42e38572133c07141d583e607545e74031806219bc406880f0896124417186e51142230c7358692918709ac01d48a18062112c3378b968dcb00c4225866f101620243728b9715e11b96031844b003200c43388709101620244068d6100fa1ffc0fd832d0b0a1dd44ba897710a61b949cb8aac8dcb2034225803105c619bc40780370d25124600a844b806219c4384880b101220346b087ff07b6195432883d502ba2bc4171849102322c44214844b002e130e404880b15e229a41ed86510c960f3c45481bf16ea04246a185270202157c00888c3027d1246171880b101220346b0870907b60f54328815d15e20cb401886710ffe16143ba897512ee256c33786e5193e12441fe8d3b00fa130c3378273006219c4405880914d21ffc32a86510c96190c1ea83c704b2082c1878c4111a60acc2b686eb0dd21c0451e86b90cd234bc63092ff08e11246404880b07b60f54328815d15e2203424846e585c6150e32886550851124624886fd0ebd1246405880907aa0f1c53242e3901a00c4337880f0d2100c64058809101a3584534807d07b6194432583d5079e00c40df81c300ae0b8c0ae8af10922343c3398e011b1200740a48aad1c52020c37244918ca20b8c32a843085c70f3c32583db0062070c0df80570cde202c404880d14d2194400980110206229c07f8bcf16e212420d6cedb1c5214f478140319012202c5b38c85101a3584534807d07b6195432883d907aa00c40ae843115e2343c633867315322ab47008a7d1b12112c07d801f029201546068e290202084400840319012202c5b38c8516ea07e4384880d1ac229a403e87ff0caa19441ea83c700322a741968585035a19cc33a8d0f181a109c018803708962ab403182b9099e039c427885710aa266c497895f115a25ec43b8771029e1cf408c82e30022230c5e7811d023635446549275062e08d469d822918c202ac1cc86b905190b8e005820b012906b64058809101a358454e8585065a00645ba81f90e12) (ReplayFast.packedGroup 6 0x218a41cc923107122be4af88ae923325dc48c482593222092029c99b00a524764cd891c9277254c4b3488192a62202430c95310c124c64b5894c908b25ac422492b9306250241bc983106d24a64bf8964924f25fc49f465b9276196a31dc9310c752496495863a91af24a431d48d5924e18ea41fc9250c750ef646b83bc907b23541de4053907a014a412c83f00a5000e412800298cf200c303878d0bc2319a0edc1f703b507760fb81dc81cb07f407242d384120b4a118c207046108b6103822c845f081c11741df83ee077a669c69f19a5228604688a09a1b20349974879901621e244ec2051139215e102885683070f840c142e383fa0b8a684c0151ad534062c7935c98a71ae462940fd840a03f207bc20501ed03d610280f481f7081407d40f9840a03e20dec201037906ee10081ba838308040e0445787c2115a0f9c1ff03e507be0ff81ee8df3203c37c46f7901e1bda37ac80f0de91bce40786f28a070f8c281450187c6140227fc3e309fd100e1ef840288030f7c200450587c61412283c3e30a0d114e1f0845288b70f8422d415d840605720abc20302ad0566101815888ab0f8422a445987c211623e9c80b0fa51e2640687888ffb20243fe4787901a1e1a3c2c80d0f091e0e40687828f0320343c04cff82024a0a0f6c1ff03d907c60ff81f08ff720243fd47f990121fe23fbc8090fed1f4640587d08f9f202c3e747cd90161f32216c205085902261018088913f25dc44f48d9877a18ec96488d8919f233c1de4cfd877a236c46c4bbb83c203424c2c4ad080924de02a80e90131244607f81e126d51d1632d92b3127624dc491896b122226143a284ec92a3016c5dd44bb8cb649f44a844b5850a465a152c4bb0c8212d214fc29f07860a9267ac05119e7117c40d4959809e4a3a455c8ab12b1255e4ab88ad933622b2127c207049d30ce3b0830d1865339610492d2980f082440688090ec20bb432d893b2566248c5b38c06967b04f43ad813e8987202c40484c296232c445b38b3c998701f4407880b19852cf640588091679330e661878f1a6d33863eb807c99b7004c4544cd3901620242e787030f4d331e94488b4997f1c446a74ca9901a20243b0875f05da14c46284b938a8a0fea54bcb9301562a5a40cc04d1031329e1ed865507b203ec00980f899431dac3a54be1901e2f8465086790cea33c2650c80f101a34d433b8cf2993f172c22d4c9b901620242e487a692db254c4b6498792a6261a5f0c80f101a2f825f2cbe51d6530162e787a697af3ba45eb8f3497cf20345f34c038cea3c625f3cc03180a19cc5f34c9987b619441ea801502ba04fa5f2ce930a763a0a5dcc80d17722f92642c7b500612f5e29d8f0e977320345eb8d4b17710b5610482d491d7260c47583f697cb2f5c67f867517c92dce32586430bae040c2e841d796e62d9c40581d716e61e3c6504c83901e202c03e8d550f1e3352635cc4111d9319e2d887e7123e24bc4d14c618f6a316e32d879b261a24da62bc0511039314697d92789713202c4048b8916ce334c3c68cd0988325ac4a84aada4f6237a534c64b0c86175c407880b1e363bdc5348aad12b52e2640588091712333261fc209256530269cd83db0caa0f646044c3da7364dca601c80f101a34046a98679180530061048e2c97ff2ffc6008ee497ff2ffc61e4c019dae14fc70f4bff8a7615147124bd7901e2ffa552cc011c262a9417d8e6297ab2f54407880d16ea1e3c5eb8cdd0cf232c25bac80f101a202c5ba4c3d9e1a14f471b4bff97fe352c67e4bd5901a202403e8c6b17aa19dc6864c3782922b0a61ac0ff03c20512612c6b9101e202466186b7198d30363518e9e981724e42764c09805203f2603c91109d9300655282f905fa38725fcc89704612fde75983d9078e0f541e78e61194e4c8a5facc4b0f1e31725f0cbf717f219cc5f04bd5901a20246358c0a979f1f5c3614bcd8a8a0bec64c4bbb83c2035a4a7c983129d2ee63398c00972f39a417c8ec09713351c3c78d48927b24f432d47458e8a1e725bacd5b180e19e46834b739016075c643878d19112d9e3c9879100612cf65888d330f1e34c2594cf1b09063b7a588c80b10123304663878d19892bc640581d3197a1e3465b4a938d6a2a4c0558b8895db1ad462b4aad9b62118c78d4aa198361e3c61d4a9d9b6e118c7924a7d94fa1ae635d86b900f929f64078b2b0d6a312c594879316e529a672885af1e5529961039304947b02ac0568b8692eb203c4048bbb17721adc5c24193901620243d481930f4d256e6908d1f0d4a30aa4aac65b25160fda47bc1d3101e202c47acd110d6a30943528d129187314467a86b719e1229e3b58eaa909b2e0c5504819838e02fc0018819109922960fc81090652054238dc71b0e5619a2450c3850385227616280f891271b0421e890112a9223635f86750e91221e1f1819f0a0e188c0f9442d89c60b3407d442b8856193c216487987121f4242cc4d90be21962374c8070dd1215e27080f890ab202c19d87250f09070e10081c290630b1413d46eb86ea1f12044c13306660222372c5890c3e134c32c46358c764dfc0ef463383b616cc95f8892892307f403685eb036505ce00192fd02e506fe19685850c764b040a6418380b21152044c58d02b100c631a801701120154050880b101229a403e83db0c96)))) (q (q (ReplayFast.packedGroup 6 0x1e3c6814cd3901e20241ec83c7053a0a6c25486d689870f3c1e384c319a60d52a13c257153150963b5874699371c1c64d5423901e202425186d6a84323c41fb541f862608eaa0ec45d07d1506e1ef8668a833143c6f15417930e1e72a0ac285045d504e026882099874c2c1f54ca78a1e139a5fad37507d52c4609a81ee8d731f5c3c5864b0c861ae45fa86b516223acc15b85d097eb203c4058bf48d731ae435b8cc29897202c64186b718963122415c3df0caa0f6407c8ca7105550469c788d49813078402d8579027a3024067408380b6065404180cea81f1a4474c4c4b8d6e312aa06c2090cb5502e398850905a1502635a8c5ca80f25b495d4c598ed61d22625c78f18b1311e6258c46a80b143c7494c4b901e20246258c4e83af2a940eb540385ee30fa980c8e507d12cae1ec83d5079e0f1c9808e6095db3aec3eb8eb2929b203c35c894d15da2caa625c6b518952fde7598e990fae35fc5fb5401982208c2475c8eb11f5150e349869104d6150a777c25704713b4e777840d1da53ba6774840d1e3136966d6840d1b49229e4538eb2a7ff14f469c53fd881a4fe29fdd3a307ed4fe61fb881311d134761ec83d5079e0f1c7304d1b881a4dda614c2471af11f1e4078d1b101634743e38c28a7ef0cd43c343bb83fa249446b882d10ea03941dd8150a7eb17bc2eb53f384be08ea9f8c2c10ded2ec65d8816116bd4fbe1d681f0a7db1b8c95086aea7d71c1c2e693e9820614129f3c2bf01f94f963b4874aa7c74b642764d5184fa35429f0c48308794f7e12c937d0476089419793dd874e0c4a9edc4070805389e7148e2707b9211e4238902a7b31f0c9c79346a7af1b8c33d873f0d794b4e22f92d2a7ab14242cd8504a7a70bb411d53d1908a4a9a9e7c66d04d6108c993822308020b1c78153cd85f208c29e5c5312793142428153c78576088a9e2c5cd02064a729e1c62703e1382e1378e0aa7830f2c1e882eaa77f0bec16a53bd8a3a0fb239dc3e30e754d8e1f19362a77707bc06b53b986fe0aec1ee53b78f621ea42f992fca76b1dac34053b385f249da9d8c76b0e294ebe2b4813ea75b143c84a53ab8b2605629d0c2c70ded4e7616b8224a7370be493ec231047e49f41125399881e3cfa9cbc7bf0bc223629cac40f1ec93b0629f8ec0a72714ec1fc537f89aa10029bec25904714cd699a87e8a6f7105c4b2537991fa10fa9b9c33704d94dc62988404a6d74b9c6a9535d84d24d6e1738ca2a68712b49a15353802e4a4a9a1c4010df61b6a997c51d15254c9e336826b08461a5298dc4e92617101c298840294fb4a9c94188fd14f9027e97282d28137027c002809aa60b1c1c28285030a96170a97fc7b10f4e0df43e952fd87061f4a97dc3350f09126e24d83198836100218ac31907820c5296fc40d07d14b7613e9278a5a710fc2cd8505259314241f652c18e0e106c20f85c3253a14142ab85230cb14afe123823094fb101c53e52b78b3614c494e45c38b72170c32c52b38f5e1f4c1df87fca5432524499529d8e0e141a947c4e9121a242447e92a3087a34fc1f3528b880e1002941d2e707d14a0612f8303047549f616b92769e07135437b4efd87860f44148825d062608da77bc8f107f13b96371867e9daf065c10081b70cb13b3637f87429d9714242754ec185fa04a2735c84711cd39a6202840308fa101c69b47ad8faa1eae3d686630f55132e2658e5989060fea728c48307e9392e17e92789c934ccc0944e3791220ef271ac59b0881266e4cd896e919722444654e2d89960fe2712c45f192d387e9ba89649c3b10341fc4e1381d200fa707c41107f1382e11f82229c030bb411f823a9bff105c7b14deb84ae087a6f3c76b0e2d378e4cd865a9bbf0fe46ecd29d09d137260a4812710da4bd26e2c8211b7722e493b4db183c2033a6d5c3310625366617382551945365e16f92769b13137407d4d738c020e240e14d6b8522358612982389abf4a8c1f34d5d890a4a426acc40f07f1355e26a8d5694fb29f42004d5785964d226a9c45f0a220fb26a8c2ed0479353e298847d080935362d58401080611f429884412636257a6a5c2970471352628982df1a8f13a496892769a8709f411e4d3f880e34ee23e84009a7314444c84d37887a4a941f44d35847e09f411c4d3385ae34c613782269a5f24d4694c9690e95344e34d8d0f87be25fa64fc50f09d12ea649689a295c31ecc37086aa915f22bc41e4a9388be0fb253ec47d0879266e96c84e8932313a44c1d2e107d925fe37f930a90d349dc434812692ef0f7c454496b887a4a941f34967802e22a24b2c45f07d1257e2d584ec92a712141fd48878206221a4a6c59b14f918ce0fb863292830e449a9493f84124ada35dc6bb152506fe0fd81be925f0f8c5d4492380be327a452c57f1149247e3378ae08dd7200c37548db901a4c9a3bac8050ee91dce4028772836307e40d841af83f206ba0d9c1f903651f9e40087e68fd320043f447e590021f9206fc1fd01bd03860fe80e08ee320143b847c190061f02073c1fd01cd038e0fe80e282a307ec0a8414d83f605320a7c1fb029d1f0e40187c28f8b200c3e246e7900e1b9a460c8db11812336497891e912324bc4484003919a000a45dc8cd1175220e466888290e323344384865919a2192423c8cd108d20ee466883a90df248c43748639246) (q (ReplayFast.packedGroup 6 0xf646238e8305420174068845708f603a42148d79081e2a3c6584c479d3e197497882b7193630963378c1f9d762bb46428eaa962f19749788ea48c67197464d866107b20f3c1e381010c664bc4491835b16422c5c1508ea5181b30946234b178cba198432a864b00ba115c008801708f52a3e65686b5196918ce08081190cba326c2728661101e202c32a864b0c860f641e783c719ee157c1ab8cab0022017c02e8059088e1144590933f03e203e49a581c1151e18cc3368b21079e0f1c1ab880f1016347466f8cd524ea30343c68ee88c67306460f8b1718362de42f486070f1a058c1ce86329a3b2c841e783c706ae202c659866d1e223b7c93a840d181932ae67b855f0cba04040028cab09de116465ec01708d532ae32e8c9b0cbe14142e584430cda32aa659c6a70d4a32f2655d275181a005454c4c0d96420f3c1e38357101e202c6588cb3181a32aa67bc66f0202197c678d2c50a0523de32a864b07b20f3c13d84771b46118c47b8ea499df12247524ced8f7e2362667cb710e063aca475c48511d64db2665c4631b4531c6371848319e12e261158e9f0caa192c23886510ce2109c5c48e8b1d56117c604c80f101a202c6748ced19d630a43868675184230246384b8997123a7a63dc50917e92e26745822b0ce2203c406880b0caa19443258c7b08e2109c22f8ce919d6308433a8bdf04161ccc3808b8898f719c432a8651084e31ea5c4c6510c96190c1e783c70dfa1bfc2b48be51d7617441ab8b8898f73a2c1158c7a98ff24ac49a4c7b8caa192c238845f1853203c4058ce90d4a33b2604c20b17bd1f6628483ea87e71cfc1f9422b8fb2063e0c78ebb04561a6c97884ad07b20f541e783c71d164c8c6e782090cb6013c4104be785d6089a115cea51d3e0754203880d101e1b8c52e8d3b04564a1449a8c4112564d1433e827d047e08e468e823f0ca20f546148eb3002a01043818cef02b108ae407880d07b20f541e783c70dc634ec52e9285126a3104495896908064d1433e853104fa08fc3a58239045639825b8c3df2625228617d8d2e83ab22843ec867303aa19e40c784071d76166c406880b10120f541e387ab16e21c0c5e9c76119de0c3a5b8c671079e0f1c1aa880f0caa194432183d907aa0f1c1888be7154a2f4c200826d16e2005425b840326c615b25f3c3df0caa190c1ec83c701fe10045b884b7053a30225b8c80f10120f641e384ad0d360a6c36c48a1914250ca554c7030ad9228620387d91142100a530c7ab1d75234632583cf00aa016c0e048a18b02095c044823a8fb7195432584708fb319c49c54581802a095c02041db802a33da0eace9f03b6075213ac45f1dfd076e22f8e8a83ab3a2c33984070ce2075432d8901087611f4200938a83ab203c32a864b08e228da0c7c80f101a202c3ff86550c96190c3c5827500fa3a7c0ea878f0f1a1ee43dd87b503b61f642c084711a3e28dc65c85d10bae196c0c4818f02be24045ae8baf0c2a1f6c45088d11df122860fc881b0876012c26093388fb7203c32a864b08e228dc49992a325911f66407880d0caa192c2388d2483b7075413a807d0f1e1e2c407880d03b6285c66e41db83aa09d403e878d0f16192c32183cf078e076c0af85d706b6320a0edce9f0ce209d40ea807d03b61f6463d87b5101a202c328864b08be3b4c77c82b716e1076e74f81d5114229842c084c70f721ffc46a81db26221f6a530c45f1ad1228622f8e448fb7192c3c58643080e09d474f807d03aa1e343dc87bb0fb617443da8671101a202c22f8ed31df21c043988e7b08051f6e4078b6b08d206c20edce9f03aa1ee42c087ff098e20fc95c892d0cf21aa43da827500fa1e343c58407101e1944325864314c222842e88c8302fa31ec5e187db0e7e076c6a281190ad922860ea8e9f0d5209d403e878d101e192c1f18103155206140c48c3911420042554ce9f03aa09d403e878d0f1e1e2c4078c8318f61cfc6678e7b07ca332a530c97b134601f43c5864b0c861cf43b883b5064e1fac3598a610ba20f8c382933c94c3203c5f38c39041631fa0eac2750f16203c405864b0c860f3c1e381d50ba235545b3882a83ab202c406880f04ea356c5308a5f1d3e50dc0ea86690e0224cc4a486ab18f61dac22f8ef883ab198c405880f04ea1e2c1e783c703aa20ae1ab8cde83ab202c407827514c219a43c586a10ce23a7c203880d1ab650dc52f864b0c860f1c5b389331aaa25245b985d70d561ab422e826f1b4a100c2008e7b0abe12b4369873103e620ac60781d5179602a45544da58ce22a64a1c8ed308c63692a1cc0130e7550de405880f14be1e2c40688090e0a1d7c50b8cdf16ce24cc6aa89491cf61aac1f28d3c997714c42764275a86e3a7c33986a304ea1e3c3c583cf078e0d5c40686550c9611c465d42758caa192c13a47478fae1d1aa1bce8b0ce6203440586550c9650dc74f86a708e234aaa1bce9f101a202c533845f25434a843585435846a088a447c82d111d50ce20b8d7899f3056401e4cf784ae088a5f1c80f101a33e45f1867519ed50c611a87609cf7192c32184ef0ba10b46406880b0dfa1cc42848e9305a239ea96dd2db05a550be6348e60a85b209c4a3539d85da49da729c23f2739317e62f8e52a85708249425429841239ea682c3f71d052bb65768ea49a07202c4048caf1a0a) (ReplayFast.packedGroup 6 0x31f420682e4951f203c406880b0ca2192c6408d5b1a0e1c3c3b5840d1a7a3c84172c2e51dbd296675582af04261954049864b08e21b8c22f8a55901e20344058d271a4a1c3463b4a5181261f6a526c8fd1497014422049fba50e10ea4f7c0930cbe197440588090c96190c27c8b730ba606443d447e3a676235a3a3d28b07d512ee25d8bce8cef143c1f5457da80e1d1a23fd2bb256249da157c66f055e3c7423f851d1c0911fe33786510c9614bc33782af0cda3c44049857d08fe1f8c4068a4d17f6196c33b87ff91ca0faa3f1cf1d0cbe203440486510c9619d43b58f210ebe0adc29885251e0e143c4f78de288ff0abc3378f1d012619b42be8f110cbe203c40688090ca2192c23f876b1e421d7c15b85310a4a3c1c2878a4b1bc511fe15780931de6195432584710cde3c743368f1108fe11846d780170afa203c406864314ba24cc493867b080e105c2008d8b1c2612da2becf111de6195432886430962109c5948be0855f0abc0498e8a88ff203c406887d1a4a2fc451b870b0cf227ea157cea50c66117c371807d0caa024c32584710cda19bc32f880f101a20243ff887d1a4a2fc451b832b0cf233a45288d6d14aa34542be85e5055e3cb43b8875f12f649d4688861108fe24b2157c32b0fae1f8c9f68373055e4f6252ac50913f529464078a37101a349438589fb9abe24ca43ec80f101a202c6938bf30cea34aa10ccc291841024e4fd8a8f10fa024c32f865d10162024328864b079e0f1c337866d041e14945288a590f5208641aa4a518cba21f454789fb079e0f64337866d041e192c32880930a4a2dd410d827b0cbe203c40486550c861e2c5288a550baa166ca1186d70db2109c23e8cd317ae15a45e58bff17724bbc76d4bcb8cc222a25bac6550ca23c6c78e8f112846143c2138edf081a2f8a52cc6550ca23cac7988f192846143c2138ee917c52956407880d10163c9c789850f0f6a34f46a0867517f929464fd83d9079e09ec02c865d08b611f4404880b0cbe1e9c3258651012619bc292866d151e21f440786551d4a3a7c75592e31d323aeca1186d90f6a3a0c213938b19a62dd45288bca93f7024c32f865d101e202c40486510c862faca1186d70db23a0c23e8cd31d3e2f5c2b48be507f64a2449a8a5913f61a9452a4beb90fa3a925ebc80d101219443218c3297ab4d3c0084bcb8062197c406880b1012342c67d83f30cea4b3ca188bea96eb19c4407880b0caa19442138d07284e2dd2547c0931d2521f60498e9310fa197c406880907b20f541e783c7151e21f43c586b3162d2a3e3af8531151d2dfe018880f1016502462a4a8f980e4c8a531c07d0d4600c243ec65f1012202c32e887d0f4e3aea43ec0930cbe197440588090c96190c1e783c710fa4b542ea487d90fa166c74f809304323c3c79a8ecf041224cc49a92bb124e253c96684ed09d614c45eb8403080a101c23e93d70a1e3c643358f3090fb166c049865f101a20243af853110fa3c3c7678a1f8412302a483c05d01ad21f632e84c288d7081c1edc8970465086632f865d1016202460241d98a7e302a049ce9f0cba19543258093038a076402f85cb02062e940cb83db08f6023c9b141d990fa0864049865d19360f3c1e3835b08d63aec72086e303b20f3c405864b0f6a287c630816326aa2d3a319c66d1d3111ae32e8c9b1641086604981c510fa2a3c32e8c9b079e0f1c483835b08d6110c590807d101e203440586550ca2337c66e8cb90d523074107866f0cda0864637870d1e623c543eb8bd51e5a0adc213446b8cba326c1e383cf038a241c1ad807d101e202c3258b2126aa337c66a8b4b0f1a058c72d40938c66197432183c714c6024c2358b7f03e607bc5d28cbd26c52dfe32e8c9b101e202c5e58b7f0b962f0c3c68eba96ff203c4058bcb079e0f1c1ad8e5b0f1e2e7a235ca631c8221f4371846b120f197464d83cf078e017c2e5810326d111ae319865f0ca2192c32183c703de172c08185050a5e19ac74c409394c621f43598a8f0c66197c40486550ca2192c32183c700fa00c435186a503a6110c223809303e607bc252810326c614142358091002614bc214866b1532308a049c07d00621a8c0e986a510120f641e78b7f04f6024c33689070206065a531c65d19360f1c1e7815f06b618cc32181ef10fa203c5318b21173d298e1e3815f0c8607bc3718ebb078e0f3c1ad880b16423a645d1866b110f1ed475543db8cba0f6c5d2487d951e311c2cd865d110e2e9423e8633193632140508ea50946298c13e8b211c323904026887c988f19744438ba519360f3c1e3845900b20d6c5908e9f1d76368c2348af0974b017c2e58458910f2a3c319865f101a2024328864308ba110c2238ba50206141c28285310a120f6c05084a5188e15c43b082ed110e07141f68e4911bd221e32a864b08f619840cb8cab033d0f6e32a864b0cbe2a3c221810308f6111c319866107b6190c1e381f3110e065c655c08f26b12e9654784430c66197464d880b1012190c1e783c703de0d6c5908c851d76390470c81c7174932167528a8f0952373a623ce31095236fa612cb9b171e047c55c4ba5973a2e8c3c68ba4951f197464d8661079e0f1c491835b0cba19844918c9b16422a3a58bcc251d3d2a3e58b8c0d0c66190c1e3865d0cc2248c0f792f1101e202432a86510c96))) (q (ReplayFast.packedGroup 6 0x4d8c0c58f0f05d63b3c10489fb1e6a296629f8de2845717b40af81d70a860f7c049880f101a1954328864b1b6e06c40c5888b0022265410880150f861a4c38484311b5a14bc1158be28f8f29647458e9f08c6046432183c703de07cc02d81d70a860f7c32883d5079e00449b1818b1e1e0bac76789fb0ada3cd429f87c694b33a2c74f84630096150c049880f101a19543288211002a1a4c218840108fa10f447c92a307d9062e4058809031a062c3d54a3b8bda068408c8643078e07bc0af81d700c606c444589950f861c24385870d0232190c1e381ef03e6016c0eb87db1476005c52ad3410a8528ee08c8643078e07bc0f9805b10162024328864b07aa0f3c003818d0316040c04b87ab05d614a40748e0d159e05246c94a2f8caa192c74f847103a5285e0a588d891a724ac4b486811c021d2a343c0170e75074e53181d2855f203c40582af185630ec3518c38855f09bc407880b24fe0aba0ebce9f0d0e024c407880d0d22101c7458d7f03ae285c3da88d31cdd285e32a864b0d0e11c4745845f0126203c4068691080e202c51d8e1e91a7081c70f41d783ae3a7a226c20717f1075e2a186871afe348c46986550c9611c4049880f101a1a4421183d50d261e2c745880b0ca2190c1e783c7089a1c04095873102ba082c108835703ae2dcc2eb8e7b02821cec55289ef8432324c64a86a51829075e69188d31826075a226c5430d0e35fc69188d30caa192c238878b1d16202c32185d1089a16a44f78f0d03a62e5c3c68c94889b195432584711d16285c22f844c942f1e2c50b46879d3e28bc3438e99012608ac745880d10160f641ea83cf078e3aac38087310a12117c1f3932311ca5032528c6e319c128d6123822e945f150c34382b71d32024c115880d10160f641e787b51d661dac5338d0b126a4aec495893b0d024ec411f82d70442089497c827a8d0f3a7c325878b0c86174474586551d2616a450b8c83145e1a8c3434a2f8a863a2c4058a5b08be256e94288fd25764b344ad843a93f7024c406880b0dfa502a4f7c45f1e0d256e23e8cbb080925366a784e68a87024c5c48e990126203c4068542926f024c3818b7091eb016c5dd46b98ace0c420c4ccd902c22dba049c09303123a2a13ac55f0a0d070642580ba832709d47924191941a34920c4c1910126203c40686550ca2192c0c981c108e219bc33680171d5614bc74c873b031250141078d171a2a19d45f7435b87aa0f3c1ec83c7263e3a7c407880b0ca2192c74985270a22309c68c86a51a29062632a80930c9606440e0847100ae064c33080110e7606247498ebb142e2dcc2d4844c8383064c04986550c96190c1e783c70382390475d85d706b616bc343c471089b202c0e98d210f1e2bc20c9c45f1d3d062632f865d101620243d387a90382015c0c4809c83233a7c6d18463078e1974404880f03221b5c23e865f03260f3c1ea83d910164c8c3d382090b3627ea0e0c8091016197432f92ca8327024c32a864b08ee190c0c985d7043207046d78e4d1e4a012c2d78a351035070610c864b0c86024c0c985d70caa11dc2268ebb055e024c32a864b08ee08640e981931012197440781910dae11f440585af0f1a07046ce444d8cba203c40481910db20f3c9a542af901e202c4ad41938cde3aac1578193012619543258477043221f475d84198f6a3a7a157c2190cda024c32a864b08ee202432e880f03221b5c23e880b1e2236b478c87b50383012c51d8c96832719b474c8213041e086433680930caa192c23b86510326070412b843114aa3a7c60486731419086622f844c83830854336865d101e20240c886d90dae198432a865107b20f5413681c1095a15e4063842719f107061ec865d101e20240c886d9078e0a6a0c9c23f0cde1974407880903221b6413e86d708fa3c746d9845f009610f447d88f924f64a8c9bd8d8d04ae08bc7374191855e194410c86870caa10c412b82150126197c32e880b1012190c1ec83d5079e0f1c0c984b70d721e9c3d4942f0cc2016c0c88010832724dc157865104321a1c32a843104ae0f641e3829d006e083c52880930cbe19744058809079e064c069805b06aa1ea45348b211819064e328865504320abc3438427080a10c412b82150cc2197c0e0841900221ae432f865d03251ae658b86510caa08641578687084e10c412b865f101a20241ea83c717a5106640688090ca2190c1ea83c7020603fc2b6830f0ec10706328865504320abc3438427080a24dc218825707b20f1c14e8037042a083c52880930cc2197c32e880b1012192c1e781c100c2106400889ef0f4e0d6c534894d0d7223d477f4937855e194410c86870caa10c401b8215041e294432583cf01364d5c9aa48f5901e202c54e88f51e49086604982191d1518ce009893685cb098414e42198cde18cc15782130caa024c3258471041e3aac1728f1b08be2954506867304312836406880b1a561a9461742e59d560abc10986550126192c2388215041e08fc4068a5905ca28342068673151e3b7c6d78d3b0096118451c8c96941b197c406880b10122ca43b58f210ebe14c4506865b11e2394476f82b728323c1a506ca0d0e1a28ba594c681145a31fa547c6550c86103420b8edf1b16100449b84b685cb203c40682e514ba31fc33e42e5951e203c328864b0ed61c2c3868f2118e6) (q (ReplayFast.packedGroup 6 0x20346928a0d07b20f3c13d8017031e3a7c407880d1a4a28341ec83cf04f63a2c328864b07aa0f1c0288e410e763a4c293931f0a22345a0c7ce9f011a203c4068d25141a0f641e7822b04f6005c51c81d30232150c74580930ca2190c31585250d22100c675818f1e26061c49b873b0ad918ae35a8e248a4b203451c82af880e4dda0ebc86d0245064e4078ac7151a30b43158bd082ff143c4c8417d8126150c5b880050caa0f641e38017002a03f442880cf053a35fc453408d945e04640eb86550ca2192c32183d5078e02340bf8471055e1bf437f856d06263cd40c9817c855f024c406880b0ca2192c5a8417f9d3e3a2c22f808d1d56192c32885250caa11c440583d5079e0baca0287c71a3105f639f8741192102360eb85430126203c40682b7011a1c1c3808ecf1e6a3cc4104876b0cb63c644728691080e064c1f4408d878e0f5408c8543056e0c4c0468e9f1d16203c40586550c9605f4552817f08e2005c48f89ee82ff04642a182b702fa2a941e383d50626023474f8e8b0caa192c1e782eb002e4b1423b81c30432323c6318b370e1e0434704417d878e0f5408c8543056e0c4c046823b02fa024c406880b04221cca0bec543011a0f1c1ea8119056e0c4c04983df0cd2001c328864b0a5e14142cd8d7f0a8608ec11e827d056e3a2c74f817d080211f436986a127d63a9462f8051088223ec4a793451d3105f632a8651182d031e0038cf0811b023451781190a86024c406880b0caa192c32183d5078e05f40bf82af045629544fd82b70b661c1c189818710fa31a427a84f90e62101425b80c707aa0f3c17583c706260f647388aa51cc639bc6f7873f12e927ee08c8a2f02fa27ec1154a3b926a24ac77249fb8ca20f540ac864307b20f3c1e38e931bf24c8c10489fb0ada0c4c759873f0e822ce456881091bc527ee1e383cf07aa0f649918e9301262034404870305a21d843af8eab131b0bb42988d48818f08f40638471012d229e4538e9892eb0b7c63248f796b62eb40b08cb6855f08ac1ec83cf04f6024c1ea82af0dfe2f9a157c09302fa05fc3258a55011a23dc1ec83cf04f62034405865107aa089c5a882ea835f09ec32a864b08ee3a7c74586430ba606bc15748f78e0e16cc43e83d9079e09ec049880d10160f5427a873117cd21f64058809079e0f1c1aa87aa8b67040c2e6819682ff05f4046804502fe08ac2d9805b10fa166c0cc83431d16150c04983d907aa0f3c1e3827310a24bcc23e843d11fe4ac466793bf264521f62a1808d02fa05fc11585b300b60f641e7827b0caa192c23b80451d163a7c04982af0b9a09cc21f88ff259a214449b8b711d261bfc27584ed0a7e4b3a428c6550c8612dc6e78e9f1d1633bc47b45b387b20f3c13d86550c9611dc74f8e8b255639046658373901e202c1b985b3196632e22d9c80f10162ec43528baf02c22d721b9cc19163605845bd427384323a2a0d7ce930b5639020bfc1d700ae05fc0c38eba83172bd45be816916f1061e2a18093101620243258643079e0f1c5b881858e0e06061aa85d30f5505fe752805507b20f1c15086550c8612dc02b808d02fe25d46e781c71c8105fe74584891b9d05f632583cf045605f40bf818726a905fe40588090c960f3c3d5818526a905f6115854307be202c404817d0f56004432583cf03024d520bec54307be192c1e78bd4811b04640eb880b1012190c1e381ef011a05f40bf8a6082f703a401e408d82f6023408c8643078e07bc0f9805b03ae202c32a86510c960f5423881af14aa040c0c581591c1a149c0c98aeb021234620d7c65107aa04640ac86550c9611c40468093101e203440583d9035e2bac00b801501fa2a8c1398c79042e0844618869310fa01ac6d642738126202c328864b05ae041c1398e090a5e1c3c68c41af9d16005c10c417b811a3a7c745880b0caa192c238845f16bd023608c8643078e07bc0f9805b03ae06bc1b9837502f6214452a808d0fb63a2c00b891f04322c6a0d7c1190c860f1c0f781f300b628bc0eb85431d16024c406880b0ca2192c1ea81af02f629543ed8851011a16cc37f87330e62149c15b8313002e084410c823b154a2cda2d9c70913f6057c0eb86510c96064c5ad86070bc21f0c4c6891d0b66139470685270a222d5a4fdc1d70a86024c406880b0c96190c2e882b70e023cd40c987310e7e39ec5ac408d8232190c1e381f303de016c52a87db1d3e075c407880b1012192c1e78c3d02fa05fc0e187ab0026023470681931b26052457486a5158d214608c8643078e07bc4058809045621440be817f0f55214611581190c860f1c0f981d702f607bc02d8a550fb62144284870b27d64e0a428ce8b002e4b1410c8b568457075c75d417b8232190c1e381ef07aa0f3c0bd810303163c3c767885113f60bac11548519d9e3c3c08c86510c860f541e383130ada3cd417d853f167108ae328864b0a523cc4385870d165d06be08c865107aa05642f681190c860f1c0f7815f03e6016c74f81d71d16024c407880d0caa192c51d847704561c2c3e18995111606bc0d88109021a118c5748acd0d4a2b1c105821714aa1a4c562818b180508ae51d86550c9611dc74580930ca208ac13982190a5e31d44288ae68f8f1c3463a422b8232190c1e381ef03e6016c51d86550c9611dc0eb83d5079e08ac3e3821714aa) (ReplayFast.packedGroup 6 0x52409e90f292eb14741f5493784b21a5a48fc2091ced236e1028203002a095c01d48d1914e0fb2462c91309d122ae22e83ec914f4b84275489186ae0652443c4d50d9a0b0437c487d881a19fc1fb88f11289216626f86f290a3188c0f6484382520fec415c87111e5203e2c3880d8c3e0612405c7ed0ebd202636c86df1aae08e203bc077004a20dc42147df8b9211623eec20705ee5002319c05501d2004c31987db812e1f1e1c293548f4b1d5497d42b38d4a0aca3a2c58b0f0d1d0634d8ecc8c7318c431b86390f1e0e449ec471d8202158438285028dcb0cfc46d4327864e1c343b842b385661b9a32cc6210cb11b4e06a80d30c4604ec1d4805b03dd19661d5875d0ff119562cc834102b91946328806d00e22a2a328cb1900de29e2325c2cd01f9190e1238681285a08c2315c59902b1170e36386f68a874d2437b85258fa21a6c261cecd0fa510662b3840487bb19b411043d98e3a0e0c334869b0fa10f562e4870708b2002c28243cf8be217dc28243c7813a025c16280fa86e7212c99980bf1a9e04a212fc25f06bf0c1411d403180624ee21aec03125810d6e0188ed6860300c498242d18062170a15bc03110b109ce01886e4830b00c432c418180620f72049c35d077e0d7a046d2e707d501f613e934480630234018869f101620241ec83d5079e0f1c03e8eb3264606142cd87ab06860d5402f845b01263a0c0c084a5054230fc96382ed047a3982049c08d00621a7c0c2859b079e0f1c40588090f560d5402f845b08fa0d0c04986ff1d560f541ec932319363a4c03e8eb30ca2190c1f7853b0ad209cc47783fa84e7203440592b1259a0b4c274870f197d061601880930dfe3aac046869f19363a4c1e383cf07aa0f64a14865b25b213ac289931e81270234018869f101620241e783c70f4e1ea42e7835480fb0234018869f098500c6a148935251202340c28663101e202401886d919a6508c03e8d7f271501f60468031030a198c978847d28463412018cea51d3e024c03e86e3030a00c437e8bf71d7506b62cd847d08b500c67558ebb0126106401840939d3e50a41398ebb05a206b40498b67056e196a168c18515da1bf44438eba856f14c49f1420d88ba064e23e84568127061457681ad0dfa3aac75d8b671d4a09cc407880d101620241ec83d5079e0f1c3b282ed01263a643718a5f1ab624f432d88bb25b24c8c93b870f09d5024e5768809101a1d9404681ad1642017c75d8b671d4a0f3c1e383570126203c32a864307b20f543498d7f053a0c3c0c98c4b01fe110c15b84b916564d041068c0e856f03fc04683e103c232642bc41ad9d763a943ef87dd079e0f1c0c28aed06ae09cc272808d0126203c406880b07b2337c35b86b50dc63134662829d054208a405084a5019a2e8c15b875b046a0c34668869303590ade405880d19c61cf440486510c861d94644856b0642046418081df11222312139c273030a3a4c3828aec84e7061475d803104e61bf43828f0b0f6a3c1a139ce931d3e06143808c1e845706245e3421984121d120eac163169d06be0238820830b061474f4187989a313c3c68c48830b061c0c2808d07c2024c33441879d76061c0d787b50f1a01f43718093101a202c328864b1d563a643988bf71afe329429341af9d76061c5b3880f10160f3c1e38031035e1adc41541af8d6600c45768093101e203440583d9078e06bc14e819318ba11f437181d5281d06be3598031035e2bb20eac809101a1d7c35983d907aa0f3c1e3829d1cc2064c65483fd1d0506be75d818716ce024c407880d101620241e783c70ec20bb41ab8c4d19be08d43718693187e3b1a0c9cc5316fd061e3598ebb101a20241ec83d5079e0f1c1ab81870f6a00c457693230ebe1d841048c61164214c41048ebb011a24f432d882711e24b640c98c830b9613b4749419385da14c40188093101e20341ec83d5079e0f1c37186b70d6a3a643498691047e101c11683f51cc23a0c11a83fd16fd061e4068809030e1d7c0c98eba830f3aec0c381939d6629445fb419191760b4a0c3ceab0126061c65282d0830f2034049880b0e6220243b083cf078e0d5c75d830d030e0adc16841878126195432886430ad613bc04488ab084e340c2c08a98830b023434e8ea48303023434e942282fb19fc70586ae8257095c11d40c7847e0892046c22b0302005c2a181810fb6061c38382b71d3e3a2c32183d9079e0f1c13d8219030a0234108812b258a031c9f5855f03de05f2046c3d90caa060400a80fd0ca20f540ae8e9f0fb6150c0c383cf04f63a2c10c8185011a024c407880d0d2610c40c984031852157c0ea8e28830f060400b83d9079e09ec139835a830b203c4068190830318ac2a183df1d1600440c080550432024c2a183df0c5600440c0805b030a19a41ec83cf00aa09ec4688e9f0fb614940c3936519fe03243d283731c81061e2a1862b07be00440c0805b07b20f3c02a81ae830b202c404864b0c860f3c1e38184830318ac2a183df0022011474f85251d1606049798187285211f44bb8da308c6325a0c0c5250302150c4bb88508303150c29286550c8612dc9b283c71016202432583cf030118ae292880b1012192c32183cf078e040407f81808a4b3864046ce8b1d3e117c04641d38c2a0e749a8418f9882250a046c6550c9611c474f808d101e))))) (q (q (q (ReplayFast.packedGroup 6 0x4754247800107ee23a4476892712924c5c05d8281050e0caa360c01704b22d9c111842d04ee1a5427080fa865708248e9801723aa39e473a820723a21b8c772817d0cf608fc22e832b044609bc13b808700f61ab437a89d914520dd4270898f078e227c00c824c831f01f4104902b23964754247865d0cda474c8e8840d27f21174234845f1f86473402c845708b2135c30c84b880fb082481591cb23aa123c59c807d002e063c7b78257007e101c1fb88ed188226c411c81db04fa2df436049b1841240ac8e591d5091e2ce40c78f6f00fa005c12b803f080e0fdc4768c41123e2d9c8e8827723a61bd450186e3268a270c269827d0972189c4d8418f80fa08248e589bb081e063a5b8c4db27e1063e13e8209205647542478b3907ee23b462086c116fa2dd413b91d30542063c5b84b7584fa005c59c943516e92df6104866d23a61b8c8e84b75967208ec59c8209031e474a4ddc2092056472c8ea848f1376474420883f711d2249c5ba823f1dca474a5bcc30704792dd611c8b38940708248e891d523a621645014b73885628a426a86f293774df459c407d841240ac8e591d5091e2ce40008fc3003e101c1fb88ed262e01f47b780db137602ec26984b904fa18fc9be842e80fb082481591cb23aa123c7e1801f080e0fdc4768c411672247c5b391d11dde01f48e94a518a8a29425b8c3a704752d9e12b80150cda4df411281db16bf08ec1d38b5d865e00c200fcb390412007c7b7801504ae00fa00fcb390412006406d89b5082247443368259126e195400f4b59802a2d645adc33304752d6601d88570b012d5e218840294870ec431481f0941717cc3e84a038dc6290a4f9c211047127ae26c932b08f5279652f832f0255273e20793f8935b270c4e789f2934f1dac516401f81b6269c4da801f1359277623493f89363282c05489ea935726c44f289dd135526c650189b1016a26ea501c0a913ba280a5a8c259066a08ea59cc209040e465259bc66f15dd2cae28788d096531eac3d886ff0fa52c861d587f896331b5c58bc6df05824d22578c401080a0ade30b82b693bb02b405589dc95db50443e14aeb8b5213aa574c0011a6d2b9e2ff81c2959f117403a4a4590ca045a4e2c5fb0385220e11383370445212600a8267044511e64208848872f005413382248427105c1f440bf9106240a03bc213017e11f41e58209040e46544fe8f6f072e40ac8e9847904de0e1c13c8fc301ea036c4e289ff047626d4000823f04b201dc37d86a3138527fe1048207232a27f47b7840708021aa620791ca88f308241098207232a27f47b780bf08fa2a648e88a450412084c103919513fa3dbc1cb902b23a627fc1c083831532474405f847d079611e400b8aa5047e1aa406c8095013601648e684852396100454ec40509b22a72354c2091ede009441b883911be251435444798412474c8158f6f1f8603d406d8479135e26d435286fb138527fe10482270442005c11f89ef13fe3f0a566c401080a2a762c48430872f08241098207232a27f41cb91d294cf13842184a1389be1be24fec01504ae2a921cbc2091ede081c8ca831d23aa08ec1048207232a08fc12c89ef23a23b944a2883911ca00941f480d904290c7614b823c842b082422e846908be3f0c8e68279002e016404c4213817e0d841e58209040e1974337866d232a39d473c91d723a6474411e823b04fa08fc109820f042a095c7b7841713c60a5c8ea86f50dc63b9450989fd141e25144a1831d10722394620802507d20fac35f84c50562119c28a8611072e23624f1c20923a23dbc20b91d308fa0f2c1df800120560a844f191cd13fe3f0c02c845708b61174236859b07d203ec46f88e1012a20dc43f81a1036a00948a480ab02e927fe23480db07d229a401249e3841240ac8e88f6f082e474c23e848508be4dec8e588df0802101441b86fb0b12009436b843101b2036c055862109b23f0c4f1935727dd276e207922888f327fc4ed806b138902fe10480bf0cda47448e98207232a0f2c11e823b04fa08fc12b820f042a3dbc20b8acf031e3f0c8ea82972056299c4b280d9239a016404a8099071211b4566934907ee11e425191ca817f08241039195047608248e989ef153a2b3c7e18279002e02fa567c209040e465412b8f6f047e09f40c791d5052e40ac06d8a66817f27bc10491d3044e0e0405f909893df0824103919504b2474412b84171edd02fe1048207232a095c7b7823f000208f413e818f23aa0a5c8158a6701b2036c7e1809b012a11740058059239a10f447d88371096009c05f81c513dd2b361048207232a09648e8823f11d24a8c49386a98cfe1b8435483e8958b052484c4aa584460dfc1124aa38ace050254ec209040e08f48ca4a9984b208ea522c407082210048e549f786ee089a23cc9f714861a94522447588f2192423a4a5f802a37aa354c6a90d4e1a8c4ff46a993fa1aa452f4a8f80660572546c7610ece162c3c44a8b8c4a1fea534c83b11cd299e00080bb004a20d44244a63881e0fa2530c41114b705240134a558b924a72528c3fb1056049a51cc26104710ade2c482b692cb259422f88e111fa4db24e7c01b139d28be1d48627054a12dc0f984d30276100a506c6270c521b7a4fdc8f110720fdc012847d01b2034a0c7c209047e09648e89345031e3b924f7c209028e) (q (ReplayFast.packedGroup 6 0x14247e1889d04de082c3568a0f0f661c448eb87350e721bf4686424b841201dc8ea8b3904ae3dbc12c91d1047e083c8e984171dca251441c88e5004a0fa49bd80d908d2473444e8fc280ef007c59c807d00ee08f410d84ad041211f481584a3239a474c4f789648437101436d86dd0d36196203bcb39052a01da03ecb39003e01f41298259042f1bec9bf934880fb2ce400f8239058201f436684010df62ce400f823900fa1b3420285310802137c104829720561b1c160891f0cda2d9c10a8f6f085a474c00280171f86426406d8469137234e423a847b239e16dc22d407d842e2ce400f823900fa19b411d83a705820a1c78189fe842f082459c801f04720b0403e866d042a005c11d83a726460cbc13d83dc842b2ce411c823b074e0824552821b044901f616088871426100200fcb39123e007c03e801504ae2d9c10a8d4b0512284c37c84e3007d08561048b3900fa007c8e98215042e0a3c7774217967201f412b801f042e0a4c11c42158412247c59c807d16ce474412b8015003e472c55282150cbe19bc22e823923ae09f414b840d23aa0fa437188df251224ac4a783f90cf61afc29887690ed61f543af91d8842f2ce403e8257002a007c104932313ca09ec0748b5b00750856104891f167201f45b391d104ae007c11c829723aa1b8c51b821508d203a47e1407d9672007c48f82091ede0ab410b825926fa0a4c147807d0d2a1a4c5a885950302057421484e109b2474c10a89ed1372006c4e4407d9672007c10b937d051e0a4c15682091ede092c03e82879672247c10491d327e2138c26f84db126e28845a882150301085e215828680ef2ce410b823500ed0b8634f9324850f08248e8807d23aa474c3718f6f04960a1c00f91cb144628a424186f5239a0b04166805d01a50ab61048f6f049601f48ea8b390cda2df42158a290dea094c144c2c104710a1e10491d308fa01f48ea801f23960fdc47488ed124e310414382890cda2df45b942899672082414491d104b24df41118225154a08ec14982bb04350a2659c8ee51a6a4d12143c209002e27747e1424b84121aa211bc69523a1086e1979322842f2ce4104825304aa4c8a03ec2091ede472c59c801f052e4df48e88411047208fc35980a10856280403e88df07d2085c10d867f128a27ec02e8055239a11847e1421b840e132415686e712ae0a2210bc45d04122ce414b937d23a211a49bd8fc3239a0154056c69d0952115a03ec20923962ce400f829726fa4744208823904aa08fc6b5831d123e4a2441b892b07ee009433f847d01b21b8436e92ad01a60eac02e818108ea474c10a8a20803f08248e58e791cea40ac03e801f0cbe19bc33691d723a6474420680ad042e3dbc21589f5046e237c4719289125624ec1fb848d0902086c340867b04961a9438987150a3a145428c836b05c2230431d421b84121da43b5821b23b108de4fa82091ede0fa49bd84690d4e47347e18a29085a227210dcb39041240ac944883707ee0fe4298875f0ec61fd43f9830d21e607cc4ef80ab023a008a10bc40d1672082452f82d7213214741f588df11c64a2449d83f90e321c5c6f385310f6a1da48ec880b23b502b6104801f0cda47448e5840d23a619bc8eb865d167201f4137820f015a3f0c23483e927f2237c470847d12d224c435886af0f6a1b848ed86d70faa1fb411d91d905da3162056c01f041e19b459c807d0412472c13c8277015a10ac10b9323052a2de411b90f30612086a10bc2090cda4744206820f0cde475c59c82170475086e104866d23a2103433791d723b215143b58a25145a162c3c04217967208241828335134e4762056c27704f2007c10d820f041219b48e8866f23ae2ce403e91cb123e3bbc11d829503020ccc1828303066a00ec2c091d921e603cc2a2876b084e162452b401f967201f448f801f002e02b412b81db1dde08ec112829516b902b600f801700fa08248e58b39042e088c12c842b042e2ce400b822304a608247b7825923a21044360823f110640ac4fa80ad07ee23a495189270cfe22748e6828711d5227600b8059283a0262056cb3904a608247b7825923a2104436089b5047e005c815891f0156121405689df239a28041d6869d13c60602360c209085a03ec27084dd145228844fa82878d4e474a10bc2091ede40ac59c891f04ee085c360808b00f603ec8e884e109ae10445118485239a1a7422b421784123dbc1048b3904f209dc10b9323052a2de4879823d05da0ea418489ab23b211f4528820915890a0629e84e8842f005c59c8255113a08920c7c51d07d6045407ac86511cd007e59c807d041240ac8e5891f1f8603dc7b780f501b6007c1438281135e085c11c909913664d2c104838523a626a410a810d031d26be03e8b39050e0894552889d1ad6082459c807d26460a5411c489d96720cae197823a850f08248e5902b1f862ce403e891f01ee03d400f825908550a064d78b39123e0824111822113e608ec6b59099052a0cbc0c0838105d226a48eb80710a3a063e4dc8d01137903d66b580f481ef005412b81db1dde35ac112829516b200c203ec2092056472c59c91d5091e01f40c78281050e0cac44e81db01ed0cae27084d714450a1e59c891f0412101c20691d104b22d9c216869485032ce448f82090d824744206891f16721b0406c82092056) (ReplayFast.packedGroup 6 0x1a3c3748caf12c2160c496483d8cae0f5c345934883bf19341e6878b0fa207fc1008a1504561e345a48cd906ea2e7430a839d040a2a6c400865707ae1acc37b8cd50d6e0ae4267818704062b741028a9b03fe2e740fa83d7078a0a7415080a103be321c11a8bd900360ca43c7c0e5105a20f20efc11b063e38dc0ef422b83fe08043c9878f04551e360ff82010f1a07560ea8ba294f3280c47983f694bb002c34f85c90fbe13fc2fb8a57842a06120d6c3e711be238c94492cd07ee06b427542898802101420385310511294640e84ea946f28045ab4a2d83f607dc29e8124945321fc0ba4a25881a38b2511c7f90e821ff2510c13b0c4607ba509c33b0e521e22162c2c501f9283e02680029407081c0014a018806134c20249ffa74a0fd24fdc45909a2116a4fad2f510c24ac408b816905a527be003800526cd27b647192cd1375278e31487f893b30f8408189230b96274633185069387198c32e873106761ce24dec69f25fd203e2688707079e1c1c94e880f0a0926ee28884ea9373157420249a78d3a116a49dc0132525232e9428c412689221e1c7835311960772032c065110e24ea449c2590d29221e02284438cae193423888868147001c04b40659376028c221847d134e01142cd8887137212a4032889325de08140ff83d7078a080c298853d0a76366c6da80cf02860c3414e489387c2012444985791c79224e4dd80a308fa269c2cd92ef0a7a385a032c3ef0ca6195c00a842911260192443c2050402221a4ddc9bb137201144d88e7e9377081410080a30886011444346b987a607fc1e28203027a1ae409f46c18fda1b5a051c0450d82115c22e80a3134e00042cd8e9712664aec95192cd07d213b42068531080a39fa360c2050402011422486c11372221e00b809680cb019444349ab8a1e092c65340a387c226f44dd89d113b219144d384e50b3608044e18eaf008a07fc3268ecd0baa2a644f18e1b1c220be496380a3068636f44d5819493c714fc27692d913bf000432d49d987a60f1418949d1934e26ec1f084e50c8a193402289d913a208040ff85cf032a27761e683c506ad276607f89d19d9a17524e4c1ff04062af408f8bb4814708140ff89c9152a028c5c849c9840a07fc05380b11501271e06a8dcc9387011410281ff01a226e64dc8da09377011422b845d137526f6022845708ba0f8441989bb934e166c5958ea89373011c6e649b583fe080c07f830d027926ce203823f0d2d1b0610281ff01a1019610282010d822a7c0328b52936308140ff89af894a03424d6c45d055d26ae10281ff0402001c4d649a7935637344d38e8f008a172c71e80491b42081410081ff002e26b604b844301a126ae4d3804d1c7a172c74749a99d0e013c6e649a792ae01140ff83c504020f347478891820616cc448497383fe080c0808bc892af3a1c0288e3c92871ddc399493b9b4223060258e86913b1ed49504893881e35da443c0171b41220e43a898e905f18541ce81dc903f19ac3bb86968fff046c70b47f38ffe22e239ac81f05a91c56329864d12e51b06102820100ce01a453c4337882e10346be432b866e0caa358c5ad09d91aa60ca85f503851a9e21184008ae7399417e8e208adf0f441e4832f04f6087a28cc48f081a0fda28ac2b9099e1ba2264c32d0b0a053c41780e4891b15cc31f856e890302a41cc81de88eb0f7c1f084d3096510b619882bd046a09b21b5c32d0ee10ab631481f2846f16b427542158b1e161c20140898bb2175c30c807d8aae101203bc27704f2060200fc2091672007c03b823904760e9c044807d0cba474c10a823708ba11a422f8fc3239a016422b84a305420aec15f8098846f082403e866d23a219bc8eb8b39003e01dc11c823b074e0ab4203841708063dbc11b858107da0ccc099850f062615748e742ad841201f433691d123a62ce400f8077047209f41f488df129e08dc202847d15d24d148e684a323a908de47192cd11be25a4104807d0cda474433791d71672007c03b823b05da14c465091d90aba327c8e74215841201f433691d123a6005c00a8fc31ede11a420b823680fb085403e82ad046f082400b8fc3011240ac00a8f6f01b6426459c801f00ee08e413e800107d2237c41b884b004602ec0a4847d21e610149b285311a72473a03ec209042a00547b7807700fa08da156c209042a005c7e1846923a5085659c807704724f1c10a40899672007c03b823900fa0824147808908fa12948e682ad042a005c00a8fc31ede11845748237880e105c11b42ad8412007c04484a5239a11f459c80770472352c8ea827d00022df48e9845f112502261048b39003e01dc6a591d5047601f42008405080e14c42c480890cde19b45be91d70f4a474452e876b23b215748e7850f051313a4125d2e107d5022659c801f080a01dc11c828f04760e9c03e8215000a005c00a8089159a03f434980d116a21d5409d83128113082400a8f6f1672007c20280770476022484c80050802162403e84e1083603444d691d1027643cc0a489c70cea27443aa93f680ef2ce44f7820900ee475412b8f6f04b2474411f824b239a474c772937b11ca2512125c2090496474a143c05d094a115a125cb39049627bc104807723aa095c7b7825923a2095411f807d0dc63b945148945128620e44728931004a0fa41f580d908d2))) (q (ReplayFast.packedGroup 6 0x1b2c9d0459f8b0a0cb4401820107a607d41e68cfd12fa1dd4384870d05d62cc21b5c7b3065a161417f87ab100608041028a7b0c8a07d432b83d7078a4d245b582b9099e33f41de897d08964e341b58773261e1cf435987fc86d7265c10086570f661eac06e81ff0c9a0dac3e087c50ed617a478f88f70e0622fc3d7436b84020f5c32b934916d619cc5aa899712fa081453d84cf0b0a0cb440181ff1612037448f81f50d4623dc1b587c30c761c2c38681cf039624f4171814d10ca4b0a1b5c5850ca6191432b864d078a1ef41b5873d0ffa11c423d842700b2128c4d342ff900608041028a7b03fe2c2406e864503ea195c1eb83c51e460bfc3fc8a150c2a167c338934916d60ae437193348b3f07fc1008b090c2a200c1028a7b03ea167c5b582b9099e33f446c897d0f7a1dd22cfc1ff04022c2430a8803040a29ec0fa865707ae1bdc35987e9133e268c4d2933b19fa1dd415587bd164e24b436684c516c50bfe4018201040a29ec06e81ff03ea195c39e82ff0ce21dcc4b8897d133233f415882ab05722c745938b6b27421b2c35987e514290bfe39e80dd1e46200c100820514f607d432b83d726923c5c5b582b90cea1a9467e8b15163a25f4193820b166103861b488030f6607fc1008b09071e081453d822b01ba194c1e981f50cae0f5c07087ab142a3c8c17f93490f0e1e2478b8b6b0e7a1c2437182b90fca26744d2938f19fa1f0c19285e516621ca45b242ff81ba3c8c100820514f607fc17f8b6b0d4623dc1f98d91003a006c5aa868f16290fce10286570c9a080c1f9868f17b600ea1f9c205040609ac02142ff8402081453d8203107a1a2458a81878086006c6c840e18f66194c32283d3078a03843fe87f90f0a1a6c37f87ae81c307fc1008b090456080c3a987511676050c3ff40dd8c8a07fc10083c504061e2c07087f9030e1d4c3a8814301ba0bfc11583f302c22da459d81211c2d0fce0ff820302862e545e0811f1c2d0bfe0ff8203028619341e6878b0fa208140fa82010cae0f5c5ce8a9b19b22d2456e8ccd190e200c2f68375024215ec307831f072a38ac3da8e330eee4d2466a82b9099e236206ec78b0c8a0f143fc873d0ff619341e687d103fe07d4101859f0b5a169c17f834903aa200c06e816307e630945cd857b0a93235c48c854881bb200c0ff8203028608140fa820115fa29dc59a8b4702360c7c1ca857b0a9238ac48d89170f7621ec467883f01ba053a17fc1ff04021a2a0c3c0e10c9a0f343c587d103fe08040c382ff0d1705bc0b48791161d0bfe3c58645078a1fe439e87fb040a08043c682ff0d160fcc0b18a77099e13145a586c916851a2e1a48585065a19341e6878b0fa2075440185a70b3e08140fa82010cae0f5c0ef892d0ce225ec9a487710f6e2364345816314ee0ae45a5468b840a07fc54182b9173d0bfe32683cd0f161f440ea83490c8a0f143fd86b30ff21cf434582fe8f1b07fc1008ba102c62d320eac1ff04020752345c20504020fcc0b1839914ee2c9426786cb16950fce10281ff1506133c2628b9f0d922e621a4c1ff0402080c558816315710bfe1db83b50772169c2cf81ff03ea080432b83d70b0a077c496867112f625849a487710f6a1b9c5cf81631695061e3c58645078a03843fd86b30ff21cf432683cd0fa208140ff81f50cae0f5c101818726921a2c1a48b9d1536336456e8cd719aa200c1ba832d0b0a0ae426782ff111221ec67e81cd03920d3e17181a302990d2610281ff03ea0d241a7822b02c22f145e38a8907e62f0a345c20503ea08041018b4916de2db453d8ab716d60d241a783f390060cb42c282b9099e33f417fc97d12c61dc43da86e6830f1e2c32283c501c21fe439e87fb0c9a0f343e881ff040219c40c3835106920d3c1f982ff16da05845e242ff84561cf410281f50402201419685850ee625c44bc897d273e257467e868b03be1e340b086130c1e072c53d8b6316d20bfc15586d50eba2c8a3c6c6b3040a07fc544851505562f0c3658b868d171acc10281ff0d1605845448515098a2f0c3648bb68d171acc102820114f614542628b6b0d922d8a1f9c64d079a1e2c3e881ff04020eec5b787b91d390eee0b085ed178d08ae0ff820104062b040b08ab683bf201419685850fc61dca0c3c6b3040a07fc0fa820104062e7454d8cd916922b7466b88030bda0cb42c2877312f225ec4ae851519aa1b246608613098a24b2070c64d079a1e2c3e8820503fe07d4100865707ae080c50a880104561e345ce8a9b19b22d2456e86150bda077c1f982b105720ad41558aa119aa2f640c393a126921a2c34686cd19ae32bc6608585003a13340558925077620b40d180e087e708045a4864d079a1e2c3e88cd90bda0dd40ff8b9d0c2a0e741018add040a2a6c40081f50cae0f5c55e83bd19fa26944be87eb0e7a2b1466a93490ce20fcc66b8689195e13342c188d887e708045a4864d079a1e2c3e88cd90bda07fc5ce861504062b741028a9b1002247c0fa873f0b0a33344968775099a13143da8caf07e633041fe8edc958b07d467e896304062b741028a9b0ca60f4c267851511b219c42c2878719ad2af60ff8b9d0c2a0e741018add040a2a6c400865307a607d4194831f065a0c945ec8c8719ae31b441e8cd5099e2af43c38a130e7a1d5466487eb199a15d45d44abd8ce2) (q (ReplayFast.packedGroup 6 0x19cc1f78019085e2cfa084c205040203840b18a7713aa05b41a480dd123e07fc1db839d039a07241cc8395142a2c9459a84910c222d2c3c684cf0992006c4108b13113608d4116860f1ce61fb434540e183fe08040708b9d034a3354084839d073228542488c48821308040708b4903fe2e7450e865707ae069466a86f72692069c0c483750bda1acc1018add0212335c2c2832d0366081454d80dd03ea06a450a86150fd2268c4d2892d19fa13141558cc10d9a31220d4c65707ae1bdc1028a9b03fe2e740fa84910d92312466082ab0c26131446c41a7879a193429241a58406038456e810919ae161419681b304022d241028a9b03fe2e740fa83cd0c9a0ae426781bf03121f443e981ab034e0db41b881a5035231b460d88c70036082c5ec41ab943a080c56e8205153607fc5ce8201073a07340e48399072a28542648c49190e0bfc00c801b085a2f620d3c1cf099e0ae446c83bd034e06ac225938d05c6071c0a641cf8572073a0dfc2b90b0a0cb41ba81bf039f07440e781cb077a112c9c6834e837f0dd42f684cf0572161419688d90c7607340e4888905c6068c0df41098366038450e820315ba08045a48205153607fc5ce80dd0ca60f4c0fa83cd0c9a0d940848329063e0c945ec8c8718da20f43088cd5142a133c30a822b0fa61e1437281890e7a32bc2f6858303a508ae1018add04022d240ff8b9d03ea1c243948725199206242f3857f15d906ce0708a1d03fe2e7406e8201079a195c32683d7100e20044018d6f19aa28540c4879f09864d22084c0e10a860d940d9820315ba08045a48205153607fc5ce80dd0ca60f4c0fa83bd268e263c9c6938f113e04245ec801b114a332411587890ce20942084c0e10a860d940d982051536037441e8109099e33522a1ca1d03fe2e74100839d072a28543088c8686cb08040708b4903fe2e741e6864d06da0dd463686eb031104261018add04022d241028a9b03fe2e7432981f5077a4d1c9c6938f06ca32bc372822b1992179c2bf810911b2072c0a64365a71a112c2c185a684571c2439181890bda1f0a0d9c20515360ad415c8bd9107a3352070c0dd040a07fc0fa8201045603840b0836713d22a240d9862d0c6e18c42bf857b0b0616145de8bc117562f141b283bb142a150c2cf8cfd056a0ae45bb85e51785167e32981ff06520c945bb8b8d0e521b922a1c65307a607fc4d289970fce1cf43c287090e4617a21ddc6530c8a0f4c1e28751076b1e1c511878486cb07fc4f4820107160e445ca8611142906ce0ff80e102c2081454489e906ce08ac06e81f5040206cc5bb801b056a0ca41b28a15076a2f0c40384cf07760e2c5ca8611178a19d42a180e710a6227c0cd454386520ad400d81a302a221dc555819a87770ca415a801b077a167c2258542876b08140ff8a8903ea195c1eb86f70d9212445db80d5170e131451e838d1ac61e3a1b2c22b065208140ff816115120ad400d836703ea195c1eb88010722167c67e83bd0346269422580e70c5e133c3f48bc30d661bda0d9c1ff01c205841028a8913d208ac06e81f504020f34326836503660ed418f832d064a2e545e28b8d107a2f0c2678611142a1b2c39e8755178218343f389a3125a0eec375c7250fa51b2e0ff820102c227a43088a15040a2a2426783670ca60f4c0fa88550f0e4bec1dd8bc70f5619c43848f330f86264c4ca895d125a1f8428a46118ca619141e983c50ea61e1c51192fa836703840b081ff01ba08040d9838d07160e445c38b95142a08d430786110d170f4c1e283108c231fb475b460f87ae0f1414e44918cae0f5c36586f6836703840b08365040a07fc54480dd03ea08041e686570c9a0f5c0d982ab05722e1c5e185c30dee179435986cd0d962eac5db8a151652133430887d10fd20eec5d441b381c205841b2820503fe2a241b3822b01ba194c0fa8cfd131e0ef44cb88750896169c5d581b3171a12445e286e50e121c941dd85e98f862f1a248c0e102c207fc0d98b8d0456081454481f506ca0d9c4c78875077a112c2d38bab0bca2f0c4458cfd132e059448f83cd0c9a17a43e9872f09222ef20d9c1f501c205841b28367131e21d4115810703660542248c10909224a0a2f4c0e106ce058406e81ff04020eec5e386eb0f861c343528b8d0416062a2f2c65707ae1a349a445a7803a13340a885438346039a1b2c1ff100e20145e1883d178906ce0ff80e102c227a41e686570c9a0f5c0d9880710062f0c2a18bc6836703840ff8161123e08ac1028a8902ca000c473801d020e0d9c0fa8201077a222c24888f707ce195c32685e70366018c23d40e1845608140ff81f504020f343268b0914f60e3c0708b6f0fa61c241b287250e462cc45b28363064a042c2bf8d650b3e2c5441e8b6b05724cc22cfc01b056a220c0a843658c9a0f3410080e116de1f443e983650f3e08044eb897e86cb08041eb865701c22dbc1158b6d065a16141b2934916d619341e687d10fa61bfc3d8869b06d73a8c74b86e31d390d961008b6d100a19341e687d10fa61c240ff8b09071e081453d89d703ea195c1eb86710e8219ac3ba86f712fa2dac15c8cfd06ca0d8c58e93a916610bfe32283c50f3e20cc51140e183fe0804584838f040a29ec11586570f660da40708b6d065a161417f87ab06d619c42cf82b105560ae458e8b2716d6) (ReplayFast.packedGroup 6 0x5a4100864d079a1f4c58783690bc203941028a75003a2c2c26782b9100e274c1018aaf0c8a07d41e2832503361ff439e81a711ae236499d838b064e2bec3088b0c834f08040ff89d304062abc2bd8585160e0eec586419b81c202a40b781ff040608040b48aaf064a19341e687d3161e0da42f080e5040a29d400e8b0b099e0ae4403817101ba247c0fa8a150f560e447918f291e5e0ef446c86a30d6a1c44466857b1bc6325c2d8418781ca080407080a902de08140ff816914ea007458584cf0572201c4e98203155e03740fa8709030e2c3c2f083690f862654496857f0af616145828b07161a1ca41dd8af9142a0c9431c41878e12039410080e1015205bc10281ff02d229d400e8b0b099e201c1018aaf03ea061c392872f161a2c1419685850bba235c99d87750ce20daa0c3c64d079a1f44072820101c202a40b7820503fe05a453a801d16160ae44038203155e03740fa865707ae0f1457c8363064a061c50a8b2907221a7c1de8cfd089626943f486b715ee0a8405082e300c611dc13d8b0100de062a0c3c20103fe2be432683cd0fa21bfc1028a75099e274c1018aaf0c8a07d41e287fd0f3e1cf4334871b0e422c1458685dd0216380c0ef86e31c0d039607080a902de08040ff816913a6080c5578645079a19341e286030c0e16942d18605160e285458180e50ffa1fec3ae8757030e2bec34f86690f5e1f4c395872d160a2be408582cf1bf5039610080e1015205a40b781ff13a60f3432680e506d20d8c5878af90fa6042639683d881cb02a4070816f02d207fc1008607142a181458186d515ee0e3436786b304062abc4e98603160e0eec586832d040a29d400e8b0b099e0ae40b880dd03ea4c3c3398aff07fa06a432c8ee7047a0fd445b8e72803b0384054816902de07fc100865707ae1bdc00e86070c0a28543648b02803b0384054816f02d206cc08481ff0402274c32b83d70dee4d240d38b0f06d21784401820514ea080c55780dd0ca60f4c0fa892d132a228c3e1870901ca2bfc00e819b161a20f43c280431b221fb43d5419b8e1207fc10086530c9a1c2c2978b0481cb07fc100865707ae4d24338820514ea080c55780e50bca2c34579801b056a066a0d9c1ff0406080455785830b0a2bfc0728b0c821302a40ff80e102de05a410089d30cae0f5c37b9349034e2c3c1b488030d66081453a8203155e03740fa862f098a13345818aff02121b340728a1515ee2c341c882ab065a4cd2054c1ff015203841008afd02ce247c41141ab803210c20d4c7ed0ca619141e6864d0ad215c438381010f5e062428241878c8a195c258855d1dd5042632b83d70d921bda072c65707ae1a249a440a981c20d2410281ff03ea08041e6864d02c6182453b80a9142a20040728b4b099e04243e887d316521c2434f81870f1a1c8c3928b45165a17742bf810b11aa37f448a85ab0a3d061e10080e102c603945a5860903fe02a450a88010c9a0f3408487d30e121f44594869f06920cb42c281a9030e0daa0d4c205040229dc5a584cf03ea195c32686710eea25ec49685df08e22d02084c187040a0804070816314ee03945a584cf057207fc0548a1510020424304834901ba07d40ea87ab0bc23c8c79486a30dc62d0478b81a90f1a0cb42c288d9125a1efc4bd8774835308141008a7707e6364400e801b167e1a3c5894187840a0804070816314ee03945a584cf057207fc0548a1510020424304834901ba194c1e981f5079a193435987e91342268c4ae86e90ce206943e881d50bc224b42c2878d030e1e220d2c3cd0c9a1a6c59441878e1226749c789a303ea08042f087c3125a0dbc2bf8b2d0e522d12072c1ff040202a450a880102120814070816314ee2754304834901ba195c1eb82030dee4d243598671034e1fa40ea87ab133e268c4d285e11e464cec072878d107a1a240c38b1281cb08141008a7703ea0cb42c28775125a1efc2628cfd16860aac3668b2481530424102820101c2058c53b89d50c12037432983d303fe07d432b83d701ca2d2c37b934909221b2436281a7164a2d0c06a81a503aa0aac05484c51bb637a440187ed0e8237943c28de10f1a1db43b78cec81cb042410080e102c627541a480dd0ca619141e981ff078a080c07281a903561e3430883bb166a050c08d8e390fda0ed20d5c6b3040a08040b18a77164a02a426782b9100e05b43048349123e07d42c281ab125a20fc458896125720a3437484810cea046ca0041ab84020f3432685e1169e06cc3e841a981c2058c10081090c8a0f140d440e5821203840b1864504020f1407281a98ffa1fec39e81a90f1a06ac2f08b4f03671e7c0d241ab81c20d242c2832d040a08040b18a77099e0ae440381090c1207d41e6864d03be2364496867512f62c4c3b887090fa6075458f836f04162cb20d4c645078a1ff4102820102c629dc26782b9100e2754304834907a607fc0fa83cd0c9a0f5c101861107762cd40a18b4702360c7c715857b1c5e1b8c71387770fa638cc9cb81d481cb0814100816314ee133c40389d50c120d240fa86b30da21b545a180ab034a03943c6861107762cd45a3811b0af618d2072c58501c9069610089d5079a19342f085dd169e2d140c4c71b0fa50396102820114ee133c15c88070ca607d432b892d107e18ec4b0930711121ba424980e50ce2)))) (q (q (ReplayFast.packedGroup 6 0x18ba452d2e706c9179632d85e525ad228607492af01a2227e1d681ee903b2074140488ba6f22382444c511081a220e1f593a310f314f41fc487782aa05642cb803e90eb18f4323856a90e7025404c85ff26a9215630c93f490a703ec04d483d80a24042386c6a704c208e411d838b0e1920b647292d9101f4c6c1f5480d8abe100a405c45f14f91fce829850f209d1fae22d84570c2e17c42ea47e9a04e143c81047e7894211b23f2c0951b1202723f1c007084601023f0c33b0f111f6e100820501291c2e206870a8f6f0e041bf87b70fb51f7e28287c70a0d1f6e1e5838106fe03ec04a47c78b0e14ba125c281081e092a3e2c7b50f351b9e32f86e68f874b4427447c180a2208a3dfc8f307f11ef6825850f208d1eee1848295047909761e183d104ba507a3dcc3af0ec11ede04e84dd012917761cf818088db11b42ee407d894201f23d5c23d1b5608e23d2c26104751e7e3e380988f1f197c3c747918ed6160a210c42108051e3e2a582150a051e3616f877385f611fa3b8c45b13f620323b7c7f305a51db693b811f02291d4631e863f0a5d1d3e324864f0a5d1cbe3f687a68e5b18740f647218a061c842834725875a07ca386c3fd0e1a1c92395c5fb0a5d1c961fe869909aa1b3437b47218bde14ba388c54b083e100a386c2c10d3117ce2f987cc8e17103c7a347098faa1d8233cc3eb0cf21c5a375c9bb081a092a33ac45d0ce91ba695183648dcf1fb43b046e58b5610fa368c01f0bc34dd46a942b58cb6239432e85e105691b2e3ed80988d93103c1f5460f880e183c20146c591ca330a360c53b1bc51ade32d8437927a239496b83ed086e000a2a9c41f0aa6100a2f0c59b0bc11a962f785f708b11a8e02880028d1716ac4dd468989461012341c407135519d62cd81a48c97128c31cc45b15e2115a24bc059092e11b422b4637828e009a31ac54f0a0518c6206836a8c5f4fec1f5422f84fa08ba316c66111b918ae2e48481101e116a308c5ef0309183e2988de28bd317a493b46098846100a296c3ed086e13aa295c52d0c8e14aa303c45f1939180e2d492d68bd30bb43b145e58b3623942f0c8ab08b1177e1a885ad19c9177623781848bb7175400e45d986a216b496d42b7856e116a2e1c0590b92120423789bc8b63115c22d845d0b3623422d3c59b0b4b117422c45a388ba167e203928288ff082423f4583841222822bdc0511a9906ce0fd81b28adf08244874543809e3572084c10925f90d6e02b835a8a4b181c4a041df83f6077a28ac209141d133e12b8b5881ef236c07b44cd866215ba264c69b264905ee009817a839f16140e744c38d361b02249c05d135d09d6080827489230aec2e144818d3e1f7a23bc66d126d0f5634f83d488971c0c98a43f58e06202a1f9c3e312450f661d48a208777164450943b780ba26c21dac3b113c50ab61d882ac8733236c5b343958b2a1b921c5c58b0f490dd6271864a86830d0431543718c0221e21b7c45d08ad0db6287836ba72614ec6ec43698b3614c42834365882e0faa1a7c33d02b10d261c383298bf21f42193c66f05d2088217fc48f050a3142171c5db0c7a176215ac51325ad0ace2a283f884a30aec14d422d86720baa115c1fb064a4d1a0ead04920be120c82841d3857a0e9c11a829a83a3186c3fd41cf865a1dca0e6c91510e506fe2b38402836716141968b3283571c1c33441a992521c620d3c1ff0406001c09f41a580b211620cdc76b11a5066623e929e83171c142ae8506831312a44d341878fae1d32073c6570c9a0f8423840e584d6088a070c66b0eee1a4206ec66b0eee1a4a054c94f0d7d00760ff8201033238f432983d3040a07fc0fa8201079a193410180dd01c202a40b78169155e29d400e8b0b100e0ae426780e5030e1acc0738a15034a0e443e887e9161e26744d089990bc20da49c7895d107e1f0c37485850e1219c43c48b0c81cf061c35980e504020384054816f040a07fc0b48a75003a2c2c267880713a607d41e6864d034e039c28a8961125a17842ee8b0f160a1f443e9879f0e35039e07080a902de05a40d3818701ca080410281ff14ea007458584cf100e05c406e865307a607d41e6864d0ce2039c39e87ed0fa23c8c58785e106d21a9446a88d703164e3c99d87c30e121e245868675064e2bcc1058af881cf19c410081ff13a6080c55786530c8a0f4c1e6864d078a1fe43c3869b161a0cb43398aff0336039c2f085dd161e062458240e7834e1acc100820503fe29d426782b9100e274c1018aaf123e07d41e6864d11ae249443a882d12ba054407386e7254e21140d48b0f0fa6042438d8af902162c120d4c2b30d4601e20cdc6530cae06aa0c3c0e504020384054816f040a07fc0b48a75003a2c2c26782b9100e274c1018aaf01ba194c1e983cd0cae19340c387d3161e17841b4819b142a1eac1c88f231e521a8c35a86e316022c0c78b81a90af6160c2c28b0715fe2c343c286830e9e11c42228668835307fc1018201155e194c0fa883f11b2266418f832d0fce2bec586873d25f5066e10080e1015205bc0ff816903362be432683cd0fa62c3c1b485e101ca081453a801d1616133c15c880704062abc06e864503ea195c1e287fd0ff6069c38187af11aa249434f938f105a1f1435186a51602062c23b80630416039c00d8af2833702a40ff80e102de) (q (ReplayFast.packedGroup 6 0x13aa55ec45f15792e568868101246d2e368848101245d2e2619a8788970f458c081923696ff45a4081923c96732ce4081810121b52df688680ff22c52dde2fa818f239905fe29e817e887314f421c4b75a162040c84048cda45e040c8af46f18986233437886fa8873196c47892d9117e13b421c882296e703fc8a94b6fa0d6040484f4b6da1ee03fc8a64a13942641aa55bcab720d12dae880810124012da60af810496cf14f44af4b63a122040c83e4b5d820641fa4eac15f13a92d263e987a896832d245a081010cde43925a4c10301fe2d225acc2090a222fd2456d257020645da146c8ad05192d5e2888de296a72d4c081810121bd2d4e8be80ff22452bde57b81030202437257bd17501fe445a579c1f903f6043a0e7c1cf2722053a578c12102f12ba6206887893af431c08090748beb17d45748af113ae2bcc57b8b3f16a52d56337921296a72d2c081866f23152bde2068af6967f08243e04b35a3fa040487e4b27967e040c08090e095ff47f4081915295f7045c57cc16505a52bc657482090a222bc4579c5f50cda481a576caed166a04048334aed82be040c59a4ae9a14617d610485f50f82275a511c90327c1275e4eb8209031e19b48f7840d15da4272487c469121e4b0a4ebc18f0cde47d246bc14702f517d646b82090bea275c32d88e5265e41fa4ebca2311af082446b89d70be6196c472932f164d275e081818f23da03fc336818f213a47bc44490f691af03fc081866f0cda063c46b8b4508be03fc1048aff081a24d42f0928910f2275a46bd25921864474444925c8beb063c8a644f58a1e13d22f9c50f0c0d13d628e909e835b117c68d418f831e06b408188d70bea13d48b280491fb913d62fa88d7035a063c32e800b15e601247d4866d0cde3f6c7ef840d0a3a18bc23e845b08ae16dc2e484f50be611ec5748fe095e717d40d68103031e197400590810cda19bc8b19169081a1474317847d08b6115c2db85c909ea17cc23d916d15d3136457c45f58cda235c0c78ae9009217d47e54ae98cda06b400f810315e606b4550c103144719bc8ab48d78cde19b446b801f031e000c55088e71fb648fc8598ae92485235e0d6801f1022216c550866d02062bec5118b530a3a0b7c97492c311ad2d4e00f8aa1169b19b4337920a95f7063c57d4ae988d24ef20d6c1ad15d2473a550c00b00062a825a5c66f24d12d263379128968b19bc9004b438cda47ea5a0c66f23052a86206865d154101e67358078967f449407f917e9663051c5984b3ba47e19ac9224b39a21603fc8b04b35a0e203fc8424b338c4e07ba598c40700812cb608191489657040c89b4b2987da11742404b278206427a592c7ed0f612c8e2878280963f43cc07f9148963b11a49754b178092000a40ec20910392c5642d88b2962710344414b0f852e2022585c2090b5a0d446304b0988d201249414b078a22143c8684b05858e4d22581c5110a1e3eb257fd0cb27fe44b257dc66d1f952ade07f907c92e310344b84aab88d24b7a54dc0491041235e23491848f9b212c05c418f955610343388ab715360404081818f0cde0fbc32e800b213240ac8eb851d0c5e11f48e9845b11ae16dc2e484f50856476c3e68af98f6a33ea555c18f15552ade54d801f0206063c8a48ab7155719b48e84a9b835a473c0c7caab15d22be40c785f58412002c54d418f8202040c33682090cba428487d90330a3a0b7c0c78f770bea117464e4af98cda19bc00582091536482a574cae90cda2be23b7c51d0edd2be60d691fb081a427c57bc20915db14745fa48d78016235c22d4a9b8cb6103432e88f111ca2a6a555caed1556040c336820915822bce83f91510a3a2bc62068bf495db2aac081866d041219bc8ab8ab724152aae574866d035a08248fd840d1556453c07f909f21f2147416f83eb11be239c944886511761db41fc4ae98cde06b49004add86760baa3b7c2df0edd2b162e7845a958301344114abd881a4a0a4cac45d13292ade2068aab8cba002c0268a0f250623cc0c9c45d03260fda550c8f311ce2a6e1fb820d25bd265e2e4845d132d2a263b48680950708f4198823894f7392445a4a7781d200ea0d6c1ad0a221974005801f0bc92946074809492ab095c6a541ad801619744aa845708ba288c2068a3d0a1e06b251ec66f214d255600f8a23081a11f44aa4a238cda4282510c1190209287683680ff2101284e07f907e93eb08fc9e649e38b3633924ebd07901fe422a4eac11926510c7e0928129063e05424e9c55507e926c632e8b18935f14f49768878934b41cc07f9086831f05240c749a38a1e429a4d0c90b19ca4ccc4cfc16b0251267617d8ec893330c3411d499788b6265623e93fc93270d4495a498f85be04524c5c8bb131525f600189f5122613aa2fac0e9000e002c0d285f50c6525e6207897492e314441f54963881e220e287888292c3103c288888292bb01447124941881e0fda49bc51d24d1063e207818e924b143c48d492388be4ff248dc5ab00a2294248cc5ab00a2144c528434f869e00fa48ac63d0c9212c2487c0f507d923de43b803a91af002c46b45f58bea025a46bc0e91142187406848d58b5a4b5a469c511213523460a4841706ca29a401348a180162282466c65d118f1fb458b84c2917f14f41fd48b78a1e144485f48b18a1e144485348ab88fa) (ReplayFast.packedGroup 6 0x2c0b2820723be479c8ee81032136452c8e5851d05be0bdc93b8993117247ac4728b288003181c85180010c0e0dcc0b291d30cda007c081920716aa2f8c8cf851d114a3de412b823b05da2d721b9c60721460dcc303800102062cea5aec01f0206147416f8d971172218c4728821022a0fac028804b009e051c0a484071f723d9c0bd90149677007c5aa91d317c60b7c550c2f71b89181e0008aa102ca181c00f810317f641fa303caa102ca117c000801f086619bc081860722ae302453e460782ca007c28e860695430004081801f06e6117c5508b5d05ee41fc028881b0cb630fc64b886f16752a861b9866f0002007c0818bfb16ba0bdc550915696bb0dcc000801f17f62cb21b9c01f06e6426432e800b1bea42745ea864b1fee2ee485243738cde2d7417b8001003e040c32e800b182e3aa48fa915717aa192c81c9219009a071c142837310292d76000801f020647348a48bd5158240aa000cbbb0002427a59dc47d02de101429881288cf322d445c88b324f62394494867904612a8628e8d9725ca2a4a000c66f00022a8417b8bbb182e4802550cbbb239d28f617b8734872b100c1ca876291f3105c941409f8a3a0b7c04f8a928d17001c12b8eef04760e9c15083cb07a20aec0d6c2eb043d05960b281ad17ee46645ea9018835b0594000801f02062b0489b416582ca06b43458be523e11a2e00f8bbb15822bfa0d6cbe102cb00040b281ad18161a2c47c902b17aa473247cc51d0cda007c47c91ef1266305c95182ed06ca08ec12b8f7291f319b432e800b17622d0c5cc8b770de711f44658d51182d1a2e33791f517aa40e20d6c68b11f2007c08c8ac1003e1474050866d020619740058e3d229a4544325863922aa11f425084950dc6208c46581ed035a1bcc0578bbe91f3007c5608b5c8d17007c51e8aa10cde19b402681c7102a20dc47c823f04ae3df4606920a82cb02348e580010d1619bc00f8103011a05fc8f3851d05be2cec499893f10b6059408b4c1785be11fa5a1c66d0cba002c202840108ae18e42c484d911b610c2000cbbb02fe00045a18051213e2d1428e860715fd2d0e5dd919b02fe000460b8bbb0cba002c5a28b4323da3a3c8e7866d176218e48fe91ff08fa232c95d827d213e4ac411e82df2739306e336865d1ad60a5c9a14c1997c645e260bcbbb17f130560a48114981f01448e64c0d882e296a605cff717aa4272604c05123e9301e02891f0980b0614168852309fd300e005864b0946019422d4bff8aba297247cc23b04720bb447c4bfd895612740c245638ac612ac2024bfb88be014453e4a5d880a280432f8a5c882b105428b83ea94bb128452e4bf9811a477a5fbc08d232d2fd623083ec8a5b239496c852c97c701448a9488b91160fb25ddcbe31776007c5f9cbd92145293623e91530b5626ec526890c97e32eb45f7c01f00052fae027817e97cf173c22c4be597aa40d25f1cbbb17c302348f14bd185ee46ba5ddcbd10da22eea5dec20717b12eee5de8bbb17a202349128bdb803e2f624a6c94d08752eee00f8bd10a22002c15a8bd10cde2f645dd407988d2068c03c83ec97b32eac32d4bd7941e2eb25bac40316ea10125eac65d0016063a5e9c0e9012d2f465de90988e1b1c343044bcf809a4a0a5decbbd0cde22c45e44bbd977a19bc04688b70412181a5e0c5ab19e925ae0bc812105a9256e440817891f309f41b94813a51e14c42018405080e11f44b546e58b56256a2bdc6e50af623e42038812977b19740058bbd0a1e2f0416f876d08ba2f3c2cd8459011a2ea48ee4bcf84122f2e49c89ba8edb34e41f688e710ca22ec3b6499b8a7e0bec4cd8ca0979308244998de32546330a5e0cbc121392f1e28a902e8fcf116c3f38458884315442104bc1977a143c5e04bc58cda197400584a30c962ec420083c507ae0edc37d829b0db52f0e0e3932d09d52f06104865d0bcb002c2f24bbd947a2ea43378bbb811a479a5dcc897173d297e0958a5f176f0bb45dac2d708fd063e1db818e9763002c251864b175f195c46d8acc975b244c473880e975714444164ba98a220824307c60f16b1169e1f685a709d50f660058985052e0c7425683d901ad2e7e17b8232973708fc51d4b999d46063c81b4b9586a247aa5c6c16d09d92df623493ec96ef3a5c0c7903296eb101c23e867b0d7a1da43ea875e835b197400581ac967702348a54b138ec61bae1d58a8a8d17023484d45f585f6061a2f9c41f0aa2100a0d6c6a514ad063e14384a508020adc202408d811a19b42fa818f003e17cc48c8b8d035a2e522f9c01f011a19bc33685f5031e17cc3758b7708be354c3458d1b16f917ce00f90af216a17cc85c4abd8c8e193c238863282ff007c411408d8bea05fc55e90b50cde19b40c7801f247248fc91992450206103428e808d22c92af65898b7708be19bc33685f5003e2cec0288abd25d214749214b3b803e2ddc22f817f0cda17d468d8b8696272ddc22f817f0cda17d400f90b316ea10340289282910701442d592a882ff19bc33685f5031e05fc91f8b13248905fe4418889248648c422f817e910742cc206888321711b9602886e4811b01440464919a21e040491c468b91c64b3434546eb973214442fa818f2466443c07f91650b5624643758b3a923317d40c7891924652e662fa90b496cf315c5b34b978a26))) (q (ReplayFast.packedGroup 6 0x6ca340c46907d919f600f808912664a8c59d91ec8113022433e8b2c8c971a74325467d811219f434086af0f1b1a748ea46af803e0004007800b0cd213ec27e8403080a116420384a3094a11745e790448d031a2c044c67d01121a04007800102061abc334869d22a91abe08184fb0e0a1c0420284a3065a46443c6918e8d03022433e86810d3a2ddc15786810d3a198c279921a8d03007c000800f001619a4339c4fb09fa100c4d68458855f003c000801f0e0a15743348403080a101c2278c7b09fd02263408089003e0404081809f08be0abc29890d90002117c003915928560bec4998583126211fc95182d707d219cc69886ae855f0abc20146818d02270e2ae84031233101c405c01f1c3d1a06044809f82064532044c67d003e022404f893325462cec594409f803e027c34082fb126630049518b3b23f21dbe34d91f28d032fec8fb409f8002003c334870709f61c0420184070d02027c17d8c01182e4982340c45f00a239a204fd26324be0d443b740898cfa0404000800f0e0a15743348405013e022488d869b0d9e44843b382ed1801022604f855d0806101c00f880b2332157420184070002003c3828669003e040c338800712664a8c49383eb0a1213fc466823f04ae1a0451b87690c8e1d7c3d18088919b08945db823a9017500c17b89330cb6208c23f92a310de05ac1f5810b0245027e22f809e8d7f040488146ab8f662c9a33ec1030cfa1aac8a486ad820243cc00f893d0dc624cc49392851882291400780010356476450786ad0dc6007c8ed919520561f5c25286bf080209f42038b9b04711ab600f893d141e209c17e8e4b0462208c13e8247009240ac7b78fc3094a4aba355c67d0dc6007c4998927250a31045228949254619c4000800f149a19a434588cd08be2a4c35583e90a1214743d9840716fe270c405468b803e303c411467d8dc6007c49e88bb0202040c0008919166a275c86c82fb0cfa365c38091568cfb1b8c00f893300022cd44eb893d1176209c4a489270d66040c00382fb1b2e11fc16b8227044a09bc11f86ad147608c433e87b3080e105c3b484010e6612947b4868b2285275e00780010356007c9428c41127a22ec08089d7277e0bec27983511b2e2d06380922093af44141a88c010fae4af417686bf1a8643a2279c001001e19a408181ab0126007c49a8969127a22ec9df82fb06a2365c23f89d724420b5c29884f327ca1cda59ac6e3003e24cc4939285188229140819159001e06ac371801f1266249c9428c41148a24f40808671000e440c9118a0f06a2264c81d9403127e0b5c25291a5243e10042028d990e0213cc686873683571a7c0d549198dc6007c4998927250a310452292a3149a2cd448c801f12664a8c080810316820bb417d82f915ee435c9bd823b04ae3d625a0c01f127a22ec4998949124e1b8c0818001000e365c23f82d7044e0894137823f27da1ab433e845f0f661da4399917a923324f445d89331292249c95186e30002001c59d8b2905f6365c23f91f505ae089c112826f047e246259ac6e3003e24cc9428c41124e291459a480b9016100a59dc45f00a20fa469f8e24966b040c8ac801f127a1a8c8fb4b2785ae1ce2526c70709f61c042018405080e11f41f483eb0d7a117c28e925f0fae4982522c7050aba2dd24ebc69f0806101450084070942129422784ff003a14242c783eb030a239c29191930a2a419248cc67d0d5a1da43d9873290171d1439842b585ee4a3204fc15f00a239a42b3855d020900060468001013e426a000c08d013e0ad400080ff22950ad615a809f17c10ad6000801f101604044eb866f013e02348f3851100160ad2405c0011016014422f89190202275e04f8bf8923314442d5888a9017023404f91dc8e3316ac02886f388be222a000c09f0002023487a41658a22229204fc09f2132027c00081650de6443c07f91648de7059404f8001003e246428886f3123648ca379c09f0a22007c5ea8bd72085059604f8001003e05945ec8b3882cb2f6c0b2801f0202027c3798bfb245d1bce04f801f17aa2b0481f4607803e283a0b2c09f000243ca04fc001013e059450945ed900a06ca0b2cba9013e00043368b2716a605945a0432d865a03fc0809180865b438c081912682cb0b7c28e8209126624fc42d92a31252045c08a841507da0d9438b871906ce17b41968469029e32340d8409f813e059402882090c0e428c2bdc45f0af5181e000880b13ad027e0b28001013e05940af86f30c0e04045a58511149a0a22303c6f3000243f204fc09f0c0e2cd204fc2df0a3a014422f809f1526222c473816914891bce0b280510412202a0b2c6f302ca428a379c1650de62d54303c51104120b7c30346f382ca000459a416582ca1bcc33790a70a1e2f22379c16500022dba0b2cba9167605945e2866d0cde08240008b7717322dac5d886f316852ec68fd810121f52e668cd810121d1059659d80010cde2f541048b6b05be305c4c9893d0a2a0be40b2903096ef43fc08091fe96772cec84e4b5da232040492b4b3b80022ea4594d0f7020247b257dc34305a925f60058e670c96470a303c97d17560dcc45c886515f50dce2888bac82cb04045ea8dbd20162ffc8064001811a2eec000866f02ca477c8f391e30206117c84d914b003e147402892e882cb19bc0008bbb011a) (q (ReplayFast.packedGroup 6 0x1d7a307c45f0dc9168e16f876c89f71444103860e855f09ac21184fb0fc504de2d7843e81130abc0448001000e002c4fe81370b461bac3578ad312fa128c3258259080a388c09c823a8d5f000404482af13fa168c357800700162d4c209891f01fe43b2375d2671e1225248e145a3826e27f457b8b77040e168a09bc13713fa0abc0448001000e275c5d84137855e27f459382af0dd6473c0af8105040e002c49e89ad104e12942028419026e480c06b82f925b91bae57b86b313fa0abc0448001000e1bac57686bf123e03fc4ae90ec95db007c5764af793fa0abc1038b2917f62c9a576cb5d17f62d4a4bec97d0d3a470a4fec089055e27f22d1c00b09461a7460184010b46115a569c00b24ce3c0432549fd93fa1e348e74a4590e2239a4fec001000e47ec4ebd19b1d1e25224e1c777044e0d2639b83490e65247e723894922791f2639b87330f92149a44bc41b0ded1bae92b8eeb129246da27dc3410d2d0abe1578b6f000e000408086eb09f6225c157895d123e42324aec259129208ec1128223154a0f1432b83d305d64e8406e8312923f000400382af003e0cb484c4897855e022485041db93fa3bbc12b81db0476089415d83a7065606023c6c001003e001c19646bf803e2fea157c01f0202040c0448001000e0abc37584fb0f1a461c8b386bf21c51e3600080070112040415786eb09f6003c0d5801f00161e34888912b1c5e44d49e7894906a201f487792c722661c142ae85f30cd2100c2028a01080e1294222844f030a2c2427f85fb078e3ec227dc00f09461a7427d84048f1b1bac04482af23aa001c00081010f1a007c904832d27be46823c6c00f00021c142ae8669080610143c68407094a113c27f850907d6239c28a90368d7f393c4a4832d228113ee27d86688ce70894279caa505d50abe37584f3003e040c0448001001e001c0d586bf1672390c5c382af129245ac89c893505fa49ec4b482330ce51afe08081030112225c86c8001003e040c00382af065a1afc17d847f05ae089412c91368d7f39544a4914489e71bac08080890002003c0d584f3055e43cc00f800723a2476449a893d12d2283c339d1db1cee40ac4a484a5232a101417e8531030d13ce00780010dd606ac0808089000e0abc33984f30d7e441470b835112924b1c87444f3801e00040d5891f05f613cc6008c171681247e0038001003e0cb448f4949a6fa09641128b5f0445247e8d28259119919ce00f8101001643ec48f86630ce5247e279920c8dd71abc08191490d5e0224000800700161bac44b89c30826007c08081030002001c48f832d226d247e86b90e705f224d423f927b123d22b60638230912f040c8a846eb803e040c0008007001622b457b832d082644ea357c0890d16007c5fd86af165100c619580308d5f007c0008007001647bc196841323311ab61d5830e8827096421d417d8ec61d7c3758404811302240be909e87b30824196c89713ad05f6044817d065a19c40d9801f020600040038933124e0f648409089119a1b8c11f82570cfe105c7a543d98ce206cc85286ad003e000400388cd047e095c51d84171e990cb600f81030002001c49e882712920404000800f000e002c19686af09461a744d3840509ee19a2196c01f1266249c9428c410dc6291400380010202003c0d58413065a08fc51d8407080211f435e87d721510cb600f8001000e089416b8993213105f6044817d003e040c000800712664a8c1969081210623349bd82571e950cb60be8103065a25741ec801f127a2fec5078ffa92bb007c49992a30002001c86090b726f6233412b8f54865b007c9428c411266249c0808001000e1b8c522832d044a08ec11c832b27b90cb611f82571476101c20b84011ea211f44ae417d803e04040818001001e001c49e8827065a117c0be894995da42044eb8b6282fb007c0288c97103611f42d784130e0e4c4c00f89331292249c35786e3251605f2526c3a50ff91abe00f893d104e41dc84989d7216d104e00f893d104e42ec84b89d720f50cb600f893d104e41bc85789d7211d022600f84130ce22b4c04481b38016192c2518bae811324cc41a8ad3036602240008a4d047e095c19680010d5e29360038225044608ec11c88cd06560e9c526432d9f2e105c52d832c95a706cc044919b127a00045698b27a29e03fc87c4ad3904e001c4eb91ce9583013c818421b895a0a5c10d831c8a4b0ba411344138366022400f8001000e002c49988352546104c8cd843b047e095c292937b1ee9149657b8c0d1f2510ee1128223154a08ec11c832b057609ec1d3844300ed104e49e88270cb6240449992a30002001c8e789d708262bdc22f83e9080e100423e84ad26da40c2209c933254610549428c41127a22ec413865b1202216c000800713ae2bdc196845f15261b8c9f683e904de101c209822708020b5c23e847f15e60b4c35e843b05f21492526cebf0061275e17b847f123f394c118467d8e721cc419d8744836719f4044800b0366192c48f83b7158237524d6cac1206106ce04481b3239d21661038ac0836702240008007041206cc8ff88cd0d5f08fc12b8a3b082e3dd20d9c15f0112041408c8209127a24cc493867d0ce23a448cd91ff0a2a1b8c81884a5083210042029203080e21640978139258e0be451d867b068a0d2c56982470486) (ReplayFast.packedGroup 6 0x2f4423e859b070622f221dd0990432284c5dd801f0a7a10ec85482fb0cb624d461f92d912d2275a21dc001001e19a437e8bbb0a7a268a178c871104e10ea0ecc53d027229642be865b144a0764178850f0a1a142c402877511e221bc2d0897b07f228b4204892c9347007c4d18de297cb1ddc4d68a690b1e193c0708bd78d2e26ee16586f6914f229c54942198432476c5eb8001000e26ec8d390ab16b2103c0ed8f80937708645eb801f23b6196ca09903d25764b34430929915363f54855851116b226ec203840f02ce3e0446b811097c701442d5856e97c34a6417b92bb187e21b44cf4bd784322f2e5db91ea8bb71a745774219843216b400f8bcb2131086600f8be10bb600041a885ad003e08645eb4be18a2223525ebd2d72576142435586fd2151176e2d6801f0bb62f5a5ecc2df21492f5e2d68bcb214d26964d28bd097ab14243554bd18dfa1ddc3984bc997a24452355d2b1130e0b4c355879a978f4b345e2c01f25752efe34e86f6977b0c747fb4bbb976e426a5dcc81323c12ede2728b9a976714fc09c49fd93fa20825d7c6490c652ea60258fb297372c245c6c08923a52e1e31087f6905f1bf43bb817c8f3b262c3ce414b81122bfa093c2d7047e2eca057c2f7041214fc274890b12264ccc93d89691176000c76081271c9608c43a693b3277e07dc1c7814b015e0aa4400882f05b638da4fec53f13f90cc6198831093fb21bc96c89fc82df14fc17d820925ea15bc43692b1025205bc9df4b7f85f608244118c3f02e207625bac2fb0a7e177a4c1c51108ae116c22e859b13052dce81e897f20712da617c823296c730441194b5f808e3eba5aec69f12fd260e4c189ba921f2dcc87e47e385ee243a304c149024d0abe2308fc0825f0abc304826b025e1f8a0ccc65b25b206625aac17110452d2e00393de9687174c00e495f84b2088a0ccc95f0b5601440cc4af79c2e2bda58acb1524ed2d062878b3b8412246a51ec20914792ce61969198966b0d4490b496b84124a9c97a856f10fe4ac44b54b2d8a1e2eb2407c50f101d2ca628a903c833314c40cc840496132c24593c08923f92c4e07f915a961308240448bf28bb7143c96b45278bf6149a1acc3c50c9a0f341ac85da95ef001c4a490fa95db16ac8df4ad38a22179255bc6210ff52aa6169927706a2441417b91a694ef040c86c4a698eee26b439985f90a4d28860038a7693fb2e347604289809a071c14492f493db487437f92189337266c85249d789da1e4c3a648bd917a1f424d2c7b318b5266e34e909c932716b41a8895b809a071c4ad92f492fb2c4c3af494d8eee038434b82cb1e05243e485891324f622ec1188e53276523868b580ff222510ee7608e4b015e000a15bc2fb18010a26436812882734aec4b68186811302245ed8089056e0a2421d813921191c7e287899a83671a7c22d413997b600040af84e50366288409c41b3801e001c005894926fa09641e283d7076e08ec15084a30e3e25f209cd0a1000e00040ed815f0ce206cc470847d214a007c003800103b6232c13e823d047208fc51d8407082e100c09c8f5a91c3002c2008acd0c92190432b84d90c72115434f85d488772f6c21d908c917b17f422a4813902603d41b2443b97b610ea409c001000e275a21dca13023200040078007087625249be8259078a0f5c1e983b704760c4c15084a30d3a22f4202443ba13210ec850457b8c92190426c85d508a910ee003800103b6007c7a681b30dd64292144c2b701120a2440988e10af6001c00081db0016007c368890f087609644d2937526f5243e7a480ff1e95238600f8089056e204c144857b0bc22ada2bdc089056e15ec409c28923322db484e91cd0016001c000843b04a6096410b8373102647cc10d8bc6919b00040038049121d0a26000800700160a24466908d087609641298217211a117c00f909911c229f402790a504363fda470c0070002076c7a686eb21412336144909c9027007c0058007000210ec12c81db1ee647bc8e686eb8002001c20b8b9b11991ba6374893283b7236c0ed42898002001c00586eb1326117c144843b047e09641298257042e117c2888d5311c223f447192cd129a16a4000800f13da086c4098d39009e14fc81d84c9207927b62888f7b11a24822144c51123420a2440984ad13bf013c80c45a38a22168a4c9c5110002001c0059199087608fc12c899293af05244688e5302291bae28886eb0d66144408c8001000e002c4ef89d712bb001c4ae49df975246a24ebc43b047e264e12b91ef11a23dca375c45f1aa623944ef88128d63354c2d489ec8c1f1bf44d642b78112183c37582b689f7455407f90fe856f0adc5de800b214a37d432542898a220a2215bc2b7177a284a15bc001001e0adc27d86690d3e2ef4103893524f6001c7fb9415047e089416b9099132642aa27dc001177a081c49a927b000e3fdca0a8233047e089416b909905f2264c854870321550ade00584a50802101429882b70d3e13ec10392bb259a1ac485544fb840e144427d88d523b5243e4878d3300f126b63bb8736856f0edc25282b7050d25f6251869d0c96101433487eb0c8a194c554491f89ca2da2307c6eb0c1e02245098b6d040e1782307c2070112183c5de909c8edb144438c91cc8dd71e340448bbd21311b9620b824706ca29a452d46af8eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf41a885ad046e1764486891305ae4c3445d80b105aa1ecc17687090f3114b628484c6886f16742d0852d06a208dc21b891311760b54176831d205d16861a8820909ca168428791bb05ee177c16a853111722614a0987f28b430d442d68237086e244c45d82d505ee46ec80f84ad130a100429886828b3b492c28785d905be42f221dc3e10d3a2bbc34e843b09461674a0d8401080a1d6c3ab823b0d1a1b5a2cec4e502be1a7429b859d0a1e168417b91a28b43128c9b885de8b3b0d4411b85d9086e244c45d82d505ee409c16f8ff488770d442d684e50b3a09646a585a108761ef22d0c5d9086e412c16f8ff88b3b0d442d6859d02322434489930d11760b5417b8bc90f8a46ca2cec8b7046d14de02e84a50fd610e20ecc66d03b114b6288850f218510de1a885ad009a2f0a0ecc1d90a2210dc855450d8232082497a92b1155110de0ec850f0a2214242d68351086e430c263c6fd135a2f4416b87b305a6262c3cd44378a1e10dc29884c7087220bc1a885ad087640e2285c3e12711131e26384370a620d442d6850f0a120824285895b134a412a285c509102622dc37e8777135a2f443af83830ff618f43e844c786a2500c2d68509023210dc29884c70dfa1ddc4d687630ebe0cbc35644c78a1e13948d984390fd210ee026896a886f16b450f41d983b210dc8fc853123d610e45948bac8873129420244378412378a204c4a5080108ae10492d716aa30fa0ecc20911a9063e507903c82cf4f4c2ef410580ba063a058c6fd1285014e08280b1163e02c408280530412284c288865b104614b45b6405382ce0414058822b11c22edc0ec853b143a1444274890b2512014c34f800b07f611f44c1422b8456014a0b3c43902cd064e478819282cf04140588a1282234d1463583f6820b007c0b38111020a1db40b38111020a2f048574167803e059c28880530d3e17920b3c105213104468e9810582be139421b8511020a10ec088850d0e3208a410480530002001c0b384090ede076c3758f7282cf014c5db8001001e001c99284c723ee477431891ee822310ec21b85110412142c28688cd0e32466494c893d1f8e01344328b5925ae40bc206840f02ce47bc7b9811104d6051c510450d887610dc2888209123647c2285c43b086e14445db88b30e324772263c94904b24a041e6822512fe0baa21dc4370873014c34f820915a510de02984370d3e2cfc84e4437886e014c007897e886f2eec21b84390a76429c850850f081a377a21cc4390002001c8468df5129110e65dd843700a600040078007018e143c4bf90a6818f14ec063443780a6000400793252151102e48988e70a1e169a058c40b0f1a4264104840b0a7a2d5c10480b087731a7c5f3431f8d3e2b12058c40b0a7a2754029878b0872378c95d865b10461434285886d259a23c451684ed117e21e430284c1081e16d4490891d10f620a441f831f077202c40ee441385ee082429e92bb0cb6208c61f847f10da23c41b18129117e184c058888688172edc8e58bbb0412102c00080070cb60f642888209176e10ec21b85e1082510de5db8437249110ee8d585e1235d102e029869f02322edc00584e5177604142e7845908ba34e429f91e904571a7c1154409925a46621a9d1dd1782478a179c53d05f605bc140817102da29ec9df42818a7a2684276422b8002003c99240c78f8613a4485891324f622ec06393b2843323241a940538432014c5898053220a007c11582f30a220a02179c05321550b6e3a584070ed21a5a115cbcb00a708642638053163d07668ae80ff220d06c60fc822a80a708640ec8511098e014c4cd40c785ae0b3c45640538b4225ec26381d90a22086400f8001000e10cc34e890f09f624f432d8b59250a208c6f192d710ca209c45d88e5081a102c20483f118824c3429b859d07da11a416d80c7068e1e4c36186bd050a201c0298885107e06c4115c1fb0221031e61f82d308760b5c063822a85b7001c2f580ff1c7a45444a4913684570b6ca0a82f314ca014c412827f110a08ac0d881108f8714ec3e192bc92f725ec26381d90a2208644cdc01f0c062db24bdc1d9003e2b4a2f5caf721d116862638219176e452c07f90f4898f076428885a10bd607643c684c69273161c3b1492da3de3a1c4a4478d8a2216823bac2f724f9131e26381d90f1a1dd245ec225044e095403b481386120a4c11e4775823214445db8001000e22cc3ba919703b6104c34e8f7112ba2ee2209c0070002076c0058f910826204c92348b3976e478a453d1dd1007012c7e2479783ee07ec09147758b52229a33cc01f1bc5131e26381d90a22007c2f5828192720a022f5cbb72395131e0ec8511098e16865e38280898f0764288801f176e131c52c91e8898f076426385a10a222edc0008007232e204c2d1c1db1ee11686000800f15de1cf45db8001000e16840ef82ed232e08ec12c91e08b43494c8d98ee31291131e2888bb70002003c2638aef05ee479c29cc2df0cf2365a263c2f70e7a2edc00781df23ce20cc8f041df8a220b7c6a485a31b2e14e445c88b310c623944948117022a0fac38b85eb098e077a26dc4db137510ee40088030f2d076610c8a1308762eec00f85a12152076421c899a8b432eec21d801f0a7a289485086630002002c32d84391bc623c496c909d0a1222c445f84ed135a) (q (ReplayFast.packedGroup 6 0xf8490686c3241619bc17042b587c2014c0088017005a02c485082b51f950dce2cd92a300064b7c1a9c0450b490ad62888049103906661ef9292824f01643254121844e049c111402d805a0ad40cc81208597086c6a582818596085a090c12106a640bc14091f686a70ef4090835306e60f7c8fb871f23ea47c46898492877b04848fc8b750c610486090902f0a2a17ca090c37302420d4c1ef83bd23e2124e02991f309263dcc20b8b592139124e104893b1f8e11a49f6826f14bd0ef61ef8c1b09910dce05891ee82430dcc817835302be024c27282e307be04640298563102607bc8fc8671041216b41a88613173a048439a43738a2a16d42964353967e466405891ef04120bdc1a991f50cde17ac49e80170bb10d4e287853921390ad6016820906a505be10482b482a34afc5568364805b00b40a883bd0a2a0dcc026816f21510ef627280530232057c05883bd07c217a40b7903a877b0f84082805d094a10e434f84010b1215ec2b684310c7a185c49d816b88f611520a8c02d02a20f848f4853f05f6177c5ae91ea82a300b48f38151016247820a8c71f23d100b60a8816b005a0d1628a8209127900b602983e109ca04640af80b1005a17a41a2434b89461002016c50b020a017425284390ac6204c34f84010aa207bc2bd8431005a124a0b5c34b02d60d121a5c0530a160d1402480171f8905ae026902c82a305440b58b7f234905ae0a880b104120bdc0b591e9241a0d2c81d804d05122054298927b04661a2490d434b87c2014c02e8011002a42a47bf822b8a221b920a8c22b02a20d2c32e81050cde406428a8b2d23450d2e0a8822b07c20b841a590190b6a469a1a5c0b102be014c272805d0c09054611583e10162082402987090cba04140a8878b068a0114026804920662dcc7cf850f0c5a1ba47a043458412208a0a8c2f70d8605440268c012079054617b8209147a14dc3ee92f506a20d2c1a283230486091c4368eb51d7240f433783bd038e0a24910938d024614cc16f81508e130f8417080b104561c24022804d0162057c02984e50c0a1a0c81e460587c2129421c80110802154400a86048e130bdc1048a3d0a6e1f7440a835105ae08fc93d920f044a4afc00a8f808d8740cc2da920e8457465c36182f70cde479c287822a8d87465c05891e10d8601247e286eb802e0f62361c5370fba0b5c11f8247044a1ab600a8f708d070bdc60046058af610c2140c04d02dd059e26f93a0816302c410482f316ce059c8fb816701620bcc1408f7f12c242a2140c2810c0a131c0b380b105e614f43d282ed0bbe488a302c16701620bcc302921f12c63dfa0b3c0b104122d9c140816707323dcc4b0909c8c0b0e641404167850202c41f0866d0732096417081670c0a1ddc41980dd08ee1a7426f93a127e208844f9822282cf14f44b181671f01184e2d6856e8c0b3df420792210b5a26ba140c2810162181417991a4850302c41048b670c0a4664058860505023db44b0908c8a1b137c2c48428850302c4140850d0c0a01247df804d20320f842cec053127514361f086fd0cd6207428489ad05ae0b842864281816214f414086130a1e2c8c4b1881d1216244c2ce8f6c8c27468c302c53d04122f82140c0b104122d9c29e828123ea143c591881d1216244c8cc859da66622ec17b860485030f843098683050216740098b028d0714f4029850f164620744858913009a4ccc45d860505ee3efc49d90188c0b267c16a459d80a60a0428886048503184c29e8053103a26448d18fd108ba0bdc2ce9295034a166c1404613809222c440e46058a7a142c84a859d84120bdc144903882e319b44a440b18b3a14fc0b883df0162046402984e50c2618140b78be30ce301140248011002e3f1a309c2090a7e0bec14483df00a605bc2f4c0450092004400b8f9e8b3b05c405886310b3a02c408c817100a6139426386050bd240ea2cec1710162167405886130412487c49291f68c6306648fb4613816204640b8805309ca40ec302c4390a16017425284010836107c2b6863d0c2e188c22a8493010a11ea2f4c5150b6a0dcc86a45b58412264a2cec515175a0dcc28790d282e305c42ce853f17c64772263c3e1098d167610481710a7e0bec144805302de01247e2902d002e142a0b8c0b123d105ae29f820913fa05bc45c93bf02d605c4999890b09d9131e34f8ecc82d73b040b5816e816316d4263870301621ddc3358051041216722dac0b10412249410486a31206220c90944c78162131c0ccc2090331167659d8509135a0b5c41085b517c5131e05885ab00a22d042ce8b3b0a1247ac3358351098d16d629888b90bd1167692a835112d514de1048aa0816302c429b859d0cda0f7c2da84c90c0a1ddc9be825908ee037420d93f08c0b19c410491f5125a143c00b8bad0bb32c5c7e345b58cda1c0c27285d923ea16d42f9c373213917ae1048b388bb31cf433885d88bcb09ac2f0c015044917668cc82f703be42722dac8bb0be6466417b927705ae29a22d0c0091291167605891dd0a6f19b40c741d99226239c2d3418f8d3e0f8499240b1816207640c791f88a5b0dcc862418f87c21a7441991eb031e143c910418f89ca057c34e8537041210ec0c789128877128c27584e90b3614c421bd309134d08de6af8908816319b41a885ad03b210ec21b852d0eee) (ReplayFast.packedGroup 6 0x1d6e00f92828e8b0814101803c8893277400e40e7803e2082048c01f25d1020604080910892039c008871980a63a3a224c0810886112407380910022000438c8668866f0cdc6c3840f1db111261e683c508921a7c1ab801c8e6b2e0c39a8a91016a2a1239ac20503fe2132397c645040a07fc32b80cf01a20a5c258471f8ca619140ff83cd0cae0f1400e835b06a91c661e683c5020613f4384c3550039179633685e485870b0c13646e58c6208f41d681808d8b10349d346c388c2222a356c1bd02b11a0641583f88ce31e1c3a285910a0518c611d82bd04790cc63e78a0b0c261f420dec58d0b26140a09ac2c901f9039633680e48263161c2fc8184825b015c02c85d682270ea40a081ec81f30f845ee4087857e1b7203fc059002101e627180f880e701e474680730a2237ca039c6311c2a07ec0fc81f700fe01cc07f8135025a2afc0de8aae80e707ec0fc82ed1cea01cc16b9277022637ca039c0791d1a19c43408e7500fe19bc6cf86ad1d5a07e40fe8d09044e397413780c71cfa0f7c00880451be606c4039884510bd01fe73a86810ce218c470a81f500fe0c0c18382570cde01dc111407f80f23a343568ead0d0219c43188e1503f207f40fb82ed1cba021c09681310cde031c73e83df0022048403d807f14e9021e3568ead1cba01e474686810ce218c470a81fb03f207dc17683310cde031c0908e7d010e01ec1ef8aaf026a0042198c1fb03fa07dc536803b07520cc2356c6810ce218c470a82ed061a39d472e8df30cde06c442e886324f622e493e4681802637cc6cf81b110c2238c1f684691d3519c675380791d1a19c42898df28ce33a9c1768e751be607ec0fc8d9705be044e45c8863022518c603c8e8d05da37cc3cb886710b610fe28881b0837710fc423807480f30bb473a86710c6201e470a8df305be3a9c68480151946397411f879710da226411840798c6219c473a801f07c607e40fe81011be60b7c75380150cde0044113804504de01e439d8d9f27a201ca03cc6311cea37cc00a83e302020044022867105be3a9c3378397044e328c0fd81f903fa07dc71d8079037629d40198aae83770e1403f81ba80f309bc380810103ea0ea409d80770a063a6c6cf850900f118c617686311ce919c673a82ed05ae18c66f981fb03f22c54087462b90b606c2309c52307b5177619785dc8c0b0a3c6b04295852a2de22f9d2bf048e225460645eb877e005c13d41bd8bf606f22d3ca57097116862d091c9227a16bc8db45a18b4216b42d4913a8b432bb48a342f18d4a0bc22cfc4d50d9a4fc229cc539275a424229cc51d0a224712248c0cf1666034a21dc5fb26a9104e1e5935481f30b3407c43db8e0214121b9d277116a4a24159432d874e0b040c042f384b219b4110849126f90bc62c38770858b1a6c39742b58bde161c30b81848457012c230843e84130d448d34207840e011c5b140b1850a4752057c66d0cd1000e17b8207000602bc32e869d127a11fc41382d7257e08c411f83d90442005400b826f1ef63de45be8f38815f000c10380af081a2ba44d788e906e623ca057c20710460114001805307c202bc00886ad0456426a057c04500a60f84008800305ee0ad41f08015002e02c42888539015d02c67a680b103bf105c95f82871136117498040af8a2202bc3728f7f166e3df2058c0b11f4d000e15a8003040e14f4a0c82f7127a30fc6f1841310e2209c45d8511069a1e5c17b927705aa0d8c1188b4d0eea00547a68df70489000e001865d040e077c8f1865b07b2239400b909b04123f120efc20703be143ca0c86c50cb5077e32e8207058a0bc40ef800506590bc634f869d056a14fc0578207126a25a485285f521550b1610392070cb60f64472801721423f2c104c5110d01077e17b84e5176a1a742d086630cba0bdc103893d07b2209c00b9279046209f411f822103be1294069840109c20b120efc1df17ca486c119903a83bf40e4119921880070ad4178800303be0ad4178800307c20bca001c2070946000c5a684a3040e08241ed853f0fc613b42cd845b08a6011422e859f08010f6e25182b507b50dbe7fc80471f55000e287843b1212244c951800307da01141b743db87c219a41ed805f1306429c57790a887b7456437e915685e30ad41f082f105e6077e1ed82f703be426a179d1e105e60f6e057909a85e3041417b83db0a1e0bc42f58233050a226c0b788e525b201142d345eb856a17ac0578ff68bd70bdc0ef8ff685e30f6c2878207206e17ac29f82f1118917ae17b81df21490f6e17b820707c217ac1ed9033207220cc5b98bb3207517ae1039209206e4864419921b05e224f2104c0050c96128c22d8065041102be28880ae8bd31c1c60245df802e22f20b2c20702c9176652e8a548b8701643f34083800e020a0d5c3e1035516d66038c188b571a7c31545a58e0e170a267c3d1099d168600a93ce8af719b42d0456d8cd62f42299c04f10790ee602f83b8863f017c18f44978d3a125a296c0131c25124e02f91368413116c22b859b08ba0822122c24504824cc2104c2090ade4a0c298840707fd0ef62888f4c85e747a441991e68163011c7fb402d805a0ad417982b5005a02c41048b6723dd0bce2068889135e16ac84e42b5805a14f41048a2505690b860269032856b00b417980b1056a011402e881d0a1e))) (q (ReplayFast.packedGroup 6 0x15ba0b0c1ff040604f44c6813e820f38f432686530a523a3c0ff83cd078a080c1758709020e043455f816106aa2b6a384c64d0ca614a41e683c50a221ffc2cd87088fff08045b284eb00ca1f4e5f7891285d70f341e982eb0c9a194c294851103fe08045978b8b02c6058496d47bf86b207fc10083cd078a22b41ab805f03290d6632283588e3f07fc101813d027e0bb418685310ace399c76a80150d730814101803b007a08fc203824e88c72fbc3df4449831e15ca221ced50032194c32b8429081e093c337823f048e1a5c780442f88c206ba18bc4631039083e10281ff153e2e9c0558ce681770c5c05d8443085e1ae46a5872f041e1c7c22446b98d72110c3228657096610bc05d87d3119622923e9c6570d36231a35cc8b3085f0c5c46d84430c8a195c25887d307ae0f14150937d085e0f5c1e286450cae110c25887d305420c5c46d8d770d7239fa217c65707ae1be4329842f0c8a12c46e98d711bae37746ed8dd1082231c23e9c20503fe0f341eb88d501a1110e1e683c50886232c1aa444388861ffc05d871f079a19341eb827b002e1cec452869b1a261fb45a44443862e02ec3ff855d080a191432b84b70fa64df406584428fa70c5c05d87ff0aba236c3298a368e3f1c1438188ac8177238405d401b840a080c5ef8ae300362a7a05dc0bb08851ae63e98e9681770c5c1e983c501761ae4189823c8d7302ec18b937d11b60f341eb8dcd1aee3a5c3e98e7f12e61ae236ac6530cae10bc19b873510be375a05dc0bb0daa1c7c4b98e7e8dab1b5470b471f879a0f5c35c4449801a112205dc6d51c2e002c0ff8203027a04fc1768eaf0a6209f44d4831711b622f447d8dcd1d0e002c242895311da4c5c05d8d7701b6368402b871f1c7a166c52548bd91b64a244b4874b0ed222f46b883f9080e104423b8dd6917b236c4a983f91b02101c20884771dd91f4e32986450cae0fbc20884b3085e1cd236ac3d3078a04641898e771d5e26a418b88db05f61b542988df5102a35da36ac31711b626a43e98e7f05f6236c32983d307ae0f14101823d080a08ec15086d504b21e1c45e8df5029235da45ecad515a21cfc56b47d38232194c322820503fe195c1f784b30ae21f4c45e84851df60bec2a28a96917b194c08c864507de15c41028203117a22fc5e68d8f1caa015c6da80db14e6046c54a47d39ae2379417d8545102a36e218bc7d3062e397a3e9c44300160f4c0ff83cd07ae0f14101813d027e0c442b086b8862f385c47c87d3119a0c5c22180050ca60f4c102865707ae080c486822504da109c01e48cd862e191432b83d7078a1974470934911992436002820504060b5c105803b121a011429b490d8ca6195c21782031d7a35ec7618dfb0822091c61b48f98fa622ce3368443001a002c1e683d704f6015c45288b32625238622183cd07ae235602a827a8893112433448cd84a212cc36d46438ed6190a462cca1112325b45e247d388860c5c3e9800b118a224472f48c5808a23143e948b7919a3b4445b8ee0919b12142478ef4918b0f5c1e2829d0c8a195c25881ff04063a1c7518e7f1c2e12144628ac9170a04743cc489183fe080c09e813f05da14c475182ff1cfd1f4e10281ff0c8a195c25883d7078a0a744e344498c8a0f3432683d70d3609ec09684488f53229444888ac8d770fdc5f788f28ae7040435d4317879a0f5c13d8017119622941ef82050cae19341e2820306aa22644b98707062e1a6c68984430cd21f4c02a866d041e1ea4128934900761fb436d847d119a3bec6c08e651c4237f42b985f31dd923361e683c506aa00742cd8957088223f4a158e76862f0c5c75148cb879a0f5c3ff889100ae09ea3ffc3cd07ae1ffa464c3cd07ae09ea456c645079a19341e283570ba2007244cc645079a19341e28898912307fc10083cd078a224218bc31707ae0f14359829d040a07fc1e6827b1b9a015406743178c8a195c35980a1096e0c5c1e683d7080a15743ffc4430d7309ec00586450c9a015c4564443879a0f5c221827a862f195c35986b927420c5a35cc9730d721aee32283cd0c9a0f1407f8898862f0f1432286b30ffa231432b80a1096e0f5c14e83d303fe080c18b86bb15922e143ff8c42918b0f4c1e683d7078a231235dc3d3078a0c5c10281ff09121aec77d8573188923161428e60917f071c45ec1ff13922e42051c2050402002c05148b7890612246e848b3914a19143268707115b174c38f48a58c8a19342eb8448913b00ec130842691330d545a141af8a3a024200fc01f035d225600f8cf28d83007c36044cb803e132a35bc01f0d6d222e00f8b168273007c09c4889803e2a6a301c01f0c051f0600f87c0910f007c47c46e9803e1ba2144c01f0511221600f8b1c9107007c5e7487b803e346a438c01f11491a8e00f86a290bf007c512484d803e22722a1c01f0a85211e00f92d6907b007c4654825803e4a7a411c01f147512ee00f84ba8afb007c2be481b803e206a410c01f14f9207600f8c969033007c7124815803e3722408c01f26d5201e00f88148fe7007c40847e9803e4a9a3f3c01f25e91f8e00f893c8f9f007c49947c3803e4a1232dc01f0cb51ef600f89348f37007c40c4799803e4a420b9c01f02e51e4e00f89588f1b007c4ad42c58e060b123b7c3cd078a0d523b6c45d0eb51cd610281ff0e69) (q (ReplayFast.packedGroup 6 0x352072c48526d902ee07388b9277d026e34f8a550b92002c22d40718e0e13fa035c4730801006e035801b0cae1934038847a810305243f38861021d01be00a80e480d7195c32684710035010e22e8090803b0bdc090401b80360f341eb808100c6010c00e81c704f601ba00ec01d00d60ee471e4043803a01ac1dc8e3d00d6010c02e8dcc80870204024801d00d61a7c10281ff07ae0f14101848108ae11f404d8dd5076e02b476a8bef11e60fdc203840f081a360c780804305ca033a04dc06b098e006c04d853d1cfd026e035801d0d3e11642cd80810092041a040cda100d601c602c808080d7026c460806b08c211a4778406b8392007400d8071017601ac037811d023638f40ff820100b616cc74782eb1ced01be037814280d70804101806b156901c66fa801d0392373471e8e871d3a2fbc4738a9310220c5c3ad850908fa121420393eb08023b52035c20504062b1c0358a7080df08140ff820100de2c040358a8680df08140ff820100e201bc53a41c9813602ec00d80490fe62104445890303fe07d410082031ace3a1c6fa8e9d08c2068c4428b1b160201d455a85170a3610f41588271039607242628a1681370814100809b1b4102b602e80ac828708140ff820116f62bd40368a7e8147103c53c4065838e28a43f4401d803a1c643df401d879a0f141ab801d0c8a07fc100864d01460f4c0ca8143025a368400e80650b363a1c230881a898f0edc6e643d3879a0f141ab8e77114a0074032859b003608140ff8eb71c7a0d443c68dcd00ba0edc73f80d101ce11f43f488b910fe0b5457887988147028c6d083cd078a0d5c73b801d09f2040c00d83d303fe08041e683d7078a080c75b931f1c7a0d440d18ab115fa04745a34473880e1d6a228c44900e9050e0ff820100be050c0cb4449908a1fa2040c0170101006e00d8e1688871c0c3b14359808e11a43ad435588be208219bc04b01cd0a8e41a87f284db039c44d41a78b36041a0b0d2890f79006e00d8e768287172c2e787be8103081410087db0102025a083c7d309d901860bb887f0fd1006e08389731cfe195c329810712e6018421381430e8a0cdc00d8065020207fc1018443027d050e083801b034e14c44b9806100ca005419b846280c3018400a810712e6006c0308161034e13dc0a18657000a1cbc1f1865308520f5c1e2866d26fa19a444986c70541050e00a85c9000a0f8c32986570852050a11ac0e71b75050e33682590cd2050c34a40618036041c08083e30c8a0f4c0ff864d078a080c030813f027a15841888011025a2324107c66d12bd050e32b83d7177e1ea2030c061020e04041e9820503fe0f14101813d007604fc130814280c3041c00d85c912e604041f1865307a607fc32b83d7078a080c214820f04da1c7409e8311002201849be8235052e1bdc34a86990cd61e12030c107003617342e4806084db041c00d810103fe080c38a813e841f081410086570c9a11c404dc0bb0135006e1e683c5003a0d540ff8201020e04040cb8005040a080c4b983d3027a0f1409f85610622112401e853106b2142402f80bb003a0f341ab86570c8a194c1ad805b07c619341eb826d04720a8400d87410a5d006e326865708e619142598337041e35c46e98d9508c2006a107c64d0cae11cc1028201041e19446d3848513fd09b60ff8201020e04040cb8005040a080c4b983d3027a0f1409f85610622112401e853100be191432b805b0966074c36a810702020d64329864d120a080c0ff8107020208040cb813f06b213c41f1801d079a0f141ab8005040a25cc1e9813d0ac20c44224803d05da14c402f805b008a0d0c334869b0546041c4b9826c8893194c102865704062274214426d916e09b2221c53108c50d661e683c5003a4dbc28242a39bca039c5f7896f11e61d2c1fc876908ee1142136c53105aa205c45a4161820e04041e981ff078a080c0d3813d0287158418841079d1e09b4083814301fe023422441438546058413681ff040604f42218359027e1d741768531167a050c3268ded17c60bac6fe80651379110e0ff8203027a0bb409f85310e120114175c56f01ce166c45c8afb00390a8e0a18ea884db041c1f7871905d5050e08383ef028603fc175814301fe1efc33781ff0406050c07f813d027e1d5429882ed136a041c1f7826d1cce1c7c2218d8284db07fc10180ff027a04fc3ae853105da26d41f786450cae0f5c3848005001a017c02d84c909661bdc13683ef0ca6195c21486b91cda132c732426d840a080c070803d066e195c1eb86f907a609b41e282a30e6a371c6ee8d711bae230c1238be90d6a2fb2228cd710822375a0a1c359020e0fbc0a182eb0cde11261ac818f1131050e0a184c70ae5050e3298107011a1bfc1f7864507a607fc10184490ad21e1c0a187c905da0b5c93b88b911ca014c7808f0525be2aac22e80a31b5111260468448820f3a3c029810685d7194c32281ff04064eba083ce7f020e3a3c0ff8203027a04fc29882ed05d637d4288852909d20b5c4848913254622ec16a8343003a174c22887468ba70014322864d0ba6232c337822685d70bb4384876f05d51c260ff8201032a065c1a189e28a5307fc101813d027e0bb42988d46820f37d474781ff0406041c07f813d027e0bb4298851109d2244c45d82d506860bae00e859b00ca) (ReplayFast.packedGroup 6 0x367c02682f71b96210c07485310a8a29bc5408ead068207bc3b2409b80e61e9474a840d07ee23a442d92a31be62bcc4ba82d71a123a9a03ac09b00ea1f346e540758c5635d40b7840d1d2a101c03a8d9f04d614b20b7c80725120fdc04dc62b1aea01cc04d8e8500ea367c21f8e8d08fa12142418dcb1d420c749578e5d04fa05cc0808e1502de39d20b9c43f1d1a0f8c49d409b87aa385404d80b98a62114204dc62b1aea01cc1ea8e1500ea367c21f8e8d03fa07dc04d847d0f32201c35d85451096101c75680b90e0a372c0bd83410ec5026e21f8e8d13b2026c0b98e3a8c5707ec0fe840f126d0f560fd81fd07aa35d4277c40f004611e641c865a87ab10fc74680751b3e06ee080805907c6237203ac1f903fa07dc23c8dcb07aa14c40dd8e3b0fce1fcc3cc8881108211f40ba80750b3611742308e8500ba1152228c1fb03ee246a0ddc1bb0a1213ba0ddc43f1d1a040c0dd83db1d4e37cc28e862a87ab10fc74684ef0a120f5471d8103037614021eac4ef0a1239d40fc81fd07aa114474241bb887e3a340fc81fd0b36172c7428461037513be3158df288f324943e6847d08f224b428489391d0a10fc74681f903fa13bc49e8452924b24e474289251c761f3423e843f1d1a026c0b9ceb502e639d23e6c1fd03ee1f3223cc9391d0a07e40fe81f70d3a3a8474d848f08d211e2492c92d0a1224e4742843f1d1a07f40fb81030b96017c4a185070a620bc434e8ea1091e24924a1c43f1d1a07e40fe8663174a24f622e80751cd60fb2496c9391d0a10fc746893d0206172c28285010cc614c41f9847d125924f671d8e7507ab10fc74681f903fa05cc3f98eb510822b3c1ea493983f207f40fb8461090a11e603a8479017124de151802282e707e40fb835102e524d63e68dca8c5718ac3f9437b887e3a341f18045009200440818e3a83871c24488837b038524ce08185c50da924b60fe81f7124b02e498c83fa811b0234008485d83f607f45798023106e217232ac1410caa1d8a491ca890ec524862fb8184898f1214263443f9be610fc43287e2923b00541ef8011008a1f9a48dc80726660492228c46108a1245e552827a921f1fd41848a8c921b197c484c23b044a08e435a8222920b0a4c5bc48fb881a177a1b9c2fb06e523e620681108ee3117c3b84111891e0442475c70707c64c4a470c64f266d236e02780e691ab011c06d87cd8f9a201a030c04900c1223e003883f8aba17be28383d78a06101450086190bde08540c240e381c6223c0ee437786ee0f5a2a3c83f122e151a466c41122a1232e2ca8784912f1a5c44b8692919319b41e28668918f016417548c38b2224e2460c8e512e922fe1df83cb053522f60448198916f2f144c387c491672e4c66393be915b1c1428285030b6e15340c24197833e065c1bd8ae6914b11a4531489d8b5e206a44cc305061201da430c2f9257d21562de87a1030a137c36b484588d221ea40bd16f00b23eda09ac0cf026a035a408c811081a4e52408cdff22e11ffe6ac93a314c51fee020803b09c2109a321c4170c850e8e0cb83a30339190e17c86428ff314c49e483ea8fb7117c43d47c988be23aa3dfc48312451ea624185de8f1f120c40c478991e223941fb820d07d11d6e32f85cb0eb6141a0ffc65f0ac207fc38e47878abe08023b8c48510391c5e38b876f92521f3a3adc65f0cba172c02f82f10a09080632f82010a0d1d562e485048beb2e4c2a288ef12da17d20f7c3b103dd1d2e07f80f88e8f1fb434d86d88ba71a7c2e9415b806a056a3a2c64f0b16100c25c4735877e0f2c150472f875e1fe2393c3c30ff11c7e02880491f8d164e2c982d0859b012c0484087859a021a38cc7fb0bb61fe20eec38f03b91c5630e81f087470e8c0f941ef8c5207ba384c9ef0af11be62fb84d903091b968f091e30dc6479236ac7050ab2141a35cc5570202304c30e813e8d6b0e9c00d46998cca2372342c161272504d626b81348caf27ec2af82d1094a128428086a507a5194e4ce93be8ca3505c5e2464d8b2a134c0c2464b83c204f2322c40d1f0518e61a88f808c2318047c1840d1f11180620b89da8bd343ac878853b21d9177e0b083f68bbb1ef4944929b086a0fda2ecc4d10131044e08981f089eb13d445892008ba716f422c45c38b862c1c49b45c3960e431a2d9c461246516ae30c840480f701ec01d4593801a4c4a08ec13f028a164c08e45a783c204fa2bdc08d0cd115ce0cb837b06ad15be17b9279260604a2054c6e301521ef21c4c60107124d52294c7030d362c92278c50310aa141a274c3df002601bc336826b025e2d8401fc423007d131e2d48824898710341f3447389a6137c2614031892e16f40c2401b803600c2098c01b02610cb600d832c85e3006c178446d80361dc215ac01b05690f5e00d85dc87a7006c2d343cd80361b921e2c01b0af50ee600d85de82e3006c0b843b7803618e21aec01b0bd10cfe00d8bfc862f006c2ec43018036170a175c01b0b550b9600d846c824f006c09342d18036192a03bc01b00ed0ac600d835c84e7006c180427180360b42102c01b04e5080e00d935e830b006c0c2418180360602100c01b080a186450085030f1e18420ffc30d04761d8c342833f0e4e16443c4418980ba06220fac3ed03974a8c3e741c983c230d40a1c13f023b0ccc0ae4107874e)))) (q (q (ReplayFast.packedGroup 6 0x1a742e388548537128c20081270d3a1e9426c89eb05362c1416381db133d0a6e14d892d044d0a6e2c984a3080224b434e87a527821bec36d86d70fe21e8400d829b08a6088c12b8a9c935f002c168401b803609424d6d0310006401a4cbd1cf132e40c233fc2470cfd265e28a914e8363128c34e849b132e06c2496c00505a1107e20f8184886f128c34e892d0c3610da163d34b04f60b1c36d49a984a609540c043b984a60954337884b07710cd61c583351196100a036c06d12a5269600a822281531f5c0544201800208024cfc8bf0db5248e298892290af013c24286ba890f14c470e42bf8002198424340c18002267a020c005008200ec06082bf10ad268e02f810305d5268645f934a933f1574100499d802601fa4cdc8e725a5265e2fb847a93270f7c9a64577867a2a3a2a3c60b07e215dc2a3498d8cde4e1203fc3e100fd1d263b588910e91262e2538184930f14842a684fe9237071c02681491235260e4b98154907b08ec11e823f04fa20f24bdc2a3004d25d68078051203d07b642881ed0c4e10124b9c33d16b520f641e8d3f10451a46289867889b71a5c26d869092d72f5c34849638b6e06124afc45f15260fa42848407106907463bb86af0ec60eac0e8434ba336306c8fe90310696257c8f6434b8696049c168805f080e3f248a784691105257e8fe845f18362b0441047338e661ce42c893f692bb257c4ae91ec92bf19748fe80890cda47ec082903112c6257c02280471f9218b47ba8247082e0fa446f883724f600940528a3492c70f7c8fe808908d23f2400b807e92bb47f422f895d1582257e5a281af213d25761ef91fd01124d4c7e4804b06a9256e377869292b30ea4588495781924f0a4a9cfb31f860d447ea409b80ea026c202494d85760afc43948878eee19ac06e869709be10a238cc04b08c2221a32bc3e10e3115fe080865680cb0134032439d82060e72085c57f0215252602787708e8b16543a24645882e19120e4c0ff0391250e335894c91d31904474413780a204da018c5c7006124f61f085da927319b45a540f792aa03da062c62701890236330808c8d5f1bf435747558e0e1d522d3c0ff0b4d15ee007857a83b700540ed412f8cda04ba49bc4ad0801223e382888e8eb7040c3ad478782021e1a37cc58f0df110fe21f8e8c80eb01d473e460f8cda25721c1c7770dfa19ac39883830c1d21d629e885e874b1d9c3b08875074a188c2c58184926b187c31086de925b187c31086d6924b135436f491d8fda2a32474c64f074a0c2c2b445518c3e06142a884b090d716242708184895f0344257886a919f134425c85510309228628886c0839f0bdc17c81ce8bd30c3c3b1453f8bd214fc8da853d238d14fe29f85452359086610c88ce913f013c8e6486b893e0612433c6211499212e17481809087123c420c16107f520d62b68ae101c1200677b865a8ff3004c0cc479d8f3a4efa3e6c69f0b92114a326c55d0942193420147a580ba0b423b7c7050a0d1c9619c93aa8327103443d81930cb51a6620784830d75177e20885de8923015407484908c57103477245f387be2c24008456b85ee17ca28fc33d02a913be1898181058e03721cec5cb00be2e9422a86630942125428285070746161c2fd818485ff151417e82fe864b13642ca8428839b120434f8996829b034444f80d28217042c192851f039a05321cdca1507220e741cd8b80818b0f7c1f080c5096511460b082b287ab200499a43a58c82193c2b5437b8096206a08bc2df022d0d6e79c82b5809605fa143c69f08a507ee206897483f3001c186865483ef0a1441e41b188a60ad4202416b80be1704320863d02d505ee3b18761074a2ada0b9c05d05d505be3b78de68247134c27080d0817b000432f80b9881a1fe470e4073813601d473e840300e6026c21f8e8d0172040403a8e7d028200bc202809b00e610fc74680b9020205141f181fd03ee11f40088045019224d205cc0751cfa01cc04d81fb03fa07dc70a80b91cba100c202823b047a00dc01c8a6d0c4e033439240b981720bdc73a40b983f607dc091886d1789026e03a8e7d087e3a342af8e150a6207ec0fb809b1aea02e4092886d017a040c48e40bd808a01d473e843f1d1a157c2ab854b1c76012402680511b3e372c74282e5050e12944508698817301d473e843f1d1a157c05c8e14813701d473e843f1d1a157c70a853108a201d473e843f1d1a157c70a80190aae152c29881fb03f207f40fb812510d6219c98b883500460084203823f013605bc05e8dcb067e129424e8e85009601446cf8e3b020616ec0db815706b6031453540bd80ea39f40fe81f7008e013c05e8d9f1d0a09f409382391d420a1472e416f80ea100473e409b80ea34ec73e407583f601d46ba81fd09dd01d603a8045087e3a34039809b08fa05bc003810302020dec71d8e151cea367c02680511b963a1445080e90b82034422d862303de198c34f87671d6a0adc756416f813611f403a8045087e3a340b98e3b02f605bc74283f308aa198c22e85050a120fb44738865036237ca0b7c43f1d1a0f8c0b7417b887e3a341f185cb1d0a05be025804f02dd05ce21f8e8d07c60124026816f9b3e24ec6e5409b802a026c03a8045087e3a341f180108137026c72e807300ea10fc74681fb03fa07dc003810302020dec71d8e151cea) (q (ReplayFast.packedGroup 6 0x3b34a0d85898002062a236c41108d905ce2c48172811f15e4047870888db091c411403185da00c20d2c5b1081e22aa018c0590d3e0f84264844b0dce162c01881a508de11b2253c40f0f11104e02c869f0826115c22d85c705c9104e02c84a70df60b942e940fb878e104c07d49bd8026014c03f41f7891e07da310c62113791f4e024804d1f3d13ae3e984ea8bab105c4114233809a08ca2dfc3cf0b7d09b6136823089370be4103418b8eaa295438385c90d3e062a180d1df024e47fa0c5c301031617542fc87af09361e9a514c04b1f79289620887a894470be460b4a1782c22502386c5450a8518b6000862c8cd70bec61f4423942e4562140c70704e909861308a390e1a108c353866b0b3e1a5210dc93704360a046a548ed88c22082317c62f07ee1424476850511fa38d2510d2891281287e3cc92b710491e8e2b087a2943b08fc3154819809e206250bd151118a455a509c701083d283e044841e94171c044c549ff9a521ef24fec18508360f5a417c55d105d27d6416865a93c701140bf49dd8c361faa367c7770dfa277437e898b0832159c36786ae93bb10642b3897c898f013c26349dba59a3b2c35549d99406288a20fcbef083d27561f589d197de239a4a5c8df1296257a0e7c585039d009e41c80269393091c22649c78a221ada4e2c40d0bbb177443d49bb88be03924cdc40f1015265e40590148c6f157c4cd43d7932e100a13ac55f04ea04041eb42018a6208020a0c141047e18da4dac259136919ee33d8186936b08e437e80dd0eee19ac4c582c10d8e225a4d9c239047609f417684bb1a9e04e2446c53b1ab113a611f8239047609f4176888c818719bc1ec407985f208d407382d7113627d4651403f802a09ac35384e9264e00fc06180789363159c5518a370b321d8a4d7c46903e90db6207836c8f471c141f181010e3a0c340ff876f0ece19a430d87a327e926ae0e5897890571514159882b0c11268633781db04b2221a286c2590d26143423b499fa51249ec1fc89b3046103d607a8c14846709b4119499b8e0204041eb8c12932f238c20049918f461d7a41fc705107d262e335941a869f14242cd834e92ff0f7c044801082230a14088496f8a421702362c5310a121b122dcc5b90c25206624488189243105c405425b89a22482078c0f104b600ea1a7c55f0202140201ec34f007907560ea896f24b61214928496f891e1224923496385f20bdc88f495d8c361d9a2b9c573033d0d5e1e183cb06ad24b632781588d531aa40cf48e38a960cfa456c6250fed224626a86d890ab0d448084113822604fa178c7050a0a0bc43b747fda3a62cd48a947f1883a06120abc1bd02ad1fae3af8b890ecd1f362af810102851eb61c289c48c8319045d247a58a0a002c22a45c18e0a22b42e085048f43040c4e88ba486530df4194476d8b361aaa3acc35105a51bee24c898a87570eac37d8a8a8eaf40bc14291988e87466c14290308bef04042ad81e902390e7602f85cb174a115467f839c8b23040497b414382860512138c101023901c6138807089bb17c42fb8500810b06142c58591125d00ae16484dd010a00ac07e46dba0b21b8c82b46578db6472a1bfd3c106fe09ea314c6290cad1cbe28385010e021d42393c00103b51bee0c787fc8de3136421346e18e021d0a36dcb95229519063318504894701740d8818508aa0b941e78103094511ce00b807e860318f4320863f0c2e187c1808472873b12941ce468d8df21002344c05d029a21ac200467b92de21bc30445d5a5fe219c95945c386861eb22dfc4b90f99126e035849a8b7b231c2c4c0010355128e0a680fd27ce0f0c9dd449b8aba219a21bc51d035306a43e7441f9206266a1a5c65b091e508218fc2ad07490b46500841f080508de02f85bf08b5069e11b84ea824f0b44251812700d61a2434e84e50fd610042038045034e1db422942d180be0b420d3c531034d0a6e3ac8b2080d7128c14d806a858f05c48fd429b824e0b4402f829b0d12185c2ea86490946100402c892d0d3a0c7c1a58281058e19b44d88727042d0a063468280858f088c55282c686970c7c09382d100be0a6c34486170baa1924251840100b224b434e87a507c20d2c33487570dbe2c6434681711342088a18fc29b0d12128c34e83e10dae0c7c3ab8669069725741a5431f824e128c34e86db0dae10dc397429b863e0b4425193090802152c14d81b0863f128c035c69d134e114c022845d00d50a6e320812709461a7426c84df08ae1b6c36b93090aba1cba0b1cba3169e058c66c41b18b82258a093c3e1024e1a744bf4127853626bc09381b10eaa13d43d2869d09460c7c34484010b12126c23985bd08a61174298840707ce26444cb88e68b27072c1f44473830a11ec30b84528537128c20086890b1226bc14d8755263a1f3214dc4a308020a6c37886890a621a742398401080e170c2c984f51321170e90183e911c64b3469c8c9f21a5164e1f488df168a47ec273c96912561daca12867b0faa1b8436b44738946100434485890a62101c093869d08ba114c2cd85c70b7a061426f84730dae1f542738fcb0b863fb42c98fee8b87170c4d58ff08b87164c7e844e788d2139a2c9c8912849139e2e183eb11be238c4b492cd09ce49a4932942524d50a6e251869d0b261bec14d84528df7128c20086890b12) (ReplayFast.packedGroup 6 0x162453f8127009a039c44d80b7232a02c472540b785f629f411991a680db005407c406582320e8c0a5915902960194044921480cb04642678a7f0b120e8c4ba847300ca100c51b84050b1e11f4280859b0acd019608c8975099e0e8c53f81270b1211cc026880726661fa498b860711ce071c2988a2f02522a1c23e82ed08022b3411e840709b2192413e8453016e198c1db874f110614142cd878d00da01920a5c1190746162453f8127099e01f43fb897509ca066c0ba8403146e101450084070c8e1d1423e814b0232133c0f68093038e28bc303879b11ce09f411e8a8306260efc9aa84950ace166c50a873f174205a45864495800e002ca0e83c682eb066c0008a7f00fa1394298854b09f2052c517817508fa0b940c1419b8232133c53f8589074625d4239819b080628dc202858f08fa14042cd84950acf071c3c6806512a623540d186391e9d066e53f847302320e8c0cd8175092b05fc144c0471f6505d62988119099e29fc0938589074625d402681c7145e181c14487e908fa239c176931710fe1004566823d080e1364324827d016e0edc3a784530cc61e942cd81751105114ea0d84f708a50ede39a87010fa21f6433e419b8a9614c453f84730232133c2c483a300fa25d432e865f0cde2a1c0cd84950362061428289e30d49066e0938401076e101c0229157033642047b091630a3a21c20cdc11905f6201c0cd8566950f197402681c7145e181c14487e908fa239c176931710fe1004566823d080e136413e83e908a602dc2cd81758f1a01b40ba43a394fe049c081805f07450c5e2ae8317031d162653f8a870b1206aa54dc0471f7d162653f812709ca1622543ca7f0d3e343a53fca8714fd2a5e84e82df23e92a1e01f8a8723992a563f188bb23ea365c84e4a91a3de2a3e8e691f50c863dca545c00500f12a269308c1721892a1e3f1817f0a2a011c8a686871f8d133e00a84ce950b01340bf4447820210141e9844726812a06093818b207908ce8ad823324390c6624a831894ff00fc817468d850a29922ffc7e30c0e45221d1c5cb073a111433183f313f612841d143d3800e00142af8275140220349b28663094215fc2e5835503610e8e1d185ff07a606142a58500888b1d6c1ce85cb0bde506c2828557088a1a32235c2f908d529f602680ba947b01341a88a3c90ab2154a014a7b85a64ac45e24a798e0a19a253ac8cb0d2529ce17e846a94e305fc02280108f5f0bdc235471b809a40ba0c5c5c90d3e1c1c27283df2836030400083170eaa1ebc38d818a945f0a24507cd510f3527f6079803c93cb209c5b4420187b208043c8497385f21bae2268e5308fd133e267807b83b6095c777862d04760e9c18989e512e601ea267c257099e3bbc9ee823a8b8f0d44963403f807e2fac80386eb07be040402285c700211bae5f5803f025e401a2e3c0170f0900fe5f5803f0f9e05fc9518045009627f43758001141e0bdc22687852066091c2e38f40941f410c8208fa126f6171c7a149fd8cda05fc375c7850dd640aa161c2250586089a3eec1cb07d514de3ee823f044a0b5c29b484d84de2132145c36306460a2a4e1c14912f526d650792149343283c8e9494d82fe1e16025804f1f3d1d2622f81f48e1f10cc4a643558b2e044a01fc03f17d640d481987cf25464dec1aa4583811217bc29885830e1e2a4a366ca0f240d16c616c87c68afb1f0c620876b0fae15f427485b086ab0f7c0448355008a012c0088017002a3cda31bc7d70e91110604492d2825f196c48088e50abe100c9b2840708fa0fac1a78440807f00fc3368433025e09643888a99047205c4447897525024d9431b87cd0f0a28bc366869292eb05c400b8a9904b208e41d3831307920cbc9a583dc929b013c4ba412f93be05fa01fc12f07be005401f80108a8f0d5487e418b824e062a286c3990a1913062608546902b1bf440a442f809610ba467c9b513410eae31283aa8f030f2c4a646298c3e233a2bfc57f26c90f561ea878087630ec431447458c7e1d122d5c6170b5501ae272806a931b01445d447a18b961e82078c01301e1261e1f1898c921f1c144c348938cda224a062c4d70189205633689c286430f0448741cf8642073a378c70105ba17bc309c54b13f9183616f823481770d4405d45678ace183409c91311f3a2054867460da25e433440a8f9a8acf44ac7cc881521910f563c292fb27e50b7608182dc87230bec09c42dd8b76184a16cc057020618f40db85bb074506fe1ef85790ace06fc2d3802f0393165c0e4424385f211fc61f88c50e92113416e82d90722183412183d4884f1bc45d7842694df14c4127c2ed049d00860a4802085470a8c6064a6d8b9a1c249f548af802603a447b428b915e0a2a535cb0923bd29a604491f094bf207c0b380dc93fb155c4fe4a4b8096292a384c7090bf6070a52ec04b1f5d29664cd8f4c90cf1b448e940438a12010a158c5b905620f5a3d7c7a710ce1eba52bca4b083e3f32526c5b31fb9292e5f7890308c208ac9ea80909477222c3f1498b8dfe262a51ccf5b12763eba51ac0471f8d14f629e8542945b14445fa499389062092492c4c92151237608090068e8f1a6c3f689250e8d22ae29885ee8dcf187c4c9444b8616112a2e9c4d50965171e1ef88dc8b6314c49ed93b4859b118428882cc80d71c1c34f83e100d6))) (q (ReplayFast.packedGroup 6 0x468a119c03f00ba12942e481b284370bec0c3cc17211905f616e81030e0200fc2e5839d030e0f5c6f883da82db098c4d2407d806e01f401f82dd0206016c380816902da05f20f6c7bd02fe49ec02581ed257e1a1c7e541ed8d0e3ce20bec03f0bde0f5c298854b0aae238c43584310246034c0e2827d0ade46941c891a682db00fc16e93eb0a120f5c20387dc82d30b740818701030d01f603e814d8e0200fc02e84a5020a10e432e85570d1216dc29184550bfa19f203ec037007e05348cc91ef229a258c3f1844d1116091c7e38f7300aa01f20a6c037029a05a43e0915882d30bec3e09151226e27247af414d806e05fc0228051131a44dc03ec62d00260f6201bc03f043601f48ea807d21fe00dc05b807d029a05b48f9921b24320bec0b4804b0d0e3f3a0b6c0b723e6455490d921900a20bec0b4cbd90469053601b80b700fa486c0c591f322aa01440a680bb2439053601f82b10112484201bc07d007e0b2c0b4805d094a041421c817d0802197433185310a96155c344814d0b6e299c22a8037079e1be42fe823b0cfa0bb4044927124da23149374169807e0b2c0b4807d23a905a603e8169007e0b2c8f9921b21fe482417d816d2432305c852416d8cb62394081870105ba17bc119921126f63dea0b4c07d007e0b2c8f991550d7e484205bc711007e1294082843906321a9c3318557094501f603e816902da02da0f5c1e5033d05b688181eb220902de03e816902da00fc86c9103220a43ec5e289b30f7a25b411f892b0afa440416e83d7080e208c87e407d82d202dc03e91db23b207ae12c89b280fb02dc0b4807d0206476c8e891d9178a196c4d987bd12da20e411f892b0afa475c38082dd0bde08cc7b78c0d2131062e08186f1007d02de03e817d02d21acc35080b714161c4412e83d503d505f6081803f020a198c22240b7807e01f49b181690d661a843438015130e02dc17d8bc50fc61ef454a896d107624ac4a7817d027214c40c584031232481a0c5c7d70afa13a48538c0d1ef905f60be804b1fa9061e11985ee80fb05b40b4807d031645b48b5916322ca26cc5e2883d047e25b417688232616061a03ec1690d6600fc388825d04c207b42528105063201f433184a283db1a8433682591532261c0f6418b82d205b401f818b047a017425281050872100432e854b0aae05340ed8a66847b45648a6803f07be19ac044935312a62634476418ba31a1ff4335416982d205b486c86b303164fac284865b11ca43dc54990fc8467155c2a5803f0fe20f5a0f6c335112d05a6359818b02da05a48e6914927d614240c8c74923a505a6359818b02da00fc0b4915923ee016c08193c50b9a4fac28481ed0562184c90a921f0bf62a4c854819d11ce0b7c1a1819083db1acc0c5803f26c61a1c00a80b682d30bec359818b02da00fc61f8bc50cb611fc1a1886d256225b447282d70c0a05a4336825912721c4444b82b107a905a638382fb007e07b4684823d02d245447bb90a104664f1211eca691ee642742f782338a6218220f6c707007e07b402d8103278a17349f5819d0a961caa0f6d1530846022445541699a1207b402d8103278a1734343819d0a6235cc0b441ed9ebe4dec8a941eb8cda096444b416d83d605b487b80510a8d07ae0af803f094a041421c865d0cc6152c2ab86890c92076c251419b85f619ac5e28351256248846cb90aa82db05b401f819b244647dc2d781eb1fa6005c45e921483d708ac4458902833705b434582b70f8247e20bed1f911da3f520b6c16d0f8229a20b6c70702da05e68fb8051136905b60af816d0cb605e460780e682f30bec32d847f152e0144073416d807e1c1c2f785570b72238c1eb886b13c605320b4c2fb277e170c3a6414b880e10741f5850904e502de8fb8f7f241a1c647e94065a33a469431b91a2807f29fc01f80b702d2404453f803f016e040403284730296406c7d0816380924a6a0a5ca7f007e02dc080855f14aa11cc0b487870fa640f41a88c3f178a0bb444092b10b220b4c0e282d702f2166c9b2816312ae00141df83c304f6089a032c06514fd02de01f902b007e052c1d180b7200e29fc18b903d10aa40620a5c14b007e0e8c808414b829600fc815411386a21e2c3eb93bf02261e7445c816d01cd02de01f83a3202200fc8158a7f024e062c05b814b807e052c8038351007e19ac81d41758fae194a0a5ca8114fd044e17d87d7171e0ed4645403f807e2a14089870504ea052a089ca85022600fc53f814b02d2452453f8169024e44dc8ac846b22a905a62e5805f02c733fc2bf4113807e29fc089814b00cb157c080806482970e8c86c40658f0e111c1e98a0126ca20340ed87a100c9044e01f8a7f02be0d14879855f0f0e0f4c5009365101a076c0b884a10862165c080811280cb05c421884a106a900fe08c83a300ca00fc41f808922a500fe0328a7f024e162405b829f038e20fc08c83a30aba1c140a5873d012629fc093803f09ca0f7c000808902fa1014334864d0682113c3fe8b9d09fe30942fd85f9075628541cd8c6702c5052e52181eb07521d9a05bc88f0e0a157453f812702e226e420180c102fa28040ed87450861019608c83a3016e45642c48065016e47640268a7f024e039c44d91a5147a2e7c93940b794fe049c0328119074602dc89b8a7322a902de03281190746) (q (ReplayFast.packedGroup 6 0xfc01b8101107e157c1ef80390052020c8a68037020220fc05b8035007201ac0419199239a47dc032c2f900ca4b1a01ac08307be00fc01b855f020220fc01c80290069020e01b855f087200fa035c0c9045200fc01b810107be02ec041806b01964d4c0758fb480d700fc01b8101107e10cc05d80d5019208a404183df01964d4c097804b00d63eec5118fa4817700fc01b8101107e157c06483df045200a43fc80ba819700dc028812e810700fc01b8101107e157c1ef81e100b615e42d38c3506660c441e183a7073e035c0678083093a03f201ac0b70e02304c28184f127ea0ffc0f486b90b22054c01a8107062100a60f0805b0af2169c61a815300520c441d380ce819300dc080803f07be4d4c06480cb006d03ae025812e8197022409740c98866030401cc0370abe100c2028101007e0f7c01c8011270200bc11c80cd027d00e601b855f08061014080803f0192032c09f80390471035605b80370202157c01f87011826140c2d593f503c20472060c0370abe00fc20280c10aa64df406687cc818300dc080855f007e10142018a370956191c10a85970b4e24ba05dc98d025d02de14080368137117c1574037807e00dc2ae8403130a030444789b90e0a026c05b897d105e1df43478672816f00dc2ae803f0ac6026c1688711107e002c50089850182223c4dc870500e20d742fd825b0c1e02dc11280bb06fe088a05dc225012e0274075827915ba225a05bc403072a09a4347830f0fde1d7a04dc03f006e1574201898513721c1404d80b712fa165451b40b78e0a0f7c06086690aba100c51b82150b2a264427f409b806e1c141ef803f018219a42ae8439130a1a8401b809b007e26e4210833f0e0a030441f800b111e1574500856300e20d742fd825b0fd62f4c3f780b706fe1f8442485e8816f0e5c112830f0729026e06081da8113012c7df40878346020203ec24714c901ae0288a2880cb0d44544403780ca00dc05b91cd02fe303c02591490d0e3f0a01bc06b220601ac043803680d7019405b803f00d624dc203817d006e01ac04d803e806f00dc8d2803721d201940358037016e466433688eb234e01f489b818b0d0e468c7df842f211901f602880ba80d701f4881807d00d6021e03280b705ee47dc0438089031605a2044d22322b216bc02888952429021e8fb803f07be1c1c90a808926a63f4c0258a5680fb021c03582f900ca00dc18a90ff025201f488287d701aa062c0cd40d5a20a035486c4129816e43dc01f83df0e0e43f404493530cb63ebc472890100961102043c06b05f2019405b8037062a021c0c58a95031605fc02586871fa2305c7d3408785f204a403e8093029647cc8fc914d0fae021a0a5c129007e0f7c963817f0ffa26340449352825300fc1ef812914d245349a98a3b1f8d04a638382f90252196c3f1847f11ca1a8c8a9858322ad04a601f82b1000e02242da807880d700dc8d2803700d643a2089d1b90fae46fa035c2fb00ca00dc18a806b030e468a06ac093010f0d44645407d970e22b4202406ba34201ac8d3818b226e024c089406b85f600fc383806b2332467c04487cf08fe0ac495185832345019603e90f3007e01f40328037232a476417e89850a6212b45e287e310da25b441381290e9a392c0e287d504fa035436e8087042d01f601f8065130a14c401b814b02f201f40a682f7013605a610d921e813712b404d89850a621acc050816882f300fc02d84ad130a155c2988937080e049c16e886b01a2034c0e2827d02f215bc0bed0f7101643f20bcd1991016467a0a6d101220643ec17c88c4829700dc032814b007e12b404d89850a621acc050814d02f2436488185c7220905e617b816922b23004911416985ee4b1c4ff844d0cb611fc3de880510de49ec0949279071e0aa4145414da34e43a489b82b72349052e01f89850a6224dc20384ad11d61a6c0008d1300fa0534880910321f6190c2738f5b11be052a0a6c707024e05a40a6817922b105a609391ef22a20144366414d807e23ac000878b095a026c4c285310d660f7c9a982f70846090c32d88891fa101f68d190e9233a1e448d2406580ca43cc03291d500ca053403e803f26c647448ec82fd089a091c00a8f6e829b01f403291d12292476417e814d23ae1a2c119863723b505360329149029a47346078701134101f603280372329019603290ff00ca440c03e806502fa05a20cdd101182e41aa0bec03f26c643ec3f1882710c200547ad416980ca00dc874407d80ca440c01b90e900fa0be487d91010c8605a431b910482d300fc27283df0e0e08cc87b865b118a305c480853116de141c51c859b045501f60a6870121b243dc028865b11ca240422090fc80cb00dc03291a12436482403e92190c8608047bd407da3420bdc03e817d23e605a40f6407da2aa05343e091f280cb00fc0cd9363006e01948d2920d002a42a42b58f7e80cb00dc0cd807d00ca0bec01f9363002a07b454884a5073a1a1c4f5840080cb0bec8d1919d00ca4f142988790833701f401b8219033646948ac86832445066e03e803704320bec0cd915122ae18dc8ad406580ca469a10cc219234a487c17b821b982e42a210cc2330f16086c10c91f523de2a3c100c0150401086617d92c7089a2f143de847f064621b493d83630f2e392c141827f0f8238fc10c421b8436) (ReplayFast.packedGroup 6 0x58e472804702c60fb41f48511080e477c204903082c711a48f18bab23f9045e21f8df7213642ac84f90a9101e4ecc9638219279901a602381630092196c034914b1756453a034c04702c61f8c32d8865022e01a40df90fb000647ea0dfc7c31262196c472804702c606fc1f683e90a12144427a8407106a47f20dfc4690a8e47f2034c04700d240cc0df91e0822f091c165406991ca01a41f6851109ea1b3c8ef406980d211a420c84f5022e0d6a20cc6cf23c50d6e27a9201105a479a0b1d09b213e3fdc2528003083241aa060c163018211341ad8f3c889b0ad47b940c18ad603042268fc28ad7058c060856b0adf0e740bf456b820615aa0e8c70103a2141a2b5c17f0cb6065c02588e50e0242744bc91f482c7058c7e18f39018211367d389ab1fa21c043f18197104e22ec00381010eea3eba0b1c0c102c63dbc7a6817f008a011c0248f411ebe040c2e5808f1eb60bdca018c1708fe11341a18f7d05ae08fc0ce83db0f5a08820b1c0c109ca15ac0e5816315fd15ae94d804509b1159e81c82012201158e84c8fc3059a47322a5c46921450a1e2cd845d050d072e0e588a4818303042a5455f9f86157628883bd935e474a060c3bd0a2215740608f388abb0ef428889af1ef204fc1decfa7077a428a2abc4f50fb9128620684a08a973f248fe83bd83960ef22a3c00321fa41ac7d7850d8a2226ba27cc4f509f21f7420781c91ef113e684f8f75135648021dec8a5135e0ef47ba44f18d3a13c201dc223154a20c401d44238cb60f64472842289e30f8c53c44e9a39a3dbc4cd91d2817b196c47287bd2512197c0cb80bd1eed0eee2b0871d07761d92273cf4109b30c5405b44cf87c61c1405744ad809a05fa255c39b02fd069632e81a4895318fc30b89dc894707f401144a1881e3dda0e4cf3903923df224ec97323ed12562cd812e88ab117c2308fcc88a72d7c803444f80ee088a223c7f30fce4a8c966880f088b487c4f6849b2071074e0e98438888301143c444398e062472218d1df000643d2217c05321f1108e7d790fb155643f2210cfc523ce478c0e491de883b1fb438187470dbe2384259861f0fd5100e02680e687ff0a640f380ce87ab0f548ee43d7a42a47dc4cd8f7e87a70f4c8f643d5a05a479440c91e287a747f44cd8f74878f25cc8f443b79f1a07dc7c543ab87b243d21d1c05b0ae50a167e782851f3d0e7638f898d22990e6e3c28a35205d060e07f8182872b012c36143418cda14320e8c6fd03a101360268340843719bc10d427581fe09d21c8c08923310a2601485f2811f03fc047404d809a0a221c7c0510e350e0e0148b9a83fb07f49c340b9911602e21b4ca0312262e5a1b1c02920590d763688f7886ab103c7bf41f38c3a07ca1a7c40d0c5d02e647388f301710d3639a832d01590d1e4658694868b01348a440f9820603e21a0c7d3202107e624281f8867f132c1b48992866b1ddc380873107060cc2199c75b05b50536023814c814f009405383f68647123c8604319890a103c4b2431791d6476a18ac663032d0c364e8867681f703ec3cf83c685e3000447542e5881e3dca16dc3e105a31a7433442cb882e20e4472802500ce084a01ac04d00690ace0238fc88563063c8ee42af9cb20fe42078f7a8517172c7af4283820243d2140c3e30dc109fe3ed90a084eb07840ca41898052479c0e6920a8057062401542738396084a131cf4d26f642820c6c6d12135062614b831d031212a434e8907031a28344ac402b8056142a130cf710426478212ecf831fae48a438c9224842f245410b41d78292075c3f3425b88222002122c5f10ba1090e0748013007508f62a282db056508de3408608815b29d434a402b80ba12a414b802b015908ce11b847b08ad08ae206840f1f29086e17487388057034c0158238805f165c017815c82ef11740fa412f820204ba094c101025102fe2d7822b017e05da10cc347069a091210bc6190ba108563718ade819303244a8420187c604049c441f9809e150c1b4882483db040c2e583f313f612e430f872e8393143c4d741c18c7e187c31381428363117c4e741a3881e14446ef40db808e036a0bac54502e9066e206817a832f103c0bdc7bd25120fe49e587dc811f0f8c9c4808f02f5062e38081878a4218d20b5c5cb0a0a141c2c385710c3e05aa05bc40f016d060e1f187090a0905f61f18a6c82f701741f185cb03c2065c384864082f314242cd83da811f0f8c2e5808f13dd05a6382856103f1054e36a82e4811f023c0db87a10306153c37d414d891e1e620a0c30d028226620a5c40f069504fe20780ca825f15843b741298e0a0c342b0865481b7036c0e0880682270bec33d41078eee05ea07ec51106d503ae34e8059092e0bc44b781b081ab123c02686ba819714443ee40c9a7ce23d2060c40f0fb902ee123868c816f1e2432d408380963e9a035c04b1e7100e602d81e1026900de01c8b8d006d019602991ce807f00a4584403980522c2401bc3df002a29c201ac50f17e100a601b855f007e10e4014806b006a4532014c029006e157c01f85a70392100a01ac03f006e04041ef935300d600d451d8fd8806b00fc01b8101107e01ac01480c1016e03541ef9353101a101c01a803f006e040441f855f130a01ac05b91bd237e044c1a88651069e1f7201ac65b00ca22247f5402980d6))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec10684c2806303940bb800303da1a7c01884f506d21a7c08a824123bd00c601880e502ee000c0f6869f00b217242d2848113f606cc312845d08fa12e417891e7139e3df4116818885e314740fa403181ca05dc00181ed050600c490082d980a611ca018c0e502ee000c0f682830d661a7c02c82df022a0c0420588bb2766365c01891e88507016417882ea83db03940bb800303da13d414187dd2402479c2078053133a3df20f6c0e502ee000c0f68017050648840e7915706a22164a01856683db03940bb80030d3a0b6427a81ed06d3090490041ed82ee0b6427a82df03d90b66072817700061a7402c801705b2479c3f188271176064c9058b4d099e4e6c90f42d982ee0a0e16f851d03db04541b4417781ca475c8e581ed00b20a0c34f851d02ee0d4c8e7417782ee1202141d1d323ae476c32d87b511ca0b6421b81fb05050b668eb89ab1edd0a0e16b85e523a107b67e191d70a3a0ef208ac2df022906661c18198839f00a402c81030b961d2c9b181ed05b2198c3ef40e581ca42748e68a97039e10248f641cf81ca473454b91f5213a00a48ee81158a3a1f3c60b87170fba26ac42d840d039e04520c8c3e3089d039607284f503221adc84f41918322039427a87cf0cb64a8c5498486832303940c880db002e1f3c95182832426354c90042838f9e4a8c42d84f5089a0fac997898f080e235c20c40e58322036c27283e300520a0c84d801721461f0c22f899b11fa3d340728ff71276114c245c3d916dd0a0e141848b17d640e2245c65b11ca4cbc243c8db20690a0e06d845303220f8c27280db002e0f641418b6b26a50a0e32d88e500520f8c06d848b045a24ec2438282891700a428e932f0831121e32d88e507c61394243893b03f62ec2243c51d09421f720c8d1d7213214740c84443981e4522204d1f50a26102460b86910e2e0bb417c85310ed2110c8fb422d88a6005c13585e5154a08b412144538cc200049a9444f82024d4a226c03f0331111e02a8a5081b7000c06d44459f8a01248a544319f9211848f64423802e113a01dc26b0cda22bc01d43478cda09944ad86ef068d0d5628886c106aa1f721a9c84703ea05fc2cd83528843196c0c984a71ea509060fa8675108d07f60a488f11072218c47289411ab2296c0118c1514c612fc24585350482146c0fe44199ef21b248f14409a3ea47e40d491f086ff3f940b78fe886d347ac0d491e2850f12a436a41a98f6a06a213dc9450c55086634986970dda10a20efc3a1031d075682486e91e8906be1fc83fb081a07520c7c18100ee05b2082c01504d6245c0374003820a00040348015031e142c001875b009a4a6a001c0150002142c94d827b0e96000a0c7c10500d200540ef818f035d04160828207806e01a2100c5ad13b50416103810500d208641438069002a4a6c0268201084600ee00a826b00de1794552803b10620ce443b42b184d6297c0374287802a4a6c13dc04d0a16014c7e48049229d086608282b11f89081e08281df873a4a6a0b1c26b00de058c52f41d9856640c2001c453135a000c15941c9938e47ea082c069020a00543a5865b07b23ebc00f90070a164d8c2174105835e01a400a9363040e0414135806f0bca2a941bf82e7269620c402d80cf03c223da0d7c39b2535041632d88e511e20f640d7929b0dd6012c08282ed23de121c61a41afa3be426c51691dc831f0004330936082cb0b5c53d416382c601bc1bf85e482c70054135806f0eee2a944ad827a82a33d747b185791e89045e7ea80472079041652e90f681b73f0c15a91cc81830f845ae40bd8d3a261a034c0690cde19b406080bd005219bc7bc81c91ee902f67b884a101790306034866d0cde030401484f501b61ba47e540db935e1ba490340bd800202f42ab40c180d219b4000865f0182036c0cb8fc481b7000432f819723c647842348272818319bc27c842080d301a40608f7100523dd47a68f390a2226bc7bc4069818201a408b90991f86472c01491cf0a22054406d86e923a1036e093869f0052473c082898b2056475c02380b101b606bc1b4847d050d05460148563239d045e03480c1022e00a40a8869f024e063c0b18fa71f923f3c7e98511020a2eb44f28f9e82c7063c34f80290432077c0b281630cb50596073889b081205940ec920d0832482a204d0a110c242a20eccbef0a2205940ec8a8b2419077e0149203086247ec17c81de8433063c34f80290f160414a0d898b081210c42228047043240ec20cc2f908311116093844688630c04901849b206110260c781270d3e1e2c082941b131611120a8c02902a2081e7d38fc9138e3f1a0a8c02902fe196c025909d175647b208bcfc521360ad48ee83e10d3e045c8f482f90812477c218851102a2478420c91e70e824794103902d00ba076445d888b257a452c1a185cf1221106616f8d97046a058c45c44099f8a268c158ca3b2295045e15a82b080d303040348fc51f4e00a47e48511005227d47e4406980d2030408b835b80520ad48ee411780d205fc02591ed213a14444d791f080d3030403480292396426c0bf8029008e0124816914b011e040c2e590f505ee305c8f383db0a1226bc8f1406980d2473c2ae909880d305fc034811682c7011c0b18219a13604147fb41178fc6196c41388bb022d06fe84f800320d5045e96c88e5022e) (q (ReplayFast.packedGroup 6 0xc40018017006e031c16b866f127a018c32d806f1d8a48a47c49241221a18040fe406f8cb620e43228f6f048e296c879401fa396064c8e840038006007c84c406986a2080200fc003006e01bc03480151f86196c00f838300f105ae37e87790a421cc20b1c8a123b101e6285902a80df01bc2af91ce80df01e4018803700d201bc137866f02c60054380816b1f86474c01a914882d71d2c06dc10302d501e632d88e5239647447e18aab23a5015620688fb0f521214800403780aa427402a90a3006e036c0c480550346005c45e80310cde1f0c32d83d9126223944af8017006205dc03c90a88347015484d80db002e00c401b935d031201544cd87e30f8622ec47e89bb034629642f282b105ae4ecc85441a39e9a06947fb403781b6005c02a81a3006e069c0cc8beb1ffd069e32d88e504c5068e02a90a300aa09fc84d418980aa426204bc66f0dd5015602a809700522f6c8f64177809e14cc4bb9006812f025c0bb805502fe013c00b8189089a0bc20c4c029089a2b020bbc055012e05fc0278115802e06648154097840e01560d38055012e045400b80310cde127204bc05523ba00c408a81770392005c0c4822d047e025c0d180310eee1bf433787ef039e07b43b0840711d225aa0d1c055031200c40bb82b1022a005c1168097239a1bf43bb866f102a082c09082ed0ec614c47b981a323d9025e0c48177022a133c04b86a081c30e9c3dc40978062005c116823f03920efc3bb86fd0cde1fbc0f68761080e0bb4070896b09b609b42718649008a025c39d9354820f1bf41bb810683db1ddc37e87ef039e29bc3b0417780aa05dc8ee41a780aa47320c4c05523ba00c433781150dfa05dc0e487770fea1d843af82ed0a62267c3de41778e7a01548f7840d00aa47c474491cd00ea045400b80310cde0f6442f88fb10f61f7430584bf08ce14440c440c78dfa19bc11381770585015606380310cde04540f6801700aa478c36883d923be0f540c890f480ab045400b8055006219bc0d380c7039208c49ae81ed049e09ac10b897324061b4490a421787c6083410b424f822a005c02a8031034e031c0e4823103da00c4337801712e60f5a118c0310dfe1ddc15887ef039e1d8429882ed045a08fc118889b24f623c4157894b23c508b63378a5f0445073e3f786ae8393005c9ae866f00ee108c11382651095031e01880550cde23ac17b8031022a01540d3866f11d6005c9ae80c7034a05fc02782f11581031e018866f022a01540d388eb03da005c1e986d10a223de4063840f0496485412790fc834f069c08a91e308be0bdc139865b039e0db20d3c1a7138a07220d3c11506d2069c0e783ab240e482411690328757103442b90370f7e40d20d3c9c5240e3ddc0d3920886d300c402a866f11d505b603b816d0539093e3bb86ff13a61fb41fa88870ec214c411f824e80ab0da402a865b06db236c8164369822a07b402a836923d6478c35891de86d3005c0c880310cde0eaa139d1e104e63dc217bd1e30da2477a0dfc9211ee106c69cc8996834f120c0d8405580aa069c1b481bf098e0bc63689034834f01540d381ed022a0f8c10bcbeb002e00c433787e314060f642998cdb200d01560188115002e069c072805501d20bc417b806f04d6069403b88af0a5a079c067842501a20e8448a821708e2244431942f7806204540d382f105ee0da64e3920485ef0bdc288860285ef27148fd42f1802e0394106826b039d06fe560817e834f06fc178899b07a6144490b840f0b522bac0d384eb121610d451042f186ba3dd20dfc1ed022a06fc17882f7081e215c4cd903485ef00c43808369020207e47a042f183220da400b899b06da014487e840f002e00c49ae84e50cde0bdc090882b046e0f5c57f82f100ed0db64cd80310cde14dc87e4369802e00c4337831787b23d6a178c53103a21fd435741bf837e103c4cd85dd240d06fe0df8f7683db07b48e542cd9f120edc7a1422d88be013c4ec41ed822a07b4274822d10ce473a116c26b002e00c49ae820d2056474c44f8770841b064445741ed938a47420e7c01703224d8c0748abd084e00f20dfc4a10bb90696037807700aa00ec07483fe822b000c8e58003022900d623480348313145c2a44115822a47320bbc77b0691045600181150da20b347ee4115a3a63f0c025845f13b2475422f8fc3009600c433781152292227418b91ce822b3f0c0258031239e1c04081841e81cb099c9ad40afa4763e1c913846d246d029e20888f11072029a01ac04908924a5a018c0e5006a000c018808d807e11ca01ac03101ca00d4036c01700b225fc8e94035a3ae00c401491cf01ca01a400a80530a1601b48158035229100c607283e10062426484d8003002e0164046909f09ea06fc02986c1215204544ce87030d3e02bc2104115a13e428c84c90a721562c2c3a5907e811b00c407290992136000c02c801709ca045485582eb011a122a08ac0312132429c07280032146045400b81cf20fe0d449639403116e42a424a906a822b00c407290992136000c8518059214e0f8434e8177213e13d40298115133a42ac7a6836d034a24920bbc69d214e428c02c82832156196c3e188f1094e4c347a6811502ee11f447d83f721420f94426806e82ef1a741f989a720fe166c1a887c4822b196c2538f4d11ca06a416b85e52142) (ReplayFast.packedGroup 6 0xec337801712e600dc0018025003a42a49018053133a0d5200ec03b006200dc0018025003a19bc00f81c90786016400b83e10dfa24f441982b1045a1a7c40a820b0fca04841b882ed00e215b201dc031006e009400e801f0cde42648e591cf2056144436091d9127a0ac48ea814b1edd009600e8031006e000c00f803b004a02f403491e923ca11ac8164069803a009403c801d006200dc001801f0076009405e921b012e40ec24781bb142e3dfa01dc0bd03920f0c1df8059002e0ac4116806901f2205410587e506e210ec2b64025806200dc05e8003239640ac8ea80b1091e00948ec82ff097643cc8ed8101118d009601880370006472c815801f017a47542478017056203e47b78345014500760398079007601cc00e803700060f84901805326a500760188037000619bc00f81c900b2005c1f086fd127a20cc1588777045a038434f88150416007409082ed0ec61d8423983b1085e035c2aa802480e700ec84c91cb239e058c01d8031006e473c8e590990cde007c49e82b1027e3dba01dc0310006007c00b935d006e064401d807300fa00c4001866f002e25cc04bc031000619bc00b83d9220501f684c91cb21e63dbc20791d905fa20aa039c01726ba064401d80bd03920f0c337822d00d22054083820b00e500760018017006219bc00e407387c220cc34f8777127a0efc02c807310e603b44b584290c8e1f440b540738b96040c0f540719186149a012c943093210a200fc0310006007c8e88025241a0be4039401f806e000c00f808d003e00940188003002e19bc038865b11ca25cc03e40718fc622ec3de927b003e139403880310006005c337939a80e30094018866f003e000c00b83d900ea48548f48eb100e101f685491e912e2480a00fc0370006016400b91d312fe00dc001802523b201f481591d300b2472c206811123aa1a7400f407d8006005c0cc91cb081a1a148e7819108a243ca03cc2f90062000c039c017012d01be00b80e50cde01dc292818e807f0f8433782d0804b00dc0018025007e0e0c4ce403f804a00dc018866f127a000c1f0803f21464294850909b00de427c0fb859d1fed01be01b803121364264337893d214a02647fb840d069500fe012803f00de00dc0018025137a47ea037c031006e000c8e880170cde13941ec8bb1133901a603c806e807f00dc018866f127a0094001822900e600fc03789bd2062477c8fe91ff0e8623e201fc073007e00dc018866f127a009437e800300fa01a405289bd23bd02963de9289081a14643ee8511206101a601880370006005c337921d23fe2f141ec806909f6267203ec037006219bc0018073007e009437e801700fa0f6405281bb21e902963de9289081a146446e817a80fb00dc01884e50cde24f437e91e500fa066a039c03f006e00c4337893d004a1cf40188037000601cc33783e11276005c04c83d900a6477c8fe8e9100e1026601b8003006219bc1f0893b002e03942728191041a08fc03e87bd07b224ac87a862b21f901f60018031002e19bc1ec8b7680e3103442f88fb10f61f743058575097e119c2a4403f804a00dc018866f127a474c8e591d5007e07dc815403f806e000c01891d30dc6005c07283e11276014c8e7820d047e18ac43e894708fa209c11792ae804b00dc018866f127a00948508f4d048e428c2ea90a4804b00dc0018025007e02348e8403f806219bc0018017004a00a437e80710186196c37582ed00fa00fc37489b10a2243e203ec02917563dd2038c031006e19bc49e8003022a3dbc05d91d4804b00dc0018059004a1a7c0d38031006e000c337893d02a20094037869f00b2026412381a50a220902037c69f0dfa01644d185c9090205dc4fd81b308de18a403882030f6206243d3402582a200dc018866f127a00947bb91e12412052c819402580de00dc018866f127a0544057824700fa05fc32d87cf1072249c20b86e9004a19fc28880a50db6416a057c031006e19bc49e815101333d047bd8f7103ee3de2037c0310452000c00b8037018e0b9c174866f127a054403784e5013206040a980af08e648245d887af2065054601b800300b2054434f81a3034f3ddc05b91e0834700c401b81510006104c0bb869f0cde24f402c81a3048e06942888352834b477c8fe91ff094e09ea0d1c03702a2000c34f805903263dc20bbc5c9121d05460bb815123c23ddc20780cb23f505460188037000608a400b80c702ee0b5c337893d014201bc0a882470dd21f3c288892723be47f431591fe82a300dc018866f00061cf400b83e107b2196c5e288f110c623949588af3082a0b4c31c8151081a21ec42f83f70fba182c25f85110a3636142a441778062000c00b866f00de064405783d921f502be11480310006005c01b80c701324dcc337893d05ce055421580af048e105c561814921fe175487e40af8006005c018866f062e01be0378177006e00c4337893d0346180406580ae83470b347c1406f806e00c41f08b5d00dd06263e5872326421d92037c037006219bc00180170452031c17482e7013206040a9806f0e7617fa0a9c56102020c2c1dd83b10289026617382e900b2005c33783c304ee108c16488730132172c081890f02a505de001803702ee00c4337893d05b202be057923882ef028400180370062064403780798b92243c209406f8452))) (q (ReplayFast.packedGroup 6 0xf8c0c1800f0cce0f7c006801300de01dc0c781a7018a089c1c0807d061e0c7c0ca802d232901a6330800307c6060c006801300320464034809d00de108c03b818f034e0314135822706c222fc1c087830a5614e404a8a07143627e45278033071a0a9c2f689ca813b000c0c18069013a0f84069817e81c31ec40cf85a0813b003c07481e7031205140d2858d027901a6006806901d202741ff80c58cc2004c03b818f0316089a04ec069006e00f41f083df00d200dc48a80e90142000c0c1800f0026018c062809d03120ebc1d081450aa2081425e84d109aa14b4319826b02be03848ce840d232d038651589b7146228644f082b90c2a038a04ec661030605b2034c00303060f7c1f0901900d20274152829f0352061c50281b10376131c8d3409d80d20f8c3338661001a0f8400980e1036e01bc2118077031e069c1358227070203cc2548245013906de33383df0cca0f8418587f50ece1b7c36c89350ba5069e330801300ee27dc0c740f381c201a400183e30306003c330800d07c2004c079806f00ee063c1138381039d03ce333866506161fd43b383b30dbe078c0e940e180d2000c1f1818320321984332800f0cce00341f088bf03ba063c1e183af075a038418587670aca06dc0cf81d30b421b5c52089e9034e02ac3bb89c101e64d220dbc3e3001e00341f082e30ba206dc0ca40698cce19940ef87ed03aa077403487b083ab077c3f683df0cc219941f081d50e8e1b7c29482c509660df449a844b031d077e0018183203219841ef83e100260a9414f81a9140a06ec47d919d0bca09ac11684f283bb19840c188bf03bd01a62cd83e10306000c80c80d307be01a40ea82a50352281441281b083ab0f7c33283e10fda1d1c36f8619096501a62cd83e107c6060c33080030cce0f7c14f88bf0fda063c18587670a6201a45e384ec839f06740e741d387be00341f080130aca12cc32484d709a21b2a06fc3e307be123429f89bf14220aac06f8393051a213a062c3df001a0f841d680c5019a189c12885d90965073e2d081a6807b0f7c1f082a501d224540068013019e189c258864f09a2134c3198db1007900de0c1800d002603a495780d1075a0a743c088f5006d06ee25a91b083631d5c8dc41a9835246ac24491b08353123c24291b880fb0f8c1ef807c834f0f8c29c852b149106961f1800f07be003406881450c3e15a20d1c3e30cce0f7c00680e90922033c0c481ef0749062e1c08446831300341d383a9019d061e1f1919a830719840ed417984b2023411c9281069a2a620bbc0170955059612a832b0441058e014814b2059055616f81a88297052c817899b1e81052e0a590110206017c273414b829640e40af806c82a701647cf414b80a240f48158351127e3fda036c029205a00a40368007000640640b8814b085601440808d9902aa1c04337902b02a637046e190171fe6400c79f9013273221ec42f86e911f6052429885350a82142428d84bf178a13fc31d859b0e5a20a435581dd1575054e0148051000640640368101000e05c40a58d9902aa40ac2158093207a0d447fb8f41200e103c0a48ad882a33ff402a8ffa8297000c80c866f03b504c62a282fb046d01b6815901100a2000c80c806d02e22a6400b82ed207a0d4416a8403117101b6028800320321c04014866f00da41341a88bc525621d6416b8d0903aa14243b683da80db1c040cb870100a201b40cd906280db000c80c866f06a201b40b2812080db1c047a3870b00da05e43ee412f85f621a2046c1ff03b604a2036c40d178a2f543ee405186c61c1c046812f000201b4265833f0a62011402893c5057e06c2036c12f0cda0004036870703364142097c06d205e04bc0ed808d0906285c7a0408da06e023409787070d362324819408d8e0e1a6c2bd819a80db00a4816812f0d3e02c4036808d118e1d542848a550a62268c42f90131f46221482e408d825e1a7c05885c90016040424081b3132a4022036c08d023206ac000866f00d9023634f8707130e15ec046412f825e00040d5812f000223ac001812f026240a4014901d020240142a2901f09964092098c12f0206000c80f870f000200a480e83e3099240943c79022811b1c1c01485c90eaa295436a808d0e9e1f1c16285be825f05fc001804505d6277c80f412184ae1782016c02d233504561c793530e3d044689b888b1f7d041e6b5829503020c0c14a89a9047503e600180ef80a6466a069c9df2331031e19c833d0449030e07f864a8177000c8cb40b18e0e2322057c12723ce000c8cb802b205a47843598417061a0c0414183591f890296001919881471c0c46487bb012e107414880a304aa074a051c70311921eec04b835f01331fb43818017087201dc10f8377276d025e00b866f1b320ee4211408d8e0e02343a78504811b1c1c282929d0ea204c203ec52b091a14e429f8a4680f304040c54073857e076a038c05b01a501b62e487070052141c3aa85870ae218f4310402da26e00b48744069a36e46b48e08949204100ee33383c1074e0eb41d780e101a22a343b387790dcd00de1e882bd115d00c647d843510f5009638293e8803f0b7402d8701030607842e28187030a03bc257401d8e3a158409785f704e207849fa4003803a000c01b808d006e000c036801d8062000c3378017007600741e380310006) (q (ReplayFast.packedGroup 6 0x75a072c727000e05c40328f77094204c2000c0e5081a03a438280a7047e03bc00081db0cb61f8c7be88891e72181c03e8f4081df305c3de82ed251224ac49183f881d3019422887271efd039607482d701c903a60328001000e089411f80e881cb01940a4817f0fc6219445d8af9021d027e0058027005a00f4034806502060004003809f01de089416b80f301ea03940a484110262217472b87e30cb611fc41d8865117623c417782f514b6008c60a810f05a6383c1fb8249098a179c1b385410a6a236207ac0ef000e000411282d70206456403280070a8a0dcc598812e81e7001c0b88065231215141b9812f080e051c0a485811ec903be003817100ca040c12b80ef1eca4624466813081df095c11f806502060394074c47914c103960798f6a813f00f4003802702e200040ed809f014e08fc0818029102245444119152814f00040038908813f009c01e800103b61c140038171020600a4408915505b645344058afe8017009c081907f007a027c05380272156002c016803d0002076c0d58f4d144a4272053c00b004e00b401e806902061e2c1a8809f012600040ed8f4d00ca04644c186b3000e05c432d8c3f11e20bb47078631023e428c37a8214813f001c0b890a0801742940348027005a00f404f800b213a16bc600879305da2ef204fc00b013e1f04860400b8016429404fc00111d642aa005c351214a001c0b880650002002c16d84f10d3a076c27e845b08fa22cc7ab85df219900f68468069004e00f404f8b2a807b00b4595803d233d01a6013802d232a42640bf800702e200048e881db004e0194053806902923dba053c0270206110a034c0290c8a001c0b8842b0206019408c834501d240ac8ea860523a6260c37a86e315c900b601491cb0052426c081802900ca04640008007005a0b5c16f919723ce05c411281210e02478411f8f710856147c0a4841711a21424086873907122aca016c02900ca465c016877323d100b6014800702e24784081914b00ca046400081db0b46260c215814900d200b420b8fc50a3a2b2c8f3832b012e01f404a806d038e2aea013c0f9164e001c0b8800101de076c8ef8f7523f6009c1138225047e09540bf865b014e0b2c8188fc9102601da013cb2723be00040ed800702e212848fd91cf1eea0b5c0728223047e019442f847f0cb6047c01340ef964e477c90180ef00ca03ce2a2885e81df001c16340e980161a740c940e5841608ec35a823881c72b0403e8fc881c31f8c0ec8bee813f1f048cc40658006027c080805300ca466a069c02b0959019604f810100ca014c04f80ff0202453c39380d300a6027c080800702e212843ee87e30cb613d444485151f92033c81840d380a6027c0808a6a819f241404b409f81a6038c02980cf013e445a069c0e300a6034c003800301c205c45a980318cb600c407340e38fc6033c35190f6819f033c53b842e81c3435c08190ec81bf000c87440cf819e034e029800b000e034c14490f481a7442c0149106819f000c48f8b9921e6001c00081710fc622ec3e792a3123e0fbc0af800b085e2dbc5d8840d039a21ec0fd83eb012644142f181db06a21d64215898302162b62063c76913fd031602788208107103c0bf836b0a22020a05ad019153605fa055c25911260c94349409da45648b40b79228812b0efc1d483cc81172d4434940878052472a040c59b103501be2d7813700de23fa03ec813012d01be1a886aa80d30124043403b8076423401ec4e507c21ef4495865b11e21f8c45d86072032017401e800700022e6403791a7041201a415b893f234246942ed91a280df0f8434f85c9036611f49928b93234901a68d382090eb20adc49f82d7234a468c40a8225143a467201ec7e30c0e406402e84d91eda0054285403b82be1f8c8cd80ef211a04fc7b6899d022100de1a1819d033e06840e28081059e075a019c029232d00b607a8364803714740aa4019872205fa006c00d1275004e009800d0021003e0ce81f303290036009801907c219841ef83e30306000c00683c10636099c063884901ca0e5c121852b0a720cec00d9019140e272c4f88a4f0552161412688a3271a01bc0a7400d80060f8c0c183df0cca0f84034802d0076123429f80372032003415683ad001e0a943138094801f0f7c33283e1147e1b7c0d4400d80060f8c0c1803720320f7c034803b0a7e123401690e90cc2004c4f3800d147e02d40558a09137e0e9c508811b139a056c0198a27044a088c392808b148e0f94519400d80d200dc1ef83e10026238400684b308ea27f2006c3df07c200dc47083e300d200ec2468183000614fc4f3802d21d2003c333800d0cca18643128a5301c20e7c508811b02b2273201bc3df00d20f8c0c18003007614fc246802d001e199c006866507c200f414c83af075a0e8401b807d0c320384529407d87be01a41f18183000600ec29f848d21d203a40168189142200f41d689e70236273414c803707c224b4258403d81d200b40c480a107be01a41f18183000600ec29f848d00c600649578a0901be1acc01e403b805a01a4006807d01d200ec06781e5034500ee03e80e9005a0624034866707be00341f08299075e00ec01b876704d62454102852c812b2244259407d80060f8c0c1901907c20f7c03490e900df466c8cb853d233100b603486610006) (ReplayFast.packedGroup 6 0x469c80c81010a62053204fc78b013e46942fa817508fa08241f99136813f1c14267819b2339025e04b800d203202042de8059004200cc8d3908d233e026c8ce85e505ae027c05e80b18036468a04fd1a72342210c3b9801b0a6246940cb91a28137064c331819a812f3db40408059000e00ca040c081012700a405d40818006008404980811eda00348cc9019012e1c1438691a4812f003480c81892331024e001801881030084001840f08a24694038c70502d9008601090f701023d6c049900700e243f42078359013e3eba049c07100ba02040038f5a8103008487b802921ea0f8c001801521d2004412b839902aa017c48690fb1f5e02e486c4079a33205cc8d3402181be00840ed80711eb6103c50b817f086a164a010c0710cda0082038c02921e901be34e80ee803b003c380808105020074083809704b20e649be8d4b064e1b1c1c388930436101c284839b00b61fcc0ad92a31f9a11841f3405b8052477400fd1f11f8e072c7b9401d87c602043a08003234e0294037801d003e000c8cf401f80061c040d5401d81020b7400780790e0201c40c286ed07c61d04337810d003e078402d849f003a048c06880d70d2a15dc14c82690622030a037c0a500061c041f1809300da04341ce908d232a19bc001870100de056c89f406f813616bc1a880bf00de3f0428486f28127013c00180290126056c8d74093809e1214412815b0b5e44fa040c00f0102032405280b1032201b42998701000600a48ce8093232d0326040866f001e01e438080290f46041c14a88eb012e076c1e482e9021e057439b83490a12148c1138327000a0364036816501920bb43ee80f71022472c60091ea81ef0624115816e81b30a5c18e85f7026a04ec2eb80e4812f0a5404b40b18ade0206337800f0e0202c4040810711d603dc1e482e90252043c39b8d2d1ae60ca401e84aa812712140c740818162000c1c880a505ba003c1f1809b0126406404081c28127000c052804f012502c600783e312cd024e0d1919e80e3156c2e280e4801f19bc0018157012600a400790f521d223ac0b38021a1fa1f6c87d400f8cde000c0ab80930052003c84d908d11d6059c01890a0801f19bc0ab80930052003c01088eb02ce47ac018920e8043000c01483e3232e469c3a093c527d61b148ce400f8f16003c337800302ae024c014919702ce478c0ed81bf23c1003e3c5866f0006055c3808029001e066c0cf919d1f7e07248cf83bf08be056c08f89df001a3db42078a6308a2237c8d288370eee05ac52d823f0431003e3c5815701261c040b3800f00420c740bf804f00d7066c81940218612025c4a68309012e24cc33781db05ba1c041f180011a960a5c11f82110162061424f807101b20dd436e87d50eba1d4c09b8d2d0b361ecc3ca8981131220dc073802100d5003e049878b02ce19bc0ed81570e020f8c0c4817f008a0424007811100020c746a582110e6504460a59034801f047c1b88329077e0f2400783130639042616e870100520f8c08880f30b8a19f42b881090161059e3808029022a059c08880f30b8a0d043bf857082cf3bf412c866f03b600a4290821916a21ca454c8ca3044217ac189411584b219bc08a41578e0200a48ee866f014a076c0b68f72822b233c0c3858f103d024e1f180030126055c8cc914d12aa352c08a823f04b2427487b8f73054647ba0abc7c101261c041f19153021a0e740ad4093812614cc0bf40938e02059c3378003233240bc8a690f711d6071c0ed809323f23dcc0ab91cd213a0d440a48ab881df1ef494483f3174a172c23e845d07f607d4298850901dd06ce380819a82cb07c438a8623028d04f609e855912b9054623485928117022c0b2405580aa0c8c0a8411b8236040a0b3c8510e5a0392045c66d01162d440b3847682c7058c82141b19f0a26ac85741aba03206a6027815a834f1424079400180024d8201bc001006d069600081c080270004009411580020452007c001001d066e000819a83470004509401f8002007a0d0c0010d51067e0008a4a833b00041434197800207420cac001074502e600080b8831f00041a741578002055a0c5c0010629062600081f8830f000419a417b800215ca0a0c001028105be000817a81d70004075416d8002065a0adc001083d05660008a1e82ab00044ce4153800217020a7c00108e5050e0008142828f00043974085800202120a2c00109b901fe000807e827b000436a413780021dba097c0010ea90476000811c82430004356411f80020cc208dc0010379044600083da821f0004338410d80024d4a085c0010a15041600082ea82070004390400d80020032080c00114a903fe00083ce81f3000496940f5800224ba079c0010a0503be000850081d3000428240e58002141a064c0010279004600080108163000438085210e6e162c28140a78002191c3ef408b84aa022a04fc00100b2136204ac8f501921384200407d8cda041203ac3d1068d01a61e0809480cb1a7c058405380ba054a01ec05b04e900b603a8029087d009e02f8232801709ac33686950dde0412003c4d90003014c0018027005a01a401e800b013e0004003817100ca1c9c0728f77241a029c11f807d0942270a03ec0e9000e05c40248fcb00fa26ac90540e9814e08fc0328149000e05c481982e11236071c4bd83f1141e)))) (q (q (ReplayFast.packedGroup 6 0x1f40038f6e80fb0064016802100b600340aa91cc801b0064016802100b647548e9845f1292120c81589cf001a3dba03ccf7900163ce2032c1330235016e00c802d004201568e9800b1f8501464f9820e805b024c00c803715320bb40164037805200da016c093003200b4014806523ba1c1c8f191cb0cda096400083070606108c3e7865b00ba4a8c48080f8805b00a48f491e523c63a040168019012613948f591cb0cda0964000811904720c1c181827d08463f1484d89af08d204e425d851b0982164a00cc0510032021a028c01900520f8c02880550cb60434472890123c63f142348261002a095c008810b121a011407c91dc80ab006404940518032015402d80510052478c40c91dd025e16f428489af1f89018e01489a3102e041202dc0190052479202ac0190052479400c80290cb61f0c62091eb0dca478405d8029205a478c000808d23d21f5c05486bd0166039a029c2ed182d006600c920900a6018c1f1810d206601548f7815509420d2a02ac3e3021a252481940538032016c7e5401980c6016c20680550336198c32f87050e0e00640ed87db1f9e3ce47e3834b00a602da00ccfcf1f7e3f4c7ea8019050a02a202ac1b3081a018c1f18055021a40e43e4807923e901ee00b803a80ab01d40a7806f00a901e602c809a80eb0f8c086406f881a230432d4063a40e016c1f1840d1f9a474c9088017021a000481a88a910ae03540a7914c80ab015447d405b80b6002c8e9405b80b6002c51d91530cb60cdc03791f080b700040058a3b0042196c478833722a6481c90891f10a32023c81a400b9476002c2cd806300b602942e58003226d018e234837a80b7002c2348a3b10f6072c03c839905163dca005c05b08d228ec031914910f6454401081cb0b263d7c203800a80b711a4031807b01d2198c43d82b50b26101c07791ef00b6002c03a407b88d214240fa4075804201d203cd1ef0b96454203ac4690006465443d91d103960e647b7406d86fe3f9a01bc08d006d00e66a58297007101ae00c80b480c306c491a405d8052229a01bc0372395013632d88e5000e3e3c7c481fb1e9d00661f1810d000600640858015000601740038f6c80770f8c0174021800600848d0803b1eda103c02680a500c2406406a8493000d01861f1810d1f7e072c8cf404d80021a64044819113bd00ee1f18015005f278c00840218002008401d80290c0a01ac0178171002e00141cc8a9926fa156c2a7813b030a048c44983750b3e0342017c04d00020e640b88169000a0964336937d250200bc07986630e0202b42cf8b7108ad00be010803b005e05c400b83990a1205fc3ee840f1e7201247af404d800205c4010803b005e005c01483990c0a01ac1ce804d03d2018407a850900da275420783f102b23dca036c80725120abc172846280d70e64323864908521bdc449406181ea175c07287010e9e14bc042858f08ed01360a1811d0c8e18fc07a402f80022a641838171002e00141cc9281011e07840be817b009a169c0a1802f0b3211da026c4f70d42232201dc00115320c1c0b88017000a0e64336937d00520a8439a817900a20b04140806d0d420d5c05587a102760682010c00115320c1c1768171002e0964336937d01420a840bc82c105761c0434983dd0e520b5c07482350736172c02640018076000400b81710041010e32385d7014d003e075800e804300dc1f18001021a0084382806b00860554250816e808700843828037033647bc0d49206806301640aa8705092e0ccc0a9804301f5008603c8021007600dc00080170062018403a83e3021a1c2c22840798002053c01d8037000200c401085450a86005c03083e3021a00a403c800f02c206ba03cc2fb152900c601d8001002e05c401b800107c6043403d906100f205fc018840d0cb6198c022878920a901ee01d8037000201d403d866309422fac0bf865b088247da03dc03b006e000403a816d1efd01e60cd906080eb005c03d406185f619b412c822505ae49dc45a928912d20182038c2571dde08ec26693dc80c30bec11e400182fe018401d803700520114024800100e2026c03a80db0cc603ba03ac045020a00ec01b8021009a456c8a8915900560e642a291551ebe044c83f4071808a04140398071080e103c25084771ebe096408a85cb04760e2c09b40718e0a05ba000c061009600dc1f1839d0736000400a8f73039647c2030c0711f96008401b840d08a201847e94071807600dc1cc8f390042103c22880711fa50186382819a809f352c34e839a806f00a401b8fc5029e00dc0bf802907c63f148ee810d009e40b202fc28f05260602023d249134645ca01bc03702fe00a4022804b020a477201bc35b0052018c01d8021006e01140238445205a172c0398f712136052402f91e9004a04dc40991e30a1214c40ca8469038a0fb4522812480bf00a4010873d05f6036c60b870123cd00de014803b0042039c45c806100be172c0398f7100ea47a49df8037213501d62e58029004a478c28484690121018601480e7117200848a58657277e47a438291e3110a1424074859b00c2426a01dc0030076468404b8021006602047df869d233e11a443d919d017a133c8d280750a8a1ffc03e8f6c807700cc04b8fbf010200840148079013e198c8cf803b135e44dc28485cb004a036a03cc43300f2) (q (ReplayFast.packedGroup 6 0x3f4c28692148047103c002888d0a760dac477851125624b344b690ab2132275c16a4021800a3d3404190a8800300042958005116200749be8017002a1f740fa867913ea101c00c8893081e05fc1f883750b3e3ce40338aa6803b001400b801d21423f2c28889af240d007600a8017000a196c00e80cb09422eac00c401d8cb623947a68fa70a96084a002c0010006466c8e78005240200747ba909f09ea008437491fa8043014c54c401d8002000c00d919a800b0004001919b000a006e00a8183005d001600080032336006c8fd8171002e038400080032336001400d91fb02e2005c7e48259213e4a049be805f064e0de41c2826f007a47f401a914e803705fc00080032336001400d91ed00962b040678fc8803700040a78fc905660124818914f0036006442291fc800b0004001919b1eea19bc8e78e9121f2001400c840f213e05240989203000e1bf48fd817f003a47b416d91ff23fa21ec37487e311f6217c234846508ce0d2c41185171076182c12484a2803b0004001919b000e47ec38c80e2800b000484f8001000a005c0cc807f206247b4062845f23f900160008f7521f20524001919b1f92001400e91fb082e1ef40bf8593106e019c011401d824e19bc0038a9926fa022c9ee400580023f24001919b23da001438c804b23f61fa43f38a9911fa21b4176843d1a9e182200dc4a50129006600091e3003247740c691de8033053c7e2801923c6234c4d740198002477a007c8a11e9900360d283fd096e03340a1400b84b208e4200859f1125001e12c83c51332037411d881f1066137c182830905e60ba4277832d00a1001621880018002001c00190190052465c8cf800d211a00148cc801d234626ec952932e800b000c00585bd0009002e006869d000600048cf91a7130e02c48ca40078006001a002c0010009001e0008075000b00cc035800187c6002c0868005001a0234005800f0e0a0f8c00b800106122264107819d000e006412989a90022009400d800b029e001400680290d36028a00cc007000a0034046800b001e1c1400b80011132083c0ce8305061200ac211821f0796009432e87b70132006a003c005011a1c14000830502420034005800f002e2264107819d0612006401481db04ae05543fd80f10cba0264021400182560014006808d0016003c0008705002e00841908019027a001c014823b04aa094c4d4843900ee18443f992a3004a0fac01885090bae03a200dc00b000a04b400d8136804b002c00287050c9206e407f885280370014006808d0016003c382812d0f8e03a200cc005001a0234005800f0e0a50e400d80f30032005c01280210642009c01588c3020500ae00b8305113206b200dc0051266002c006854d003616ec0c2802b063a0a5c24f80ed0da500ae2988005006e0014046800b0e0a00340078017004200ec0008333005a00ac01c403b801650e4002808d00021c140148f8303363e2201cc25b246100b612d923e8057001404680010632117c43d9040804b005c02b83cb04f20092013c01700ae095412989a900ee00960da87e4804319b412c825f0ce5006e002800d011a002c00780250b62006603a800b80160014046800100a9002e01b8005801a00b400c866d04b2001403d808700024a0411c8a99015a0bb4376859f0d8e009c01491e70c1a426a002c0190cda096400280170041001e1a2902a800b003400c82591a96006c015800b1fba3e8418c8fd902e20014003400b881e002c51d91650316164c07785b28057006c00c802d001a19b412c8d4b000205c49408239000a02b436380b70955006e00c839900f1006600d807b003200ac383816d00f1006600c802b80f6006c383802d00e63bbc12b801500e20104032823a803301ec006801b005a00a400c802b02be11148ee8f71015e478a015c029007200ac02340398052018c7f1402b8cb6239401489af08d214241f493eb1021006603d801b0e0e00a4401845503ea006440d40218042089200dc03b002a00e4026800d002a00e434e8017000a269c4fd845908fa11ec0a285311082005401c8017001a00a4015802d007e05fc08b836f23c6006c8f3404d8b96005c00680d30073005c002800d02ee352c18e8297026a0ed40348b0f0f56198c01c813b03d203cc9fa80e4807f00a48e891cb213201bc8eb4021804208ec108803a804300841f1821d005d00860108663001a076c475803f02e2243421688090536196430d8146807f0084331802d001a0cbc17682d70052001400b89f304220a5c01f80ad0dda167c0268027046a472a013c02900ba009c222404d88fe00b40ed804d00163ea47ef89ab1e7501367c590b51356491201fc02d03b600fc0278bc5256249dc026404f805211fc91590ad0a3a027201fc1db005201641cd802d03b600fc5e292b124ee018440e845f14990086016800d11d6076c19782ed05ae0f8c33482db0076005c4f98211052e1b1c02780ad00fa166c02d80f30a12008401f8bc5104a4ac493b8060804300a4010839500d9016e0ed82ed0052016a03ec00d05b6076c01480e500b714c402c803f1081016623f825c807f00b40ed8bc5256249dc030848502c500b60068701007e0072010c029248e4934924924b249e1f3c462876b0f6a24a429881a70e250066284859b01d1003600c802d0042016c00691cd00b2) (ReplayFast.packedGroup 3 0x3e004801900163df420780032346001432d868511e220e490f887907f244042988140801b143c3ee400b8036000c000817f008a004400983e1072100261ef802f0003007400a80170046003c0008007018200940048019003e0014010808306b9002600e802315324df400080070cda0024007874101164f7400b802501820bb412c80150016154c20d800d27e210143498531018d008e00b8003000a42347df8511135e467a007c017002a007454c82ed0002001c012800f0032002c20380231f4e05448514023803a005454c82ed002e00040038025001e0064005840701960012007c0050046003a012c0052152))) (q (ReplayFast.packedGroup 2 0x5600a8013001e002400c800510ea032c8354015802600440048019000a42844b090fa8027003c3ee800102e2002400c8011001e001428890a110be196c3428531107205048544011801e002c00280cb1e99003e000800b001200640b884a0801b000c005800900320004002800f001a128420781711ed9) (q (ReplayFast.packedGroup 1 0x3db2000c00d00120064002800f00260054003800120d603f488140018002003400a825919460b5c0038011001e002400c80050496144484c83732151) (ReplayFast.packedGroup 0 0x3000242340028001001200640058003027e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41201 : (runProg 6 (evenMask 217) (s41201,get4 s41201 0) p41201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h53 h57 h67 h74 h82 h85 h89 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s41201 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R u48 (R u32 Z3274 32) 48),(R Z7049 u74 74),(R u1 Z13 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4381,(R (R Z7670 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5405,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2390 112),(R Z6212 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z283,Z3446,(R (R Z7191 u74 74) u89 89),Z283⟩,⟨Z1158,Z4772,Z1158,Z1158⟩,⟨Z1984,Z5648,Z1984,Z1984⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6459 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z447 65),Z3668,(R (R Z7340 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1385,Z5064,Z1385,Z1385⟩,⟨Z2131,Z5779,Z2131,Z2131⟩,⟨(R u113 Z2927 113),Z6630,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z650,Z3867,Z7470,Z650⟩,⟨(R u96 Z1557 96),Z5224,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2259 48),Z5998,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,(R (R Z6828 u21 21) u85 85),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3325,Z7100,(R (R Z162 u2 2) u3 3)⟩,⟨(R u82 (R Z931 u81 81) 82),Z4553,(R (R Z7686 u21 21) u85 85),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1853,Z5464,Z1853,Z1853⟩,⟨(R u112 Z2433 112),Z6262,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z300,Z3512,(R (R (R Z7232 u21 21) u74 74) u85 85),Z300⟩,⟨(R Z1198 u85 85),Z4860,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2014,Z5700,Z2014,Z2014⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z6477 u21 21) u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z531,Z3741,Z7376,Z531⟩,⟨(R u32 Z1420 32),Z5101,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,Z5809,Z2165,Z2165⟩,⟨Z2983,(R Z6684 u118 118),Z2983,Z2983⟩⟩,⟨⟨Z671,Z3884,(R (R Z7574 u21 21) u85 85),Z671⟩,⟨(R u96 Z1600 96),Z5265,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2307,(R (R Z6054 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3143,(R Z6890 u89 89),Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3372,(R Z7122 u89 89),(R Z191 u67 67)⟩,⟨Z995,Z4632,(R Z7719 u89 89),Z995⟩,⟨(R (R Z1897 u33 33) u53 53),Z5508,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2474 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z329,Z3570,(R Z7268 u74 74),Z329⟩,⟨(R u96 Z1236 96),Z4932,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5727,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6508 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z562 u67 67),Z3794,Z7419,(R Z562 u67 67)⟩,⟨(R u96 Z1458 96),Z5139,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2207,Z5850,Z2207,Z2207⟩,⟨Z3006,(R (R Z6736 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z721,Z4032,(R Z7613 u118 118),Z721⟩,⟨(R u96 Z1644 96),Z5298,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2332,Z6109,Z2332,Z2332⟩,⟨Z3180,(R Z6966 u118 118),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3417,Z7161,(R Z244 u85 85)⟩,⟨Z1025,Z4716,Z7816,Z1025⟩,⟨(R u34 Z1931 34),Z5586,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2509 113),(R (R Z6404 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z375,Z3635,(R Z7302 u118 118),Z375⟩,⟨(R Z1328 u18 18),Z5011,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2074 112),Z5749,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,Z6586,Z2840,Z2840⟩⟩,⟨⟨Z621,Z3831,(R Z7437 u89 89),Z621⟩,⟨Z1519,Z5164,Z1519,Z1519⟩,⟨Z2231,Z5872,Z2231,Z2231⟩,⟨(R Z3047 u115 115),(R Z6782 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z761,Z4216,(R (R Z7654 u21 21) u85 85),Z761⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5374,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2351 48),Z6158,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3228,(R Z6991 u89 89),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 (R u96 Z3300 96) 112),Z7062,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4400,(R (R Z7674 u21 21) u85 85),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u34 Z1819 34),Z5414,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u48 Z2405 48),(R Z6224 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z288,Z3454,(R Z7198 u74 74),Z288⟩,⟨(R Z1171 u21 21),Z4779,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨Z1993,Z5661,Z1993,Z1993⟩,⟨Z2671,(R (R Z6463 u21 21) u85 85),Z2671,Z2671⟩⟩,⟨⟨Z472,Z3697,(R Z7345 u89 89),Z472⟩,⟨Z1404,Z5068,Z1404,Z1404⟩,⟨Z2136,Z5785,Z2136,Z2136⟩,⟨Z2946,Z6638,Z2946,Z2946⟩⟩,⟨⟨Z654,Z3871,Z7477,Z654⟩,⟨(R u96 Z1561 96),Z5231,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),Z6008,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3104,(R Z6833 u89 89),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z178,Z3331,Z7105,Z178⟩,⟨Z936,Z4573,(R Z7699 u89 89),Z936⟩,⟨(R Z1866 u98 98),Z5475,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2437 112),Z6272,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z308,Z3528,(R (R (R Z7236 u21 21) u74 74) u85 85),Z308⟩,⟨(R u32 Z1206 32),Z4899,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2019,Z5707,Z2019,Z2019⟩,⟨Z2754,(R (R Z6482 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3760,Z7380,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5111,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2185 u74 74),Z5813,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2988,Z6698,Z2988,Z2988⟩⟩,⟨⟨Z679,Z3977,(R Z7580 u89 89),Z679⟩,⟨(R u96 Z1604 96),Z5269,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2312,Z6074,Z2312,Z2312⟩,⟨Z3153,(R (R Z6906 u74 74) u89 89),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3382,Z7139,(R u1 Z199 1)⟩,⟨Z1008,Z4656,(R Z7771 u118 118),Z1008⟩,⟨Z1905,Z5537,Z1905,Z1905⟩,⟨(R u112 Z2478 112),Z6324,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z341,Z3589,(R Z7279 u74 74),Z341⟩,⟨(R u96 Z1244 96),Z4971,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5733,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2821,(R (R Z6516 u89 89) u118 118),Z2821,Z2821⟩⟩,⟨⟨Z567,Z3810,(R (R (R Z7423 u21 21) u85 85) u89 89),Z567⟩,⟨Z1476,Z5143,Z1476,Z1476⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6748 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4085,Z7617,Z736⟩,⟨(R u96 Z1648 96),Z5306,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2338,Z6120,Z2338,Z2338⟩,⟨Z3190,(R (R Z6975 u21 21) u85 85),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z256,Z3424,(R Z7175 u74 74),Z256⟩,⟨(R u82 Z1030 82),Z4732,(R Z7824 u118 118),(R u82 Z1030 82)⟩,⟨(R u34 Z1943 34),Z5596,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6424,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z380,Z3642,(R (R Z7320 u21 21) u85 85),Z380⟩,⟨(R u82 Z1351 82),Z5025,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5757,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2865,Z6600,Z2865,Z2865⟩⟩,⟨⟨Z628,Z3852,(R Z7441 u89 89),Z628⟩,⟨(R u32 Z1523 32),Z5178,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,Z5922,Z2236,Z2236⟩,⟨Z3052,Z6790,Z3052,Z3052⟩⟩,⟨⟨Z768,Z4236,(R (R Z7658 u21 21) u85 85),Z768⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5378,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2362 48),Z6166,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,Z7007,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3317,(R (R Z7070 u21 21) u85 85),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u82 Z923 82),Z4492,(R (R (R Z7678 u21 21) u85 85) u118 118),(R u82 Z923 82)⟩,⟨Z1828,Z5429,Z1828,Z1828⟩,⟨(R u48 Z2409 48),Z6242,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z292,Z3465,(R Z7220 u74 74),Z292⟩,⟨Z1181,Z4816,Z1181,Z1181⟩,⟨Z1999,Z5674,Z1999,Z1999⟩,⟨(R Z2675 u115 115),(R (R Z6467 u21 21) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3704,(R Z7349 u89 89),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1408 u89 89),Z5072,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u34 Z2145 34),Z5792,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2965,(R Z6656 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z663,Z3875,Z7484,Z663⟩,⟨(R u32 Z1576 32),Z5250,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),Z6026,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z6848,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z183,Z3339,(R (R Z7111 u21 21) u85 85),Z183⟩,⟨(R (R Z960 u3 3) u51 51),Z4588,(R Z7706 u89 89),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1870 u98 98),Z5479,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u48 Z2461 48),Z6280,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z315,Z3542,(R (R Z7241 u74 74) u89 89),Z315⟩,⟨(R u32 Z1215 32),Z4910,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,Z5713,Z2024,Z2024⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6487 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z544,Z3764,Z7387,Z544⟩,⟨(R u96 Z1444 96),Z5122,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z5830,Z2189,Z2189⟩,⟨Z2993,Z6708,Z2993,Z2993⟩⟩,⟨⟨Z695,Z3993,Z7601,Z695⟩,⟨(R u96 Z1608 96),Z5283,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2316,Z6088,Z2316,Z2316⟩,⟨Z3157,Z6928,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3393,Z7146,(R u1 Z212 1)⟩,⟨(R Z1015 u18 18),Z4665,Z7783,(R Z1015 u18 18)⟩,⟨Z1912,Z5543,Z1912,Z1912⟩,⟨(R u112 Z2482 112),Z6336,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3615,(R (R Z7284 u74 74) u118 118),(R Z348 u67 67)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4996,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),Z5741,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2828,Z6570,Z2828,Z2828⟩⟩,⟨⟨Z591,Z3821,(R (R Z7428 u21 21) u85 85),Z591⟩,⟨Z1485,Z5147,Z1485,Z1485⟩,⟨Z2223,Z5862,Z2223,Z2223⟩,⟨Z3031,(R Z6756 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z740,Z4109,(R (R (R Z7637 u21 21) u85 85) u89 89),Z740⟩,⟨(R u96 Z1652 96),Z5318,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2342,Z6134,Z2342,Z2342⟩,⟨(R Z3208 u118 118),(R (R Z6979 u21 21) u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z267,Z3430,(R Z7181 u74 74),Z267⟩,⟨Z1115,Z4742,(R Z7844 u118 118),Z1115⟩,⟨(R (R Z1971 u98 98) u118 118),Z5608,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2628,Z6444,Z2628,Z2628⟩⟩,⟨⟨Z391,Z3649,Z7330,Z391⟩,⟨Z1370,Z5056,Z1370,Z1370⟩,⟨Z2112,Z5764,Z2112,Z2112⟩,⟨Z2876,(R Z6610 u118 118),Z2876,Z2876⟩⟩,⟨⟨Z638,Z3858,Z7455,Z638⟩,⟨(R u32 Z1533 32),Z5186,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨Z3075,(R (R Z6820 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z774,Z4288,(R (R (R Z7662 u21 21) u85 85) u118 118),Z774⟩,⟨Z1770,Z5386,Z1770,Z1770⟩,⟨(R u112 Z2376 112),(R Z6184 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3252,Z7034,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3321,(R (R Z7095 u21 21) u85 85),Z141⟩,⟨(R u82 Z927 82),Z4516,(R (R Z7682 u21 21) u85 85),(R u82 Z927 82)⟩,⟨Z1843,Z5455,Z1843,Z1843⟩,⟨(R u112 Z2429 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z296,Z3503,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z296⟩,⟨Z1194,Z4848,Z1194,Z1194⟩,⟨Z2007,Z5681,Z2007,Z2007⟩,⟨(R Z2679 u115 115),(R (R Z6472 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z512,Z3719,Z7371,Z512⟩,⟨(R Z1412 u89 89),Z5092,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u34 Z2153 34),Z5800,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6672,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z667,Z3880,(R (R Z7570 u21 21) u85 85),Z667⟩,⟨(R u32 Z1580 32),Z5260,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),(R Z6036 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3128 u57 57),Z6870,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩⟩,⟨⟨⟨Z187,Z3357,(R (R Z7115 u21 21) u85 85),Z187⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4609,(R (R Z7713 u89 89) u118 118),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1886,Z5499,Z1886,Z1886⟩,⟨(R u48 Z2467 48),Z6290,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z322 u3 3),Z3560,(R (R Z7245 u74 74) u89 89),(R Z322 u3 3)⟩,⟨(R u32 Z1221 32),Z4926,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,Z5721,Z2028,Z2028⟩,⟨Z2797,(R (R Z6491 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z554,Z3771,(R Z7412 u89 89),Z554⟩,⟨(R u96 Z1451 96),Z5132,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,Z5834,Z2202,Z2202⟩,⟨Z2997,(R (R Z6719 u21 21) u85 85),Z2997,Z2997⟩⟩,⟨⟨Z717,Z4013,Z7608,Z717⟩,⟨(R u32 Z1631 32),Z5288,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2327,(R Z6102 u74 74),Z2327,Z2327⟩,⟨Z3166,(R Z6941 u118 118),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3399,(R Z7153 u118 118),(R u65 Z227 65)⟩,⟨(R u82 Z1019 82),Z4685,Z7800,(R u82 Z1019 82)⟩,⟨Z1922,Z5579,Z1922,Z1922⟩,⟨(R u112 Z2487 112),Z6344,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z353,Z3619,(R (R Z7295 u21 21) u85 85),Z353⟩,⟨Z1311,Z5002,Z1311,Z1311⟩,⟨(R u112 Z2067 112),Z5745,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2835 u115 115),Z6578,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z3827,(R (R Z7432 u21 21) u85 85),(R Z614 u74 74)⟩,⟨(R Z1515 u89 89),Z5159,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2227,Z5868,Z2227,Z2227⟩,⟨Z3038,Z6764,Z3038,Z3038⟩⟩,⟨⟨Z746,Z4173,(R (R (R Z7641 u21 21) u85 85) u89 89),Z746⟩,⟨(R u96 Z1656 96),Z5368,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2346,Z6148,Z2346,Z2346⟩,⟨Z3223,(R Z6984 u89 89),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3437,(R Z7185 u74 74),(R Z272 u2 2)⟩,⟨(R u82 Z1138 82),Z4758,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5623,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2648,(R (R (R Z6451 u21 21) u85 85) u89 89),Z2648,Z2648⟩⟩,⟨⟨Z403,Z3661,(R (R Z7336 u21 21) u85 85),Z403⟩,⟨Z1375,Z5060,Z1375,Z1375⟩,⟨Z2122,Z5771,Z2122,Z2122⟩,⟨Z2891,Z6620,Z2891,Z2891⟩⟩,⟨⟨(R Z644 u9 9),Z3862,(R Z7463 u118 118),(R Z644 u9 9)⟩,⟨(R u96 Z1547 96),Z5211,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),(R (R Z5984 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3081,(R (R (R Z6824 u21 21) u85 85) u118 118),Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4344,(R (R Z7666 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5394,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2386 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3260,(R Z7044 u74 74),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R u48 (R u32 Z3280 32) 48),Z7053,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4389,(R (R Z7671 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5408,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2402 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z284,Z3449,(R Z7194 u74 74),Z284⟩,⟨Z1166,Z4773,Z1166,Z1166⟩,⟨Z1989,Z5649,Z1989,Z1989⟩,⟨Z2668,(R (R Z6460 u21 21) u85 85),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z450 65),Z3670,(R (R Z7341 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1394,Z5065,Z1394,Z1394⟩,⟨Z2133,Z5781,Z2133,Z2133⟩,⟨(R u113 Z2930 113),Z6632,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z651,Z3868,Z7471,Z651⟩,⟨(R u96 Z1558 96),Z5225,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2260 48),Z6002,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3100,(R Z6830 u89 89),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3326,(R Z7102 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4557,(R (R Z7687 u21 21) u85 85),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1854,Z5472,Z1854,Z1854⟩,⟨(R u112 Z2434 112),Z6266,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z302,Z3514,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z302⟩,⟨Z1199,Z4874,Z1199,Z1199⟩,⟨Z2015,Z5704,Z2015,Z2015⟩,⟨Z2748,(R (R Z6478 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3756,Z7377,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5103,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2168,Z5810,Z2168,Z2168⟩,⟨Z2984,(R Z6686 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z676,Z3885,(R (R Z7575 u21 21) u85 85),Z676⟩,⟨(R u96 Z1601 96),Z5266,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2308,(R (R Z6056 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3145,Z6895,Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3373,(R (R Z7123 u89 89) u118 118),(R Z192 u67 67)⟩,⟨Z996,Z4633,(R Z7720 u89 89),Z996⟩,⟨Z1899,Z5524,Z1899,Z1899⟩,⟨(R u112 Z2475 112),(R Z6306 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z330,Z3572,(R Z7269 u74 74),Z330⟩,⟨(R u96 Z1238 96),Z4942,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5728,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6510 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z563 u67 67),Z3795,Z7420,(R Z563 u67 67)⟩,⟨Z1466,Z5140,Z1466,Z1466⟩,⟨Z2208,Z5852,Z2208,Z2208⟩,⟨Z3009,(R Z6737 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z723 u74 74),Z4033,Z7614,(R Z723 u74 74)⟩,⟨(R u96 Z1645 96),Z5303,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2333,Z6111,Z2333,Z2333⟩,⟨Z3181,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z247,Z3418,Z7162,Z247⟩,⟨(R u82 Z1027 82),Z4717,Z7817,(R u82 Z1027 82)⟩,⟨Z1934,Z5589,Z1934,Z1934⟩,⟨(R u113 Z2515 113),(R Z6408 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z377,Z3637,Z7303,Z377⟩,⟨(R Z1329 u18 18),Z5012,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2076 112),Z5750,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2841,Z6590,Z2841,Z2841⟩⟩,⟨⟨Z622,Z3832,(R Z7438 u89 89),Z622⟩,⟨(R u32 Z1520 32),Z5167,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2232,Z5883,Z2232,Z2232⟩,⟨(R Z3049 u115 115),Z6784,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z762,Z4217,(R (R (R Z7655 u21 21) u85 85) u118 118),Z762⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5375,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z6160,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3229,Z7001,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u112 (R u96 Z3306 96) 112),Z7066,(R u65 Z28 65)⟩,⟨(R u82 Z920 82),Z4405,(R (R Z7675 u21 21) u85 85),(R u82 Z920 82)⟩,⟨(R u34 Z1820 34),Z5416,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2406 48),(R Z6228 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z289,Z3456,(R Z7199 u74 74),Z289⟩,⟨(R Z1172 u21 21),Z4803,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1994,Z5662,Z1994,Z1994⟩,⟨Z2672,(R (R Z6464 u21 21) u85 85),Z2672,Z2672⟩⟩,⟨⟨Z475,Z3699,(R Z7346 u89 89),Z475⟩,⟨Z1405,Z5069,Z1405,Z1405⟩,⟨(R u34 Z2138 34),Z5786,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2958,Z6644,Z2958,Z2958⟩⟩,⟨⟨Z656,Z3872,(R Z7480 u118 118),Z656⟩,⟨(R u32 Z1573 32),Z5240,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2274 112),(R Z6012 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,(R (R Z6834 u89 89) u118 118),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z179,Z3333,(R (R (R Z7107 u21 21) u85 85) u89 89),Z179⟩,⟨Z941,Z4576,(R Z7702 u89 89),Z941⟩,⟨(R Z1867 u98 98),Z5476,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u48 Z2456 48),(R Z6274 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z309,Z3531,(R (R (R Z7237 u21 21) u74 74) u85 85),Z309⟩,⟨(R u32 Z1209 32),Z4900,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z5708,Z2021,Z2021⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6484 u21 21) u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z539,Z3761,Z7384,Z539⟩,⟨(R u32 Z1431 32),Z5114,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2186 u74 74) u98 98),Z5814,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z2989,Z6700,Z2989,Z2989⟩⟩,⟨⟨Z680,Z3981,Z7597,Z680⟩,⟨(R u96 Z1605 96),Z5272,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2313,Z6076,Z2313,Z2313⟩,⟨Z3154,(R Z6908 u74 74),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3384,Z7142,(R u1 Z201 1)⟩,⟨Z1009,Z4657,Z7773,Z1009⟩,⟨Z1906,Z5538,Z1906,Z1906⟩,⟨(R u112 Z2479 112),Z6328,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z342,Z3595,(R Z7280 u74 74),Z342⟩,⟨(R u96 Z1245 96),Z4981,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z5734,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2822,(R Z6524 u89 89),Z2822,Z2822⟩⟩,⟨⟨Z568,Z3811,(R (R Z7425 u21 21) u85 85),Z568⟩,⟨Z1478,Z5144,Z1478,Z1478⟩,⟨Z2217,Z5857,Z2217,Z2217⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6749 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z737,Z4096,(R (R (R Z7634 u21 21) u85 85) u89 89),Z737⟩,⟨(R u96 Z1649 96),Z5308,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2339,(R (R Z6121 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3191,(R (R Z6976 u21 21) u85 85),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z261,Z3425,(R (R (R Z7176 u21 21) u74 74) u85 85),Z261⟩,⟨(R u82 Z1031 82),Z4733,(R Z7825 u118 118),(R u82 Z1031 82)⟩,⟨Z1948,Z5597,Z1948,Z1948⟩,⟨(R u113 Z2550 113),(R Z6432 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z382,Z3644,Z7323,Z382⟩,⟨(R (R Z1356 u74 74) u89 89),Z5027,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5758,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2866,Z6602,Z2866,Z2866⟩⟩,⟨⟨Z632,Z3854,(R Z7442 u89 89),Z632⟩,⟨(R u32 Z1530 32),Z5183,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2237,(R Z5934 u118 118),Z2237,Z2237⟩,⟨Z3054,Z6791,Z3054,Z3054⟩⟩,⟨⟨Z771,Z4237,(R (R Z7659 u21 21) u85 85),Z771⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5380,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2363 48),Z6168,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,Z7014,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3318,Z7076,(R u65 Z62 65)⟩,⟨(R u82 Z924 82),Z4497,(R (R (R Z7679 u21 21) u85 85) u118 118),(R u82 Z924 82)⟩,⟨(R u34 Z1830 34),Z5430,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u48 Z2410 48),Z6244,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z293,Z3467,(R Z7223 u74 74),Z293⟩,⟨Z1191,Z4822,Z1191,Z1191⟩,⟨Z2002,Z5676,Z2002,Z2002⟩,⟨(R Z2676 u115 115),(R (R Z6468 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z482 u9 9),Z3706,(R Z7351 u89 89),(R Z482 u9 9)⟩,⟨(R Z1409 u89 89),Z5077,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2146,Z5794,Z2146,Z2146⟩,⟨(R (R Z2967 u50 50) u57 57),Z6660,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z664,Z3877,Z7487,Z664⟩,⟨(R u32 Z1577 32),Z5252,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),Z6028,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,Z6856,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z184,Z3341,(R (R Z7112 u21 21) u85 85),Z184⟩,⟨(R (R Z962 u3 3) u51 51),Z4600,(R (R Z7707 u89 89) u118 118),(R (R Z962 u3 3) u51 51)⟩,⟨Z1871,Z5480,Z1871,Z1871⟩,⟨(R u48 Z2462 48),Z6282,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z316,Z3553,(R (R Z7242 u74 74) u89 89),Z316⟩,⟨(R u32 Z1216 32),Z4911,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,Z5715,Z2025,Z2025⟩,⟨Z2787,(R (R Z6488 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z548,Z3765,Z7393,Z548⟩,⟨(R u96 Z1445 96),Z5126,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,Z5831,Z2193,Z2193⟩,⟨Z2994,Z6710,Z2994,Z2994⟩⟩,⟨⟨Z697,Z3997,Z7602,Z697⟩,⟨Z1624,Z5284,Z1624,Z1624⟩,⟨Z2318,Z6092,Z2318,Z2318⟩,⟨Z3158,(R (R Z6934 u21 21) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3394,Z7149,(R Z218 u21 21)⟩,⟨(R u82 Z1016 82),Z4676,Z7784,(R u82 Z1016 82)⟩,⟨Z1918,Z5557,Z1918,Z1918⟩,⟨(R u112 Z2483 112),Z6340,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3616,(R Z7290 u74 74),(R Z349 u67 67)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4998,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2061 112),Z5742,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2829,Z6572,Z2829,Z2829⟩⟩,⟨⟨Z599,Z3823,(R (R (R Z7429 u21 21) u85 85) u118 118),Z599⟩,⟨(R Z1490 u21 21),Z5148,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2224,Z5863,Z2224,Z2224⟩,⟨Z3032,(R Z6758 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z741,Z4124,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z741⟩,⟨(R u96 Z1653 96),Z5359,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2343,Z6138,Z2343,Z2343⟩,⟨(R Z3210 u118 118),(R (R Z6980 u21 21) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3433,(R Z7182 u74 74),(R Z268 u2 2)⟩,⟨(R Z1119 u21 21),Z4743,Z7851,(R Z1119 u21 21)⟩,⟨(R Z1972 u98 98),Z5613,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2645,Z6446,Z2645,Z2645⟩⟩,⟨⟨Z392,Z3651,(R (R (R Z7332 u21 21) u85 85) u89 89),Z392⟩,⟨Z1371,Z5057,Z1371,Z1371⟩,⟨Z2113,Z5765,Z2113,Z2113⟩,⟨(R Z2887 u118 118),(R Z6612 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z639 u9 9),Z3859,(R Z7456 u118 118),(R Z639 u9 9)⟩,⟨(R u32 Z1534 32),Z5189,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2241,(R Z5964 u74 74),Z2241,Z2241⟩,⟨Z3077,(R (R Z6821 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z775,Z4297,(R (R Z7663 u21 21) u85 85),Z775⟩,⟨(R (R Z1786 u33 33) u51 51),Z5388,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2377 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3254,(R Z7038 u74 74),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3322,(R Z7096 u89 89),Z158⟩,⟨(R u82 Z928 82),Z4528,(R (R Z7683 u21 21) u85 85),(R u82 Z928 82)⟩,⟨Z1850,Z5459,Z1850,Z1850⟩,⟨(R u112 Z2430 112),(R Z6250 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z297,Z3505,(R (R (R Z7229 u21 21) u74 74) u85 85),Z297⟩,⟨(R Z1195 u85 85),Z4854,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2009,Z5686,Z2009,Z2009⟩,⟨(R u113 Z2718 113),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z518,Z3724,Z7373,Z518⟩,⟨Z1413,Z5093,Z1413,Z1413⟩,⟨(R u34 Z2154 34),Z5803,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2978,(R Z6676 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z668,Z3881,(R (R Z7571 u21 21) u85 85),Z668⟩,⟨(R u32 Z1581 32),Z5262,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R (R Z3130 u53 53) u57 57),Z6872,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3359,(R (R Z7116 u21 21) u85 85),(R Z188 u67 67)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4613,(R Z7714 u89 89),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5501,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2471 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z323 u3 3),Z3561,(R (R Z7247 u74 74) u89 89),(R Z323 u3 3)⟩,⟨(R u96 Z1229 96),Z4927,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2029,Z5722,Z2029,Z2029⟩,⟨Z2807,(R (R Z6492 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z557,Z3773,Z7415,Z557⟩,⟨(R u96 Z1452 96),Z5133,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,Z5837,Z2203,Z2203⟩,⟨Z2998,(R Z6720 u89 89),Z2998,Z2998⟩⟩,⟨⟨(R Z718 u74 74),Z4017,Z7609,(R Z718 u74 74)⟩,⟨(R u32 Z1636 32),Z5291,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2328,(R Z6104 u74 74),Z2328,Z2328⟩,⟨Z3167,Z6943,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3412,Z7154,(R u65 Z231 65)⟩,⟨Z1021,Z4701,Z7804,Z1021⟩,⟨Z1923,Z5580,Z1923,Z1923⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6348,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z354,Z3620,(R Z7296 u89 89),Z354⟩,⟨Z1313,Z5005,Z1313,Z1313⟩,⟨(R u112 Z2070 112),Z5746,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2836 u115 115),Z6580,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z616,Z3828,(R (R Z7433 u21 21) u85 85),Z616⟩,⟨(R Z1516 u85 85),Z5160,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2228,Z5869,Z2228,Z2228⟩,⟨Z3041,(R (R Z6767 u21 21) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z747,Z4181,(R (R (R Z7642 u21 21) u85 85) u89 89),Z747⟩,⟨(R u96 Z1657 96),Z5369,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2347,(R Z6150 u118 118),Z2347,Z2347⟩,⟨Z3224,(R Z6986 u89 89),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z276,Z3439,(R Z7187 u74 74),Z276⟩,⟨(R (R Z1145 u85 85) u118 118),Z4763,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5624,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6452 u21 21) u85 85) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3663,(R (R Z7337 u21 21) u85 85),Z404⟩,⟨Z1376,Z5061,Z1376,Z1376⟩,⟨Z2125,Z5772,Z2125,Z2125⟩,⟨(R Z2892 u118 118),Z6622,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z645,Z3863,Z7465,Z645⟩,⟨(R u96 Z1548 96),Z5213,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),(R Z5986 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3082,(R (R Z6825 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4345,(R (R Z7667 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5400,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2387 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3261,(R Z7045 u74 74),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u48 (R u32 Z3283 32) 48),Z7055,(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4392,(R (R Z7672 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5409,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z286,Z3451,(R Z7195 u74 74),Z286⟩,⟨Z1167,Z4774,Z1167,Z1167⟩,⟨Z1990,Z5652,Z1990,Z1990⟩,⟨Z2669,(R (R Z6461 u21 21) u85 85),Z2669,Z2669⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3672,(R (R Z7342 u21 21) u85 85),(R (R Z455 u74 74) u89 89)⟩,⟨Z1395,Z5066,Z1395,Z1395⟩,⟨Z2134,Z5782,Z2134,Z2134⟩,⟨(R u113 Z2933 113),(R Z6634 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z652,Z3869,(R Z7474 u118 118),Z652⟩,⟨(R u96 Z1559 96),Z5227,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),Z6003,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,(R Z6831 u89 89),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3327,Z7103,(R (R Z164 u2 2) u3 3)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4565,(R Z7697 u89 89),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1863,Z5473,Z1863,Z1863⟩,⟨(R u112 Z2435 112),Z6268,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z303,Z3515,(R (R (R Z7234 u21 21) u74 74) u85 85),Z303⟩,⟨(R Z1200 u85 85),Z4875,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2016,Z5705,Z2016,Z2016⟩,⟨Z2749,(R (R Z6480 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3758,(R Z7378 u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5104,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u98 98),Z5811,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2985,(R Z6688 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z677,Z3886,(R (R Z7576 u21 21) u85 85),Z677⟩,⟨(R u96 Z1602 96),Z5267,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3151,(R Z6902 u74 74),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z194,Z3375,(R Z7124 u89 89),Z194⟩,⟨Z997,Z4641,(R (R Z7724 u89 89) u118 118),Z997⟩,⟨Z1900,Z5531,Z1900,Z1900⟩,⟨(R u112 Z2476 112),Z6320,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z335,Z3578,(R Z7271 u74 74),Z335⟩,⟨(R u96 Z1241 96),Z4943,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z5730,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2815,(R Z6511 u89 89),Z2815,Z2815⟩⟩,⟨⟨(R Z564 u67 67),Z3799,Z7421,(R Z564 u67 67)⟩,⟨Z1472,Z5141,Z1472,Z1472⟩,⟨Z2209,Z5853,Z2209,Z2209⟩,⟨Z3018,Z6739,Z3018,Z3018⟩⟩,⟨⟨Z724,Z4041,Z7615,Z724⟩,⟨(R u96 Z1646 96),Z5304,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,Z6112,Z2334,Z2334⟩,⟨Z3182,(R (R Z6973 u21 21) u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z249,Z3420,Z7171,Z249⟩,⟨(R u82 Z1028 82),Z4720,(R Z7818 u118 118),(R u82 Z1028 82)⟩,⟨(R u34 Z1936 34),Z5592,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2516 113),Z6418,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z378,Z3639,Z7304,Z378⟩,⟨(R Z1333 u18 18),Z5017,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨Z2862,Z6596,Z2862,Z2862⟩⟩,⟨⟨Z626,Z3842,(R (R Z7439 u89 89) u118 118),Z626⟩,⟨(R u32 Z1521 32),Z5173,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2234,(R Z5887 u74 74),Z2234,Z2234⟩,⟨(R Z3050 u115 115),Z6787,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z764,Z4221,(R (R Z7656 u21 21) u85 85),Z764⟩,⟨(R u34 Z1723 34),Z5376,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2360 48),Z6162,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,Z7003,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u112 (R u96 Z3309 96) 112),Z7067,(R u65 Z30 65)⟩,⟨(R u82 Z921 82),Z4429,(R (R Z7676 u21 21) u85 85),(R u82 Z921 82)⟩,⟨(R u34 Z1821 34),Z5417,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u48 Z2407 48),(R Z6232 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z290,Z3460,(R (R (R Z7215 u21 21) u74 74) u85 85),Z290⟩,⟨Z1173,Z4804,Z1173,Z1173⟩,⟨Z1995,Z5671,Z1995,Z1995⟩,⟨Z2673,(R (R Z6465 u21 21) u85 85),Z2673,Z2673⟩⟩,⟨⟨Z478,Z3701,(R Z7347 u89 89),Z478⟩,⟨Z1406,Z5070,Z1406,Z1406⟩,⟨(R u34 Z2141 34),Z5787,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2959,Z6648,Z2959,Z2959⟩⟩,⟨⟨Z657,Z3873,(R Z7481 u118 118),Z657⟩,⟨(R u32 Z1574 32),Z5242,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2275 112),Z6020,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3108,(R Z6835 u89 89),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z180,Z3335,(R (R Z7109 u21 21) u85 85),Z180⟩,⟨(R Z958 u51 51),Z4577,(R Z7703 u89 89),(R Z958 u51 51)⟩,⟨(R Z1868 u98 98),Z5477,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u48 Z2457 48),(R Z6276 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z310,Z3536,(R (R Z7239 u74 74) u89 89),Z310⟩,⟨(R u32 Z1210 32),Z4903,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,Z5709,Z2022,Z2022⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6485 u21 21) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z541,Z3762,Z7385,Z541⟩,⟨(R u32 Z1432 32),Z5116,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2187 u74 74) u98 98),Z5815,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z2990,Z6704,Z2990,Z2990⟩⟩,⟨⟨Z689,Z3985,Z7598,Z689⟩,⟨(R u96 Z1606 96),Z5280,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2314,Z6080,Z2314,Z2314⟩,⟨Z3155,(R Z6914 u74 74),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3385,Z7144,(R u1 Z205 1)⟩,⟨(R Z1010 u18 18),Z4661,Z7774,(R Z1010 u18 18)⟩,⟨Z1907,Z5540,Z1907,Z1907⟩,⟨(R u112 Z2480 112),(R Z6332 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z346,Z3613,(R Z7281 u74 74),Z346⟩,⟨(R u96 Z1247 96),Z4982,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z5738,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2823,(R Z6528 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z588,Z3813,(R (R Z7426 u21 21) u85 85),Z588⟩,⟨Z1479,Z5145,Z1479,Z1479⟩,⟨Z2218,Z5859,Z2218,Z2218⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6752 u21 21) u74 74) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4100,(R (R (R Z7635 u21 21) u85 85) u89 89),Z738⟩,⟨(R u96 Z1650 96),Z5309,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2340,(R (R Z6122 u21 21) u85 85),Z2340,Z2340⟩,⟨(R Z3205 u118 118),(R (R (R Z6977 u21 21) u85 85) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z262,Z3427,(R (R Z7177 u74 74) u89 89),Z262⟩,⟨Z1040,Z4734,(R Z7833 u118 118),Z1040⟩,⟨Z1954,Z5603,Z1954,Z1954⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6434,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z383,Z3645,Z7325,Z383⟩,⟨Z1360,Z5028,Z1360,Z1360⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5759,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2872,Z6606,Z2872,Z2872⟩⟩,⟨⟨Z633,Z3855,(R Z7443 u89 89),Z633⟩,⟨(R u32 Z1531 32),Z5184,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2238,Z5942,Z2238,Z2238⟩,⟨Z3055,(R (R Z6806 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z772,Z4277,(R (R Z7660 u21 21) u85 85),Z772⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5381,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2364 48),(R Z6174 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,Z7019,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3319,(R Z7077 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z925 82),Z4509,(R (R (R Z7680 u21 21) u85 85) u118 118),(R u82 Z925 82)⟩,⟨(R u34 Z1832 34),Z5445,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u48 Z2411 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z294,Z3498,(R Z7224 u74 74),Z294⟩,⟨Z1192,Z4841,Z1192,Z1192⟩,⟨Z2004,Z5678,Z2004,Z2004⟩,⟨(R Z2677 u115 115),(R (R Z6469 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3708,(R Z7365 u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1410 u89 89),Z5083,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u34 Z2150 34),Z5798,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6664,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z665,Z3878,(R (R (R Z7567 u21 21) u85 85) u89 89),Z665⟩,⟨(R u32 Z1578 32),Z5253,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),Z6030,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6857,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z185,Z3351,(R (R (R Z7113 u21 21) u85 85) u118 118),Z185⟩,⟨Z967,Z4601,(R Z7709 u89 89),Z967⟩,⟨Z1875,Z5487,Z1875,Z1875⟩,⟨(R u48 Z2465 48),Z6284,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z320,Z3555,(R (R (R Z7243 u74 74) u89 89) u118 118),Z320⟩,⟨(R u32 Z1218 32),Z4912,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2026,Z5716,Z2026,Z2026⟩,⟨Z2795,(R (R Z6489 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z550,Z3767,Z7394,Z550⟩,⟨(R u96 Z1446 96),Z5127,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2198,Z5832,Z2198,Z2198⟩,⟨Z2995,Z6712,Z2995,Z2995⟩⟩,⟨⟨Z705,Z4009,Z7603,Z705⟩,⟨(R u32 Z1628 32),Z5286,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2319,Z6094,Z2319,Z2319⟩,⟨Z3163,(R Z6935 u89 89),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3395,Z7150,(R u65 Z221 65)⟩,⟨(R u82 Z1017 82),Z4677,Z7795,(R u82 Z1017 82)⟩,⟨Z1919,Z5564,Z1919,Z1919⟩,⟨(R u112 Z2484 112),Z6342,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3617,(R Z7292 u74 74),(R Z351 u67 67)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4999,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),Z5743,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2833,Z6574,Z2833,Z2833⟩⟩,⟨⟨(R Z612 u74 74),Z3824,(R (R Z7430 u21 21) u85 85),(R Z612 u74 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5152,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2225,Z5864,Z2225,Z2225⟩,⟨Z3035,(R Z6760 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z742,Z4148,(R (R (R Z7639 u21 21) u85 85) u89 89),Z742⟩,⟨(R u96 Z1654 96),Z5362,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2344,Z6142,Z2344,Z2344⟩,⟨Z3211,(R (R Z6981 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3434,(R (R Z7183 u74 74) u118 118),(R Z269 u2 2)⟩,⟨(R Z1121 u18 18),Z4751,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5618,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2646,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2646,Z2646⟩⟩,⟨⟨Z400,Z3658,(R (R Z7334 u21 21) u85 85),Z400⟩,⟨Z1372,Z5058,Z1372,Z1372⟩,⟨Z2116,Z5767,Z2116,Z2116⟩,⟨(R Z2888 u118 118),Z6614,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z640 u9 9),Z3860,Z7461,(R Z640 u9 9)⟩,⟨(R u32 Z1535 32),Z5192,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),(R (R Z5981 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3078,(R (R Z6822 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z777,Z4329,(R (R Z7664 u21 21) u85 85),Z777⟩,⟨(R (R Z1787 u3 3) u33 33),Z5389,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2378 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3255,(R Z7040 u74 74),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3323,Z7098,Z159⟩,⟨(R u82 Z929 82),Z4536,(R (R Z7684 u21 21) u85 85),(R u82 Z929 82)⟩,⟨Z1851,Z5460,Z1851,Z1851⟩,⟨(R u112 Z2431 112),(R Z6252 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z298,Z3506,(R (R (R Z7230 u21 21) u74 74) u85 85),Z298⟩,⟨(R Z1196 u85 85),Z4858,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2010,Z5692,Z2010,Z2010⟩,⟨(R u113 Z2719 113),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z519,Z3733,Z7374,Z519⟩,⟨(R u32 Z1414 32),Z5097,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u34 Z2156 34),Z5805,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2979,(R Z6680 u118 118),Z2979,Z2979⟩⟩,⟨⟨Z669,Z3882,(R (R Z7572 u21 21) u85 85),Z669⟩,⟨(R u32 Z1582 32),Z5263,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2301,Z6044,Z2301,Z2301⟩,⟨(R (R Z3131 u53 53) u57 57),Z6873,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3361,(R (R Z7117 u21 21) u85 85),(R Z189 u67 67)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4620,(R Z7715 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5502,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2472 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z325 u3 3),Z3564,(R Z7257 u74 74),(R Z325 u3 3)⟩,⟨(R u96 Z1232 96),Z4929,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6498 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z559 u67 67),Z3774,Z7416,(R Z559 u67 67)⟩,⟨(R u96 Z1456 96),Z5137,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z5848,Z2204,Z2204⟩,⟨Z2999,Z6723,Z2999,Z2999⟩⟩,⟨⟨(R Z719 u74 74),Z4021,Z7610,(R Z719 u74 74)⟩,⟨(R u32 Z1642 32),Z5293,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,Z6106,Z2329,Z2329⟩,⟨Z3175,Z6944,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3413,(R Z7158 u118 118),(R u65 Z233 65)⟩,⟨Z1022,Z4709,Z7805,Z1022⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,⟨(R u113 Z2507 113),(R (R Z6401 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z372,Z3632,Z7299,Z372⟩,⟨Z1314,Z5007,Z1314,Z1314⟩,⟨(R u112 Z2071 112),Z5747,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2838 u115 115),(R Z6582 u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z3829,(R Z7435 u89 89),(R Z617 u74 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5161,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2229,Z5870,Z2229,Z2229⟩,⟨Z3044,Z6770,Z3044,Z3044⟩⟩,⟨⟨Z748,Z4197,(R (R Z7652 u21 21) u85 85),Z748⟩,⟨(R u96 Z1658 96),Z5370,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),Z6154,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3225,(R (R Z6987 u89 89) u118 118),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z277,Z3443,(R Z7189 u74 74),Z277⟩,⟨Z1148,Z4767,Z1148,Z1148⟩,⟨Z1977,Z5634,Z1977,Z1977⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6457 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z3665,(R (R (R Z7338 u21 21) u85 85) u118 118),Z405⟩,⟨Z1380,Z5062,Z1380,Z1380⟩,⟨Z2128,Z5775,Z2128,Z2128⟩,⟨(R u113 Z2921 113),Z6624,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z647,Z3864,Z7468,Z647⟩,⟨(R u96 Z1549 96),Z5217,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2254 48),Z5994,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3087,(R (R Z6826 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4353,(R (R (R Z7668 u21 21) u85 85) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5401,Z1796,Z1796⟩,⟨(R u112 Z2388 112),(R Z6202 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3262,(R Z7047 u74 74),Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u48 (R u32 Z3284 32) 48),(R (R Z7056 u21 21) u85 85),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4396,(R (R (R Z7673 u21 21) u85 85) u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z5413,Z1818,Z1818⟩,⟨(R u48 Z2404 48),(R Z6218 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z287,Z3452,(R Z7196 u74 74),Z287⟩,⟨Z1168,Z4775,Z1168,Z1168⟩,⟨Z1991,Z5658,Z1991,Z1991⟩,⟨Z2670,(R (R Z6462 u21 21) u85 85),Z2670,Z2670⟩⟩,⟨⟨Z471,Z3680,(R Z7344 u89 89),Z471⟩,⟨Z1403,Z5067,Z1403,Z1403⟩,⟨Z2135,Z5784,Z2135,Z2135⟩,⟨(R u113 Z2936 113),(R Z6636 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z653,Z3870,Z7475,Z653⟩,⟨(R u96 Z1560 96),Z5230,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),Z6006,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3103,(R Z6832 u89 89),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3328,Z7104,(R (R Z165 u2 2) u3 3)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4568,(R Z7698 u89 89),(R u82 (R Z934 u81 81) 82)⟩,⟨(R Z1865 u98 98),Z5474,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2436 112),Z6270,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z304,Z3527,(R (R (R Z7235 u21 21) u74 74) u85 85),Z304⟩,⟨(R u32 Z1203 32),Z4876,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z5706,Z2018,Z2018⟩,⟨Z2750,(R (R Z6481 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3759,Z7379,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5110,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5812,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z2986,Z6692,Z2986,Z2986⟩⟩,⟨⟨Z678,Z3973,(R (R Z7577 u21 21) u85 85),Z678⟩,⟨(R u96 Z1603 96),Z5268,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2311,Z6070,Z2311,Z2311⟩,⟨Z3152,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3380,Z7138,(R u1 Z195 1)⟩,⟨Z999,Z4652,Z7770,Z999⟩,⟨Z1901,Z5534,Z1901,Z1901⟩,⟨(R u112 Z2477 112),Z6322,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z336,Z3579,(R (R Z7273 u74 74) u118 118),Z336⟩,⟨(R u96 Z1242 96),Z4957,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z5731,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2817,(R Z6512 u89 89),Z2817,Z2817⟩⟩,⟨⟨Z565,Z3800,Z7422,Z565⟩,⟨Z1473,Z5142,Z1473,Z1473⟩,⟨Z2211,Z5855,Z2211,Z2211⟩,⟨(R (R Z3020 u51 51) u57 57),Z6742,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4057,Z7616,Z735⟩,⟨(R u96 Z1647 96),Z5305,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2335,Z6118,Z2335,Z2335⟩,⟨Z3184,(R (R Z6974 u21 21) u85 85),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z251,Z3422,(R Z7173 u74 74),Z251⟩,⟨(R u82 Z1029 82),Z4721,Z7819,(R u82 Z1029 82)⟩,⟨(R u34 Z1941 34),Z5594,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2518 113),Z6422,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z379,Z3641,Z7305,Z379⟩,⟨(R u82 Z1348 82),Z5022,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5753,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2864,Z6598,Z2864,Z2864⟩⟩,⟨⟨Z627,Z3847,(R Z7440 u89 89),Z627⟩,⟨(R u32 Z1522 32),Z5177,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2235,(R (R Z5907 u21 21) u85 85),Z2235,Z2235⟩,⟨(R Z3051 u115 115),(R Z6788 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z767,Z4232,(R (R Z7657 u21 21) u85 85),Z767⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5377,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u48 Z2361 48),Z6164,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,Z7006,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 (R u96 Z3310 96) 112),Z7069,(R u65 Z32 65)⟩,⟨(R u82 Z922 82),Z4453,(R (R Z7677 u21 21) u85 85),(R u82 Z922 82)⟩,⟨(R u34 Z1822 34),Z5427,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u48 Z2408 48),Z6236,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z291,Z3464,(R Z7219 u74 74),Z291⟩,⟨Z1180,Z4812,Z1180,Z1180⟩,⟨Z1996,Z5673,Z1996,Z1996⟩,⟨Z2674,(R (R Z6466 u21 21) u85 85),Z2674,Z2674⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3703,(R (R Z7348 u89 89) u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1407 u89 89),Z5071,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u34 Z2144 34),Z5788,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2962,Z6652,Z2962,Z2962⟩⟩,⟨⟨Z660,Z3874,Z7483,Z660⟩,⟨(R u32 Z1575 32),Z5247,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2279 112),Z6022,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3109,(R Z6836 u89 89),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z182,Z3337,(R (R Z7110 u21 21) u85 85),Z182⟩,⟨(R (R Z959 u3 3) u51 51),Z4581,(R Z7705 u89 89),(R (R Z959 u3 3) u51 51)⟩,⟨Z1869,Z5478,Z1869,Z1869⟩,⟨(R u48 Z2458 48),Z6278,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z314,Z3540,(R (R Z7240 u74 74) u89 89),Z314⟩,⟨(R u32 Z1212 32),Z4904,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2023,Z5712,Z2023,Z2023⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6486 u21 21) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z542,Z3763,Z7386,Z542⟩,⟨(R u96 Z1440 96),Z5120,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5816,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z2991,Z6706,Z2991,Z2991⟩⟩,⟨⟨Z694,Z3989,(R Z7600 u118 118),Z694⟩,⟨(R u96 Z1607 96),Z5281,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2315,(R Z6084 u118 118),Z2315,Z2315⟩,⟨Z3156,(R (R Z6920 u21 21) u85 85),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3392,Z7145,(R u1 Z207 1)⟩,⟨Z1014,Z4664,Z7775,Z1014⟩,⟨Z1911,Z5541,Z1911,Z1911⟩,⟨(R u112 Z2481 112),Z6334,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3614,(R Z7282 u74 74),(R Z347 u67 67)⟩,⟨Z1255,Z4984,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z5739,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2827,(R Z6532 u89 89),Z2827,Z2827⟩⟩,⟨⟨Z590,Z3820,(R (R Z7427 u21 21) u85 85),Z590⟩,⟨Z1482,Z5146,Z1482,Z1482⟩,⟨Z2219,Z5860,Z2219,Z2219⟩,⟨Z3028,(R (R Z6753 u74 74) u89 89),Z3028,Z3028⟩⟩,⟨⟨Z739,Z4105,(R (R (R Z7636 u21 21) u85 85) u89 89),Z739⟩,⟨(R u96 Z1651 96),Z5312,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2341,(R (R Z6124 u21 21) u85 85),Z2341,Z2341⟩,⟨(R Z3206 u118 118),(R (R Z6978 u21 21) u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z263,Z3428,(R Z7180 u74 74),Z263⟩,⟨Z1095,Z4739,(R Z7843 u118 118),Z1095⟩,⟨Z1959,Z5604,Z1959,Z1959⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6440,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z386,Z3647,Z7328,Z386⟩,⟨Z1363,Z5053,Z1363,Z1363⟩,⟨Z2110,Z5760,Z2110,Z2110⟩,⟨Z2873,Z6608,Z2873,Z2873⟩⟩,⟨⟨Z634,Z3856,Z7453,Z634⟩,⟨(R u32 Z1532 32),Z5185,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2239,Z5951,Z2239,Z2239⟩,⟨Z3056,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3056,Z3056⟩⟩,⟨⟨Z773,Z4285,(R (R Z7661 u21 21) u85 85),Z773⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨(R u112 Z2375 112),(R Z6182 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3250,Z7020,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3320,Z7081,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z926 82),Z4512,(R (R (R Z7681 u21 21) u85 85) u118 118),(R u82 Z926 82)⟩,⟨(R u34 Z1834 34),Z5453,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u112 Z2428 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z295,Z3500,(R Z7226 u74 74),Z295⟩,⟨Z1193,Z4843,Z1193,Z1193⟩,⟨Z2006,Z5679,Z2006,Z2006⟩,⟨(R Z2678 u115 115),(R (R Z6470 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3716,Z7370,(R (R Z484 u2 2) u9 9)⟩,⟨Z1411,Z5091,Z1411,Z1411⟩,⟨(R u34 Z2151 34),Z5799,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6670,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z666,Z3879,(R (R Z7569 u21 21) u85 85),Z666⟩,⟨(R u32 Z1579 32),Z5257,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2286 112),Z6032,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6865,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z186,Z3352,(R (R Z7114 u21 21) u85 85),Z186⟩,⟨(R (R Z984 u81 81) u115 115),Z4605,(R Z7712 u89 89),(R (R Z984 u81 81) u115 115)⟩,⟨Z1880,Z5493,Z1880,Z1880⟩,⟨(R u48 Z2466 48),Z6288,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z321 u3 3),Z3559,(R (R Z7244 u74 74) u89 89),(R Z321 u3 3)⟩,⟨(R u32 Z1219 32),Z4916,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,Z5720,Z2027,Z2027⟩,⟨Z2796,(R (R Z6490 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z551,Z3769,(R (R Z7411 u21 21) u85 85),Z551⟩,⟨(R u96 Z1450 96),Z5129,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2200,Z5833,Z2200,Z2200⟩,⟨Z2996,Z6713,Z2996,Z2996⟩⟩,⟨⟨Z706,Z4012,Z7605,Z706⟩,⟨(R u32 Z1629 32),Z5287,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,Z6100,Z2326,Z2326⟩,⟨Z3165,Z6937,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3397,Z7152,(R u65 Z225 65)⟩,⟨(R u82 Z1018 82),Z4681,Z7797,(R u82 Z1018 82)⟩,⟨Z1920,Z5577,Z1920,Z1920⟩,⟨(R u112 Z2485 112),Z6343,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3618,Z7294,(R Z352 u67 67)⟩,⟨Z1307,Z5001,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z5744,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2834 u115 115),Z6576,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z613 u74 74),Z3826,(R (R Z7431 u21 21) u85 85),(R Z613 u74 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5158,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2226,Z5865,Z2226,Z2226⟩,⟨Z3037,(R Z6762 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z743,Z4172,(R (R (R Z7640 u21 21) u85 85) u89 89),Z743⟩,⟨(R u96 Z1655 96),Z5363,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2345,Z6146,Z2345,Z2345⟩,⟨Z3222,(R Z6983 u89 89),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3436,(R Z7184 u74 74),(R Z270 u2 2)⟩,⟨(R u82 Z1133 82),Z4757,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1974 u118 118),Z5621,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2647,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2647,Z2647⟩⟩,⟨⟨Z401,Z3660,(R (R Z7335 u21 21) u85 85),Z401⟩,⟨Z1374,Z5059,Z1374,Z1374⟩,⟨Z2121,Z5770,Z2121,Z2121⟩,⟨(R Z2890 u118 118),Z6616,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z643 u9 9),Z3861,Z7462,(R Z643 u9 9)⟩,⟨(R u96 Z1546 96),Z5203,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),(R (R Z5982 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3080,(R (R Z6823 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4337,(R (R Z7665 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5393,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2385 112),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3258,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3324,Z7099,Z161⟩,⟨(R u82 (R Z930 u81 81) 82),Z4545,(R (R Z7685 u21 21) u85 85),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1852,Z5462,Z1852,Z1852⟩,⟨(R u112 Z2432 112),Z6260,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z299,Z3510,(R (R (R Z7231 u21 21) u74 74) u85 85),Z299⟩,⟨(R Z1197 u85 85),Z4859,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2013,Z5697,Z2013,Z2013⟩,⟨(R u113 Z2724 113),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z522,Z3739,Z7375,Z522⟩,⟨(R u32 Z1419 32),Z5100,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,Z5807,Z2159,Z2159⟩,⟨Z2982,(R Z6682 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z670,Z3883,(R (R (R Z7573 u21 21) u85 85) u118 118),Z670⟩,⟨(R u96 Z1599 96),Z5264,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2305,(R (R Z6053 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3133,(R (R Z6889 u21 21) u85 85),Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3363,(R Z7121 u89 89),(R Z190 u67 67)⟩,⟨Z989,Z4628,(R (R Z7718 u89 89) u118 118),Z989⟩,⟨(R (R Z1896 u33 33) u53 53),Z5505,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2473 112),(R (R Z6303 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3566,(R Z7262 u74 74),(R Z326 u3 3)⟩,⟨(R u96 Z1235 96),Z4930,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z5724,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6506 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z560 u67 67),Z3793,(R Z7418 u118 118),(R Z560 u67 67)⟩,⟨(R u96 Z1457 96),Z5138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,Z5849,Z2205,Z2205⟩,⟨Z3005,Z6733,Z3005,Z3005⟩⟩,⟨⟨(R Z720 u74 74),Z4028,Z7611,(R Z720 u74 74)⟩,⟨(R u96 Z1643 96),Z5294,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,Z6108,Z2330,Z2330⟩,⟨Z3176,(R (R Z6959 u21 21) u85 85),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3415,Z7159,(R u65 Z238 65)⟩,⟨Z1024,Z4713,Z7815,Z1024⟩,⟨(R u34 Z1930 34),Z5583,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2508 113),(R (R Z6402 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z374,Z3633,Z7301,Z374⟩,⟨Z1317,Z5008,Z1317,Z1317⟩,⟨(R u112 Z2073 112),Z5748,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2839 u115 115),(R Z6584 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z618,Z3830,(R Z7436 u89 89),Z618⟩,⟨(R (R Z1518 u85 85) u89 89),Z5163,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2230,Z5871,Z2230,Z2230⟩,⟨(R Z3046 u115 115),(R (R Z6781 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z749,Z4213,(R (R Z7653 u21 21) u85 85),Z749⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5373,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2350 48),Z6156,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3226,(R Z6989 u89 89),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z281,Z3445,(R (R (R Z7190 u21 21) u74 74) u85 85),Z281⟩,⟨Z1155,Z4769,Z1155,Z1155⟩,⟨Z1980,Z5643,Z1980,Z1980⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6458 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z443 65),Z3666,(R (R Z7339 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1383,Z5063,Z1383,Z1383⟩,⟨Z2130,Z5776,Z2130,Z2130⟩,⟨(R u113 Z2924 113),Z6628,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z648,Z3866,(R Z7469 u118 118),Z648⟩,⟨(R u96 Z1556 96),Z5221,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2255 48),Z5996,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3092,(R (R Z6827 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4361,(R (R Z7669 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u115 115),Z5404,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2389 112),(R Z6208 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3264,(R (R Z7048 u74 74) u118 118),Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41201 ok41201)
