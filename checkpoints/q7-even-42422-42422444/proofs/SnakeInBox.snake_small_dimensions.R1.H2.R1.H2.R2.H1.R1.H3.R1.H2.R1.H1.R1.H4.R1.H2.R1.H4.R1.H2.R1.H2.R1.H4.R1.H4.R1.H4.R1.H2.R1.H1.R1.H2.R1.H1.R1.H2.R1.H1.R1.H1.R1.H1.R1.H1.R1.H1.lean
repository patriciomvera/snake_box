import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s46420 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954852740864573456) (lf 111058057232458) (lf 90117)) (node (lf 3288719405) (lf 1135039058432458864) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 74773770354696) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 945837292990906388) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 43433863667727) (lf 783715955963707422) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 9297942726354516951070) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 1062926485121433612) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061709118619870) (lf 1107967979624923158) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 84626873552489231146975240) (lf 963877534184423468) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819325103) (lf 1062926485121409036) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 945833992576598030) (lf 8389369947) (lf 8389369947)) (node (lf 3162411) (lf 1126034055449444388) (lf 3162411) (lf 3162411))) (node (node (lf 1315075283132653572) (lf 927848738104918074) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 936859236700815496) (lf 630578717978099720) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129453998121) (lf 7453160227091591118868) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440993) (lf 135247849914410) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764803079) (lf 878296495538143256) (lf 1108015258624950376) (lf 4764803079)) (node (lf 16174686381) (lf 7895963147455695224848) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 891787499989942280) (lf 16174948557) (lf 16174948557)) (node (lf 136905641107641) (lf 82466727821334) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 79724190736521) (lf 1116982328389730334) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 7896026211044618059816) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 1062926485121482764) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 3355787300) (lf 3260675) (lf 3260675))) (node (node (lf 7969714099905612644488) (lf 954858789453594670) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1056829) (lf 1107966880851607572) (lf 1056829) (lf 1056829)) (node (lf 8523604047) (lf 882783596853936142) (lf 8523604047) (lf 8523604047)) (node (lf 3424567) (lf 945863679390810150) (lf 3424567) (lf 3424567))) (node (node (lf 26940786647049) (lf 954873085252239432) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710789) (lf 5534689829625983565832) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 1098959680723779604) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309941) (lf 1098987168514752562) (lf 3309941) (lf 3309941)))) (node (node (node (lf 110512261243017) (lf 981874339165716504) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987297813) (lf 7822176175558769311768) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369429) (lf 1098953083654619144) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204578660539) (lf 1107967979624382486) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 29139004497941) (lf 918826693899681832) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 7379508373079091216430) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 8707809035685718540300) (lf 5973385241) (lf 5973385241)) (node (lf 3490065) (lf 137447141163044) (lf 3490065) (lf 3490065))) (node (node (lf 10478164998020239958028) (lf 900827139937992756) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459208065542299652) (lf 108860308766758) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778321) (lf 7453367389375915655182) (lf 778321) (lf 778321)) (node (lf 3424585) (lf 1098993765584617510) (lf 3424585) (lf 3424585))) (node (node (lf 26941055131685) (lf 1117004868713644108) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 7453160220494521352200) (lf 114912724033677) (lf 114912724033677)) (node (lf 111225898279994892218925104) (lf 945837291111530516) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3391869) (lf 1126034055449444402) (lf 3391869) (lf 3391869)))) (node (node (node (lf 42334217707533) (lf 918823944650850332) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680279) (lf 9297942725255005323292) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704738771141) (lf 666609714020384780) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609606975724) (lf 7305793441184017317910) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 47830836387863) (lf 783720904101576748) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 8855355999663247949896) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 675618011847245838) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490077) (lf 111058056986660) (lf 3490077) (lf 3490077))) (node (node (lf 12819095695) (lf 918834390481076278) (lf 12819095695) (lf 12819095695)) (node (lf 57729259987013) (lf 891820487016497220) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 9076743918260092289038) (lf 1925283) (lf 1925283)) (node (lf 3342675) (lf 945863679390810154) (lf 3342675) (lf 3342675))) (node (node (lf 26941189349391) (lf 1080980471888609364) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 1125974681820889096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641074869) (lf 8707745989688981749780) (lf 136905641074869) (lf 136905641074869)) (node (lf 734173610343907344) (lf 9076707920249398837318) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1409359877) (lf 1080953530431176720) (lf 9076861044835752968266) (lf 1409359877)) (node (lf 3288703017) (lf 1144050655733727352) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 882780298319118344) (lf 5436465169) (lf 5436465169)) (node (lf 139654621749430) (lf 81371243282452) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 113811198713999) (lf 837759151492251678) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 7600869293167915466782) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 1125976880844144652) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056895) (lf 9076897045045469675542) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107194376) (lf 1116987276527599660) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 78073982959630) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 1098956382188896270) (lf 6241820701) (lf 6241820701)) (node (lf 3326251) (lf 111055640805414) (lf 3326251) (lf 3326251))) (node (node (lf 3154452519) (lf 981886984287633466) (lf 3154452519) (lf 3154452519)) (node (lf 1663051) (lf 5534662808028219293704) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 9002686729286012026900) (lf 16846250187) (lf 16846250187)) (node (lf 3539297) (lf 1108019656671526954) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617434119) (lf 878300893584719896) (lf 1108019656671527016) (lf 2617434119)) (node (lf 8855234388183685070992) (lf 6346382606463792283672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 9076689871766028861448) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315055288) (lf 82470351699990) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 114908697059465) (lf 774711505823563816) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 9371900844932887904296) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 1062926485121548300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 134148203560996) (lf 3350935) (lf 3350935))) (node (node (lf 12550660253) (lf 981880387217866798) (lf 12550660253) (lf 12550660253)) (node (lf 1564857) (lf 8657354788) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 1062927584633110542) (lf 14967070927) (lf 14967070927)) (node (lf 3522875) (lf 1107993268392067110) (lf 3522875) (lf 3522875))) (node (node (lf 89464347826477860678582280) (lf 1080973872671359048) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59929625468997) (lf 7231790284410349322248) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930401964) (lf 891794094777745428) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3408249) (lf 1107996566926999602) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109962438312073) (lf 1144003925751349272) (lf 109962438312073) (lf 109962438312073)) (node (lf 134702591025301) (lf 7600842268271616311320) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 9224470989938833129480) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052309766652090) (lf 945838390623158294) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 46732801187861) (lf 954855490918711336) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 7600959377255090946100) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 1062926485256241164) (lf 14564384981) (lf 14564384981)) (node (lf 3277079) (lf 1062957271447273508) (lf 3277079) (lf 3277079))) (node (node (lf 12684861581) (lf 954862087988478004) (lf 12684861581) (lf 12684861581)) (node (lf 954875284611965122) (lf 7382286369) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1056857) (lf 9076680867865308987406) (lf 1056857) (lf 1056857)) (node (lf 3244363) (lf 135247849914406) (lf 3244363) (lf 3244363))) (node (node (lf 59926403964941) (lf 963883580894396494) (lf 59926403964941) (lf 59926403964941)) (node (lf 936861435992506508) (lf 9076473698983914684424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153054011597390000) (lf 1107966880112787476) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3506557) (lf 891820485338775620) (lf 3506557) (lf 3506557)))) (node (node (node (lf 112710479126669) (lf 954870333855924252) (lf 112710479126669) (lf 112710479126669)) (node (lf 65425170161703) (lf 7822320292945868685340) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070630109380) (lf 666609718046916620) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2089087) (lf 9076680872263355498518) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044238889312262) (lf 819749701120606252) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564735) (lf 74769206878216) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 7305586271203111387150) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440927) (lf 1098993765584617508) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627843072142) (lf 963870386754863158) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 1107993268392067105) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 974953) (lf 1098956382189453326) (lf 974953) (lf 974953)) (node (lf 3539285) (lf 1098986069003108394) (lf 3539285) (lf 3539285))) (node (node (lf 25841409253391) (lf 981902377450422358) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 909801896485896200) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982617780) (lf 9224254823753788719124) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 774708755769425936) (lf 9076743949046417866822) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 2483134469) (lf 1144003925214478352) (lf 115456103743570) (lf 2483134469)) (node (lf 7583703081) (lf 6346364587667236257808) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 74774173073416) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393833) (lf 9003074038853966594068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 113261375783055) (lf 918823944785068062) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639513) (lf 9297978755151535980574) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 909804095509151756) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105599) (lf 3355754532) (lf 2105599) (lf 2105599))) (node (node (lf 101715094462601) (lf 878300895061114926) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 1098956383061966862) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 909805195020779534) (lf 1826911) (lf 1826911)) (node (lf 3227955) (lf 107756703334438) (lf 3227955) (lf 3227955))) (node (node (lf 10846928735012546469894) (lf 1135009371618508858) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486237360290619402) (lf 639585917232857096) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129722466349) (lf 81366679322644) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375473) (lf 107759119401010) (lf 3375473) (lf 3375473)))) (node (node (node (lf 22541666164741) (lf 878304192119652376) (lf 22541666164741) (lf 22541666164741)) (node (lf 168229171806259) (lf 9371648634557661675544) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 909801898902110216) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979451) (lf 82466727837718) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114910844559501) (lf 810740302842593320) (lf 114910844559501) (lf 114910844559501)) (node (lf 94905178124558541550665770) (lf 9150395803058917769260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 9076680866765797359628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 108856349179940) (lf 3514795) (lf 3514795))) (node (node (lf 12483543196) (lf 1116988376039227438) (lf 12483543196) (lf 12483543196)) (node (lf 1515697) (lf 115454224138273) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 1125977980355821582) (lf 17114587351) (lf 17114587351)) (node (lf 3440961) (lf 108858631045158) (lf 3440961) (lf 3440961))) (node (node (lf 11812544648) (lf 1135017070347386952) (lf 11812544648) (lf 11812544648)) (node (lf 100344827939109294114897932) (lf 9002677715489687502856) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856700463) (lf 81371242741780) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506553) (lf 7382827058) (lf 3506553) (lf 3506553)))) (node (node (node (lf 5033271307) (lf 878294296783290396) (lf 5033271307) (lf 5033271307)) (node (lf 134152768102548) (lf 9298122867041077215256) (lf 134152768102548) (lf 134152768102548)) (node (lf 102762089264516544363790356) (lf 8707502790911056789516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658419804) (lf 1107967979624415254) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 117110136316053) (lf 981877088682983464) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107741) (lf 9298059833138968330294) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 1107962482066833420) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 945864778902454308) (lf 3424537) (lf 3424537))) (node (node (lf 10551816850933027094542) (lf 981883685752750132) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1630279) (lf 10804936746) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 891790798927478798) (lf 1827033) (lf 1827033)) (node (lf 3391821) (lf 135247849963558) (lf 3391821) (lf 3391821))) (node (node (lf 130304007577741) (lf 1117005968225271886) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 882780298319003656) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 81370840186900) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408255) (lf 9076707919149887209540) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112160656195725) (lf 1116982328255512604) (lf 112160656195725) (lf 112160656195725)) (node (lf 135802102669463) (lf 9298113862040845713436) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098997070629994644) (lf 8707538819708075819020) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 115457138711704186634747966) (lf 7748542320551616135190) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 118209782161559) (lf 900814494413422636) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 74773770280968) (lf 8523341883) (lf 8523341883)) (node (lf 16846151899) (lf 675618016813301774) (lf 16846151899) (lf 16846151899)) (node (lf 3178789) (lf 135247849914404) (lf 3178789) (lf 3178789))) (node (node (lf 270361) (lf 1116992774085738550) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 1098993765584617505) (lf 119310502125765) (lf 119310502125765)) (node (lf 909383) (lf 1107963581578461198) (lf 909383) (lf 909383)) (node (lf 3490135) (lf 108859033698346) (lf 3490135) (lf 3490135))) (node (node (lf 61026049777679) (lf 1135024764781297750) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439694991) (lf 74774172975112) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511255) (lf 891794097462362132) (lf 69827109511255) (lf 69827109511255)) (node (lf 819744752043212816) (lf 1107994367903989830) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 4630814725) (lf 878288798956634136) (lf 9076897078030818508882) (lf 4630814725)) (node (lf 11879702673) (lf 7379382255796850196496) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 7453367386077380771848) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955257345633878072) (lf 9076897043945958047764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82208726765350394861289480) (lf 954870333990141982) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 9298113863140357341214) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 1107962482066243596) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 6979633188) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 900827139535339566) (lf 119307280490633) (lf 119307280490633)) (node (lf 516129) (lf 945837291111456788) (lf 516129) (lf 516129)) (node (lf 6376087583) (lf 1098956382188912654) (lf 6376087583) (lf 6376087583)) (node (lf 3375413) (lf 7382384678) (lf 3375413) (lf 3375413))) (node (node (lf 22542605918217) (lf 918844288233209928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 639585920856735752) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 945837291111481364) (lf 139104396091627) (lf 139104396091627)) (node (lf 3482023) (lf 909835981346619442) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 927831143637172248) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325524299827) (lf 7600770210677578252312) (lf 64325524299827) (lf 64325524299827)) (node (lf 117661972979906) (lf 74774173515784) (lf 117661972979906) (lf 117661972979906)) (node (lf 1702429936633724986) (lf 82470351716374) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7674638256168252850316) (lf 837761900606865448) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845889723) (lf 9150539918246993887276) (lf 16845889723) (lf 16845889723)) (node (lf 8120901719) (lf 891789699415851020) (lf 8120901719) (lf 8120901719)) (node (lf 3375377) (lf 129749620244516) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 134148203511841) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 78072707956750) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 1062960569982205990) (lf 3547567) (lf 3547567))) (node (node (lf 1342097980676988938) (lf 954875284275494988) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 130305886871749) (lf 675614713715015688) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 81367216242708) (lf 1974385) (lf 1974385)) (node (lf 3244411) (lf 1108015258624950322) (lf 3244411) (lf 3244411)))) (node (node (node (lf 1155085) (lf 810737553593761820) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 9297870667660967264284) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530389) (lf 5534689831825006821388) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067245805) (lf 82470351814678) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 116560313385109) (lf 1116985077504344104) (lf 116560313385109) (lf 116560313385109)) (node (lf 16980091067) (lf 9372080996614564446262) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 7305577264003856629774) (lf 14564270233) (lf 14564270233)) (node (lf 3375389) (lf 1098987168514752548) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614550765582) (lf 1144013272338382900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113263121064130) (lf 7382319137) (lf 113263121064130) (lf 113263121064130)) (node (lf 1777873) (lf 909805197436993550) (lf 1777873) (lf 1777873)) (node (lf 3162451) (lf 1126035154961088550) (lf 3162451) (lf 3162451))) (node (node (lf 129754184654988) (lf 963886879429279828) (lf 129754184654988) (lf 129754184654988)) (node (lf 43435743043599) (lf 1062924286098178056) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039931916340) (lf 1107966880112853012) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3539327) (lf 1126007667170279492) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1171471) (lf 756694358199435294) (lf 1171471) (lf 1171471)) (node (lf 135252279746710) (lf 7379454321087469649950) (lf 135252279746710) (lf 135252279746710)) (node (lf 65426781003847) (lf 882782497342259212) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578889951) (lf 945838392502534166) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 117659959230615) (lf 927836092177694764) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228243487) (lf 76968230133772) (lf 4228243487) (lf 4228243487)) (node (lf 16846119115) (lf 78068144439310) (lf 16846119115) (lf 16846119115)) (node (lf 3326245) (lf 134148204118052) (lf 3326245) (lf 3326245))) (node (node (lf 1319065) (lf 900827140340645946) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 5239505895649074839560) (lf 114912455598217) (lf 114912455598217)) (node (lf 581671) (lf 675621310516346900) (lf 581671) (lf 581671)) (node (lf 3490139) (lf 1098993765584617514) (lf 3490139) (lf 3490139))) (node (node (lf 11812593806) (lf 1117012565295038554) (lf 11812593806) (lf 11812593806)) (node (lf 936862535504150670) (lf 74770146476040) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523800631) (lf 909808495971876884) (lf 8523800631) (lf 8523800631)) (node (lf 900827137522073616) (lf 1107994367904038982) (lf 900827137522073616) (lf 900827137522073616)))))) (node (node (node (node (node (lf 141837671120900) (lf 954870333050617872) (lf 1107996566927245386) (lf 141837671120900)) (node (lf 3288719401) (lf 1135039060579942512) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 74774173007880) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 9002956945263654748180) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 81605370723245044522893318) (lf 878297595452440606) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825655833) (lf 6715425577628246376478) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 76973196214284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099733975230) (lf 1098960780236013590) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84628054144109948558278664) (lf 981879287706239020) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12819325087) (lf 76973196189708) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 78072305188878) (lf 6241869853) (lf 6241869853)) (node (lf 3244331) (lf 1126035154961088548) (lf 3244331) (lf 3244331))) (node (node (lf 1315079681179164676) (lf 954865386523361338) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 972888033719779464) (lf 630578721601978376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500509225) (lf 7748308132271480815636) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473761) (lf 129749754937386) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1543626759) (lf 783715955561054232) (lf 134148204118120) (lf 1543626759)) (node (lf 11879653521) (lf 7527046280379342618640) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 8707754990291166740488) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315284696) (lf 891795194289356822) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 97316511015053) (lf 1134996726899245086) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 9297978760649094119464) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 76973196263436) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293443) (lf 108856349114404) (lf 3293443) (lf 3293443))) (node (node (lf 7969822190145161576596) (lf 954870335063883822) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 401441) (lf 82470351675414) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 891790796242894862) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 107759119400998) (lf 3359035) (lf 3359035))) (node (node (lf 57727112224777) (lf 963880282359513160) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 666607514057605128) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416012) (lf 1107966880112738324) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342709) (lf 1107994367903711282) (lf 3342709) (lf 3342709)))) (node (node (node (lf 92369178460297) (lf 1080953530968047640) (lf 92369178460297) (lf 92369178460297)) (node (lf 93089501971846011145191444) (lf 7895963151853741735960) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51132995625029) (lf 1107960283043577864) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144052860663447770) (lf 1125982378402299926) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 46731190542357) (lf 918841537642201128) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 9297978763947629002798) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 1062926485121990668) (lf 8120901705) (lf 8120901705)) (node (lf 3522833) (lf 891820483057057828) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736230924) (lf 918833290969448500) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463588810756) (lf 6979633185) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1056863) (lf 882783599270068238) (lf 1056863) (lf 1056863)) (node (lf 3457353) (lf 1108000964973576230) (lf 3457353) (lf 3457353))) (node (node (lf 33538124898341) (lf 1135019267223158860) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323533) (lf 675614717875765256) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 1062930883167993876) (lf 132507057660081) (lf 132507057660081)) (node (lf 3416479) (lf 1126035154961088562) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 927831143905607708) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 7822239228152575868956) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060609606975676) (lf 7748515298953851863062) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 47832447000599) (lf 878297596391964716) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 9298077857433082495048) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961290) (lf 675618011981463566) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522845) (lf 1107996566926999588) (lf 3522845) (lf 3522845))) (node (node (lf 14966579343) (lf 927841589735833654) (lf 14966579343) (lf 14966579343)) (node (lf 40136939708425) (lf 945863679390810145) (lf 40136939708425) (lf 40136939708425)) (node (lf 1597603) (lf 9224317870850037137422) (lf 1597603) (lf 1597603)) (node (lf 3391829) (lf 107759119401002) (lf 3391829) (lf 3391829))) (node (node (lf 26941189316623) (lf 1117009266760155220) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 74770146443272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 882786898207604756) (lf 139104664330421) (lf 139104664330421)) (node (lf 878288798419763216) (lf 945864780378947654) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 2483101701) (lf 1080971122617221136) (lf 1107996566927294538) (lf 2483101701)) (node (lf 3288702993) (lf 1144052854756982908) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 891787497708077064) (lf 5436448841) (lf 5436448841)) (node (lf 136356019486902) (lf 1098959680724336660) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 113811198828687) (lf 878304192522305566) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 7896017198347805163550) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 76969169698828) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056893) (lf 9224470997635414523926) (lf 1056893) (lf 1056893))) (node (node (lf 84122774184073) (lf 1135001675037114412) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 78073983025166) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 78068681326606) (lf 8389369933) (lf 8389369933)) (node (lf 3391789) (lf 6979665958) (lf 3391789) (lf 3391789))) (node (node (lf 3691323431) (lf 1080966176089964602) (lf 3691323431) (lf 3691323431)) (node (lf 50033081294923) (lf 639585916293333000) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 9076473705580984451092) (lf 1941613) (lf 1941613)) (node (lf 3244397) (lf 1126035154961088554) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764917767) (lf 819744752580083736) (lf 1126034055449444462) (lf 4764917767)) (node (lf 32439284441139) (lf 7379400274593406222360) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855378520966094717072) (lf 9224263824355973709832) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153058410180837560) (lf 82470754353174) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 114910844559503) (lf 878296496611885096) (lf 114910844559503) (lf 114910844559503)) (node (lf 33539064487979) (lf 9372062974519473537064) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002144061571222) (lf 1098955282677383180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 135247849406500) (lf 3416479) (lf 3416479))) (node (node (lf 14698143901) (lf 981891932828155950) (lf 14698143901) (lf 14698143901)) (node (lf 1564849) (lf 3355738145) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 78072707891214) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 1126007667169984550) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678565896) (lf 1080973874818842696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551661581) (lf 7305577260705321746440) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399170220) (lf 909808493555662868) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3424633) (lf 1098993765584617522) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900812294652559497) (lf 734173611149213724) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702859460757) (lf 6715425574329711493144) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 639588115316588556) (lf 64327403610133) (lf 64327403610133)) (node (lf 2072701) (lf 82470351749142) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931263069331460) (lf 954870334661230632) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8389107765) (lf 7896107282434980642868) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 9003074034455920082956) (lf 14564384969) (lf 14564384969)) (node (lf 3326231) (lf 107759522054180) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 954870335466537012) (lf 103914386137229) (lf 103914386137229)) (node (lf 112163609419970) (lf 10805428262) (lf 112163609419970) (lf 112163609419970)) (node (lf 729121) (lf 7748524301755060109326) (lf 729121) (lf 729121)) (node (lf 3293515) (lf 129749754937382) (lf 3293515) (lf 3293515))) (node (node (lf 33538124849165) (lf 981897979403911246) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697804) (lf 74769341120520) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140753663295664) (lf 882786895388885012) (lf 140753663295664) (lf 140753663295664)) (node (lf 3539325) (lf 891820485741428804) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112711552868493) (lf 963859940924637212) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 7822338307344378200092) (lf 65424633159703) (lf 65424633159703)) (node (lf 972894631594852500) (lf 9002677717688710758412) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69827243729007) (lf 891795196571336726) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10256777044239291965446) (lf 878301994438541356) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341815) (lf 74769341095944) (lf 4228341815) (lf 4228341815)) (node (lf 14967070931) (lf 7453160223793056235534) (lf 14967070931) (lf 14967070931)) (node (lf 3473695) (lf 1108000964973576228) (lf 3473695) (lf 3473695))) (node (node (lf 1318945) (lf 981884785264377910) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485877768) (lf 108858631045153) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 860231) (lf 1107963581578412046) (lf 860231) (lf 860231)) (node (lf 3359063) (lf 1107993268392067114) (lf 3359063) (lf 3359063))) (node (node (lf 61026049810471) (lf 1080981569252753494) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 945830694041731080) (lf 114912858267791) (lf 114912858267791)) (node (lf 136355885252788) (lf 7453376399873705295892) (lf 136355885252788) (lf 136355885252788)) (node (lf 783715955024183312) (lf 1062958370959196230) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 4630618117) (lf 734172511369134104) (lf 1098993765584797778) (lf 4630618117)) (node (lf 7583703057) (lf 6420151563962208682000) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1098953083654127624) (lf 5436416017) (lf 5436416017)) (node (lf 66528306077785) (lf 9076861015148939018260) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 113261375897743) (lf 918841536971112478) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416639157) (lf 7896107270340352737310) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 76972793577484) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105597) (lf 107756703236132) (lf 2105597) (lf 2105597))) (node (node (lf 119307280507017) (lf 819750800632234030) (lf 119307280507017) (lf 119307280507017)) (node (lf 9371806279240076607646) (lf 81366276644884) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 78072305205262) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 108856349179942) (lf 3277107) (lf 3277107))) (node (node (lf 1384489) (lf 1144016570873266234) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 7305550239107557474312) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 81367216193556) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408241) (lf 1062957271447273522) (lf 3408241) (lf 3408241)))) (node (node (node (lf 22541666230281) (lf 900809545872900120) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 6198817661073102192664) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 9002920909869565952008) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727731871803) (lf 891795194289373206) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114910844559497) (lf 878300894658461736) (lf 114910844559497) (lf 114910844559497)) (node (lf 11585104751533025091634) (lf 9297969755648862617644) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1777753) (lf 9224254819355742208012) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 111055640870948) (lf 3547567) (lf 3547567))) (node (node (lf 14631026844) (lf 1135002774548742190) (lf 14631026844) (lf 14631026844)) (node (lf 9445588753034933305504) (lf 6979616801) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 891790796242960398) (lf 14967038111) (lf 14967038111)) (node (lf 3473729) (lf 108859033698342) (lf 3473729) (lf 3473729))) (node (node (lf 12349415560) (lf 1144024267454660680) (lf 12349415560) (lf 12349415560)) (node (lf 114912724082885) (lf 9076464691784659927048) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 1098959680723795988) (lf 8523735087) (lf 8523735087)) (node (lf 3539321) (lf 134148204068914) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2885804043) (lf 774708756574732316) (lf 2885804043) (lf 2885804043)) (node (lf 134153036538004) (lf 9372062965723380514840) (lf 134153036538004) (lf 134153036538004)) (node (lf 102762974726248130400632852) (lf 639588120282644492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658288700) (lf 891795194289471510) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117110136348821) (lf 981891932425502760) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107381) (lf 9298086854736732602422) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 9076897039547911536652) (lf 16711885013) (lf 16711885013)) (node (lf 3473689) (lf 108858631045156) (lf 3473689) (lf 3473689))) (node (node (lf 10551960966121102950414) (lf 1080962877555081268) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 47834058006599) (lf 8657453098) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 9076689875064563744782) (lf 1827025) (lf 1827025)) (node (lf 3457357) (lf 137447141654566) (lf 3457357) (lf 3457357))) (node (node (lf 130304812884109) (lf 1135020366734786638) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028331806795) (lf 891787497707962376) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867061) (lf 1062930883168059412) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441023) (lf 1062957271447568452) (lf 3441023) (lf 3441023)))) (node (node (node (lf 112161729937549) (lf 1134996726765027356) (lf 112161729937549) (lf 112161729937549)) (node (lf 135802505322647) (lf 9372080982320913285148) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 9076473701182937939980) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634616894) (lf 9002920917566147346454) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118209782210711) (lf 900827139401121836) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 74775448584200) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 9076473702282449567758) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227941) (lf 129749754937380) (lf 3227941) (lf 3227941))) (node (node (lf 270353) (lf 1135007172595253302) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 10805428328) (lf 110514274869385) (lf 110514274869385)) (node (lf 909351) (lf 1125977980356378638) (lf 909351) (lf 909351)) (node (lf 3359067) (lf 1107994367903711274) (lf 3359067) (lf 3359067))) (node (node (lf 91277957943850287122169870) (lf 1144031964036055126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439662223) (lf 1098953083654029320) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 9002902902068126203924) (lf 69827109511223) (lf 69827109511223)) (node (lf 837759150552727568) (lf 1126008766681907270) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1006706695) (lf 756694357796782104) (lf 9224480037820018114642) (lf 1006706695)) (node (lf 16174686383) (lf 7600743184681767469072) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 882780300735184904) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554777) (lf 9224470996535902896148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907429036952849072140) (lf 963859941058854942) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9372080983420424912926) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 882782497342308364) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 129749620146212) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 918829992434565166) (lf 119309428007061) (lf 119309428007061)) (node (lf 499769) (lf 81370840047636) (lf 499769) (lf 499769)) (node (lf 6376054863) (lf 1107963581577871374) (lf 6376054863) (lf 6376054863)) (node (lf 3391797) (lf 134148203626534) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241189) (lf 927851485340483656) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 8707502788712033533960) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 81370840072212) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506545) (lf 108858631045170) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92919001391241) (lf 954852741401444376) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140480991253) (lf 6715371531134182948888) (lf 29140480991253) (lf 29140480991253)) (node (lf 119860996235458) (lf 1098953083654569992) (lf 119860996235458) (lf 119860996235458)) (node (lf 140204713140443) (lf 1062931982679588886) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7674638256168252850312) (lf 878304193193394216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 9298113870836938735660) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 9076689873965052117004) (lf 5973401625) (lf 5973401625)) (node (lf 3408145) (lf 7382384676) (lf 3408145) (lf 3408145))) (node (node (lf 10478020867438799912972) (lf 878301994975412276) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1728707) (lf 135247849357345) (lf 1728707) (lf 1728707)) (node (lf 9371950412022486253726) (lf 1098956382189010958) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178821) (lf 111058056986662) (lf 3178821) (lf 3178821))) (node (node (lf 1342104577746755594) (lf 963882481382768716) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 112713566560397) (lf 675614714251886600) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 882786895388819476) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277179) (lf 134148204118066) (lf 3277179) (lf 3277179)))) (node (node (node (lf 15944059559947) (lf 819744752848519196) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772698647) (lf 9371657643955939688476) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 666609713080860684) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067245757) (lf 82470754467862) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 116560313417877) (lf 1134999476013858856) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685058221) (lf 7600959380553625829434) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 7748299121773691174926) (lf 16711884953) (lf 16711884953)) (node (lf 3391773) (lf 1107994367903711268) (lf 3391773) (lf 3391773))) (node (node (lf 10671546511) (lf 837769597188259894) (lf 10671546511) (lf 10671546511)) (node (lf 117661167575234) (lf 6979731489) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777825) (lf 9076707889463073259534) (lf 1777825) (lf 1777825)) (node (lf 3227987) (lf 7382384682) (lf 3227987) (lf 3227987))) (node (node (lf 129754989961356) (lf 963886881576763476) (lf 129754989961356) (lf 129754989961356)) (node (lf 52232104534031) (lf 74774172958728) (lf 52232104534031) (lf 52232104534031)) (node (lf 1675407238955171892) (lf 7305793440084505690132) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 734170311808974864) (lf 9003074065242245660740) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 25840603766799) (lf 878294296917508126) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252682399894) (lf 7600815249972386922526) (lf 135252682399894) (lf 135252682399894)) (node (lf 47834326425623) (lf 891789696731217932) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578889919) (lf 9002956946363166375958) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 117659959279767) (lf 954857689941966892) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341871) (lf 76974471397388) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331868874) (lf 78068681310222) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309863) (lf 135247849963556) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 918836589504331834) (lf 1319057) (lf 1319057)) (node (lf 119310502109321) (lf 5460866824533992112136) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121032745) (lf 675621310784782356) (lf 8121032745) (lf 8121032745)) (node (lf 3318163) (lf 1108000964973576234) (lf 3318163) (lf 3318163))) (node (node (lf 104465417232526) (lf 1135026963804553306) (lf 104465417232526) (lf 104465417232526)) (node (lf 999913480378728590) (lf 882780298319052808) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826975031351) (lf 9002920916466635718676) (lf 69826975031351) (lf 69826975031351)) (node (lf 918823943845543952) (lf 9076897071433748742214) (lf 918823943845543952) (lf 918823943845543952)))))) (node (node (node (node (node (lf 1589410) (lf 963859940119330832) (lf 1062960570116702282) (lf 1589410)) (node (lf 3288719377) (lf 1144046257687216240) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 1098953083654062088) (lf 5436465225) (lf 5436465225)) (node (lf 140204310192311) (lf 9076743921558627172372) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96217938927759) (lf 810737553727979550) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 6862999530218191224862) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 1098955282677268492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153061709118423230) (lf 1107967979624972310) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 84628054252200188107210772) (lf 981891932693938220) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325179) (lf 78073982910478) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 1062927584633061390) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 107756703268902) (lf 3260715) (lf 3260715))) (node (node (lf 1315079681447600132) (lf 954870335869190202) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 972891882211819656) (lf 8707493781512778776584) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846266603) (lf 675621314945531924) (lf 16846266603) (lf 16846266603)) (node (lf 3490145) (lf 1126029657402867754) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617368583) (lf 878297595049787416) (lf 135247849963624) (lf 2617368583)) (node (lf 16174686377) (lf 9297978747454954586128) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 891787500392595464) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315284664) (lf 909809593067274262) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 114908697059469) (lf 1135014319085289502) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622809) (lf 7600959370658021179432) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 1107962482066276364) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 6979665956) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 963865988708352046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 96718788214909369626001440) (lf 1107967979624341526) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 909805195020812302) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 107759522054182) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128457) (lf 963880284506996808) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710733) (lf 666607514191822856) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399415980) (lf 81367216209940) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3252619) (lf 1062960569982206002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109961364504713) (lf 1116982327987077144) (lf 109961364504713) (lf 109961364504713)) (node (lf 93091568025198314593337364) (lf 9371702677753190219800) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 1125974681821495304) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144052860663447738) (lf 82466727870486) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 29138736029701) (lf 927833893154439208) (lf 29138736029701) (lf 29138736029701)) (node (lf 8389107771) (lf 9371900848231422787630) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 76973196771340) (lf 5973286937) (lf 5973286937)) (node (lf 3293461) (lf 945863679390810148) (lf 3293461) (lf 3293461))) (node (node (lf 10537312397) (lf 918841538447507508) (lf 10537312397) (lf 10537312397)) (node (lf 1459212463857246212) (lf 10805379110) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778273) (lf 8707745986390446866446) (lf 778273) (lf 778273)) (node (lf 3490121) (lf 129749620686886) (lf 3490121) (lf 3490121))) (node (node (lf 24741897609229) (lf 1144026466477916236) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 675614718278418440) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753663525072) (lf 81371242774548) (lf 140753663525072) (lf 140753663525072)) (node (lf 3441021) (lf 7453376426261984362564) (lf 3441021) (lf 3441021)))) (node (node (node (lf 80999653353768227677749252) (lf 927848736091652124) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65424633258023) (lf 9297978754052024352796) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 7453151215494289850380) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153060609606910140) (lf 882787997316579350) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 30238650327047) (lf 810742501865848876) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091037) (lf 9298113888429124780108) (lf 16980091037) (lf 16980091037)) (node (lf 12765696389844770185298) (lf 675618012249899022) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3359007) (lf 115455700910116) (lf 3359007) (lf 3359007))) (node (node (lf 14966841503) (lf 927848737836482614) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 945863682545041476) (lf 57729259986953) (lf 57729259986953)) (node (lf 15705063586) (lf 1062927584633618446) (lf 15705063586) (lf 15705063586)) (node (lf 3424597) (lf 1062957271447273514) (lf 3424597) (lf 3424597))) (node (node (lf 61026184060967) (lf 1135023665269669972) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929432590) (lf 882780298319020040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138555110105300) (lf 9002893894868871446548) (lf 138555110105300) (lf 138555110105300)) (node (lf 756694357259911184) (lf 8707809067571555745862) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 4630585349) (lf 1116982327450206224) (lf 9076897073632771997770) (lf 4630585349)) (node (lf 7583703085) (lf 5756068777307456864272) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 74773770420232) (lf 7583965261) (lf 7583965261)) (node (lf 139654554370230) (lf 1107966880113295380) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 95668115996815) (lf 900809546275553310) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825541145) (lf 7379517371482252951582) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 882782497342275596) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 9224480004834669281302) (lf 1056889) (lf 1056889))) (node (node (lf 101715094462613) (lf 1144008874291871788) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 78072707817486) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 882783596853903374) (lf 6241755165) (lf 6241755165)) (node (lf 3457327) (lf 7382319142) (lf 3457327) (lf 3457327))) (node (node (lf 3691372583) (lf 1080971125435793466) (lf 3691372583) (lf 3691372583)) (node (lf 1486230763086635018) (lf 639585916427550728) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727060930637) (lf 9224047658170929299476) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309933) (lf 891820483057057842) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4765048839) (lf 878301993096364056) (lf 1126035154961088622) (lf 4765048839)) (node (lf 168228903354419) (lf 7600761203478323494936) (lf 168228903354419) (lf 168228903354419)) (node (lf 1728595) (lf 909801898499457032) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 1098960780235407382) (lf 2056315) (lf 2056315))) (node (node (lf 97316510998665) (lf 783718705078321192) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638576115755) (lf 6862999537914772619308) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076770979996205891734) (lf 1107962482066341900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 137447141097508) (lf 3449251) (lf 3449251))) (node (node (lf 14698373277) (lf 1080959579020197934) (lf 14698373277) (lf 14698373277)) (node (lf 1548473) (lf 107756703219745) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 1098956382188945422) (lf 14967070879) (lf 14967070879)) (node (lf 3375425) (lf 909835981346619430) (lf 3375425) (lf 3375425))) (node (node (lf 101166882300040) (lf 1117002669690388552) (lf 101166882300040) (lf 101166882300040)) (node (lf 100344237589254090412032012) (lf 666607518621007880) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 945837291111497748) (lf 69826572574799) (lf 69826572574799)) (node (lf 3449251) (lf 1108000964973576242) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006739467) (lf 878288799225069596) (lf 1006739467) (lf 1006739467)) (node (lf 103366442524820) (lf 7896017195049270280216) (lf 103366442524820) (lf 103366442524820)) (node (lf 64327672045589) (lf 639588115450806284) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727732084845) (lf 82470754402326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99516339658901) (lf 963862690173468712) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009373) (lf 9298113875234985246772) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 9076861010750892507148) (lf 16711885015) (lf 16711885015)) (node (lf 3375385) (lf 1098986069003108388) (lf 3375385) (lf 3375385))) (node (node (lf 846764701413179532) (lf 963869287243235380) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 116561655931074) (lf 17247879206) (lf 116561655931074) (lf 116561655931074)) (node (lf 663585) (lf 891790798524825614) (lf 663585) (lf 663585)) (node (lf 3342667) (lf 1108015258624950310) (lf 3342667) (lf 3342667))) (node (node (lf 59926403915789) (lf 1080977171206242382) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 74769609555976) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153054011597390000) (lf 891794094777843732) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3359103) (lf 9076689904751377694788) (lf 3359103) (lf 3359103)))) (node (node (node (lf 112711552966797) (lf 981874339434151964) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 9298077833243826683932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109332) (lf 9076464693983683182604) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69827243728991) (lf 9076689879462610255894) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100615985504407) (lf 837764099630121004) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 74775448043528) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 7748308128972945932302) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490079) (lf 129749620686884) (lf 3490079) (lf 3490079))) (node (node (lf 270367) (lf 1080963977066709046) (lf 270367) (lf 270367)) (node (lf 99135754527527676485861384) (lf 108859033698337) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860199) (lf 1062927584767868942) (lf 860199) (lf 860199)) (node (lf 3408215) (lf 108858631045162) (lf 3408215) (lf 3408215))) (node (node (lf 61027123585067) (lf 1080981571400237142) (lf 61027123585067) (lf 61027123585067)) (node (lf 122609439695047) (lf 74773770321928) (lf 122609439695047) (lf 122609439695047)) (node (lf 138554908508340) (lf 7748524305053594992660) (lf 138554908508340) (lf 138554908508340)) (node (lf 878297594512916496) (lf 108859033976902) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 2483200005) (lf 878287699444989976) (lf 1108000964973756498) (lf 2483200005)) (node (lf 11879702701) (lf 6641512492847125954576) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 1107960283043086344) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 1098959680724385812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 927831144039825438) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 9298059819944828796958) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 1062926485121449996) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105593) (lf 108856349081636) (lf 2105593) (lf 2105593))) (node (node (lf 119309428007063) (lf 837765199141748782) (lf 119309428007063) (lf 119309428007063)) (node (lf 516157) (lf 81372517810196) (lf 516157) (lf 516157)) (node (lf 6376087631) (lf 1062927584633077774) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 111055640870950) (lf 3309875) (lf 3309875))) (node (node (lf 26940786663461) (lf 1144021520219095098) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576194228418) (lf 7453124191697502322696) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1639378441600868396) (lf 882786895388770324) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3441009) (lf 1098986069003108402) (lf 3441009) (lf 3441009)))) (node (node (node (lf 40133852274697) (lf 900827138058944536) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 6420178589958019465240) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823505596499) (lf 945830695518486536) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243499579) (lf 909809593067290646) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6493974569610265067656) (lf 819747502097350696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11585104751533025091626) (lf 8855256905078282829868) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973401685) (lf 891789699013197836) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 115454224252964) (lf 3244301) (lf 3244301))) (node (node (lf 14631256220) (lf 1135014320159031342) (lf 14631256220) (lf 14631256220)) (node (lf 1614019) (lf 129749620129825) (lf 1614019) (lf 1614019)) (node (lf 17114587343) (lf 909805195020877838) (lf 17114587343) (lf 17114587343)) (node (lf 3506497) (lf 1107994367903711270) (lf 3506497) (lf 3506497))) (node (node (lf 32438747504683) (lf 927853684363739212) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323595) (lf 675614713312362504) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449731119) (lf 1107966880112754708) (lf 7449731119) (lf 7449731119)) (node (lf 3187075) (lf 135247849914418) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033287691) (lf 783715955829489692) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 6715326497336932417564) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 9002650696090946486284) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672121417788) (lf 909809593067388950) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 98966516727957) (lf 1080956280485314600) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685107373) (lf 9298113876334496874550) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 9224479999337111142412) (lf 14564368537) (lf 14564368537)) (node (lf 3490073) (lf 1062958370958917668) (lf 3490073) (lf 3490073))) (node (node (lf 10551960982613844549654) (lf 1116991674574110772) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 5839118407) (lf 17247387690) (lf 5839118407) (lf 5839118407)) (node (lf 2105567) (lf 909805197034340366) (lf 2105567) (lf 2105567)) (node (lf 3359055) (lf 1108019656671526950) (lf 3359055) (lf 3359055))) (node (node (lf 103365905588364) (lf 1135020368882270286) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534087) (lf 909801896485879816) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528305913909) (lf 81371242840084) (lf 66528305913909) (lf 66528305913909)) (node (lf 3473791) (lf 107759522349124) (lf 3473791) (lf 3473791)))) (node (node (node (lf 112161730035853) (lf 1144003926019784732) (lf 112161730035853) (lf 112161730035853)) (node (lf 104465954168982) (lf 6420223629252828135454) (lf 104465954168982) (lf 104465954168982)) (node (lf 48934106587207) (lf 76968364376076) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186097745982) (lf 9076707893861119770646) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 100066162573463) (lf 918828892922937388) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228309023) (lf 666609719321985036) (lf 4228309023) (lf 4228309023)) (node (lf 14698569931) (lf 9224047654872394416142) (lf 14698569931) (lf 14698569931)) (node (lf 3260709) (lf 1099008059235991588) (lf 3260709) (lf 3260709))) (node (node (lf 1319071) (lf 1144014371850010678) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 17247879272) (lf 114912455614601) (lf 114912455614601)) (node (lf 974919) (lf 9076897040647423164430) (lf 974919) (lf 974919)) (node (lf 3391835) (lf 1062960569982205994) (lf 3391835) (lf 3391835))) (node (node (lf 104465417232526) (lf 1080983768276009050) (lf 104465417232526) (lf 104465417232526)) (node (lf 999913480378728646) (lf 1107960283042988040) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 66528440148023) (lf 9076689878363098628116) (lf 66528440148023) (lf 66528440148023)) (node (lf 878304191582781456) (lf 1062958371093446726) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1543577607) (lf 878294296514854936) (lf 129749754937448) (lf 1543577607)) (node (lf 11879686313) (lf 6198817656675055681552) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 8707745983091911983112) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554745) (lf 82465922514966) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429036952849072136) (lf 981874339568369694) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 7895981175048344272936) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 891789696731267084) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227907) (lf 7382286372) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007049) (lf 927837191689322542) (lf 119309428007049) (lf 119309428007049)) (node (lf 499761) (lf 1098959680723755028) (lf 499761) (lf 499761)) (node (lf 8523604055) (lf 1125977980355788814) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 135247849472038) (lf 3424565) (lf 3424565))) (node (node (lf 57727649128487) (lf 927851487487967304) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162635) (lf 639585921259388936) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091565) (lf 1062930883167944724) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539313) (lf 1062958370958917682) (lf 3539313) (lf 3539313)))) (node (node (node (lf 110511187435657) (lf 954870333587488792) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412517) (lf 7527028270378879615000) (lf 64324987412517) (lf 64324987412517)) (node (lf 119861130453186) (lf 1107960283043528712) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204713140411) (lf 82470754369558) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 7674638256168252833928) (lf 900812295390167080) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548349) (lf 8855401020266358947884) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 8707773006888699510796) (lf 5973385289) (lf 5973385289)) (node (lf 3440913) (lf 134148203626532) (lf 3440913) (lf 3440913))) (node (node (lf 10478164982626875768844) (lf 837768497676632116) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 137447141048353) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 1107963581577969678) (lf 778333) (lf 778333)) (node (lf 3293509) (lf 1107996566926999590) (lf 3293509) (lf 3293509))) (node (node (lf 1342104577880973322) (lf 981896879892283468) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 130305886871693) (lf 7231799291609604079624) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279995991998988336) (lf 891794094777778196) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342715) (lf 135247849963570) (lf 3342715) (lf 3342715)))) (node (node (node (lf 24740957921293) (lf 837759151358033948) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 6862963500321660567580) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 666609713215078412) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067180221) (lf 1098960780235522070) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 8855337977568157040698) (lf 12685058205) (lf 12685058205)) (node (lf 9150562459341049888920) (lf 666610817558544398) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3440925) (lf 111057654333476) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 900819991971561526) (lf 12819095703) (lf 12819095703)) (node (lf 117661570228418) (lf 135247849472033) (lf 117661570228418) (lf 117661570228418)) (node (lf 1153043564894748832) (lf 945833994456023054) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3277139) (lf 134148203626538) (lf 3277139) (lf 3277139))) (node (node (lf 1433647) (lf 981901277938794580) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 1098953083654012936) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028053) (lf 7453367392674450538516) (lf 139104933028053) (lf 139104933028053)) (node (lf 878285499884830736) (lf 909835983359918150) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 43432789811215) (lf 774708756708950046) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 7895963155152276619294) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 909804095509135372) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578693311) (lf 9076743922658138800150) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1253401) (lf 954870334929666092) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 882782497342234636) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 891790796242845710) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 137447141654564) (lf 3424553) (lf 3424553))) (node (node (lf 29140078370853) (lf 918841538850160698) (lf 29140078370853) (lf 29140078370853)) (node (lf 972891882211819716) (lf 630578717038575624) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66528037642313) (lf 675621311321653268) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375457) (lf 129749620686890) (lf 3375457) (lf 3375457))) (node (node (lf 12752117902) (lf 1144034163059310682) (lf 12752117902) (lf 12752117902)) (node (lf 999913480378695822) (lf 891787497708011528) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7986667575) (lf 9076707892761608142868) (lf 7986667575) (lf 7986667575)) (node (lf 927831143100301328) (lf 9076743951245441122378) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 872488965) (lf 981874338628845584) (lf 9003074068540780544074) (lf 872488965)) (node (lf 7583703087) (lf 1135043456478969976) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1107960283043020808) (lf 7583965263) (lf 7583965263)) (node (lf 139654621749462) (lf 9224317874148572020756) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 113810124972175) (lf 819744752982736926) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 7379508364282998194206) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 1107962482066227212) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061708849987774) (lf 1125982378402889750) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84628054252200188107210760) (lf 1080958479508570156) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 78073982926862) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 78072707842062) (lf 8389369941) (lf 8389369941)) (node (lf 3309867) (lf 108856349114406) (lf 3309867) (lf 3309867))) (node (node (lf 30239724216359) (lf 963872585778118714) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211803272) (lf 9076428662987640897544) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726091) (lf 675621315348185108) (lf 15906726091) (lf 15906726091)) (node (lf 3514795) (lf 135247849963562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 810737553325326360) (lf 137447141654632) (lf 4764852231)) (node (lf 16174686353) (lf 7822320286348798918672) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 9002902895471056437256) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302812229816) (lf 945838390623109142) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97316511015049) (lf 1144003926154002462) (lf 97316511015049) (lf 97316511015049)) (node (lf 9150418326558640242840) (lf 7896107275837910876200) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061571270) (lf 1125976880844193804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 7382319140) (lf 3326211) (lf 3326211))) (node (node (lf 7969822190145161560200) (lf 963877534318641198) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564861) (lf 2550431777) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 78072305238030) (lf 14967070935) (lf 14967070935)) (node (lf 3506491) (lf 1098986069003108390) (lf 3506491) (lf 3506491))) (node (node (lf 89462576903014139050622984) (lf 981894680869027912) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535388872717) (lf 666607514997129224) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218401956012) (lf 882786895388786708) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3375481) (lf 111058056986674) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109962438246537) (lf 1134996726496591896) (lf 109962438246537) (lf 109962438246537)) (node (lf 93091568025198314593222676) (lf 8855211858086892765208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 9076897037348888281096) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135045110511911098) (lf 891795194289405974) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 46732801155093) (lf 927848736896958504) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 7896026217641687826484) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 1107962482066784268) (lf 8120901657) (lf 8120901657)) (node (lf 3211543) (lf 107759119400996) (lf 3211543) (lf 3211543))) (node (node (lf 12684861589) (lf 927840490224205876) (lf 12684861589) (lf 12684861589)) (node (lf 117111747322053) (lf 17247830054) (lf 117111747322053) (lf 117111747322053)) (node (lf 761889) (lf 882783599672721422) (lf 761889) (lf 761889)) (node (lf 3539273) (lf 7382827046) (lf 3539273) (lf 3539273))) (node (node (lf 59926403964965) (lf 954876381639639118) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697860) (lf 9002686722688942260232) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140753663525040) (lf 1098959680723828756) (lf 140753663525040) (lf 140753663525040)) (node (lf 3473789) (lf 7748524331441874059332) (lf 3473789) (lf 3473789)))) (node (node (node (lf 95118293082253) (lf 954852741669879836) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258007) (lf 9297996768450533867548) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 8707529812508821061644) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609204256956) (lf 9002893895968383074326) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 47832447049751) (lf 878300894926897196) (lf 47832447049751) (lf 47832447049751)) (node (lf 9298010295745849426076) (lf 630578723279699976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12765696389844770185290) (lf 675618012786769934) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3408159) (lf 115456103563300) (lf 3408159) (lf 3408159))) (node (node (lf 105014031999119) (lf 954863187500105782) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 1098986069003108385) (lf 57729259970569) (lf 57729259970569)) (node (lf 909417) (lf 78072708399118) (lf 909417) (lf 909417)) (node (lf 3473749) (lf 107759522054186) (lf 3473749) (lf 3473749))) (node (node (lf 34637770743847) (lf 1144030864524427348) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300615) (lf 891787497707978760) (lf 114912858300615) (lf 114912858300615)) (node (lf 138555110105268) (lf 9076680871163843870740) (lf 138555110105268) (lf 138555110105268)) (node (lf 878294295977984016) (lf 945864780781600838) (lf 878294295977984016) (lf 878294295977984016))))) (node (node (node (node (lf 1409392645) (lf 1134996725959720976) (lf 9224480033421971603530) (lf 1409392645)) (node (lf 3288670225) (lf 5829855753602429288464) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 1062924286098292744) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 1062930883302752276) (lf 2039929) (lf 2039929))) (node (node (lf 113260302041231) (lf 900827138461597726) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639529) (lf 7600878300367170224158) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 891789696731234316) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056881) (lf 2818883620) (lf 1056881) (lf 1056881))) (node (node (lf 119307280507029) (lf 810743601377476654) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325167) (lf 78073983516686) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 891790796242862094) (lf 8389369885) (lf 8389369885)) (node (lf 3162419) (lf 135247849406502) (lf 3162419) (lf 3162419))) (node (node (lf 3691307015) (lf 1116994973108994106) (lf 3691307015) (lf 3691307015)) (node (lf 1486237360156401674) (lf 639585916695986184) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 68727060930605) (lf 81366410887188) (lf 68727060930605) (lf 68727060930605)) (node (lf 3285391) (lf 945863679390810162) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 837759151089598488) (lf 9224480056511715786868) (lf 1122313)) (node (lf 168229171789875) (lf 8855139800492854706200) (lf 168229171789875) (lf 168229171789875)) (node (lf 50033618231379) (lf 8707773004689676255240) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 1107967979624366102) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 114908697043081) (lf 878297596123529256) (lf 114908697043081) (lf 114908697043081)) (node (lf 67623924949035) (lf 7822230229749414133804) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798002144061472918) (lf 8707745985290935238668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 107756703334436) (lf 3482023) (lf 3482023))) (node (node (lf 14698373279) (lf 1080971124630487086) (lf 14698373279) (lf 14698373279)) (node (lf 1548465) (lf 108856349065249) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 1107963581577904142) (lf 14967038159) (lf 14967038159)) (node (lf 3408193) (lf 945864778902454310) (lf 3408193) (lf 3408193))) (node (node (lf 12349472937) (lf 1135017068199903304) (lf 12349472937) (lf 12349472937)) (node (lf 100344827939109294114947084) (lf 666607519023661064) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 81370840088596) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473785) (lf 129749620686898) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2885787659) (lf 756694358065217564) (lf 2885787659) (lf 2885787659)) (node (lf 134153036562613) (lf 7822320290746845429784) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135043605) (lf 639588115719241740) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732084797) (lf 1098960780235456534) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 117108525703317) (lf 963877533915988008) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107757) (lf 7896107283534492270646) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 9224434963340837355532) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 1107993268392067108) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 963877534721294388) (lf 1302559) (lf 1302559)) (node (lf 116561924366530) (lf 135247849373729) (lf 116561924366530) (lf 116561924366530)) (node (lf 106390194915959185433296928) (lf 8707754993589701623822) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375437) (lf 134148204118054) (lf 3375437) (lf 3375437))) (node (node (lf 90673421238059478307602444) (lf 1080977173353726030) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027648652) (lf 74770146426888) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007157) (lf 945837291111596052) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 909834883848290372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 94568470151309) (lf 1080953531236483100) (lf 94568470151309) (lf 94568470151309)) (node (lf 93696104730989123407757334) (lf 9298086840443081441308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 7305586270103599759372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 115457138711704186634747998) (lf 9224263832052555104278) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 118208171548823) (lf 878304193461829676) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 891787501667663880) (lf 4228341791) (lf 4228341791)) (node (lf 14967070923) (lf 675618016410648590) (lf 14967070923) (lf 14967070923)) (node (lf 3522847) (lf 7382827044) (lf 3522847) (lf 3522847))) (node (node (lf 270365) (lf 1080971125167358006) (lf 270365) (lf 270365)) (node (lf 114912455614661) (lf 115455700910113) (lf 114912455614661) (lf 114912455614661)) (node (lf 974959) (lf 1098956382189502478) (lf 974959) (lf 974959)) (node (lf 3424599) (lf 1062958370958917674) (lf 3424599) (lf 3424599))) (node (node (lf 61026049810447) (lf 1117010366271782998) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 1062924286098194440) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 891794097059708948) (lf 2023543) (lf 2023543)) (node (lf 810737552788455440) (lf 1098987168515031110) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 4630683653) (lf 734173610880778264) (lf 1108000964973805650) (lf 4630683653)) (node (lf 11879702697) (lf 6862873421732043227152) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 7305793433487435923464) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445145505848) (lf 1107966880113344532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9346855575561) (lf 954852741804097566) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639129) (lf 9298086841542593069086) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 76973196230668) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105585) (lf 115454224154660) (lf 2105585) (lf 2105585))) (node (node (lf 101715094446217) (lf 900815593925050414) (lf 101715094446217) (lf 101715094446217)) (node (lf 516145) (lf 882786895388745748) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 78072707858446) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 6979731494) (lf 3326259) (lf 3326259))) (node (node (lf 31338833174565) (lf 918844286085726280) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173263995074) (lf 7748272096877392019464) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1639378441399271468) (lf 891794094777729044) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3457393) (lf 1107993268392067122) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40134926016521) (lf 918823944382414872) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661834789) (lf 6641539518842936737816) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410953392339) (lf 1062924286098735112) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702428837122097210) (lf 945838390623125526) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7674566190327676371080) (lf 878301994170105896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845873339) (lf 7527172396562072010796) (lf 16845873339) (lf 16845873339)) (node (lf 5973401673) (lf 8707754992490189996044) (lf 5973401673) (lf 5973401673)) (node (lf 3293455) (lf 6979731492) (lf 3293455) (lf 3293455))) (node (node (lf 14631256222) (lf 1144009973803499566) (lf 14631256222) (lf 14631256222)) (node (lf 1630403) (lf 7382269985) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 78072305303566) (lf 14966972575) (lf 14966972575)) (node (lf 3522881) (lf 1126008766681628710) (lf 3522881) (lf 3522881))) (node (node (lf 32438613270539) (lf 954875282128011340) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912724082829) (lf 675614713446580232) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 1125981278890672148) (lf 69826438094895) (lf 69826438094895)) (node (lf 3219847) (lf 1099008059235991602) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033517067) (lf 878297595318222876) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 7822131141761518780444) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771155) (lf 9076437672385918910476) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792886373586534460) (lf 945838390623223830) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 116558702772373) (lf 1080971124227833896) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107357) (lf 9298239977124063477814) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 666610813532012558) (lf 16711885001) (lf 16711885001)) (node (lf 3522841) (lf 108859033698340) (lf 3522841) (lf 3522841))) (node (node (lf 10551960982613844549646) (lf 1135006073083625524) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 963883583378350274) (lf 6979665953) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826977) (lf 8707773007988211138574) (lf 1826977) (lf 1826977)) (node (lf 3457359) (lf 1126034055449444390) (lf 3457359) (lf 3457359))) (node (node (lf 129754989985965) (lf 1144027565989544014) (lf 129754989985965) (lf 129754989985965)) (node (lf 61028197556295) (lf 74773770305544) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 1098959680723894292) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506559) (lf 1107993268392362052) (lf 3506559) (lf 3506559)))) (node (node (node (lf 918828892453732493) (lf 1144021518205829148) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135252682408119) (lf 6715371534432717832222) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106587159) (lf 76969169682444) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711701987074490430) (lf 945838392099880982) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 117658348617879) (lf 918841537910636588) (lf 117658348617879) (lf 117658348617879)) (node (lf 8523341879) (lf 675616918576742412) (lf 8523341879) (lf 8523341879)) (node (lf 16846119123) (lf 78067876003854) (lf 16846119123) (lf 16846119123)) (node (lf 3309861) (lf 1126029657402867748) (lf 3309861) (lf 3309861))) (node (node (lf 1319069) (lf 900822190994817082) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 1108019657409740916) (lf 119310502125705) (lf 119310502125705)) (node (lf 974887) (lf 675621310382129172) (lf 974887) (lf 974887)) (node (lf 3440987) (lf 1107996566926999594) (lf 3440987) (lf 3440987))) (node (node (lf 12752126127) (lf 1080983770423492698) (lf 12752126127) (lf 12752126127)) (node (lf 8191291231262545068174) (lf 1125974681820905480) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800663) (lf 7748542319452104507412) (lf 8523800663) (lf 8523800663)) (node (lf 900809545336029200) (lf 9076861042636729712710) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 2617319431) (lf 774708756306296856) (lf 1099008059235991656) (lf 2617319431)) (node (lf 11879686289) (lf 9297870661063897497616) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 882780301137838088) (lf 14027432137) (lf 14027432137)) (node (lf 136905775325369) (lf 82466190950422) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82209907429036952849055752) (lf 1080953531370700830) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 7896017203845363302440) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 909804095509184524) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 135247849373732) (lf 3252619) (lf 3252619))) (node (node (lf 6789122479188201341064) (lf 927848737299611694) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 499745) (lf 1107966880112713748) (lf 499745) (lf 499745)) (node (lf 6376054815) (lf 78068681359374) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 909834881834975270) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241161) (lf 954873083104755784) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688581) (lf 9224011622776840503304) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057627309) (lf 81371242725396) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178869) (lf 108859033698354) (lf 3178869) (lf 3178869)))) (node (node (node (lf 110512261177481) (lf 963859940656201752) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412501) (lf 7600815246673852039192) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1125974681821446152) (lf 1744981) (lf 1744981)) (node (lf 139105067032763) (lf 1098960780235423766) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1220629) (lf 900827139132686376) (lf 1220629) (lf 1220629)) (node (lf 4094124085) (lf 9298276000423524368428) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 9076707888363561631756) (lf 8120901717) (lf 8120901717)) (node (lf 3457297) (lf 135247849472036) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020239958036) (lf 900818892459933748) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 46734412161093) (lf 108856349081633) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 7305793436785970806798) (lf 778329) (lf 778329)) (node (lf 3342661) (lf 115456103563302) (lf 3342661) (lf 3342661))) (node (node (lf 1417261) (lf 1080976071694614604) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 7305586267904576503816) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279995991730552880) (lf 909808493555695636) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375485) (lf 1108019656671526962) (lf 3375485) (lf 3375485)))) (node (node (node (lf 42333143965709) (lf 900809546141335580) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680295) (lf 9297933718055750565916) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470319253) (lf 666609713483513868) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664527037) (lf 1107967979624480790) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30238650343447) (lf 1144006675268616232) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 9371846811632964010042) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 9002677718788222386190) (lf 1794139) (lf 1794139)) (node (lf 3473693) (lf 1062960569982205988) (lf 3473693) (lf 3473693))) (node (node (lf 14966579351) (lf 900827140072210486) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 891820483057057825) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 9002956941965119864846) (lf 1925315) (lf 1925315)) (node (lf 3293523) (lf 135247849472042) (lf 3293523) (lf 3293523))) (node (node (lf 26941189349415) (lf 1080980469741125716) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 1107960283042971656) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028021) (lf 7748515297854340235284) (lf 139104933028021) (lf 139104933028021)) (node (lf 734172510832263184) (lf 8707773038774536716358) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 43433863553039) (lf 878296495940796446) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 6641611579735509680158) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 76972793561100) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310257855) (lf 82470754910230) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 13745439023113) (lf 963864889196724268) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 891789696731193356) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 909805195020763150) (lf 6241869901) (lf 6241869901)) (node (lf 3522857) (lf 1108019656671526948) (lf 3522857) (lf 3522857))) (node (node (lf 1315079681447624741) (lf 927843788759089210) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7969930299079227113608) (lf 630578717172793352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 7231799298206673846292) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408225) (lf 7382827050) (lf 3408225) (lf 3408225))) (node (node (lf 1450033) (lf 1117024659922944112) (lf 1450033) (lf 1450033)) (node (lf 999912930287337614) (lf 909801896485928968) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140204444672215) (lf 8707809040083765051412) (lf 140204444672215) (lf 140204444672215)) (node (lf 927848735286345744) (lf 1062960569982451786) (lf 927848735286345744) (lf 927848735286345744)))))))
set_option maxRecDepth 524288 in
private def p46420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcec21d443d867610f21ccc3390731049e0bc8126824305e4090412382f2048a1cbc339072d199e34986668c571a5431546878d221a1a314c6950c51189e34a86268c4b1a5431246238d2a188a342c6910d091a0e34886828d031a4434046658d261992331c6930cc519863498660870705ec1c1510d82f24432896c1a90e630c9439886fd8f5a1bf2895c5691e8d2aae118870503751cde192854f15561cda396c72d064944a619287390e6d1c4e11881bd0e0b1c14389512782b6023a892c0a100e50ffe0ad813687f307c40f78f0683fb0ffc2a983f883f307e419581fc8d431a8400146b78ef61ada3ddc4f507311e3e3c787ba89c7138c33987790f0e1f5a891c46b0bc9448631c87b908692b8e0ad80fa95c3056c0494ab795c62adc2c78ae08e8f05bc061828d02111b5e084836b0e8e1b5a2e0c0350416017486d455b8d1e08442c085c0829b156c16e814ca23f087c05c511d8a561a1a88dc531094d424608b80d8870710a411380ba87030e042ac83828dcb0b94332431d882e42420a0c1570dca1f3c35c86d901360c740a05119883e15722dfc68f0b7d445e0bc80ef02d1445621380b8a227178c331417782ee0532888c2d10ca9443e86686cc8ddf1404345851902da0b1431982ef0dde1952886c0f1052e43e2885c55307954426265852f08321572883c33f08160ec2882c16d08060204867c54f219e05621b4c4bd067e0da2881c4bb01c20412880c17300be14340a150ff82de0b3402e8142a1fb08f41208dcca1f70cec22f843a8d7f153c35f8104a1f3133c09150f78076023287ac28f03551b0e36187478e721d1a879c0c30a12432a878c79b0d831e1c36050ef8426105404d505f89fe417a868c50f21a243ac32b50ed82e20a44263810521aa1862358c50f05a21ac2875c7c90dc31e1c37050e986e60122377c7cb02ae1ace35986eea0af415c2e046ab82de1aaa873c4bf02de0a4406186aaa1cb0b44287865321621852871c2d10a1e43860b78140827f05bc09f50cb82e2432a86fc325020e1cc4368c7ad0da143763988324a14b429419250db82e2042404f90d98da21eb435e471f8f9e1c7a843d0870281435e1488615021243563d886d58f0e1b52869c0f120c543461688142a16b174c85a50cfa19a1df235fc6d10f5a1e02357c6af0d7d1ac632b87c90d621b8409f47918f2243363e786e4869f0cd41a750cb82121b6c0a150c988624114116471d8e3a0912863c1af0091431627090aea187034c2f250c18e7a0d0285fc3450e7b1cf40c150bd8d661b0a839c16f20e51b6e36d87c30d9d1e5e3578796a1771ebc3a1c7990e8542e63a087ad0f291bfe35986fe8d57042436786ab0db604fa85bc213082a170285ac2cb0cad42ce168850f0c32195c858c7a90f831f0c3e0473d8dee1dec39e471d8e3a1eb43e250af855e411a856c2bb026d42ae21a875d80061d743c786a094470e8c0e280971445126e24d835ca15313842194a678d2214d42ae4a5f843a06b252eca5d058a0b0452f4a5d94ba0b3c53350a7864a185c852c6ad0e610dfe20f837ea147421c0a150858a9e421422a50a18d1213f431a909d8a9e4274339509f8a9e417484ec7b70ef9425e0bb9096a11b0a2c346908c8f9b1f343e787bea11b0afc31a908ca13705dc16b82ff06654266198832903e928d603f807d14690dfe1a3837ea12f14a42ae509589a211b2830d06118b941e634b90788aaf099c1358c8a8aab15542ab8332a1270d1c1e445cd8d2e1732848c39307ed292634a84d70c5528e651c807b14911cbe3978324a11f0e4c1e5434d866a0d32846c67320fb41f4192508b84c636d2529c6890d1a294a844c2af04612aae35987888f571a243468aaa8d5b1ab43d550878a9e1b6c3e1877e88a313f42284b5596aa04ea385c7c30e151146289845084870bac1214451896a10bc2a78451210b1dfc3b1c7c30ec51e1635887850a9d3bae76d847b1dd5420e2a883f6a10309fc2fd907f864a417483ec72d0f6f1f3c3e646c78f6e1b1a121c2bf04fe08ac192907d04851c6e3e1871aa0fb1c6c3e1872ea0f7135c3145079884a173283bc5850b5141d610e82db03a941ce0a182470dba41c63d6871ca0df0b6c127506d85b60874199411f82f2047a835c41f068e0e1a5aac6e1064a1ac439a4b5196aa2d44199506983de3c62833c2a120c91c163c78704a0cb13548315037a06e06ea092c17909b20492831c17902491c0e381875aa0c315cc63447238f9e1c8a2e4c6970b3e108411085c8a0bf0e2c1d64357866e0d5a33bc6890a4219da82ec6890ced416e3e186daa0b31a3c2df9057864a1e5c3cc87328f731d6c3d0c7a50f711dae3e7876a8ebf1e443aac7cf0ea90d7619b835c8d4b1d7c2ed86a50f411b263c786c88d3b1a74001505580ae0e4481b81bc8e13014c0f481bc8d531aa438447498e0e1a8e00186a50d451c0e3d287488d3f1c0c0c0869f0de51be635486f8a0a70ce41dd834ea0a31bc438047598e761d6281ac003206a0612827c26508f2411a826c22f208a10ca825c77b0ebd41263c7875ca08f10d411890458ebe1dec38a504384ca08c2820c70f0de31ed4378503f847a08ba81ec78f0e2540ee00187490f4a1a7281cc057071d40de383874b8ef61d2a39dc7b50e7540d637887b50d3140ce3d28702a063104410885810b7d) (q (ReplayFast.packedGroup 6 0x1952909c0ed0245484614585d30c29483e10685bca41b017c09e520b8a620c2c3028682a35f0ee48d7520985c61684332520789b60a940935205844e02f2901c4cb09b203e2900c4db0245052e0a580d4a3ff1b6c08251fd89b618aa8c6c3c5069544c603a8071043e02ea5a3cb47231913a65a384e8a2332d1c8985109968e446284dcb472211425e5a390968ef32d1c3bc455d968e426a199cb470ab9094e5a3833284a3094c19682508e7b006439e8342a3f7236c46a858f1151427629282fd213947e617e8674a1a3111486851f78a4a0bf439b51f58f6e19d28f9c4f7026547c60968644a3df15848f6c643025e19128f5c0a1008947a687090ef23cf1abc36f51e58522131c30b91e38b7e47863cb87aea3bf081c2d784150b7e43c404e46c38d860daa8e6c01523994776356877ca06f40f41164adf80ae40dc81c4add828a01d235bc14501b5020e35b808295b72b7456d85ad15bd476e01a90daa10f0b4402f9086a3b31e9c3db8672a3af05bc1668063210d47560aa86b30a9d474e00c8344a3a31abc37551cf835e011a8e6c2410305472e3a59038a3931d6421846a9886e13ea1c6c0570d520e328e3c7490379471619c8004a38710dc23451c191aa237c2d788aca37f24dc2d6892c96eb1f0439a4b4da16e43c48774b47969a2d1c5ba4b4d8ace2d328dec4e108692d362b68b4ca3770e4c27d51b98c5e28e25a3c573168d46de3cb87d4a36b1d441d851b38b0e0ef41ca51b1809e06e2555c04f055e2aaa8d7c587072946b614c8628a357086c2e651a986e20d328d3c4f70875469618391a3852e09da8d0c093011e467e10c80bca33b323c85a8da8a33714d41fa5199858a194c3e0872ea32f01fc04e519589ee10f28c9c26b19cd46462e6832f0ccd463e27b8648a31b0b6c10a83328ebf0f943af85bea317178c32351898e9206e28c3c4450bb546162228db2a3070e941d08c8ca3031354091517f844217328bec41b06b141f683e8674a2f7089c04850e78aea3cca39dc0170e76439a8bcc43106be11cc1ad474d882e0fea354c6a90e9944ae2b7912aa2bb00848ae5177846245d681e86a0a2e70c1c0fd51718a621a1a8b7c6490c860b64333516d85be199a8b5c2990c4d1c168b5807084f706ec382822e84f309ec1948278a2d70b840eb516988b60d328b3c2651775452e2bb914aa2cb075c43e44e989d215728b1c5691e4544ae2bb912aa2c3028c037515f849217aa1a0c73b0681457600d8cfca2b710842e65159883617321c8c70307211ade35b8706a2af0afc39b5155843207da354c6a90371454e1b9834ca2a30dbc1ac514f883a0fd2888c19922214126350843f209210c28a6c56f1c79452e2ba856f1e654526376832484d31bb4393425d84d2097439b5147899a189a8a2c7250e5d450e08580488e771cec001514184ee44fe14b80f6a27b07a40dc45d98c221762364c0e90d921a8289dc6a30e2a08b289cc6a70e9a0e3289bc15b011944c615b9130a26b08fc1165133884602ea898c2b9066544be26d80d8a23f0b940bb511d8f521f0432951178f021c3a889c47908fa388a873c3a1088e439a888c00b0301441e00e86a2a20b0b8c33351038476005487950c9889208fc86450d7888e435a879c22d208341040c250ed85f24412873c017068943960e483a50b2d435e00b90d188621d641a250b5828a04d2859c5bd21471e5c3bf50a1807a02ea0a0c16f0281420617b90808daf131436b508d82de428a5aac16f16a941ce17890a0a0db0bc484645c18826170251cc68b21c928d60b790d08f9f0b2483947c38d1642ca3dac68d21ad1eb626090f28f4b142487346b182de1ac23cfca3514711d1e26087468f331a34876436988160da23c5c17122051e2628291068f0f1a2c888477b8d1a42d23bcc29b20d91ce614a82748c331a3430c46178d1a185a09dc16f027504f60b7813c828705bc0a146738d1219ca33ac6890ce919be344866e8ce31a24338409982e6026230ac68d0c29027e0b9809e813705cc04d410982e20422081c171020504160b88104820305c4080410782e2041a329c68b0ca5195e34586568ca31a2c32846558d1619522dec68f0b791ca639c87288dc71ce437147718f0e1de23a2c7870ee11cae3c387448ddb1e1c37646a78e561a9a38bc72b0e2d1b2e39586ca8d8b1dec36247578f321d5a3a9c7990ea51c363cc870c8edf1eb43b747658f5a1d923a0c7ad0e811c863d687208eeb1f0c3ba47518f861d42392c7c30e491dce3e787728f071e943c546b58f4a1ad23c0c7b50f3d153e3c4854e8eff1e0c2a7477d8f02153a39ac77f0a9d1cce3be854e864b1cd419246998e660c92001c69900051a9e35380028d371a6c00144e38d16145c317850109c5054e0b6815282ab05b40aa415782da055a0a8c16d02a102760b9809c82b305b40ac455b8822156a83dc533222d0c76294831c8d231a4488e46938d26444a34ac69520f51b9634986e4a22b05ec88f50f982f644520bcc17921f143be0b990eea16f1a3c85b437f89a20dfa849c29b14bd1a5e20f9092817b05ec05e40b782f602da05ac17b016902ee0bd80ba86970cd41a540b982f602e21cac339072905a60ba81688b971a5c2e545c78d2e171a2e2c6970b890d2619a834888730cec21c50318d1e40c21adc33706b50d6619b83588877) (ReplayFast.packedGroup 6 0xfb498f513380de44cc03a532b8d0a1822994c0570e754c9e16d81d6a64b093c16e80d6a3ef0a74267906288e31324238478385a6093a379c16d23ed06160c285970f061bca822d045086145d68ba822ea6471a44322532185fe094a98fc3b706654bd60df90f299b74bd466d531d86ea011298dc32902d148d61bb835aa44b05a491a4ac7a4961822541c39925264892526c55908e1292e5638a8301c2292a51bca371516037c5264a3781ce038c51b531980e20b84039531787ae355a98ac30d02d14c4e69c823d1add4c4610c80ba99af335c66f823b1a754c3e20b835880ef0b5403b41fb843207ea986c14904a540de0c186f5a06e1bd2985c30f0d09445e35987b283a7074c0e8825299af08f41208cd68bb7445c2ed5309899e0122983c5771ae14c0e9818d16a60b4c042b993038ae2343a980cd1725ff15e46a852fba5f615cc2b68d66a5fb4bec2b98d06a5f7345c2b38d12a5f3134c31152278ad2344a911c48b087113ce2799223244e0e62828c2af20a11cf60cd83610e7941460e390512081357e11e8d2c99b7336c2278d5ea5ef086c0fa506581aa419406d5237872a0e641cd84df246e474a97ac445088e337a979c4df25e5494e9298398a5e70e6c1cb51f78d1247da95ac171256942063449080a5ab130496a50a38d1e428a86fc17121bd415e0b99056a16705cc85950a782e2429a381c1730e05020e0298082a437133c90d509d82da42728ebc50d23ad1b5e0b886d6a0e7145c839506d8a2e41b296fc2eb25bd1c7e140871ea57305c495c52a3880a4a8a938c17324e1485e15f92168b8313142e04a3585a228d23dac1710f694bb620b92eca5d3084c97452dd840e4b720c0c01103014836286920ca4330a2490c5215859e4852358c68b0d61417e201905ea5af131c96b52cd882a4b3293ec50f24f906ce233834c836306cc19881b0a4d7009c935526f898e49ba909c29724254876293921ca447162491147bb86761eea3c3c50f0f0d1ce61838738a53f0b8494f528b86224a2a936c31124d94bc615291fca2d713348b5520588524812900c2a5240149661829258a5df107405c52ed88320d2a975c32b066209d2974c415013643c496652e7898615f430b52e5842a07d2971c4d30c554b860b882890e5d4b7e15f827f0d314b762d885be9aab35346b383d71aa94b6e10b9172a5b30cc4197824c8e3f0bec25d80e30bf6061c083826f0e3e1b3296bc2910c2d4b5606192d3821211543b186cea5a312941ad50df898e0a4486f50578426105482b52cf8a021942851c415214642da352c23d0d4a10c2394c7290f954b3610985bca1c343ac87050b38426105485952cb8b0e0ef41cb51e7a3ce027a961c5010c66139a381c28d25850e3e381838ea14f0a4426390a6a593173c31551f98a4a47e2963d11d0c314b162ff8686a58700cc107928102114b0602c809ea57f1cb438f826ca57b1df495dc76f09054ae63468291098e477430b52b78d5e1a6295ac0df050645240ac52b38ae23bba958d2af1b42111c76652af888a11246ca4181838a0602956c5730af215b47f6513d80a644f2955c527095101960b78173009e01925a1c29d01a22bc626a812695d72d0c578819b15d52d0e0cc81a316854aa617280cf02ed4a9e5ae823d16754a9625f85d10c294a8e25b851b0a9d4a8602480baa53f01b40bb529d843e02f2230c461066541060e3904103754a6e1ad841906b941468288184a5330b6c126529785c608540ea52958b0a1922041c08303794a4e1cb841707314a462c286590c8d4a3e20d85ca8eb71c443ad822f086608cc21f80daa51b076447a528b8a721a0a8b7c58922dd489e20b843d244e10ea3dcc4330f7218da944c529072d09a617782b504d2055a943c1f70119432623d8263219105ee23d8263208d05d60bd817507de023a820c001208208ba942c13f02aa433436c5283820a4a0636890dca4ff149417e8156a4fb0b44329527ba1c2479c04d52798d5a1af292dc41d24b5076e0ad8177026107660ec832f03b549de02480430996109c1995275842610542df50d98a721a1a258c291098e041c86c809c895b12c42a884aca4e701ec17c8158a4e3103c282877ca4df0a4430a526d8a7205a2935c02500362f9a934c4d109920d6a3acc4310eb20d0a933c30b0a621814343469385be1a4a932c3ef0729498e7cd917d0b9549867cd85cb0852011a7d3c47b086134ce6998f999f4e0f741ef8f989f4f3e9c1ec8f9ea4bf107405e525d86161a1269ac5d31cb934ce69c8d3307ae34d292dc219011202e292cc52b0c821a0a92bc30f249149561858682a4a70d641ae92418a4e4902928c587072a16941da85ca9f3710942e54f919f360d8c7c8524f8c121834926c4cd0c55492e29a8684a49314d434352478a5214bc21e52458a561a0a921c4f308791cc639881a6a483132c88447038e0610d291fc3c90b4d48f618480f30a6605a291dc21d05aa094a1a2d237068948e602986a6a46f1d642195235857604c2919c5a524630b7c331522fa45a106c2e583f503fa089c29b808ca45b106c10d85caa45710842e55229884a1712913c4c9244b14bc199522389e60e5a910c2990c5545ae301916aa43f1334314521d899210dc255521b8956117c0915219818212ec082521785d609fc39752158a1e018c2c990e121d6))) (q (ReplayFast.packedGroup 6 0x1a3c85944f38d1e415a1a1c68921390d069ac8ecc84c316242794259a66a4ce20dbc68b1469060e2bc9402830315ac9c0400f8026003a075c40725b9000e00180eb0302060c2b091c4832307a4683418382ea098c06e857325fa07a402987090e263bf415484f926ee04da0c0c003268103ae00193b881d30aa409b400380064e9c19c80e90ac20012074c263033240dc11d823302ea06042b980eb00a6013c0748343087e337435b8c5283030ce40028175033200bc0fc8d271efe06c40f888ac81d70664131801d220e45dc37b86fb222206d40c840e98df21c5c88881b7046101960a28130809b0a74127400380063a649c3800383020ce4002856100060134074847306ba0d6c1f68f0b00ca2fb45a28c9306ee4cc2074c04d067200142b08f0b01d6099c913802300a64dfc35180e90d924ef42b78715087e03f4116823301b236c2075c339000a3c2c032856117da2d146898c931e92008c0299253271242aa032c04f038a344c8c48f46809b0ce4002856100ca11cc1ad804d01d6014c2b98d6681d70d7c01491770ae60d04157839b072e13e48134065a70a019402992fa80cb098c01491770d3642ac15486c709be03ac0a78136809b15cc7bf40038ac201340328b3f1682343c7838c8f0046014c91c80030d461cfc3788715087e111c34e8da904b2098435b8233206a060c0e081c32259019602685611eda32d46a680530d9501363c78d0f1e0e008c02680648f1f3db4014804f00c9060619c80050ac205d49a0856102ea0604798469d845a08c411d82a9055e467427c8f36830306042b0817504c63db465a8c2101421e3c38b869d0e7d1e3e116823104760aa41578def216a13e47f946cb80524edc353823304761cfc6f7843f0d6d1a7621f84471bde051435b806f04664bd2074c73f0eb247243658717081603a4116828904761b5a0c0c181009e1a7235ac4ef07311a762b081750f1d06062b0817528223db4769806580061bc434e90330d6a07149b6818100ca46c40dd8235046e080c0c482ed168244b2a08c0291e61503e1578f36a81b2dfc2b68b82a81707a4389540997ce501e2b68c20a80b196432153b780524eda8e9c52f0c191cfe3b0873f23a541de32c9076a78319642d2475980321d629cbc589272d4d5e2c493569f733ea47dc91b31959411639182b4a08711e482290428f7b132430545fd844a17322fbc5fd0bee1ef4118478f9ee215cc7834637a07a1e3c11793c10c6d500e2b985771ff1500673685711d094ffe2bc8df4a7fb3cd42b88f50a7f715d471953f98cb2168a9fbc5310d011a461958690a7eb109c1c347bd8f7a18e280ad0150ace405a9f9c29504ed4fc61888686a7df012402293ed844606ba91ac48f24694f1632c93c525214fae32c85eca20f003488353e98442498a9f3c4c70f6945de0149176a7cb0a8483153e38746071456f53e189c24f7e1579054a7bb1dac2424709804a0abc0298708a7b715cc72653d9843e4c9a9ebd0a50c293c3e29886849e1b3c342b985771f0d3c36786856f1e1d4d5613182671e851bd637a9354a7ab15cc60853d38e8a12129c2c56d270944f6029913ca4cb499430353d18ace3a625f0c2af17c14f3e82e8159279b1acc3ec53cb88d617aa9e4c607061609d29e3d24b0c0d4f1632193c3860a1a1a9e0c64b046617b276cc23f1db144f6012913c8e930c3c92547098e921c229dfc6850c194ef600b844706854eee2b69386a77315cc75353b784c644ea9dac26b1bb14ece03783cea2ef098c8bb53b1975a159c5d753af8c2e42ee85d836aa75b0f0c19941b9838e06e29d5cba5224a31729d4c44f1b814e9e2b98feca74b0cb409153a383de06f29d0cb1506494e7e1f983eb06654e7624f83f306b94e6e27c92caa7330cac0eb5391a72240729cbc4f9072d4e5666493938ace330a9c8c56d1e954e3e27c86488e773cb42b68fdc80ab015439d513d8d4644f29c6cd510b7635328c4c02303de46229c5c5731ba94e2626f932c9f3f15cc7cf53878ae63bba996c399265a0e5a9c2cf7f0ae63c2a1f7c56d192d05d60ba83ee86871d8439f8342a7073c2c2b38f0ca5e7363c2b98d9ea3a7474c9798432a703159c2b68f32a6ff008c91c52658c160c2c9255253891a48d21f7d26507de494a9bec227044a011a868c47b21a14dee3a9877ea6f315ac71c53518ad64d429bbd26d0c914dd696b90d5020d4dce35692d6a6e31d94229536f8ad6330a9b6c011009e071481a400f8022003c6ca4fb784823eda9b5c04321f201229adc44726b54da622384451c214d9e22384451c151dc63b887c8a6cb08ec6355363a0624d860d486ff0f394d7e11e823b1b8d4d763b984e6a6b711146e3417f8de205fa766cde5002a3b329acc019002e36829abc4f907314d5600a823b03054d4e149824ca6a315e42b88f46a69f08ec5d6534d847640d289ec70722794d2e0508042a693028403751c9a392474a9a3c2c30f594d161b08bd6a6873adc0cf8e90a17f0064223823b217d4d0676b85731d291ef638b87bca39b1be48e6533f8ad62f5a99ec21904a54cee01481eb23114ce66f785671be14cde22284471be54cd62b8856b1c113e9e3258642868b0e641ca84df07360d123aec02b0eba3e9a8bcc4c908d50d0e8bc8342a667051406b5331a63e0ccc1f38394a65f08841138072a65b) (q (ReplayFast.packedGroup 6 0x4cd64118799126144468c4839700d2035a785c37522224c72766cecd087126664cb89990ac92d165a28f0a9d9b2d147664883968a220a59fcb45167d2c4e5a28b12946b2d1451a5239968a48e28c4cb45231140de5a2903695072d1454152f5968a4bd2896cb4522594c3e5a2930ea65b2d1499a531f968a4eb2986cb45273d49de5a2932c84c32d141305241968a4c7a0e9cb4503a511865a28460a4772d1493b51b7968a49028d0cb4524752d1e5a28b4689d32d142745119968a4462884cb452211426e5a2909a94cf2d145334779968a1de2199cb450665094e5a28252a25f08847cd51158d120bdc86e50ab80d64a726a6c163234112665a2846b09324a6c6a6835ca0ff03dc14b8126a07718c451c4b73a07640e25b1c5cb0b4d2d6e0f488e0949f03045274b4ba21e05425a2cb5b1696159c5a24b5b8ada15cc5b94b3d858e1bca59cc68722dd1bd611d86f4966f0ee41a54b358afe1e62567c1c504762392549ca93159e03845464a9381c6037c5494adf87362b7a596c47b21552cae0f583d707192c4e231833296070a840bc4b0189a644ba57fca8b02452bf6314921f15f3134c21c4a8b899e135421c40d189aa0342544c34f06f92a1e6888d1707ae343a542c329064e093253fc5210d12084c2d6907e94f7182c3414a31853a03340914a2f8c7a1a0a516c63d251528a613f822b04891f3628e86310ce61f343294a0d869611aa447c0cf02f11b0e26180370b061b0c04e454d871613fc39a877509cd0f961a9836a86470d4c1f243198a9a0c8c18c85450b5a16fc8db86748a8f07a45a4416b8a8e05ac0b6816f10964d022a3ca7b0a8d20560b78171145a28c40b98a0d163244545178a290b5a2c0c0e28b368a8f05bc0b8816b102620520b5c5470612223c0b5815b04e905ae5428a7f16ae05c40b5832f05ae45cc452416b8a8e223c5428a7f06122d5c0b8816b0252094c44988250432085c021488f950a29fc447854716ae0cc414a936b0252010c0428171114b224c412c825114a0012542ca7f111e151c184816b05c24cd419881d494ff151c53dc309142d06a60d48a798dfe1eca53acaf9166a0714580488f8a8e0c244478a17852e2d8a447c17102e6223c05087dd0fb60012447c547061205ac44780ad261a2d5c2a3888f015a04a4033830902e2224c50b800503ea209250bd099114b207c0da8822904b20840da8824912720bc4188004911f151c1848b5702e205ac0b98b5b0086284496d8a13036a04a450b481985c207522a3c16d02e2151c40c88170009151e14b85470216223c1958274911f2d5c2a38893028a051c57e816b052e220c06781190aba223c09b8423212e024c05c488b843a0752441c30726791f8e21183c88a8f1f8c88f85470fc605b40bb82e110fd21ee10f81d48a8f0a5c99c8893007a00ec3f1910d052e2d5c0b6887b05ae151c5438a8b150a06d453f925b15120d5c441487b8fc605da2a3c16d0a8e228c45280048a8f0b5c0b6925305ae0c9c57c8547063e0c640da887b0caa1efc39182b3111605f45898b35167a08fc2c28b3904ee179c3008644911705b453c8a7514fa496c1ab8a7b11070d4c57f81c5165d21ee0b682af165605f443c887b00091dc63b886528fc7224c14b87e3165a05245ab816b02da02b42ae8253060e4d6444581b511054d660b68b57000a494c0da8880965b05b443f47e382e605b403387e295fb05b443f889311330b8410f806703a9224e0b9816d0fc71f843f1488f82da00f41a48afd111e226419f88911126001244cc899112e0012447c88d111e001257ecafd038a2cb257cc1c703922be243fc87d10fe0012929c88911160012858c06722292d6e021829526692c6e5998b1b04762d6a40ac81500092dc6858861896df108c03483ca96d70a5c13a4b6786122d8e0768274963b1a143034b198852494a58bcb1716c62c642278b70962f2c7458b844916cd2c76222844716392c8e5b58b2308f62dba9a0c84d00094ce616e824c8fc71f8c002533585c2094c10e821f00852d662b88b5896af2d642b38b56a6630b740bb4a4b852e292a869c29721a54c8617c8156a61f0a4c9904a4b899e434a51bca3714954bd6295833281a303440914f399dd638ba648cf391e3e0eac64851858b3e45fa7a0c5290e993c9e7a08f211e4e11246d34f419e8246146d64f41889e111c7a052dd895a12ac26583588f87174c3e152b5857e4ad296ac4290b954ad6143872ca4a7089c05c5239860e086c129522789ae188a8e2c5ed0bca135c14f8628a33b169c2d182e30cc546262648a82a25b13242938332a22310741ac51078bca0b7c1264ecd9d9a0d32876c9c3251a163c4df50b3a25e17aa851c14500e1427621285a2a103188426d80f901ee415e1848276a06f4a4c5338398a04f179c2f2860b05ba0a4c069824c9fe7136c15286289ecf0aec18181329e17133429885ff06664c3c2534f07828a04ca782c5310c913b361a7924108751d6622287589bdf0a540d64d4d8a520cca65ac93f128e0d4c4a64b4185be093a59fc34d146b1324199478f826214b409a43bb87760d2a39fcf6703e23c1237dc92d11c2163c49946f9888a4ea237bc1e903e23d6a378c2af2099000e00180192775000e2b6857900051b2e17a92b48d93148c87646c78a3a420234ec50925a91a6e0b990a28b13) (ReplayFast.packedGroup 6 0x61ca3e94b981c635e2a5bc5090d3a1f3e413881f28fa05f43e754b59192206c34e884ea96714cc07a84aca9630cb420f84d706660a8c14c82a506620ca491386670cc619e4306849f0a5e14cc1be838503ee0f14021809321f152be1568525055e4f360aa93cd0ce552b634782110e5952ae28f852513e5529e2ea828b0c291c4e066824c81d31c4c29485370a5e03a4a5380fb290d529e13c80f7052e09dc17f813683070bfc8d140e98e2614bc29b852907a23c3406e802904f2060ca5380e91a7a04dc15481f9010624940738912a94f07a40f58d7083071c4c2a8930d0305405e23d90168e2752840b194a706ba528404991a52802529ca508093234a09e40ee808f043252ac03c85111e1a015c13188870e260bbc15781570dda1f5c3398975061e07daa55d4a706ba52a2074cf0d00ae098c0748712a94f52842998093011e086429885270ac2529ca4f8648a95315e47d154a78a66149ca52c137270f0c049c354a183f252842bc8f0d294e354c69e8d71094207aca5254a7a94215e478681e9123a0f747fc8fbd09425296a4382792947098c48954a18af23c341ae8d5303d207e448e83dd1ff1527e18081f6a93b4f3482e549b88b210e29d4c35b091e4c326e4cc071d563d7c6e4823b270609e4728826301fe24e49d4882a950b4b6454281f6a9330a5c1858276a92f13248d3549592d20d4c4ae5493842e07d2a48c4d1099610e2a47c3c5069d469607b91a501f552362bc8e6ca91710e4293843aa913124c1ae85290879521e72094858ada3a02a3fc02f006651fa5b2c40f0a16026c32a87c10d7511462178b6508a1520e0d8803b0542044c0d78333043a105c0395481805e0664a3fc1b1116151f606480c7102551ee2b083b7072a51e620e8070a8b7516c4725477940e27942ea8956a20f094414e9106a4ef107c1be9277078d36566c98d8f1b2a35dc0018d98a8eb046406b54739b1e36545d18d9b06ce067c45e5471870251b4a388bd117a60d84a375471a8da067c749836728df26b42bf89a8a8db235446c857d117951ae02288451066206c2c18bd7006e1f6a849d46b2126179a93bc41f066615841f69277236e0d72a35c80f140e26bc46d80370b062f5aa34c045264e075c06a832d05c606b440789af0bce255c46d803726fd519e4e88353135951960b18133012604c4278830128c70b6415d5461932616dc48a4eb9847e3ae2958cd9d0392316a762d2b11d8a3ba42278d989ec3076416a8f60a1d743ac09f545f84823182a2ec58b039a0e94946545b91f603244294f6180e2087c0eb46f98df23d842248dbaa6b7018c6504f69a6b63da2a2cc34f00ea32bc665844f18cd515e10e945585aa0752a29c2a100ea01c410e9451807606b2a27cca9038a326c946538b854206ba7d9c59f03b1382e11e938b1b4937466e8823b04823eca6e8ce0b047a3742a26c4c316e14da6063810896e30a2c3bd85d316e13ede1978e11865a06ba6ffc2e30b3a08840eb4de19bc24da46ff4dd39ba608ec7db4dd39ba608f4708544b83ee243aa24c21503ed511e11085caa88b17b406d8db2a887236c358884ea88307a40cc88aca70b4e149c1543f91b6163c46a543d8332066c600543b9f0a04d27d2c3110d093e4e875927c9f0b0b4c7b34c9b9f260e8c7d24c7998f2071c64d83a1193d31e663c83a118f93ab611385cc991325ec4e286311dee32240e681c91d593bdea198f851ded50e62c986b0a86f066c9635435864a1b8409f4ca79322164c4bd4c899912071c6535433999e32a41578ca0a86326444c785d1130550be433833f10c150b602081aca85723ec03189b6a85326dc0618836a84f017402f88f4a84b00640c254238b0230daa10c84f0fbe21bc1af80370b02011c5f690d3030e216aa0fc561283e07629b8c513085e12d49b8877ca83f168ca0ec22103a9506e0cc88b8a827021c1fd54118a2a4f66201854c9eeb01c49ec80749ecb3b240e28f7507463d92764cec907463b7aa01c62d05753e160e28f84a54b36246d982631bad2d062a8926911f62d0426684cb099e123c246890906b223c440f8279282223a4a01923b008a088c0d78329053605a484888e50bd621f42ea80c701be36225a0d26906b6135c1bb84d9121206c44549417168215eca094b4186b6136440f84d712120a441bb835d24d223ec259855905264f2406e80f7061209dc2f7941b0fd200cc08386d50f624a94937890b0b9e2d02a0dc087017602dc1979419a66609329e4d3c904f1505e0d888a9103e242447d88e50bd603642ea80c726fe50566d081a31c15504e26c881f09ae242447f92030c1623a42fa80e31d0150461f983eb066649a48d488fb0ac205d484d84cd099e123c24688f11212207c13c88e9280648ec02291eb0446021c1e485cb10fa23d448380df067e15f47325403836222a42c18039277b2fb461e826518192c9e0b58aeb164e067c57453bb851e15fc30b53b985121aaa9d6c21301394ea614e811e88bb117476653a78a520d729cfc35d253614a4199538982b603da9c3c13305ae0aea9c0c10b01ed401e803823d1dbd4dfe9bf8bcf17ba08fc5d1537fa6fe304c1208ba6a6ff08f411d8bb0a6ef30ec5eb823d18194d66297834b082e2cfa34fc69f03754d0601281e901054cd699a933d91261e644c75335a66a20940da87991211)))) (q (q (ReplayFast.packedGroup 6 0x53665f0817d11d2535e11594d597c6066c6064be1979a2f845e754d3884e0e14a448332a99b22b40be88e0957b1c7c3108331157a108c19980bb02c65332a68c26304ca362aa67c8b500722572a66c71f157a108c1948331267f291c05d4d85818235e42b68d849d2f2ad41994e618a4e04ca58ac83910560d7407c883f070a20cc1a98edb1c46099c7584abd8e3e187431085cf05460a7c14c82a504fa0cb41948abd06960d6450685ed162a532c07c933f1056209c4198837107620fc41c833f06a63a5c73082631f19532e29984a6a67f0d641a580f9267e5024a5dcba1127d5026a6194c90072502299fc359069632d45d094bb297205dc03394c1298e4cfca64c8b501c6233299fc03902fa4cfaa63c8f906a623fa5d0c95d117a268c4cf80e30f9e031c5d09472962b0d641a580f5095a2c540bb806721d252f45498cb5298222f44cf94c591e2031c0be9472a98353141a988c5298223e2a62c8cd11fe530601c817d17692a4e25694bd29862a4aa5ed4c512d2037c44d50e981ea0d641a5882b106620dc41d883f1072205c19f835301ce398258ac35901ea12b409990e9162a18fc15d50e986b203d4256834b29822a4ca618a37298a52f487454c581c2038c44354c39cc239ac1b38bbe952712b454988bd13461f3c7118199177d53061ac84ad069632d4a5c9277297651cc54988bd13461f3c5d0c199174152fe1158d7ca97752f41a988c5136a52ec4e354bd919a27644dd94bb80720cfc34e54b990be21ac1a98862a4ef031c0608866a1d30d2c42f942f10ce51f46ed4b159056209c41b883b107e205c44988130a0a51f417a80e705864a1255ec71f0c420cc41948427066602ec1c2835d156b14cc523c1f7012526464a888850dde24f2398c97312ae211c4fd88a3132221cc28182f501be0b0c06092848e3f187431085cf05460a7c14c82a504fa0cb4198802f0086012421383330a221cc42ee871f162a0df419e834708b6119ca5980f921d22ad452389f1108e236c07184bb0f9e041c0c386cd1266433484c808500f2228c17a8158948f0124021832d06620b2c55e9277106e20e42858403296e291c32b83b10ea61f1a523c58b0b1a164c83c81d7148d52de02c81d502ee207c0318812957b0cb419889c91376142c2018abd0cae1f1c3a983b100b207540bb88ff00c621aa55ec32d0662162c2c6859320f2075c55e527782e200bc13e832d0662038c25d87cf020e1b3c36887c124ee142c28788c110c2061c0bb891b0142426293bc68b0efa195c2c5907924ee26d420389bea4ef100c20689cc956b20ac4b0897312d2258c0b8850b08061a2c16584bb0e6a1f0432b858b0b1a164c83c81d7156943a62b0832d065214a429b853524ed2c560248043084e0ccc196833106525224874846b01aa158458a8527296b14cc29892778c8642b258ac35d07e64bbc858806915b91c7e0248043084e0ccc017827d1272209c4588957162a0df48b1890f030e49dc1ae894d0a6a1c7c4ac5277921e255c2b0852f0a4e14c44a3864312a225642db862f1ea5458e1988b29865207da58ac68b104e05c449c8511005e0d1c1b9845b128652cc28580f9129a038c25d81070da21f3c3be8187080610344878947245a254a3e7ce331c8211e471b47ad86660df4a44846a8e63188415282a30092010c2138333005e18742e7829f053209f41968331065217b4a4580d90f9e0d3c93b80a121321cc43d68b15165224e448788b1030e458c7944b29808600bca5a882b165222d2a5ace97268e031c6f382651b954d1e40d818710453a5e7498da704763c423d6c0590b9e04e4284807503ae196415d8b2101920b240a187ad0dba20ac449907114512c86413934712792c5602480430b9e2c5449c890f104e22c442c818700ce4e0c47281b5127a0aec09490770c7a03d4442907912b2037c4a985af1c792c56021802f1d2e22d440d88ad109e05c426080c705e6019c08488a90d9e1b5416382010e360c941228b1504ca2c8274bcb291056204c411818700ce207c0be8d8f088e3a5a594c1710982031c08486cf0daa1c6c59482c725c24e840c38da5046e363a594c24702fa4b841018b29274323a4033885aa5c3238403388549653061c17993a08e63016406c8043005e259c4a488c9107626dc49081710406061c17992e110ce019c47d817d058e2ca439852e1859203042868143162a416c9705277854a0a8c0248043084e188414c829f0c3a1f3c1a7837d01b20ccc2f6832d066243e40bb83f328c91f3e06c80490086109c199948b005e173c13e832d06621f3c87c81d502ee49dc19e8373296a52cc07c94b713b2259c4a488fb1076219c07180c102fa35daa5bc0f9296e1a7442d885310b221ac0be947d01c635daa5bc827103e20fca3e817d1b46444c6cc52778ac20df40ba83c88f9f17b40248043084e0ccc01785cf04fa0cb4194805900d601a40509099296e49dc2cd865905761f3c464881b116222a442782c70f591f3ea5d87cf10aa216c429885910de204c42e820702fa51f4a5c47cf8a122ab43d687ce955b0b0c16682c9155952ee4908967129223ec4ef883b10ce260c10380c102fa52e63478171048552de06c948b009200bc19e8373296a52cc07c94b71242259c4a4883b13b2219c0c380c1297152de07c94b710aa216c42c886b1026) (q (ReplayFast.packedGroup 6 0xca41cd807303ae0ec42ee86591bfe232415d88d50982141445c868f04263a6a1d8c58b073615842d183b111b51a5e3d6842d0dde1c7c31085cf0ac20a7c14c827d065a0cc419480330fe21fbc3fe869700b232443fd80730806075c2c591570bba203c2d183b18596142c2128657070e1f1c19e87530761455e3f781710bda200432c8dff0982141415d88090fe61a3c1088e9b85d6455a648c7fd0fe20cb41988329083e0ccc1c38385078a0d7483c81d71d2e14cc40487e921321f843478211058e1fac5d3c0810d951a5e3f781d50fd205f49a1822b0fe60aec9ab8ba70ff6107c34b93eb07952e9e3f4839b20ee41e440485911dda067c74d47ad885a1bbc38f861d0c421584151829f05320a9413e832d06620ca40db80bf01b2035422f84670bba0e1c1c08553083e109494d92dd072a168c06e80f503ae040403986cd02561dcc09486470d061eb43b88beb19122e9c4b18947045625fa644c8f51912270a5d3c38b174d2fae4b58951045626225d3cc91185a2e960cd8bd48f5b231446d88c111a222e4398c38b258506de38f861d0c420a8c14f829904fa0cb41988329036e177439888b511622324a5a80c7174d1cc63b88731296a2fac4b380c7175a066c5d147318ee224e43f78947298a2524204820f17ea2e9426082670186041c42c86d302ee1abc96041b78b9e15842f6873108b61eb420f8425072a168c0eb807302ee535c3b881b7298a250c5f4918317dd06dea5a89610fe225cc42d896d284e03042c681b6a9af15842d188b111b6230446a88a9109e16347b294ea8e631cc445a88b1277a52d42b68be2a96b2fac13294e117bd2fae5e5823b17491cc623587710e620e14a6b855317ea2f9c5e58ba517d6129c11d847912991cc62b0835d22a244b4a5a8332885b1bbc38f861d05460a7c14c8359085a0d3423394e912ba22f44c88731277a535c0cd8bcea9d353a401c94ed806a1f92a74c3590e62535c60a85751815535ea6294d729c208ec45a819b1759535e2bc8bd2a98b24e445893bd04ca066c5ef473186b22fd42ba8be6885b0d64377871f0c3a0a8c14f82990e6210b4a6b94c5116a1f9401a9345277a539411d94e11749539660483611815538611d82651765535e49c88b113222c849a294d329c22fb2a69c19b17ca0d845f354c593222c849a2823b175a53060cd8ba4a68b2f4c9a28bd0885b1c7c151829f0532257445e893f132210b44bb822b0ee353545e7442d853e24fc15188bd0e3e1884196833106520aec21685dd0cb2267c0eb94c4885b18b449f85cf0bda26bc23582cb085a13dc4d385010ee21392398c35902e21bbc38f861d0c42173c151829f05320a9413e832d06620ca405f80d901aa117c2ee93f529a62644a60895d127e266c4d787f70d161024107824312ee051409481d501ea12b43984243a9ae090aa60c33301aa0d64a608561028a0754a6f94e389e2191aa60c0d506b20aec0a29357025204b431681d5079203d454994e3095a52f4a6054d382e222d445888c5117a236c3f284c5080a1a2c165803502121b3c368871b0efa28a428088b9284704b446853f581b2117c06a80bf06b2173c2008553094e03e4398814503a93ebe46288bd06a623324c8c03300721fda398c3590e623ebc49f8cb513213ebe1ac8abd12ba23c44d187f702fa038c0198bb4957b131401c81090d9e1c6c4c894c702fa0b1c123499180722f4c5f3819b0dad1cc61ac8fae8ddf1c7c30e86210ac20a8c14f8299054a0cb419883290dde036406a845f08ce17749fa835913221cc42a984290846129c2d180f903ae2af47d7c8b1117a5324a6094c2957b0d642b085a303ae537c7d78abd12c22574474896d299e1644a114faf86b224fc4728943196a254c01c859118452af61ac85611f5e191c56e812915793ebe1ac8add02562af605a94bd152601e4a6088f1135e223416382090d161b2a4c8c0d51056206c41989910e63051405e46ef8e3e1874310856105460a7c14c82a5065a0ca455e94d306b245a437788331056209c40d87310bba26441998b210456224c15d919509d63616298864296433adc7c894d49323211c2b084290846210c41b85a30b1a16048108faf04ca3d12398d4d31066522c41d83330852108c42188370b020cfc7918c1b03323b1a377c6210e3e2af4a6983590c3a173c151829f05320a9413e832d06620ca4a7281bf03ae0754033805900d653a415d86ef0bba522c21c84af01ba1cc493b8991020a1b3c82d871b027621749d082bf145104ee164813a93231304262899e8e6322c449f8859129200e459046ef8b16534c8b483590b9e15842f685a308520e0c19980790dde44b429680f9297a1cc46c2893f196a5022398c35910be52e4a0446ef887a14cc39889910dde53ae06081b68ddf217443686ef109553a62b0865929cf4b542d154e5957a188438f94d322d20d6430e856105460a7c14c832d0652537c8ca84f7234e17748b88642a9c705c44a3893f080a13144a889570d1615344a154df8576537c49c88b1127a24fc01c8be129aa2fdc0cd94e184ca30f25fbd383055e2fdaa6fd4d9116a22f445c822b29bb3e446048c0b06c230327c8cf911f1b0d941b38f8c9d6f2f3c75883651d6d5366a6c88ed12b625dc0be8039179e536e5ef826517955366a6c94cf007208ac478817d2685) (ReplayFast.packedGroup 6 0x206c1f986f3066614a429b852f11a210f407a8879297a23342fd8e511cbe39f4a57842f1172232415d85dd0c851bce20e84190daf1f942a1c03511790fce15182a5048e206c0db81a10e3e187431082990a860ccc200841d07e6106426288bc8a87206c45a85370a5e03d4a5e88cd0bf62f221f9c24705461f9414f88b1054a206c0d0871f0ac209f419683310836105c46a8213070e075c0ea85a300b2177486d80c711910e1e46088d50fca158403988a90b4e01842c88b84848f06dc33481a10e3e187431085cf0ac20a8c14f8299054a09f419683310652150c1f984010aa6107420c841b082e0e1c4c882470dae1c6c07a8ba70de6036406a85dd0b46075c09581290c8653625d3c9910ee21fc44ae896d041e13142c08bd702fa08ec47490db00b2075236bc77101ba2c54257895d12da0d442c086d70a7f08ec5eb4247883a10644c88771082e0d2c20d8553253603e429f871b047608dca5e816901162c544b4896d122612ec2d78246962b099c1318bf487e70ccc29b852f01ea0fcc4158817107e2bb60738abc87e70ccc2978537297a2af438d8033299e1fc41c283f301751c6e38d8bc2957b1c0c9de871b976a066c5db47038762151470e8657834638e22a2c1990881150e49c88270a860ccc29b852f01ea28dc4a685fb1c8238bca408bc88a87107420c841b132224fc2a18952836f068438f861d0c420a8c14c82a5065206dc2a2833314ce14a429b852f109225d407a843d297a27cc32b83850f9e26cc01c877104ca2f2232bc537114e0cc419483f303ee02ec49b8811030e01ec0198b8c8a8b0ca414c82a30c3a1c7c0d081b70aa6107420c841b070e264434389b3140a25d42a1c581277914fe5ef8bcb268a09944ae43878342105c20e8401054a195c41b42479322042436786d30e361e5c123838712ba40c44b6438793224ef4a69819b0fee245c57682f30e0506de92488de83431c7c30e86210b9e0a8c14f8299054a09f419483870a2214f429f8333034206dc45888c50a42146c28a88df119a234434192590c7618b445c85ed11b60afc21b921d0ca6129c06e87c522a21b4423580bf020906de31083870a220ccc2a285430a7a18742e7829f053209f419481b71272251c290851b0a2a25644a689510d06496431d862d127a17b44ab82eb058a10dc32984a70f960d648948427041e1fba0dbc32904fa0a9414c829f0546173c30e871f070e0684310851106662e9c55e8521036d2af63b8896304561bcc4bf80d5025a04a44e58519112906de38f8299054618741c386210a220ccc194827d054a0a7c2e781a1174e1dc42a0853f0ac20cb41988515157a109c20f8b15036e0e5410780bf21b6042402c86d303aa1abc04e807907b601fc84c94cd17a92af61c385150a360a64151861d0c421444199832904fa0a9414f85cf0e3e06845d3832d06620d6455e8c910de6036423393f4992325ac4ba89690d06129c31d84370bd92af61ac871f05320a8c30e83870c421444199832904fa0a9414f85cf03422e9c3b8842908460d2c55e86f312ba25b49a28581269d2af631083870a220ccc211842906b20ca413e82a505320a7c15185cf0c3a1c7c0d085410ac20cb419880bf01b2177422f85a3094e075c55e89a2974f00e401983b10dde148428a8b15084e533c4d989a7045649644bb4b158fe22044403822b24b21fca377c99b084e1ff2220c19f04ca3bc21d8d3430332068c78b41a18a8a150c29e85111056209c40d88390a42145442488410d06496431d862d1126211c11582eb057e1dc432993430f96068489443878e3e187431082a3053e0a64152832d06621bbc1d8882b104e206c3ed88390812195c41b8441103e075c0ea806d078a0f0c06a83870de61a5e01b883288830a941d886ef10721f6c2048657106e0a8c40d829f104e0a64415871f0c3a18840be84410bda41ac1ac8833006e536c75b444185460a941d8881b053e209c0be81bf0dde20e43ed84090cae20dc14c882b0e3e1874310827d065a0cc419485dd01b220ec34b806f174e1104379d4b50ee1110641d82c702fa083c41c8409105600dc9a188330456107c4498333162a0aec096863d0252522c74b88411092205c27e86f300fa11046804ba797461eb66c7819f1b351a5e0bb881328fa017462d4657854a1f6c151881b053e209c14c882b0e3e173c13e832d06620ca41cd86570bba036441d94b70d2e207c039817d02ee51f462d469783ae37fc2c5865910860aec449822b05d60afc3b884f303464d0a32bc7db041e05cc13e832d0662211c34582cb0a1610b440f81d703aa162c02c86570f8e1f2c357912901360bcc03c9099104510b61cd8561037e05f4030859300e616a464043b18dde1c7c30e86210b9e0a8c14f8299054a09f41968331085a1a5c45a88b1118a1f9420487ad03aa22a4163820b174e23040308c910bba236c1d88593192a32a41328ccc992322c406c88c902ee13040638505109e2bd48464ba7883e0ccc1c38385068e0d7446491b70a6614c426088d110f2237c27e86f28f5b0a8c34b88c50dde1f94204829f11620a6445a842d0e3e1884196833106521eb4460841f06660e1c1c283c506ba41e40eb8e970a662354454909910f21a3c10682c7174e22b23d6c05905461f9414f88b1053222d40b8871f0c42173c13e832d0662))) (q (ReplayFast.packedGroup 6 0x160449f4fb197da458c75dc187121d2f563b8823926fe098c06c871b08d2127407c4ab5904e210c419858126ed1a5e4c886970fb5151612381a105460a7c14c82a50c3e133426b84d3160203e4024834d08722af40ce83b10a8a03fc523c2672115067658a87708323091c14c82a5033a291c0c88ab50ee22f54199861f099a2c5407c871a97ab291c1238ab50ee206440ce81a1053e0a641528551222a41ac38d835904c608e45f38827196a037c2998884956b06440ce824703420a8c14f8299054a0cc4021804909ae489c19985cb222a0cb41988329156a07dc05c8bd5104e251c4a9890f0b62061c71e80df01c62214299894c97ab07dc75d8bd51f62061c9c181ef1a1608f468c4fb18ac224b4a66891d0b5a075c03589370b4619e43314bd5a7a2061c83c892d0b5a2f5449b4ebb982a3a7475d82631c5530560d5819b204608f47d841ab83563d3a0c8c19d03420a7c14c8331065224e44b1819122ce25b40fb89130b623d3c74e81ab847a3c620c8c2a5053220ac4b1829f148e067412381a1054609f4196833106523054021804909ae489c199916712da07dc48981ab03362ad42d881911d4d2ad6198832903ee2ad404985390c19459e19885ca982b0a6414f8939148e06842b693768f3b30548b38bc88dff08441048906835724e44b68913042203ac3cd879d0dc21bfc0d5817d11d2075403580592742258416480c10a1a050a8e9c91d139a16bc4eb51c39a6608aca3051838ac20e644e58beb1a65455e0408a86a22b03d429980f8982b2c541358c14a0f3258c0c3891c97434d1c4154a47833a091c0d082a5005e2e841998a4720f21f6c01b906b1065436e0fb8090a0f306745d08333148e00bc12381a1132241ae3118eb7870a38e624f835c974338e4017824703420a8c14f8299054a187c26684d709a62c041ae80f9069a10e42a28039174115161d8882b107615147934a478662067401780bb02c60cc41948a469c7300bc0ce824703420a7c1528331104e51fc01c87ef127e02ec26b8e3906651e463c88158956b0cc41948ab49c73135c311939d0709067671c82a5054639cc2ac82470342158414f819d128e41ac1ac893f1d6e10a42118953072a0d2c4a1858118363084616833f196a0e2c4a491c312a13ade152829f054639cc0ce82991272091c19883291d6d41ae152829f054639cc0ce82991272091c1988329084e3ade0fb8e978fde251c4878091030e01fc5c64e738086109c0244e39854a0a641518247178e0cc419481f70e3e363471c8e551cca208c41985b1006e210c21487da9ccb00e44c88917085216c44d44e55907200e44cd4e39a706363421380911c4a07bc97d4e25904600cc3f54d8d9e8e068c74e4bf380fe2a1a5e3c82b299e00cc21387f08e3f4d1c0c380390066245c21387ea833b091c0d08299054a0cc4194819d01f207dc38f823926ee1dc438d819b04c62f340f58912833b2f1c5f98331065206740fb893697e7154c19492c497bb25b45a687f0978f068411c8553048e0ca40c392c5053206744ba4239978e2f8a0cec1a126fe02fc1238299054a09f4198832926ee1dc45e3819b033a2ba45ee8bcd04721c7c0fb81eb1046244c13191150da204025e3cbf3047a2f2a38fcbdb1c723042123c2470342188c38f829f054622c40d08299054a133426b8049178d30ce2ac8622848f1c7c14f82a311620a9440d81a1053209f419683310c3e30cc123841d0832106c20b840100861f9445e88d5070e4dfc262821303aa02fc02c90da9867187c15182a5065a0ca46198e650092109c1998bd50c3e30cc15282a31cca01242138333118a0a7c458881b053222d40d0856111be183424f84a30a66149c1be88790732234406f8e2507162304a58834711b6190c06c88c90c5e031c6c64e259ce6389411e8e549ccb30cc30f871f053e0a8c45881a105320a94198937f178e036406a85ff1cca0ccc05e849f092a01a41c2834b08d1399646f9377118a10a4211842711aa0d2c1ac88bd0b5a4d14a728e39847a3102619c2a3118a187c38f829f116206842b08299054a0cc4194804326fe4ddc06c8bc70bfe3a5c648853306661084212839511820d2c1ac88bd08d24d14a728437047a23441c58c3299231f9402188c5103622d407a8879011e037c03e8b88978f206c07c94c9176b2ed45dd823d178d1c7e15182a5103605c414f88b1053222d40d0827d065a0cc4194871f19221bcc4628e390bde3994213841f084a1f9446088d504261a3c74b85ff119a532425d8e9b117208ac17582bf257d3a6e15d86410c5a50444684e9791aa1f9446288df0b5a07dc456809100fe4c4c6834e6590361bcc462855302e222d41ac88bd098a00d43f2842908462354460834b0d1e3e4411588b9057618b4a0888d10c8204bc27b860d01ea12a271cc71f0342188a6cdc2651a03394c23c8e5699231c7c0d08623054a0a6415181a1053e22c438f8247066600bc40d832d06620ca4648849f0a660e1445e8035267e1f92648c3330c1a2f5633c852b0a7242b2123c33314ce474c123471f805e0a8c152881b0532133426b84d301f2532445e835b069a50241f9c36306ca3992123c81b116a0ccc53385370a5e237c07a94bd119a17ec0dbce5f1c5e08f474441a18ac20a8c14c82a5065a0ca4310861d034206dc3348247116a) (q (ReplayFast.packedGroup 6 0x2cce59780c712b217eca004b2fa9a235f2574c2791366267c49f895d1066268c06380e30bf6362a025c2790ac217142cd8659072a13ec02589a71332267c4ae899b1066268c1c5842f01c639c2025c5610b8a166c1ca835b069a012c41d883f108220dc41c838b067e0d4c7e2404b84f20d6c6ff865f0cb2172c1958227044a012ca6f4acb880a1a24290954e953f293c9a2836706c63b4a54ec4c1211d29a61018033232d293e5e88ec7033e3a4a515c17d1746293c53480c71455293e0648a4e948b2eb4a608ba294872df45c1819b16fd286620585052109285634482fb21b928460b98171142a284450c817d16662ba41b2835b165d29060308505081641543c48a450ea21a2428e873494432a745218a9f2a9a288251fc68920f928f60b88a3f148228f4521833f06a62d7a564c4bd098a2902560c5dd25f11d4e15181ae839f05cc282840f00c2553c3a984b515960b1c0e7475380c2103c0b9877f0f0a1abc3a9952d01360ebc560807900fe0e240fe8ac8aa9f141425e877f0ea61e22aa6c06120a94d961b08bbca04707ac0f88ce49ef33da46c68bf09ed306640cd8c38954b34cc7c883b1154938268118e0908924042620cc1f175e113c62046f98df23da47bc52af8cb217126efcdcf1bae11146e54d99867e372c6f28ddf047a4aba65ecec51ba2066c7934cab9b32380c11e8dce98eb05f49bf8c7f033e31d264fc17d1d8932166429365195531f664f8cbd038e31f22ccc5650b321712228c40b067e031c22851f58d120bc48fa92b4a6f7102c58b87890a0a4deaaa5c63f0cc9177e14f85df049d552617e86729f273e4c8715547872a13b45d351cd8aa6156425447a388420cca2ecc2410bb2066c8e687a2aa8b15e49c14bfd97fa0cf45e69383180206c41c0819b2a870d8445e54058b0a5012aa0c60b0c120c14787553f828a03528f3c20b23cd54f696c9218a5a71304969553b8832109c047553987d20e52a9bc48b022603e2988c4eb186543d626a833294f3107498846238b06130c9d68a7921e909ee311830d0261000600082af04f54ec60068017276154d61c180bb2a67108c2d350838ab2420aa98c23b1f56111c7ca5217857e08ac90b8725056554be79381991d8954b610482c70649474604d91d1268554ae26c84d50ab20d341e455298506038c08255278a120174166908caa4b082c28791e6a61f0c048d0521985a64c3a843c68b0806421a36dc0c10592486436d813eaa4718ec30355218a52105c199551f89ae189aa8ec52f167d1ef626987bca7470c9c19781f4a2bf014c9d146218c4211948af522388b2488aa8dc13702660b5c0bb5519a4d20d32988c0892621545e11e8011038a43caa8ac29304ee0c9c1275513844602d2a88c19104e2182aa87c0490086109c1be5325a64a0362a86c3ab039a0612a85c1331a7e04d2a84c32f0662093aa83d2f10c1543061b381a32181541622f91a6aa07133c06b550186ba4a6c53354ff836a3a9299fc51d267d28ee28e8a3a8f171e2c177851f01c21b348668154a9fb03b40b454fb844a0a5412951ff818614248ff813ea3cf43fc02e91e6a3331a2c177919884df0a040c3826ea9f3104c96154f7807a0492a7ac40506451afe0b8850901861afaa79c08724d906a62bf81a927754d862ad80370b024d829e7c525010216dc9e754f1854206b23c8c0eb01020be43c8475f880e1d7aa77c0c30a1204f2a75c2f50a460562a74c0350506131408354e186b60ff2523d4d1148e35e2a6dc30f0d0553662d192970b4d535e2658332a98b0bfc8d054b785b2094aa58c33b0672529e29584faa9031a3c3458a02a8c3017c0608b7aa81349d48788c9ca7eb117c21c440d8d1216bc206909e96eb05bc2878b750f0d4f461128f9aa10b12f419f9084a17715f485d92e6a75b0a2c30c539d886e28329b4c05f21194d3e2a786e3027d4d1e2ee862aa6870bbc0ab533f8be219ca989c5dd0c4d4b0e03d820501394b0606f8283020d12fe25f94a6a50b05b4204807d25094afe217851325794a1629190cea4f708cc307843f0baa17a419f80c91bc949c615284db20c542ae938874106d134fe181816899b3336469f84470872352a18bc317062a49ea550c423215501de16b807694fb0d2c02383bb231a2dba53bc4db054a189a51dc5fb0ce528ce5198a771486039c51d4a7781be03845504a3394fa28cc0718a76a49310342de43238a360c8a913c5ff228d3dbe28f80e7250928be1828a2e9d471a3c17885ad0c62148483e4c9d882a4eb263dcc7b244e3dbc0e68c9c98f73b5463d81c91d45489e0e381c5196d423e1449368a117133c199506b882e423a82ac0c71a613ec607081069a63104c14491da8b570e6c2c9833f0b560d24657470b819e049a0e7c17d0e5e1c2c0e74c33892a10f25eac417212d2ed60f881eb1a61188e169830104a5091e1eb81eb20a90686006801316f9064614c81a10322091c2a885350a5e18343114a378bf624922a2c23d129908e62a2879d047228dc5db4545905624e4a5e8bb4848f06441518299054a15144158ba7299e091a5d3c4d708320cca123c29f0532151449c82a51056064412381a1054609f4196833100924dfc58083330802107420d8ba68a8b064412381a105460a7c14c82a50a8a0ccc20e84190836105c6198e7306961a5c5ea89531f62) (ReplayFast.packedGroup 6 0x20b63fa804690530cd419b94dc9043073c19b833505460df42cc894112f2114445f85cb0442086c11388f31232011c0be81b529fe3a3c0cf8bcc8feb089c96a4451844a1d4a151c1cf0b32133426984db09ae2c043fa82a3105211444d0883512f2031c4188835134a03e4473895e88a320a415187f50b32073c58084d709b6134c266855106760cd419c8745009220c443488e30b9a166c2ce8659105a13ec45d8aeb02fa208448088f708a22412471c86901f2088410d882d117605f4475882111c6240407180c7030e35e245dc0f9119e22ec40e88b7018e239e07194be90d30cd419b8a9f268a21a440e482d866a0cdc47e865f119520a615187f50e8a073c26d85991052135c4a084cd066a0cdc02488b300724d144168831899a420413c482d905222cc01c894f066a0cdc07c893b01c6534c5e142a38fea16640e78b0109ae136c26984cd06760cd4312919105460a642cd804901f220b44a0894f129620a44a2893b11660cfc071952f177920b60248335066e4dfc4738f9110d220b4115883091cf0cec19a89a1197a22fa434c335066e3e4401c88bb045622da3fac599039e2c0426b84db09a6133430d861f23221fd4412c59d0b36447c039932f25a91fd63fa91910aa22094331883d8c7604d2412c33b0672197427d81348feb46442cd855106760ce43fa866309f60b9409a4803809221a44d0883d1372252c46588030072518240ac23b048239723fac3390aa2493c25983370cba48e43a283f50b3a0124473858b06760cd42e58227265e4bac048911f01ba20543fa88250df2276c434883d1372252c28686da904b0b0441281b5115e215c4888923050e47fa473c33b066a23f447388ab11df54bc9bf4815902a2d5a3fac8ef12f225f44ca8981130a1fd40308aca96cf0cd419b8f79153d1d1611285ca8bbf1a2484f41cf839e166616f85de839f16640c8804b160218a49a3833301b2036c3a281cf0a662d9c30641cf83222c043149347039e18aa648c59b078d2f464cf865f11f5073e19980db0e8a0b9428885ef034e37fc2e585c5065607fc10d82270b16166c32c834f057604dc84b852706ba1834544827501ba2e8c0e788df118a21e451788ac974725644a38885167728bc48741cf808e0d742b0828716662a7c47889b3133e1fdc4cc89170d120bec0e74b33a99a05f443e890d11f228be17c93ce8e8b0b9433c852b0a7219fc856404b8b3206440d38dff00961d1451784cd09a6136c26b8827103e206c1ad834d1066012432f4a2f832218a49a3833314ce17fc300853906ba171407d859b24022a24874474583221d1431483330cf214ac29c867f0b960cbc85647458322069c6ff8551099a134c26b8ac1116223243a280c70c364204517827911725324a5f88b4958303f426b804909a60d34266835b013228564cf88fb1292197e0be8a9e813303f426b804909a60d34266835b0872064404c8625210209e42d98039297516ce13c8a450ee21c6c0638b151271026607e84d70092134c1a684cd0872180430d80f9197a2644793871b1272098c3b8404b8b3206440d3804b013203f432f85b309a6135c30d843906b60d34024874513224dfc4a4893f1d8a534c60d9367186926461a680392a5e267a3a2c34d087237fc45488b1119222f476286f9018e071c6cc8de10b3623022d9c04b0cbe183407e83330b9616cc97546c79322291232fc191099a18ac19985330a4e1714a02865f0d8e172a37ec0c10186252236bc0fd0dae3242363c32b215902662cc804b0d8e136c97892010666128c04c46c78b32012c0c881a71bfe209c40f881b02fa172c10d822700861b1c30180990c564dfc26b86968d8f010c40d8191249e18345d0861b17960ccc34b849f070909160c89115249e186c19941a7844a06ba04cc04b0c1a17bc0c8861b0bba0ccc288824501ba09cc58f8227043602643f7894d12922564413890f096a484c17d888524e64f3c37489470ede14a4241842f12a1026658f821b044a089c0ff80dd066614446ff8099121a237c49b881110920b1c0be828702e6484c04688a705f249cc03d90cd160a1cb204cc689163e089411381ff01ba0ccc2888dff013253344708925115a24843f58823058e12d414381732426049c440802f05fa0c9486e87450dfa12142bc81a681331a2458f8227065e07fc06e83330a2237fc17d86c72426049c017816b011a02641438ac116660b1c0be8a1522521bf43ec81a720ba07ac0f88cf8966721f493987e895830a1c34490cd0dda4ad43eb952d0ce6500c4764099844a089c19781ff11522b043f288790dd601ec357809900b201740bb884e963f173432f82529583089c11287e524e621e2363c3330b67057c07b4245a5d6172a025cdff03223fcc560921f0c52189434a8afd0aa212cc84085cf04f2012c9168ae9048a20fc413882b1092207c41185fb058e08042d986c716762d7411d8b1e848b09e41ad8dff02e209144b388fb13b225244f3892101c60b1c2fd82010f9e1b1c0f58e50848b05c413c835b1bfe2ccc4f988ff12d2253449282c70506031c1008a15148e41c41224b3382e209e46ff8b3301c623a4489893912ea0b1c10082fb0512031c344851d064a286436a8961153a166c8ad8225299d2cce0b882790f9e2ccc4748913127225d4163820105f60a2406386892505))))) (q (q (q (ReplayFast.packedGroup 6 0x1f043ab8651152a2a0454b8a1f00fe16dc19147ff896a05b428f80e706762b445518ad315862b5c5128ad906a616dc03d85810ebd0c8625a83210ff205b428f833b15a62b0c5178ad88ff3253c52a432186421fb417b8a3b0a3a12d43e887d30f821dbc2428651152a0d4c54b46518a0e19423f6ca9b0d62296a190c4b502da147c17a833b02aa25e486685091ede0c84399426f8fda147c3fc80e705ea055437486ed0e421f5c51d8aa904de2b123fcca630d622b523f6ca570d622a6219dc68b0a0e0cea3f3c55907911f761be841f21391cd6344869b8a4a286219dc7350f82194219cc173096e1f7219ac6590bca4fac14f869105b6161450d85a306761f9c19a83390d360cac182831103aa01b409847e7866a0ce42c286590c8a0ae434dc1d307910cee32c85850bca4fac14f869105b6286c2d1858b0b9e156420b84230786107c19d8645280a283c15c812d20ea2d1c94c80d7008e02fc938862911ba1ac406e85ef10ee213442b8a2f10c90cee2c285a3083e108c20b85590802520419d82db053e162c5a28a210ef22d1c129804703fe18a430088dd0fce4a6405f869b12ca247c46387ff139e1e4e140818726c11a6e316869b0c82202c3c98927124624ac3fc87ec9017278440589ed13ee1fe6283817326e11e4e2d885bd16ce1e4c46987c1259d1f9e4d289a1133a24643fc89ab0a3612d449a469b8d36233c46b88cb115e1f9c25b851b126b141c497c5b10b111a6e19a8337153e2d9c5758935124e248c3f6892f096e146c28385810d3524d62d8898d12de27844f682c505da0a042839129254523764d88a0313aa24d446e85b116cd288614f867b0c51286e2c286590442446412986450cf6172c2ac8628942700dc8f34a0f8b0a1964322812f2809276e10d917a93730bfc13a49958a4e0cca1bec4d706f926163068628930311f413589688f3f1e7c50d8a0f0102284a4bcca6f14e629645308a6505ee4f3a45dc1b3049900365e48e2f1d0239a400690c08d2341dc2c286590b4a10842f28691280a22ec199861b278922ee2a888ba8d23161483b86590b4a10842f293eb053e1a4432282d312f209324becf4329423ff24bcc4f1025a0ccc26d80d68d23161483b86590b4a10842f2852b0666186c34885ca92bf39b473a83d919e5253e5478a8d1522146c202868b16e9091e6d68dc11c0237b41238df6929700e44a2ca4f1836066c5f24941a5ae131c49dd0d50209244662581c91a09176e11e85db207d0ee61dc8b3709a20d3a482cc85047e08f462d49018c02495247bc34f0696106458940d1853a0342479d3791c6523ae2c0936291cf085c18381f691c7051403748c3894a182a45fc659079522de32c834b20ee44bc2d148b38332068c6d748ab9dd208fc75a486990d2362473384471cf521a64148d83089e398a428c1a31ba120d67168e21047e35da416c7d30ede1212414c449088a35fa410c08702d1207640e8abb058e2b3240ec2cf05962aba401c55123751f7620987348e8b0d4c03e8d5287c30d4c20283e08d3b0d4ca61461f87b24f8230ec451059203249dc8a508b3b104c15244518bae032435842a58a3a177a151c2a3054a141c2848a6c854b0a8c535850f15c90a8e282850b0a1a29c214cc40b081e289a0e7c2b70c89008622887f50546136c26b81cf0092166458084d300420ce419a8c910b3a01cc416911f1006208430e82990c360a942c591908c3b012419d8335116e20a43ee85cf1166230c762823b1b310a6614c86250b9e1f7445987e7103a2144144869c854b135c26984db160201cc88f8821100620b402484cd09660b6419d83350c36187c3318b170c7a183417f82530fba07fc45988c310d222aa151c02105b2073c19c8335192216642ce833b066e0df43a288fd06660a8c33185cf0fea011c0398835054a036488f8803104222dc30e91ac916f1f7445987e7116e2074428827f0d3b00d434e461d8666008416c82a30cc618740e78599066a0cec47e87f5066e0df42ce86650e8a011c15280d906723244039911f1006208425e88350b16180430182ff163e07fc91787dd1166230c4558a3d10d31f9c5208a208fbb0cd419b8a9f0fba534c60d47dd806e00e43ee42a5854a21a47f94835808e0b643318335067623f441a861d105a21a693881270946036c09480fb04e60aea416c073008e0cd419b882c906b01cc0238335067623f419b8ff3105b036488f882111ce23ac54f482181b2011c4a088f3117e1fe4515803310690a8e95782a28abf05cc3c242a3a2ce18aa010c2a306660a8c3a281cf066e0cd41be882d0546240431489050b9e073c19c833519220cec47e88f70e8a157c4108599066e20a443482550c02008448888e3268924462888335066e24442b58c1692230cd419b81a306ca232c45988c316be2d8411d8a188043306c7638f631f9e3f24005802100ae1a8c38a90891fb213c43244905854618ac480c29910d123f62ee846891ef0a8c3a28821039e0cdc19a837d0b32167447388eb0b96089c0238a9e8b3b08842ce85cc91d7239c475817d12960cfc4a248eb91fa0cfc47b48e791960cfc46148e3866a0cdc1b283671d8521a6151833311c604dc29c853310d1238e0e782a30666239ca5888e291cf157c45d864911c7149c434c60d10d122ee33c8869a2ce18a2418c1a329a5) (q (ReplayFast.packedGroup 6 0x27cc4538a0b0a3e05b44bc459d896e0d4c202859c92f31a2ca9089d709e204b4884833310ea26cc200850f096e0d4c2ced3dd0e650e7e30686070322158432282ff04ea037432185ef0c5a0e7c096896f0b3a25944868875242a282a4b7c891138a2596a5582fd2799253e88c8644926b16442c98a00925f374c6ce8eb91de910b6216891a8cbf23544d489070cbe254a495c41d008d249e8e98923a37e16dc2d88a048687272444a89d7096e0d0a46bcd5f1a3d10b6456890f11c21fac2168932917735b462983ab1a8d1e4e3f08811145e1bba3b4c095083a109c377888d136628bc48b459d90fa228c90a884a888709d48fe80f687c3237c4f3890d193e25621d4c4bd096e27621cfc2d5025a507c0e98f6086db142c2868872853317bc1b6835b069e10e4137862d0f260a6430085e52a46246214cc35b0ed222ec22189d9112e26dc14c89e7096e147caa483a906861f542e2841b073e1d5c1f089c688870cfc25e8443112226ec3fd89c502da167245dd01106c23f9a1d4c40b067e2764400889713be279c25b81730a3e552415287d507521e5c9664793a6a23f2a3b4c997133e1fdc44689a3136614140b9840f0a3e12d42ef436d86b609bc07d836d0c1a182c33c867b0c360ccc3c9876912ba22344d180e71cfe15b471e4793832203ec0d3841b008e49c445d4769885623743c994490ed11e4e1a7879311ae011451885ed123f18ec48cc63d026d237601781b124e21a5c379881a8f270d3c3c980bf2402011446bc1b1268a3de41c347938f26011406b8bae8f2706449388047035e085c3b4c08d0ecf4e5c0fe4589938623d4a92886086db173c3c981b1005e01141508ff3034e06bc2f5910703fe087405f80cd0b120db44db88f50ff62184209850923cd0db6205836d11f62004433850d23cd0db6205833f0a0a12f422a87690ece42f43a1836d11ae027ca13806110a5235e404857d1019233e347868d13fd16264cb88f1133e1fdc446885f134626a4284851f096a16442c4479381f60d6c02387931fe617ac883829d017e03348318f750966076446788d711ba25744468aed134523761a788d3285e1434205833f11f6284c40048d781f622444dd8aed12c1234e54f88d30346066479148d3918e306a467c8bd1182232443c87e5119a236442788a90816147c34695268f27011c07d834f0f2622f446088c90fca28cc40d833f006a2ef23c9c0fb0f25232e2b083fd251207f245dc04701f643a445d86d6853f0c3c180864484df1a4413793eb05b619642f2829f1435231ea699344917752f43b248b38a461e4243bc531278521962d8807f2812215e68b81991a0d21362d8807f19b91fe60c385b11a2d1eb620b952114ce50122c2c16d02e628722b2c2ff04ed09be32c85850b464fac2f2829f04de18a47f991c50aca4d5c3d647ed8622024a3eecb8d1732066c5c545658cb209bc8e293eb0bca3fcc14f86290b0a168c2b2864707261eb69f5869105b619642f2829f11761f9c03680d7049915962b286590bca4fac14f826f0c5215449e147938d2e1d940ce94bd10551d9634b871a8acb4fac32c85e5053e16142d1826f0c52471419dd4050cb2161432293eb0d220b6c2f2829f09f2446445d81d10fcd09be9f586590bca0a7c34885850b46186c19d826f05b6094c33d82b90c890d5e109879286770ed419984ed0cf25012137c6590bca186c2c285a304de0efc199867909e2501219acb8d17e20f7c5f34321948a22cc3d6426f8d22085410f821d03a219642f2861b0b0a168c19a93eb05b60a7c2c585cf0c5a09bc32386450a5654842ff8601079244242b2824d06ae100405f8091008e0c8419d89eb124a268c4e48805119a16c42c0807f1acd0cee048829f067603e438994430ca21ac44f289d31266203c50084b50a12146c497465190de52e442f885510c616c42c08fec867749c49368817111a2254a5e869c8643053c0b68651026203ec28f87130ff21ffc19089c70d3a267a190c4b5067509be3488215043e08740e886590bca186c2f785850b460cd49f582db053e162c2e7826f0642053c2b2824d017e0f248d38553082e107c1ac86510c0612a45a280dd01ea1c4c3f64651829e02344f589251346272440288cd0b621604229c07b1acd0c8613786590b0a168c34881d1066a4fac16d86590bca0a7c2c2858b0b9e159412680bf0792469c20f84530d620c842ff889b025221aa190c6590b16173ca028a0f025a0c82229c65913e2228c5a28a0e84df1a4410f821d042a19642f2861b0b0a168c19a93eb05b60a7c2c585cf0c5a11cc12680bf04de190433c86010aca540419987dd0802105c023884d08a627944e98933101e27ec50084b50a3613f449744538d62215c25a85070ca21f143e387650f2e114c21789f5134e156c4684857912e04a4433484d88e6053c0b6851f026603ec38987f90d161ffc42682f502aa1b9c3e092cf0ca22772426c96b12ce202e27e93708fff053c23994bd01ce20aa3fcc9af13a625cc073869c84df4fac34882db0cb2179414f824d017e087c10e821503fe186c19a85850bde168c2c585cf0c5a501450784f1025a0ccca909109080209bc975856501ba0c843f6c3230d62274c5058a2f12650c8e43a8855145e218a190c8a30d62212a137c26f096a0c843ff87ed0ff20bdc51d87d10faa) (ReplayFast.packedGroup 6 0x3da221c4d30bba1a242cc88850c5a18fc294952124a62e9c199889106960bc415f841b083a2934339889f0fc202fc3e887d9042605cc82d912922020a2442580cf102d0a1e18c83430c0e064430685ef0c5a0a1c183827501ba03dc26d89b1088625e44b289e692f325e407b49b1860e09d406e85610c5a100419985290c920b64441923912ca281420a8810888718343038191050e0c1c13a80dd02da0d0c2f785610c5a110c32482d9247225944f989fd140a25be25a84fd0d1e4afa221c6070c1a0644143830704ea03dc26d80dd295605b418c83430bde18b431f85292a420ccc20d896512de27cc4c98a050a0a12d4177868f23a90a661f481f8850f181c1a181910c1a0a1c193865b08850a1ea5583190686181c0c8860d0bde18b414382990c7e0bfc13a82530266037407b81ff139e25944fe893711be0be4a7d822302aa281404688110dce1bac0fe807b082a1dd435783890136139c02c84fd2552279a14cc2870c0e0d0c18c94ab0ac219242948ba706b60a64199841d011a215e27c81fc8a8f12d41d489a2877314242828860853314a45d3835b0b32064430685610ab212cc26d84d30c362c041fa80f7004210e41a6866707264bac2c585a7035e075446f88bd1192230402c868926f50a1e18c83430c0e151c18c86070ac218340c8828701ba09d417f86490a522e9c1ad82e925d6064c1a194ab02da16642f7862d0772156420b841d0c564d1c1a580470cb20a644d881d70d12552432f87b70b5e26aa1dcc6070ac219242948ba706b6064ca55816d0b3217bc31683f50666490c1c984db09a6186c580834b009226c434495490f6e26ac10183b90df254bc79381eb18810ee64c192b512910a1e3038343063216640c8860d0bde158431689cf10ae01e4046841d0772186c0108333050e14a432443b98632273c303834310ae023420e8079032616640c8860d0bde18b433389d5050e4a542948ba707ea0ccc92183b909b6134c58080f7009221a438d899f007220ea143d4ab02da0bfc129821f12ca054c4ac8937140a2434376828705f21a3ca9649d5883a00824e7d4ab06320d0c30381910c1a17bc2b0862d06a20d6c26b8ba7291214a432482ff04ea04cc07b896513e624dc17c81550dd21dbc24284b513ce1774465c0cf08d9215e30383430632151c0c994ab02da16640c885ef0ac218b40fe8857072e232c31f95470ab21074023862b268e26c434482fd2a920a643eb87b70dda26ac93985af101126c61a589c51366279c4d2c33f11a5215ea55816d0632181c1a185990bde18b41c9813312ca256449b8a05050e0be434781550dda54b4486882d8b4201b40ec45478836008218cc607068616640c8860d0bde1584316835d0632192429d839905b20bfc13a80dd01ee136c199882d0126151c5d1816d295625944eb89371a660be40408155219a1bb442b88df050e26946ff890d16662c14a9649a5850e275c49b808105f2249c4d282371a0d215e17f825303fe5314a7d890d124e0b1c58789b11a0d151e049856105fe09d406e825307320d7444e889b114e225444285131102151c69982fb0b6e21e4a6294fb044621f444f87e1058e05cc03f8a7f046a341a416c883011e07e22a3c895114e10040ff809311020bec2db86730faa1abc3cb85470fc201fc42b809c8ed3066468b4547844e1da4818889e86330d7430383430b3218342f7862d0c7e0c64174832b060e024c41692531136229c44a8885110214742db89a110f2080c8fa8b6d16b2151c58649a1832206ba416c191035e52ac0b68599105a264c4eb895911be24dc101808113424ad4866934293432c1c2b98b0e905b05b434495490fae1edc376882d135602042db89a11a0e345c69c893d117208dc0ca89b1846a1cb24d5c90f115a26c41088209125a37fc47049a181024d0a416c97f128e231448e820325690c661a1863f0c0e16640c8860d0bde18b413a80dd105a0c640b694ab134226ac34482fd2a921f5c3db86ed02b201e40fc832317460b9412981ff136228bc4bf92b5118926c648a92b5115926ae2f7899313ae256443a88df05de0afc1728287134a37fc91c890d126e024c5998081036a33e24d2c9d702da2814a5690cd02b201e404081f9126d268618c83430c0e0644306862d134a264c4eb887505ca094ca7d821d042e249c4868937012602044d049a58c1a064413a80dd0bde259218cc607068616640c8860d0bde18b4929889b114e212c44a888505e21474172867304a61edc18c887929f6087410b822310fa024c49388810fc201fc4d0c1b51a550c660ff868905e24ad40b98b2706321f84113889e92f3136c0c89346905b0d0c31f8541827204c229ec1910c550e7e242876f0dd10d0e30381910c1a17bc2b0862d0c8a190c17f827501ba03dc26d839f2a4225e4096898d068614f42a089af13e2228c4e984b706a620b4aa4453d909621ac1a194b910be552425b882c868714f41a1454192f2158432186070c1a064432282ff04ea03dc26d839f2a4217bc316850f131a26841a1c5410a3a14841a189a29343181c2b086450c86183417f819104ea03dc26d839f2a422634287816f12f21a2406e85ef0c5a2674aa487d10f824b2493e499d913622542ce888c931b13c488449798ac2190c303860d0322191417f827501ee136c1cf80dd0bde))) (q (ReplayFast.packedGroup 6 0x4804883400988aa1584322864b0c92060c143863f0e2e005c77180cb045a1c3c3c08009201219648069517230e32fca478fd080133b8c0e3800921e5032e31f8287002e3cf477181830ac21924119823b047a37f480690b3273e15e47f04017850e060c2b0864908aa1c5c26f81432956015c004801701d204c40658715045a08cc07e82311b4644d477f85eb0af23b6c1ad8ba706b908c611985610c9203642bc8edb03730d6c26c939e81fb52ac2b0864909be015c065871504620bbc11682bf04661e3438386450c9605b43168235047608f407e81b9028a0e7413790b303b233349cf81c51fee24340168b2d12c90e760b68b7719a607148d8913d03be452499041b99c3209bc70940fd80ae071c2b681b90b2e16542b981df073a4162065d04b0d4610d42198029004a00b425a839f02a5005e143814308aa060c2b0864900121c5c26f86450c963a7c0988139002e32640a28db5047608b438a86c52096032c21a80fd01c203dc7204017aa2e3d541378f4d21ca0e948e5878c801313c4098876f0012368c0a28c870026001c3b140098012005c3b1cbdf0ec63b3a3b7c0110032002c00a876f028a2ecc3b18de68edf2e1c6588763869e0d341bd91088e2f10e480a463f8ac24e3a22ac2871e19060e0a194ab050e1584316818308aa191431f80fb12ea25a4aa487d70fb21edc3768f0d12b61c5c3ff80d112720afc17e868902da49fc03c876304fa0a8484c912903c226aa3b1d181019e04c238bd4af1ca118fe2b084550c92137c3228183087e050c143862d04f203748d280f7052e135413b931305d252ac0b6896502aa27cc49b899314121b9c37490cd0d1a12e439286ad0ede120c21987610e2e08b415f828b0e5a0ad430a81df047a3a7a22ac28708aa0e9e1d380fa88ab0aa40c18143295605b4143862d04f225d44b4868905fa55243eb87d90dda0c643ff80d1127249fc22a855f1e19176e06781328abf014ca05445580f24e0c74f8235046e0ae489481ff03c207d44894443846a08dc51f431984f225944ba418382860a1c12a82f501f6060c4f980e71c82095c22182a913e610fca558155232a1b9c3748e7d0f821ab422a85cf0abe177418c8a088abf15843168643141604b493e887488ab38bc2b08e89036e41342ed84df1f4d110e2b08645132608ac2218958830752ac31695490fa2416c0c18964863312e430a4183887e037c0738263107e3a7c068894d047608f411b8a471eaa117c23380cf26aa3ca443591c90a1a04fa0a1c2870c5a226c4538143112e060c13c888705ee17ec51d87d30da211542af8319102e52f425d82832a52041c7208e2f017e066411d8879110a0a6c1a1c2d304990c6614388a70286225c0c184550abe226c3168279110e0bdc51d87d90bf61a242b084d501a2221413f863f04c60c649c18e9f169e3cd411e8237273e0d0c8948643280a07fc0e082d922c918fe13c888704fe2c947208e2f046e44a472881df03820654440887d10f20a849874319913609e444385fb04c611ec74f8319047608f4523845f0685157e44d8279110e17ec72f94bd102e13541f68fa308f6465418c43ed9e3a4a6c1ae833301d20fb47d44455913618b44538287030609e444382f714761f642fd8143112e1a242b0864524a61154a5e881701a2221415f827f04562d7478e8f5f1d7e44a40ff81c1032a21f443c8dff29e200ec44f82130fc111569298279110e397c11588850887178c12880d30261060e0a18897114e1a2444d851d050e158431680dd234a03ec07b888104aa0a5c26a82fb0aca191432492532626137c45085f109724cfc3e987d90d5a1dbc24181831e3a3d7c0f58fbc830710cc3b08717045a0a2c15f8615254e08f48948e9f03be3aaa0a1c8a711360a1c2b0843f0872060c0a18649113a10bc18c8279074f44fc2b24319913603ec44385fb1f5a3d0c1318e7c8307229c44d82870ac218b432288a3030606442b280fb110e0bdc2fd8a3b0fa21f4c3e086d10632173c2eb878311090c662b28887114612d421f83430bda0b4c93e824d109602fc0669529102d060e451843f1136179445085d10be20c641a1818301f50d0e7df8f5504f23a241318886863303dc40b8279297a3a220a1c43f0872226c25a88a70d121474143862d0c7e494c1788319114217c499f87d10fa61f5c82d87630d5a1b4425f8885028603dc40b8279297a49bc1488e7d089204120a1c2df087e441c14e80bf019a093c42585cf0cb205bc16185090f0a050c22a840100b20e9c19e83cf11210c66453889b050e0c642fd888704f23fcc07b43198b32221431f9253050e0c6407d88870456397ca5e8ff3102d0c6631688a71136147431f925305e219cc3eb8599110a064425a8689050e09e413b80dd234a03dc193832b110229dc26d86590abe075c44a887d134216dc0da887916663a9a143c62d0bde183430381910686166418c82871136229c442851d0d12110c21c8897096a1ddc31f852924a62e9c178834d0ce61f4c3eb86d10abe136c30d8b0101ee205c7628f2725d62a740cc81af10f1157e294952106662244200841d0a0a157c3f04777896a229c28e85610c5a192444e82ff09fa10bc13a84e501ba4aec3bb4443850e229c44d851d06320d0c30381910c1a17bc2b085dd09a6110c324843d05fe11b413a8133019e) (q (ReplayFast.packedGroup 6 0x5644c38969045625342cc89f1113618b4104822d270508260ac8987038209b4004867b04ea182c4b4822b129a16644f885610c8e08d444d862d041208b612b813102da0b74126824f04a6034c2e781ff13b2141c8cc420989be38cc71e919509f238dc71a843500ae0f5c1c841c184da05644c3889b02da0024316827912d208244f781370c7627c4116860f04562534387813105ba1c4c126824f107e051406985cf0506276413794870a0e0764132919911fe070470e470fa7060994728460f8c5a056410489ef001204dc31d822d1cbe15dc718422d930e27c4162827912d2226c06f883f14ee136c90085cf017e183c11689d90bda141c518865321d621aa307c89b04f225a406f883f130e0c6e115894d146204c2104c26d02b2002418d82090c7604da104c60f04f225a44c389f10e1e25342f3822b0ba60822387c60f0d890c6e307826d02b2002409b863b0e1e1b144f8860f06362532387c27912d2261c115894d0d8b04c4218c2dd049a430c127426d913605644c382ef06520cc4196819113de09b441f8431129a0a4c14d8969297a182c46687030d8a0b0c160886b11fe0754033804315791c0e10181f712491b16346870321bd10c6136883f032227bc34683310652226c0ac898705de0afc2188279052a17bc46681f7124a080c853857f0b0627ac7cd89a2886308cc136883f032227bc0ac8987001225a4a5e822b026e18ec4f8831b8bce34d2136c19113de05644c38009052e0a744b4860b129a08ac09b863b13e2179c2e98e5d04133c6c1358fbe82b3002431e89f102b2082418d94bd107e10c40c8829d04d910c60ac80090c7a27c4104831b297a20fc2e78783129a174c97889ee841310c40ac889b00120c1432089e90a3218f44f885010c5a08244f7819104ea25a4a5e82f5107e1a8c4a682cb04fe0782351c2d30e2604ca104c43102b2226c00483050c8227a428c863d13e2140431686c512d252f417a8285107e08240f082bd05960b444a6871310d50786345816d0ca61efc3e590cd2252055c0ff807903c21a8a104c68b02da0a74150894d119a0b2c32987bf0f96433489481570406082403c892525ca23fa362c63d13e21a2c182816d04f24bac13a82950bde48640fb827d052e23344a68925107e0b2c17c8203214a49ba218c15900120c1432089e90c7a27c4280862d270610c436289ef0e0e25a49758275052a486413e8297119a25342f3883f05963aa426394368e0f4e0c12a826304d6182c7af46c5a706064413a8969297a098c41f8f5d09b6480409985459462033c2f64431a7060564004863d13e2173c18d8969297a098c135883f2a0e3d7a18dc27925d6180490c826d93de174c4a6415982b24f6c9c141599136002432089e90c7a27c4218854512d2173c0ac82f50a32140431681550dce1ba43e087210ca60c6c895826c8a8b002444d843112d2056431e89f10c8239742a2894d0f0609440c889ef0266174406989d88a8b388472e8e310c7a27c411988150ba635f44f78b012a0215e472944318c8227a431e89f10a020c140b6862d04f24bac13a8601243207dc13e89ef129a179c49285d305960be43838e3e82b30bd412a864113d218f44f88501060a05b431684310a8a095c0ac86c5129a0b2c383823d0ae638aa383c68b0ca63a0c3e581eb225224940ff81f68d8b1e0c1288191053a0a6c05f860b13de20fc4668e2f033625020acc51913e2140415485cf02b2055411786e70e221f043ba90330ca6139c1678057037505662e789f10d1605b411982cb0bce194c0c887bf0f964334894815903fe077c03c86a384a64e8c49245459c82182c0c885450c36540447945459c3a38fc3c185448863190421e863d13e20aa41328e1d1c6e1a8c71f823d207e253438a87832096064421885d113dd1a8e320843d1c6e387431e82a90d4608cc2f685e709a654049fd46a3845e1c54388904b206610c4820843f04de38ea31fc9370be224c22cbc9930be2263a2cad0450e5913c623c847d1c8d11564c781b5126110ce219823b047a37ca219ced91b2d0fb665588ab047632aa1ddc9590be225521cfc3bf069500268958008873b17c42fa8974863328242fd8970850f064434a423586b6135c9cf422d817e173c2ee85e1019e27c44a6886b04fe0b2c38e927c837303dc08784d509b2044c26d910713b20d340d8894d0bd623bc4664183a326342a0a1c29b0f0500260a194ab050e18b40048f1d030603ec72f94bd0372039c12d883f13e655243e986ad045a0fb4a5442319d7e00640088f97077632b2116c4b309aa136426d835b069a268c4f78fa31f2e0d8430b41b980120a1c0c180fb1cbe050c4b487ff232a3eb423d8fa306b613641f64183850e00242b0827901ee0a5c2b2864901ee06e407ecfa3019715e478e400982860a1c0c1800901960e9c1548439295618b413c831912ea259c4b487ff2a921f5c376927f01fa11ec217896b03723dcc2af8f3481fb3dec2af8f428197050ca55862d050e060c00482a904aa03eca4380e713e655243eb86ed04c63a7c9c180e505ea05b493f80cb00220064005801519323ca45fa8a471e0e0d3c1a6837b1319032e02986a1238e40f40f781e1088608ba00bc0e91ce9002614381830286002412a80fb0262005c4c380e7290d005e115948701be039c41f894d019a) (ReplayFast.packedGroup 6 0x2044c08d4a89d3176422380fb02b200242b084d909d254041998a670cf214ac33e90370d9a024c3e8888712c6244c0408a870e2e1f4c4c084811a951f4e0748d5a8fa31e3407388951a66098c13393550f9711ec79a478d8f9e366ca4347178666299c38b47818ba24b1a3b7ce5d04ca3a2238dce7d04ca395a38bc963110e19f43668913012602048118cf08d9b07dc0fc8219011d17660ac84470e0603ec00485d903221b3433c83330c361ef426b8439069a4c949f788690362195c46446cd83221c0c07d869515fa18a41ad84d30f9e0d349f781b10cae1b3445e8f9117751b360d88657116a206c45e879d04ca2a4c1b18e688bb30564223870301f6182c38b85d9036222d443c88d9103612e42fa82851cbe3904717871b0d9a1e9c0828615017e08ec2e7825111611c6e28f876b0af212122ecc4470c16056438180fb0bb2453472045d9888e182c0ac870301f652140178717088e182c0ac870301f600242ec84e90c2234041328887105625c445a851f09760a447d8803f221e1c6a308c3772a0113a621e949109d1176622387170c22056438180fb00120d6c0248045044606bc14d876f1ca6396423c8e57087a10e431d84e9087e179ca4d8e5d0bb235f23b7c265105625c44ae8939047608f43cc857d25aa25b2308c02f0c16056438180fb001238bc7108e2904ca221c4158971116a147c25d82911f6218443668e2d219a1c6c111803f035e0d6c14d91130bce389c31d843c8e37221c3f8927312260c3c92b8217011e07d238bc4470c16056438180fb0012064c32b804300921c5c38d8e2f1c4238a413289710afe25b411392608e37064c07d87030cae0124017860b0336065c7408e5904ca221c415897109763ec436a87b10c32173c11e893904a21dbc1bb94910e3639aa3b7c65703265404a878e6b08ba1c6e23c8e768e2f111c07d815900121c5ca8083330f9e14ac21e471786ee52443e746578e36195c38b47038ffe52f440b444782b200241858447066209f40c8829505260a5c07b82790bde19e419981f709661dbca4880490b9607b4381476f8966172c38181ed00920dec26880d90bd61c74394876f0eef3c9c37c81eb1c12066c762476f912e038441d471d8bd621a44a489e313be20d42bf8dd083db1c747bc81ed0e36195e0cc865683db2bac467872904061d8c9c181ed0ede03844508885113e15fc78b8237214d1dbe4678827108a210c2bf93bb1e2e1ecc11b91288ec707aca1e472991020384411471d8e2e1c8407088a111021c7444f4721908a210c411871d8afe3a9477781eb1d311c5e38d8e1d033e38a2381c879103622b407087031c3e38ac0f58e1c8e07206c45888d90e0651b426880d90bd6232440a85d51b111c0e72c823b1281111e004830b04ea09dc07b86790c020ccc08784d915161354089835b220e08d61a681b10bd6078446c88b1119222f49bf8ec50baa3744a9883671bc907862f5834d03c23b1454f899e83c30c842f5834d03c224fc428937e83c317ac59088d3047625244aa844f088e160c80941b9869a1be44cf894911922a7c9af8b2082b300240ac80fb01ee0c2c14b82770cf207841998a8b03710786004815901f603dc14b81e1046a09b69c181b1119a096ea1e8bcd033e3a9211ac89b061609dc2f7860113de08d449282f908021a340b6826d04a606b415e88cd051e1c0c34c91290d5e1ecc38b89eb04b64b9c307953b13451c5e96a8f9b100a268c01b92c284db249413681b1119a13cc307c2b103d207bc6c642b18562067c0d18cf689e702ac046431b83d207bc7a342b19a060664689426d924a4a6c44d826d04462014046807b171a15e45c9426d924a4a6c44d88cd04b6170c914841b0842268c4e480930696231c0408b9884b723344f789eb0afe30e40f58bec846b10040fc88e703ee086410d80792a7623340ff880513d6268c14786c3098600dc2bc81a883c300240ac80fb0616082449281e10722078e0f1822d845a08d4685422d83d241a20f1c2b127050786004815901f60c2c07b829704ee082449293810c0227bc06e889b0c5a0784116898727060be40f1894d049a0b7412882bd05be21ac2e782b513e21ca493e41e385f21a340b6828b057e0ad439387230dda1cb40f18150845b27bc31e953d13e2179c4a685d326be3aa20f0c89b0012056407d830b01ee0a5c13b8209124a0be49c0860113de18b411689870c7a1904a9e89f113d2253428082cb0ba6146414581e0845b00bc20089ef0d1a226c0b682a905de0aac0da88ff25322534145822d04a607fc0598699100a1abc961422d85c204c2104c22d03ed079603c81ef038307e44924159913600243168159130e09b40e086790cf609d44b4860b0412037c41f84db24e20ccc18d81e527063c6412d81f7124a07bc68583918152023212dcf19270602cc116808d124a07bc68541e59136037c41f82ef02da096c1c881e5016608b4046892505631bdc68f41e59eb62d4c5a881f7057a249415881e522890e461c881f7124a061c0f481eb119a43dc69c4391816608b4492808d03d208d60f58d38845b02cc0fc82172a76011a104c26d0012070433d827512d2226c0ac898705de08247228e211c62396c0f5892503ee512410b8219043623fc466880513d6071c0e18281033613ca104c1c104da002433d82750c16)))) (q (q (ReplayFast.packedGroup 6 0x22343f0889f096e0fe444a85b106a601fc6a843f98d1e08140b984010ac218b420b81fd11224a4c31d86411146494c285858d058a19543e387c90d5e1e5c3c2809d249211fc1fc4745880215840b6851f01ce244c4b6895d0fe21a3c25b807b29f21ae435787550efe1d144b1841703fa2584949850b0c7625ca3a2c5b129e91b261c8802f08021a8c0d481ed01ce244c4b686c9008e257420e84b70b02258c1f290b901d51b262b084270832107c3f88963072a01ec2d89409150e08b60cd8d0683db15844438881030e07b42138419083e1f8444a839517e507b644f9383111a160418d8d12835310a4212804682a70a2c2748447253605640048153045a06a433d860b03f209d414a827d05260a5c3948e730d92038425d887903da106c2148425112a1a5c3f0888d06a601fc5c946c99ce6206c42284b903da106c2108429084a20e41a5869728d620cc1a994d3184106a61168153051613a4223929b0ab2056400482790e0606a41509063008200ec36480e712ba1fc43be841b0e8a258a3bec95d12e225b40d7857d042e3d24371cd6b1f0207a448946c9910e228444681a7113e15f43be8f48835309e435186c9005e1b8c44388a1050a12e40fc8881030e080c0d48f49113e160c212888c8efb098c7da46e381ce25c425c86e303f2244a371c28f005e154c1018687065649844b6857f035235ac0f48f808d9315642a9906306521a1a359ce9f03463d22116c28b088e154c11680088d4722d4073887882a70a2c22385530012054c116c2ef061e15020a9c1f9051613a4223929b2802054c145844702b2002433d860b04ea0a5413e8293052e39cc32b8879103622e445888ad045a4e0c8118e4c845b08b40da878b0476031470e913d19c1054e14584e9088e002418286a302a61acc49886c50c1609d414a829711b239cc32b46c59ca239040f48cf28d6707e4351c44700120c14145855305de150634381f725d6182a177c08d083a024a0a9c1f902b212e40a98513088e1584004864125260c1431e828b09d24a6c2a9840105de150420b841f08421ffc34385010c164bac13a8295243209f414b8e7303da206ca3692b88a8312e434685131386224448d850102da0be40fe90cf010226d2177c15909721a340a984470ac200243209293060a0a2c274929b09fe500430581fd04ea0a5414b8e730cae21e446286c91159054e00486410c7a13a4223840102b222744fc89fb02da147c34684b905de26f4285854f0efa1acc356921112a204cc0aa815308620be417a80790526426448942ef82b20024320889d0a3e27e42238305082e107c21086cd0d890a2e27484470ab210040ac80090ac218b406e80fb01ee0c2c14b82770c020bbc21e89190c8e1504351868b0bce1b8c44e89f912a205b428f84b924220a2c2e987b114721e14436850711962772371c5590802144c28089650dc612e425a879112f254ec21386d903f22034866927312611b8e0b685010a261a2c2a7877d257e1b8c35689792422252423680bf019e2164168813e92f314044f1895508da0b2c05f80cf027e21c24b2c8a1110a12e416592110ba6447247bc06111e700dc52148ef8a0613fc43048978b6201fc6ac4791897212dc4d646c5913a272c4d389f50d8a24a233cc651109d15062ac85530802158432389fb140e1a8c289868d0972179c2a08417083e108436687fe8a83228c0b689c309fe4afc4f2846908da23dc36689d30d9224ca177c00901f60c2c07b829704ee180406e84e9088e0564316863b0c82465433c87910a820bba3c8c8ef0ab2154c2009109082e108421186cd062a233c3ff889702da25943c889e311e6274244bc8970fc2141c0b9899c8f2305b44b2879113be23cc4e64965933e245c4cd87f70a0e0be4942479182da15f43c88921123a23ce283859c8f2305b417c8791138e1ff4283807b219d1ffe4518a07135e274c50089330d8b15f43c842ef91de03ec07b829708020bbc45189e510e6281c4e1816d0a3e1414218868d0efa255c35684be85df23bc07d80f7052e1ffc177851f062a2284425889108361064218889f111a22142c6831f8afa2dc2177c0fb01ee0a5c06e84010d8a1ffc177816d063e228444b88852422174488e48ef897212d44f143158a3e146c44a42ef8d161ffc2a7877d0f0a1acc35687c905de2284908888485df055418a82ef2862194a3ffc5070a1626da33cc5590262033c813846c89d300242f784e901f6526407b44e9a32a13a22ecc561082e106c2d144e98bde111c94d87ff02b1111e0ac844701f61764274835b0cf2136c545860b0cfa15dc3e548e795161ffe2bb867c8f97136c3058a8b06b619f43e594868f9f0d8c45e47cb89aa0d3454580290af23b6c7f48fcd1ee63e8c001801904c63f844ae896700ae0cfc2178b728e2f17ac08c91068cfb1f3c3ff8f3508f63d0a33cc4e906b6111c07d8159001215841998a670cf214ac33e843d206e1b3404987170f9e1f2c3ffc47d09023cba3e5c7cb12f91c5e0048a67066619f436680930ac214ac81b843d0cf213a41ad844701f6056438b801701d225f423d8fe08e2f0024199852b087a299c274835b088e03ec0ac87d1110e1c5c4b147d184ca09ac68047178012299c199867d0d9a024c2b0852b206e10f4274835b088e03ec0ac8d3304ca2574489871706a6) (q (ReplayFast.packedGroup 6 0x1e40fc921511f201fc4704a598ac2168c03881d90ff626fc4da89c310c24a342c7942718f6295663e83d7199129460ec942706da0b445288a41841624d45b2485783b220243f5880f0fe61f7c3f481b50b1a4d6a391c0090e464a6c50585610c8e215c03c85d9083a105c03881d90c16090c200862d02b629040d8802f008a480405f858914aa295e40787df242a1fa252ac36d005e06442ac8401035e18ac0ff85cf013a1aec3e0905b241a2974329887294a3241c4298a45a84e47a22c4c5890ff5290620e8417008e23741c347239416182c0c882430bde00242b087230846168c4c6926d01f2037451e88d5119a230446288bd109e1a3c28d836d02de167251ec22328a1263694d80ab015202940d681d914491c8e004929b0622282c12187ff012249b407c860b032218b43918047021626340d74a33813e084c102892c931b011c0c8929b0ab215840ff821d25b218ac2d2806f131a173c0b988cb0e321a2c4128f930a1e49f402e87c111fe2886478851b0671209642994b918f51ffe2b081f703f2512410b91610b4a2892391ca0b0c16064400485590c5a024493680f9024e02fc0d886548e3327c448589cb135d19560c8884f11b618ac16882db8b9e0822121ca0b00120c4494d8559083610842148425143a02448ca926d13c2544412991190e32182c07c86550d92049c0a381350c76090c46687e51182231445e884f11b612dc0b9836d0ffd090e004842908360c445058a1d0122278493695112232094c94d91950e32182c32a855901f2049c0a381350c76137c2108071057a10941a58561072a18b441282db04851c66214841b0622287404885530c0253f45104243aa224a6c2ac860b01f218ac09385cf017e1c644b2824312ee1c8c49f4243841e05cc01b88d3153e534c5218af3185a300474b824327c520960048311143a2784214841b012249b48ca8421084a0d2c2ac8561146641dc2d484690c7618f432e813504a627f44124a3380120c4450e89e10b8d28b62b088f11332217c90a89ae93c310a420d8091084210941a58561072a4a6c99782210b8608944e781a9144a28ac47889991336278448b4a2b806e234c54f94d314862ff47bc8c21186e2fb461681cd07562caa514c583153e289e61b81c71801289646688a9118a272c45e4a21885210940228421069615642b08253035a171c2c5865d0b520b6c17085e701aa11a40f08a1f9192236c42784511161287610d81f694270c44198827103ee283e048926c941700242a993f0940701842c892e893fb043407c829301b127ee094864693ef0a844fac045036127b6483858d12152786030807f13ab31e462849cf900a1fa43fe87f713970d4c63d49b181c61e324d5d1e30c31268625c857f0c32478493a499d81f220143f887e50fb6038c32b498d8ac2169440287f11012203c3fe87f30fee1fa43f783530b1e08ac7ce49798fbe3e4c40749658fe21fbc3f9854b857e152a48cc91911fd22764b089bf12f622744a14919920e240c47a88fb0d1e13fc9b8483d945a20f2391c54b0e33216c10489728a970bac514822b0e321c8c15945498a92152c43648eb92ae250c472921510b1232e4b189cd12fe251c44ec68f10db0bac90b47ff8a36421a3f0c8cd118a230442788a90a36475a3bfc5831e911d5e1098187050200dc47543e38d5e1d5c3cb809b07c60e94966475584be4ada34ec8bd28da0d4c7f84447a7fa0fe61318ebf03363ed2145c0dd0cfa0a2c7868eeb0722098c4b8895b116a1a3425c828f055a066c0ca8617164642921c8cfa308f63eb2145c0dd130212043e88ed11fc6066c45a4209a4fa143c875415390ba216442d94b904563e8a004c4470ab2054c0c880090c51056648980e7110100260a981910516111c94d8159001219ec30083f90eaa08241c8869d0efb085c0fb469d882e0bbc3b343918d9a0bbc1c88895123a273434782070d3a1ff403d874599ca338c0f58cf08d3b258c48e82f302da025411186ef035a094c25b802f00760af441c92c105064a021c8c6cd05de0e449f684e98ffe220403f87e0872315846748ce319e20d4c1eb902319d6245c18ac41f07290826223929b0516054c004867b0c020fe43aa81590ac21a741048391062a011c20c841f0efe0e540f6877d09d21d143ff8ce1033633ba3ffc08100fa1faa3a2ce3507b2338a274c7fd123a41e403d8ce2862b0a2c0a9844702b24a6c004860107f219ec3aa869d1ce6480405f8209032213a42ac8561084e108c20e80b3015e0c54129862b0cb6092c2e785a30bda0764067867902de1d143be8cb50ffe0d4ca63907902fa38723ffc561135e2664a1c88f08efb38cc711819b1cd51d1645e88d5118a2304347836d0b391a769388745084e108c20e834b0cae22f434e88c48e8b15843be953b0832107c0fc83950efe1e2c3ff8745006638943fe85b110111d165db8bbf0e8a2f023ffcba10f3e338a3c5ce3d1c5606645e2477f83f221e43f288d5118a22b42d8807d19e11df63b2881b0fca22f436b8035082e2f0c5df834b26c91d562b0841b084210a421286cd072a195493886c90dae1a5c5db8bbf17822f143a2c3d720f11b5e36b881a8d9306440d34655832211fe0d381a887f300240a986010cf606441458447253605643819271005e08241c886c9008200ec0d387451102) (ReplayFast.packedGroup 6 0x191c7b08075104a1c6416884772a7a4864a8480bf05b511de94d85590bce11a406d921308ee39cc14a93ee88ef06c423b480f8c7a04d223bc1e114490d5e1ab863b0c7a11dc09a46918d22017440746918fbe018443044e5a56207140e38c66896b29d45ab44778ac20d5c31d92931416182c2cc863d0322090c0048311253618b4172825303fe11dc0fc81fd2306153c34784e5043e23dc4058d33105a1a444798173113a50441c58897124a12d449048f38fe208ac3f948dd8a2a05cc04f889d0d720e2c27f935c8d2325343f78943129212d4328c1732821139694d8a0b04860d5c31e860b0b32158431d929308ee153c0fe9183001249b418880f903f20644172825303fe10f431684e50446297447b842b069a202c348858b079a238c32887ef196a243c03f938c8d2318b412183570c7a282c30585990322002418882e504a607fc2b0863b25264a6c23b81fd087a07e493680f923061394111880b11ee29742ac862b0d2206c40858651129a32d44a4842f1fc9202e3fe8173119519461a681f91a66202c11589690fe22574489865112cd202e1a687f3130e24544bb89830ca301fc1a98cd88a9f07f44e6896d1316254c1158d3289cb064418882e504a6166494d8559080215841148427084602c405985a7069626340bb92a90c56197c32880bf0b9e1a3c50a880b085e2bac59844779416182c0c8800906220d5c172825303fe18ec2cc863d04864a6c200862d00f202ac0ad88f711e605dc9008059123211dc20b841f00da0f040488045042e267432f817301361af435786d1126a0c8434b877109ca32d45e88a9d04762a7c41944e5984a308c2dd8c2088ef02ac03c81ff03224a6c2008073069e512410e932d070202444ce88dd02e6027444e86b90d5e42f43b989350cae19443b88beb0a2613fc272847b08ee2bbc2a7493591aa22d445c88b10d1e4b7a48cc3c303a601ca479ca0b0c160d5c0c888f70b32156406c92c911e523de0c88559268d23ce505860b03220024188835705ca094c05580bf028a056c0ff855920c6033c315862d1416182c1ab85990c7a25940b985610c764a4c121929b080209bc0ec88f3069a0f3448c935118f523ce0ec81730ac24a4c94d84010832107c1bc88cb1232227463d806118f22952370c34f0ff61fdc4d288008ca30d3c4dd89a3134a27622cec36303323cc22c9cbed0af230821abc00906ae11d62b0812b13f50da67f58363186d0d5e505860b0322090c2f7800906224a6c2ac862d08ea0d5c37083692892076402c8071084e1074052865124da18ac0b780dd0b9e3e4c4f88a011386274c4d7868f06da16721b4c62d0012282c121860b08ea1b841ab807506d2106420e85930f8e509c407c7230ff51f1e0c980470e821f1455b88f30ff51f1649a89ec8e83325464081991709164e0c9804700ea1f7c429886111ee217a1b4c62d0012282c121860b08ea1b8403a8357253615841ca8369084e29642c987df10a6218c4398c7b00c20b3c63e83d91481164e2b0839514b201d43918a5b0ac20e5452c872300ea1d0463d859326dd1d062b0839514b201d43168a510fd11c8ea1380630fd10da631680091416090c30584750dc201d41ab819303224a6c2ac842b0e32209431582d10a1e173c32987c50f8e1d043cb8f93101e00bc054926d232a450c5168a0d28560da44df872311e90da690a94c706d1203e31680091416182c0c8824308ea1b8494d835700ea1c6441285590c56173c7c9834b0f920c840938a2d232a234c5069429067e50aa3e4c5cf05a202fc104472380c6163c2ad89968dc30d5c0c98191253615642008417083e108c023862b0b9e1c8c37f806f139e209438c868b0a1e49f43e387c90f821abc370875700ba43fc04f80bf024e1a5a3abc8ff144223e2391c3112892076432880591f2625e450089d3135e25cc49985b10ead0d5e0c9819106224a6c2ac85610b1617642d185a5083e108ca248047012218ac328926d01f2173c09380bf0d62280440789af12e60d5c49944759416182c0c8824300120c442ac85610c5a1c8c23a85d90b46169420f84232892468404880470caa49b452b80f888eb158439186412526282c3058191048617bc0048311253615643168475082e107c21187ff012249b407c911901ba07fc36f806f043a011c32a8a57817e049a36fd29b0802076441289cf02de1c64345850f0dbe23fc47c88f10b3b146c2ce46df98f6017436f8c7c8e33076438c89d28dbf017487186df0dc21abc3e4809b0f0e0f642c789cc88eb10f40c8929b08023d8403a898d14ae1fec4df89bb138621844de928d0d1e163ca13851318f6330423a8b7494af064403a898d0ac24a4c94d8a5714c207f403c808b14ca214c439820b126a01841678b6494cb509c53289071216084c2c682d116c929961058935059a33246508c9516ca07ac4994a63909e236c454942705a22902530c19100ea26342b0929308562974462884f115223441c5942718f929760c881b1035e010410b80f9141d263694d8427083a2634512926d01f200eca8947239416182c121800906224a6c2b0862d0c8e1c8c2138419083e551c2d1807114b229443f2877d10ad29462b085a303b22944429886318f624d40308a5494a315842d181d9284e294452dc90b13a631ec49a8a5494a315842d181d914a2))) (q (q (ReplayFast.packedGroup 6 0x39cc0ca841914160d7c30382110afe295c258884905b628a441c44b1806612c252bc811100a1bbc2f88a298b5a4092505ca0913fe203442288d913a200cc2d68356832b39cc12188b7032a272e4a089ff0b0226b24a0c57f0b0626a20cac2431ce622dc34b8607187a065416dc83f109217c4422419597ae2fb40ca8c01253630841218607187a4ef42008009096227bc406897109020c2413b82db22c607a431f44b1987a090c25888110be22012258cc0117da30f49de8401001225044b4830904f209dc06e9163096207a44924941a536308423c9195186922de30388df11b21f94466881b28da22f42f8803518791e4614889408ca31a5c1ab854107ae2f9c610819b17a515066168ba517d10d5e5ed8f6917e10cd6048841913e90b6e146820f013a12c435e89ef0da21e44083424385b6282c1ab860104860024188929b0aa615843169195025611d494982e5066a01e40ad82750a824bac14a8293052e19444e588b71036207c390817d104d272e14b82951ce61804149847505ca04a409585591032075c02c8067028a162c9488a1325da11a420c81e10fca2354a368b4c916f0a5c14a8e730c020b942f78561012a284c20b841900e6169c1a581770cce02fc2e786f30d2e22dc9f389ac8de7105c3798386916f1a5c51593e7101902562b08095084e108c20e86ef0696169c4e888c511f2210601c8a288ca30a5c14a8e730c020a4c46785ef25361564200856107a2284c2138423014a0d2c0bb81d50cbe02fc06c85a708d228942e786ff0a9a05c43ab80391cca26b42bf91e48a9b20fc41989cb103d0cd616d800908ea0b942b0812b252604a48ca824314160d5c30088cf0bde0c4494d85590aa6100431681f924da53f40fe80dd2a22094c19a821f105a4cb410e842b07020d3c45b846d017e2684528854d107e21143ed8841106e12e4328454d919e05c452b89ef138227e425d851b0a99295e14684c7128204142bf86d3101224b43578a689343274441c89cd118a0a3c2bf8940916f0d3c2b0862d0b9e22dc233918b03b201644d088390ffa295c46249a1919e29444d0880d0ff6201440488070fde1f6c263851b0afe2c6c2a649a194ae20fc422884310460a3c2d889a094af0a340198a330d7a1ab4368926f020e12ec4f74a5191b21f9440d88c111a2131c328484d83f20c843f288d5115a2134462433585b6002423a82e50622282c936951104a646541ab86010ab2154c19a80b100e64c7c0a283c10cce09349e5433585b6002423a82e50622282c936951104a6154c1ab94fd025204ac8ca8601048617bc2ac85610c5a05dc19a85a725220efc2349324866b02fc2b09293253607f40fc88cf0cce173c52087c9142a39cc1148427069651b4a388b270336068c3ab83351071290620f81b3079928560d8802f02d61d5c41f88451072210450a88368eaf4f9c4f789d10eae27023e4c0dd266a2d5c3e489c10f3220da3e4c7c9107e211441c8841142b12e4a0847c98f3227bc4e8875793f212eca0846df992a15e465b42db8f92090c2b0875705b607641df87630b450b6e3ab87c905b60d5c1218a0b00120c4494d8a15082e107c1d983bf142609d407680450362289437f86de9443531c47846df86ae00241888a0b05b6284c13a80dd0f92090c2f7862d0ec61b7a50ac3110ac218b41a585a708320de4509827513f607dc88c81350c76215a4fdc1b1045227b60ad81f8934b214c47280c1103d263646a8591115123de2b083950b4e29643e2872314a21d043f247578f920b6c50583570c02090c0048311253615642b0862d0eae106420f838114260e5413a80ed1ce606bc197821d0b4e465447b8469264a542433388eb14b21f1449748f78e7a03549e5473d8ac2169c1ca823325b2035c21f85e314b21f143918cc3192a3204657873d196d1c8e348872310a5225e6ab8d450746314242bc561072a296452888568eaf465416d8a0b06ae18040048311253615643ab846910ca0a4c128827501da4c92432c0db242601140d881e1101f1f9445e88b1103600d49bf475794160d5c30087570fff179c3b1c63b101d1d5e2e787c905b6090c50583570c02233c00483112536156420085610c5a0a4c13a80ed008a06c43b1886504a6093411480bf01ae07e404585e30b4a1ffc4e788250e321a5ca92850f24fa1f043ab48658cb6092c891476385b60d5c0048311052609d407680450362173c3e48a0b0c02090c94d944903b24a642c58659017e1764048867928861ac434b909313a624cc19a87631ef11f2616d8a0b06ae1804121800906224a6c2ac85530c5a01640378071263e512420b841f0782024450994fd232a01140d886790f92173c7c988972532035c2f189791402281c4e9893311b615fc4324897aa7e4f2a3e4c1b100b241bc88284692a7e078446c88db116211de2e98f9285b7282c1ab860104860024188929b0ab2154c3168427084610741a582db0c761f242f3847700ea0294057944929fa06c433c91952a7e11a40f088d9117a22c4464927b118111de50583570c020b6c31d862d0012090c3e484230ac2168c213834b083a07648ca84768f931584211841d0b464a6c213831105263dd413a871903b203b441293ef02b602d4a8487c925b10b6e1218a0b06ae1804213842306961074004929b0ac218b421e880f0b46) (ReplayFast.packedGroup 6 0xca40048169010e010c196833103ae01bc04581950666182c41e85e3063220841e78691193231cc6368b8701fe2e82410d1a90fc306041f0ca8f2049090e1948009052a03e412183e10a6e20821f0c32d0662075c00481950536035412183e100ea0a540c883290ac21f842968539073247bc1e3866702c617ac0fa83470b9a0c523f0c009032a0a6c06a824307c20a5407c832902d202840d84767902a35f2309c94d1272171e3e8867c87c3064414a860b05360cc419480bd017200fc04280870b9a436418ac35b0c160c644938a6884870a6c06a829501f206443058193065a0cc40eb8195001201bc18a853707c21a441218319195a321c64c8c7318da098c37a43e183220ca483583cf07961a1c8b784610bd50c56196833103ae01bc0ca831526ae0f2a18ac35d065a0cc40eb806f0322182c004869104860c6464c85791975090e316883d11d6179c4828c8528be31da0cac1950436090c2e3421b84362782121c195084210941a5856108360e542148243253615642a984010012170c8f78dff0cb21974039876725e2181c1ce8319009a0c5419482a103ee06a4048816914b64654538810d08d20f843488a5d03c21a2466986130fc10c5612181950012106c21491ef0cb21d9c9788607073a0c642108dff0cba170c212834b0ac20e540d3825303520c3404883150ace296a3b3c0090486065420d842923de197432c85c30aa61d9c1278329052607dc07c809102d11d9e0ca8429084a01140d884210696090c94d8559001219643b38191054e4654538846910c91d9e0ca8421085237fc32e8659084a01142e1834b0ac2106c1ca824325361564004862b04a6181c184830d063202440c08a5a8a9b153441c43b79d3a3b5c7798ee11d963a9c7738d9f005a4ca20caca91048600240ca83b714521074493842703224a6c2ac86290c5618343b3865b061209d4076825327de087c058822313f62892548c24323de00224fdcf7906ae3a740cf8eee876f002412191ef076e00241218559032a064431587670c521834184827501da4a6c2cc93470cb6094c0ad939703f207f406c834f0856249c1c08e7314e208740378691139f31a4391945a876f00241218559032a06441db862b0c521834184827501da4a6c20b841f27de06c48f78599268e196c1a680d904a627ec10a882d012219e442686fd10661f6c40d8037118d1d9e2b08a930ebe4f021dbc009048606540c885590ac21d9c1db875f152216923afc5610b4247b21dbc767082e0e6c121929b0ebe0edc4e7806f037e2884a24892701220e3254cc5612342087432282e304a50e366b390011efe3fb41ec831b071928861939398939f090c53880088ebf1d9c20f84170012090c0ca8191253615640ec89cf14421d7c1868211008e2894314860d14e209d441280ed00ba1a5c486890711f216b461c475f80124a6c1218767082e107c51081d9139e1d7c02e8a7110491d7e493890d11fe241c47c88f111c2147410994c700fe1d7a510c1d9153208444938cb90e46288254cc1d9008e289463f8b830332324a3b3c243032a06442ac876713091c8e6418ca3038e3322348c6910e4623d254bc4e518bd2a4e2b093f88ecf002412181950ece06442ac856114e201c40ec85a3152319643154a718ac204ac09486488ecf06540c88009061209d40ad85610ece0e542d38073048607e44939001203a3bbca2e8cc48ecf4a6c3b38009032a0644184827501da0fa4536c419008a15842d3807303621bcc34b854117ae2e0ca2e8c368de7106420e80470de6206a52dc0731f023bc461e8cc7200635ac5118fd6832b090c0048607032a0e7418c85610c5a296c5368a71124e0c340fb81f928920cc4548841f072a01cc2d38a9306f22a5c7788cc7200651748104a978ac2169c0398a970b7620244df890700c231e254bc5731e992a564e8857f13992a4e5718124952300241218607032a0e7418c8a5b14da18b4538892704220c340fb833103f215640238ae320c52a3e2b98f48951b01bc43187fd133627444e688f900ba15f46634a718c0e0e7418c8a6d2536105c20c8a711503022c0fc4a7186960c643038a711e923ca479a836114eb26cc4d48a738b5e245a538c56d0632181c7da8f8103d624dc4928931125a244c48b851d050a097c8ec92e694df243448385af11c129b694d8a6b9ff215ac812431581220c521cec30923450c5694d85611ae23e1c7fc8f5103d2249448e835307b2245c18a900a86330e7418c89ee94d33ef477d8ff91c2e298611d8cb494bb27bc4e8895528ce10cc6994a5b883a28a44938a5b054228f252dc4270c0e4a6c19a89cb14af452c81243358c0e295a0cac2430c0e4a6c0048195084e108c20e834b066a39cc51489270efa295e46f88d9119a51b42f8902494530c348aa477d9ef21df2505c0f90c0e236440d946d073a5324740477da8e23bba19ac55305b6088c0d880f9035e02a498d41958486181c2a98009032a0b6c07c8211066a05a4337c32909630cac0d7439d873a27cc2f9896885b70c249f94211861a1df20cac2430c0e4a6c20085610c5a39cc0ca8419083e0e54505821111be1f9446a88cd118a230428e82130be216b43378ff920161f541ec83e28423090c73981950832282c3038211140a27ac40488430be2083c01984b117be066c5fa42118486)) (q (ReplayFast.packedGroup 6 0x219419984d101b24654198832902b607d430e8ab712aa22c44a9890f129215fc37c8f2703d2336c6a14ab790e623244f1892113be15fc6e88e991d4a07a468148739d8a1be47938dd119ae066c3bdc1e911591876004815b01ba0cb419881d500b2090c0ca819115360a9c432833309a212cc080858b1bfe167c23a82a3226200bc3e0877b13b2253430e886a8f83209c41d881308a2211a3bdc19104fa041c36787c120b61dec42c94ef12911dee36d88710ef621ca508c81b119a22c436d884e84870644080824301f20a4c56681950012057c1988a9b02b654441ad85cb156d269e566800914221a5c56589a708ea03549bf89550b0624fa4d3c35b0ac218b42cd863b0696231c4d189ad1332269c4cd8ad18a361a349ec4acb86b630849bb8cb4956f0cc4950832903ea06440248ad50d2e0ff4343892706ad090e0c88a9b00920d6c8ca8101066206540048ab70a720ccc26e8acb04aa0a4c2e58acd15a21d8c569953f162602f456a869704861dc45c18bd71802545c61d4ad58092206c45888bd28da1f9401a937695a711bc8c6911e95a30644566832d0662158423a85a50b4603540ea83c508dd2b3632c85e69597002455b853903220ca4562c60b0d0d2ade0c88a9b009204041988329032a00248f7860714e2196413c82a70632094455b81f502d24a8429b8ac51416249c34b8356956f06443038279054e094406b831900920d6c0b18b13156e021c5628a0b0d2e090c61e4ab78322181c13c8331065207dc55b4ac59bfe166c4718ac38d22331c2b68c98956f0644024835b0662024496a8a0b1553249c3be4a9ba32a04040c8832900120a5414d80f9153647bc53883190cb20354551846d212a11bc2a8834b02d2166c4fb8087010a0c52551c0f90c162a745518845104e20ec41585d50e424a92551caa312e224e44b385d5018e3862551c0e31c822cbc0db86fd10b12a7607c89ef12d227644a685d528fa4a9254dc2950322182c1948a91a1b20022240c9b112e224e44b385d5018e37cc6c484811c311dbe07c860b107e2114413883b105619f42ea85f51ff6406423d876e916f39b40db8cb482030cc40ca85cd020120864b8896b12c21a34a0889628f1b0d7433e87d101c639b47178e5f14c22cba311c68d28210f9607c862282030404196800907ca199c23a43e5820200241f28a7103220a6c2f5829501f20cb40ca80090a7249b4199862109a205dc3c0d1eb03610f960808191065200241f282930c161d0e86c8a708c47206c45a88cd29921e321f2c1910b9e0404196833103ae17ac3c0882100921ffc4e586ff032209f445b8a910c4618644f589a9139a210c3d78039080a1d0c1f24a918972130c4d148b786ba27bc4d6884528ce00e46104623916e266c4a388f91caa05f431148b784fa18643d787970e860cc4194840701d607dc48b8925104600e41f247ff832209f440d88c51152236446a946d080e083426387ff135520860ca800909a20ccc29c8a708fff0cc419485b103ee22b23c0c1910bd60404196833103ae0654004853706661184259862124d213440bb80491522016432f8271103622a4458946d117a1f9410680351a624d1411d8c0c84e3012434b8593048751c4a69946e82030cb419881d703220654004824310420a4c1388537066604048f786670bd6118426880491522173403788b70d2e0f3c348940c820309c4410829304860cc40ca80090c5a1ffc8ac853706662a6c268832d0cce12cc06a833103ae064413e810111ca255442c88b112ae25244a982cd0afe1e02080c191065a199c19881d704fa24bc8fd8721064200bc021808729e602e406e80590b1e0404367905b027621c443788730ba62cd22c7c843103e163c4234a9b865a199c29b83330966035419881d7009217343e18a91066a1a5c9bf4a91810e4a823e1c19104fa2364458884f11b651b48fd87c28fff208414981910ffd296e4c688c09427158429685390c911e0628487808e4351f493b883a866b01bc47288591162254c4ab87ef00ba163c3a0427190420a4c06a8243065a0cc40eb819106520654004862d232a4d5c432833309660cd43038271142649b43b181f70b9a179c4678a5b0e422534472894710b2254c4ab851b080e163c5ba4721925e20d43e291fb0e42298c050804906f60f2c2688ec5136d298e9bf80ff0641296e2f38a5b079602845478dd126fe298c0d188a8951f251c48788b112a616c47bc4a63925e05f4a1f4a5b8bce23ac4978dd10f8a27044df857f11810cd6004819110422194198832904f2056c0fa8687032a00240c8882110ca0ccc9ab919506ba0a4c06a8243065a0cc48f786670b9a17ac230892709a20edc0248f790669219629c815f107b181c13c482183220cc419481950012182c41085370a720c640b181f514b520861218191054e0cb419881d7032a0ccc410935710ca20f42688049017a01d41e3846308c2094241ec0f9065200240b48865010a20840ca824303220a9c305833101ae09442f2883d0632296e2e689e1924e40942b68f5090cb0024194882101f205a419890da904303e4194800902d201e40ca833304860cb419881d70c5a021c03780431042188406b866709a22c4c1e785cd10c9208619480090322182c410868723dd21964ce86910f8e298c460482184860644153825101f2) (ReplayFast.packedGroup 6 0x3bb47728d031dba457402a45df83620c8440d88d928da1e62075c31502020024188926d01f209dc0fc86010bde03749ab835d232a065408d8333096603ac26880d90bbe1ebc1f689c71242277c69985b115ae08f411f8d9e87db07e41f689d1107224742ea80c715ae371c0f78cde87db34cc1f68433101e2b5c224823d1b3d203e1ef83d719ae33fa3d7c8cf129a25544138949128e254c14881710a36101c35f88590256254427e92be8c2f13440fc8ab70eed177e9e885df0fea010a2efc4d107064f4406c83811f3648a41a7832f0442162c1e2859b02ee505c3e0871d15b103ae004831524da03e4080831104ee18042f780dd26ae0d740ca811b066612cc31684dd01d602fca9f80d516260f240958475028e094c33385df163237fca7d8043134e2364462868d14a1177e2b085a727de087c10e8ad50ca22682075c009062a49b407c8101062209dc300935706ba29742ef93ef036203ac56a869712822b2a075c009062a49b407c8101062209dc30085df27de06c48ca819502360ccc26e846f06960d749ab8a5d03f217bc25992a1016e087c0348059078a1d8c33c86fd051e250430b8acb0f521ebc72a905b0f2e438c50080eb12651bf645891fb125d177e08081a7232a002418a926d01f2040418882770c02065408d833309ba11bc1a59185096601242e28383134e203a18ac35d232a065408d8333020200242b18a71062a181c30d84db09ae134c9f780d7036209440dc85df009647ba2efc1b101ae07e41ae89270cf215541908db10ef633722aac7210dfa209a18ac555001229c48ca819502360ccc080856120ae18740b48d3f05d20c9c195830d0c8a177c40e83150bc6093a18ac19502360ccc26884d3001229c48ca80d5062a1734566859b069611ba40ec33301ae093440e84d710a317ac551481d81ae0d7453487438b96249a2efc4b309b213543e589a313b221ac4f989c9124a05bc28484050a4216dc2ef461d86ba03e490184db09aa044c087834d0362441c2f581e1119a22c445e88c5109e23241a980c90866377a2aac00914e246540ca811b066604042b085ef0aaa04bc322905706660e742f7835d01f20c640b4859909a62c04195830d0c261c842e589271b62361c4c08e00873b17bc26d839d063115562f781352a16159407c84db0631046e08081950012158429b852d0a72284c1ae83990c860c0c16c81290aaa058c0af82750c1a452c08d81f9124e047208dc2271bfe01bc08d86910b360f2a08dcc99294232fa080c1950012158419483310322040414b829d0c16465408d84d9066614dc29c816302be0d749ab91ef14e20c640fa948712fa047449385cd1bfe166c566861d226654d43488cbb18ae329423d81e48c3b045c01e806f0d2232b465d8cd318da432464c411d9ea25284805411ba32a040414e829703220cc419481950012187408d811d022e0ccc29b853902c607d42e58314823706441ad829d052e0cc419487430666135408d81e08e87182c29b853902c60c640fa85cb124e3de477d461d86b646540c88101052e182c1508195001222d446c88cd0bea1874199853702c6057c9ab88c50cfa1f4c4af82631f31187615088cd052e22d40c888d90bea04543e545438d2e1f942a1881a87cb00e454f8851104d0dee7c883b11179090e9c18f27130623ec0da8920820304040ca800904860dec32c826f23de134429c833286f7090c54d919503220cc4194819500120dec14982510c16187426880d3066611a429b853902c60d1c1ae91ef063207d41f2874315ba37fc4f0474386620ca40fa832d03aa43e49b58691170e33446528c9903d6389230ec37b052606443058251065200243a180d686f7090c54d9195020206441988329032a002415388650666134406c861d06f6207447289490f4a1be4094893d036a512a40ec10115ca4e6c0ca8a9b048600240c882a710ca0ccc30e837b09a2036425991950c5a20740958aeb00e6504c568883b13c626dc4e389dd15db05c43114ad189662c5c65e88d9119a23444608ad111892bae26880d900d2010c9bf89e51d8a3c9c2b68dd093cb20ec464803310012076572819502022a6c121800903220a9c43283330c3a0dec8ca806f00ea20749a4808706ba0e0240ec4d10e420364259858b032209f419883290ac207d4a9a8ab7005e166c439881d13ca1f04433850f0d552b960ca81011536090c0048191054e2194199861d06f6134406c9195065a0cc42b081770f4a1c8436d83c90b521d8c303827902b643e4348890518c11b6e8ca84d10e4232ac27c86db119a232421788d08db713443908cbd13b220ec47d886713ba05f42818d9501ba1b6a3d2c0d912aa209c45888e512922164a9782cd0f490dee26880d903220cb4198834f06f6505c1e280bd02ee1c744138ad991622164569c6fd06411c76390832111b223243f2884f0baa0174635461d84860654004819115360a9c432833309a20404196833103aa523c196833103aa090c0ca800903222a6c15388650666134406c84b3232a09f4194862d0c3a09e42f7860703ee1ddc569883b1192278c38e847513ca219c2e98a388e3b03643b18dff00ce010c531871c95af38547dd823b1df12b4e37c8f27197a206c46c88ad018e17540f58e148eef1344458890f0eee252230ec243032a00240c88a9b054e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27bc4b4886b13b2253406482b38baa4a92025c055032a046c1998101001229c423a876f0622012c26d84d909aa1c4c1ad85eb0cce0acc33c42b591ce1f2a159c33302b6043c1fb939b02ed012e0048a71062204043b7825303fe04a40958055232a065408d8333096618b402584d709a21a7493682e701ba03e41a8861106e22d0413b81b10bde2a041fd83890b2a1c6424282c1036a0bb415982b504da27e4393851327a512164c38983090a2622159c2c105da0aca38cc92512522484242c51309fa121427387750ed90ace148868d02e207fc25983250e5e44a436a87250f6604141598615017e173c11f92d90eed16564228823105e206c452868d05da0b041478b570b291a760ca811b0666012c26b800914e20c44080815b0cf309d4562465f907e20ac1e5c7570cf9054e0b983ca80970024538831102021dbc23a8055032a046c199835b05ce056c13a815309ba1664025415386221ef4343404b832a046c199856309ba03640bb91eb00960024188810104a606c40a943cb82e21f6a173c11b032a0ff20a9c087011608a202ac19502360ccc08080090c5a0d749ab805500f205840ad827502a6136c26b84d3069a1a74173825303fe19cc343861b27de4c9412881b1079604a423a817700420164051865f10162674877865102e61abc49a43cb832a046c199815309b60404269800900aa058434e82e704a61a1c30d932504a2135c9f78673069a4d5c2b0876322c20f2c3f385a885cf1a740ca811b0666054c26b84d3069a136c004805502c204040ad827526ae0d74197876f0ec6035c17392990e320f1c0ec82a300e247ac04281ad0f5e19e42aa83211036532450847af865e040402a819502360ccc0a982e726ae00240b0869d0ede1d8c8bf871989ae134c1a684db0ac2074c3f385a30d92012405e90da85cf065408d833302a6134c26d80090ede035c34e8763056e1c64173826f04a11dbe17284748e334d5c0ca811b0666054c26b84d3069a0f1c15b82bd0d3a136c1ae862d0ec6035c03a82e70e32153441282510b9e3e4c10480c328551a760a9800900aa0584080815b04ea29c430691ef0d3a196c312469d832a046c199810104a61a7432c86248d3b19cc2cc84d309ae136c9f783ca8ce7087c10a8090879706c406b835d22c228942a68ad31049054e004805502c204040ad827526ae46540ca811b066612cc316815307961dbc538844704a645848f78659117e203c4f7886b13e6272447f87af1375111e2b0865b039d0f2e004805502c204040ad82750c16046c343800900aa0584080815b04ea182c1ae8319062a5124145c92714d5054e004805502c204040ad82750c160d748ca876f0632054c54c906f05160c54a2489271ff2405c74243158ac237fc110894e8517182c18c835d12d223344a68447036d054e004805502c204040ad82750ede0c6453881950c5a054c4f7896910d627cc4e488ff0d1a0a140b782f70a420b3433987d9225207fc10683cb0b8a27aa0a9c76f001201540b081010ac20c541e5815313b6169a0a9c05500121dbc538810102c20c541e591612a12056c13a83190c164d5c1ae819502360ccc2b0952b01aa2a8c2688a6902a604bc321859b124e084451493ef15aa1944546415386ba0154080800902c20f2c0ad82750c160c64538819502360ccc9ab91612a56035453481ff232a1584316864502a6166c0b78aad124e232c1088a2927de0a2c3b2869c8797158488c82530cba191218ac0090ede29c402a81610202056c13a860b26ae0d748ca819502360ccc316880f079645849a4806f2232094c0d68085057a0a2c18a480f86ba182c33e8319096601d440784f10d22021440e890910e2018c4e0481d80ea0d7433e84f109661a34142881d11f2214c47088f5121a14840b782f30b6e100c286909e903b0d7463d881d297213644d88812903b05bc1668063136a246c4e2852105e616dc1008a3e901f25c44b1897510b623a44b087af8d1a148420191d68edf002402a81610202056c13a860b15211d5e3e884f198e6098c656448184c60e4218ac60b06ba0c544ad891311d206d472884f11c910c561ae860b0cfa0c542fa948c862b182c4f789711262263c484867d036a1f443838e5081d7182c3b78481153901561ae9195032a046c1998101001218b418a831124da015426d84d909aa044c08780ed069a06c4883861d0bd604a423a81e105ca22d446c88b1119222e4129868d162e07fc4364055832a015407587af0ead1f265038f9310e11ebe0ca811b0666172c2e292d908ca09ba3abd5090b95177e0f881ef270503ae02a810103f24d5c1ae819502360ccc2b0862d01d65424127878304a241bc16e82df264a2c4c2d284d1078e3dd442b8381a7de02f2075c009062a49b407c8101062209dc30088cf00aa07e42f7935706ba065408d83330c5a173c07584dd04de17943b195230c7a0b9412680bf216a22fc0ec834f142a1f241c0802f02d61d5c422881b0afe210a075c31104ee180419984d10bc61184232843125b24a649f781af017644cc1e488f680ab0c540808009062249b407c827703f2180406e935706ba46540ca811b066603ac2e785eb159a118423285e70cb613441e38763223e094c99793ef0362177c02a87af04762a3a3d7c1b11a662a94a6a88c480ab06c4a388ec717ae) (q (ReplayFast.packedGroup 6 0x1896484881f0c4a1fa232fc9c1106e1fec312c03327cd16562f08599093311d406b4467800e14cc2658333083e0fbc84d832b02d219cc03984250ac2169c048821106620cbc233849920c64b1453891ef0d22419433385dd0b2a185e39085558aaa21622cac321152e22a224cc00709960ccc91d837502f24bc4a8284a888cf001c29984cb0666107c1f7909b065605a43398073084a15842d3809104220cc4197840108ce00bc91d837502f212a405f91a708be223c33386910b121f149ca4467800e14cc2658333084a233c20f83ef21360cac0b4867300e615842d3809104220cc419781ff072a0f94316906302a6165444e8499025611d40bb853f0cce02fc06c85cf12ca119c30888e511da21b4474461180c231e43a04499800e132c8318333083e01cc84d813520ca13dc8e692dd06de12649e594170e3a1e922cac00709960fbc1989063213614cc1958169012208441998425119e107c33980730ac2169c1f2862d025e04a429f869120ca0c843a089a50e461654304863d0bce31d419a45958ac2426c29984cb0666107c1ca8425095e4fc41b78c79138a26d42d689be88ef27044308477138514fe52888c48a27211c7c9881288fb033c090446f800e14cc2b0926d1a7e463a1f7c0070a66132c199841f084a426c22d809124da05a45388927064e01c40ea869107de331222dc30d03ed0f96003853301e648f418492eb07ca426c2658333084e436a1f2c00701e609e43028a71061209d414b829301aa14cc14a923b23de0cb430192eb247a18b41738333073a12a413084f7234e0e7c2e78acd08b6075c1f2807508de106c20e86f30d2210ca237c46f085228a455487fe88df01d43488433118a1eac52844338d2e50321f2c42300de0f321cfca4d073e199a1cec3eb06b10b9e264848d091217ac15ac1e100aa22c2138c4331f4243f4758419584a220fc42288271066211c41c85d306a610cc7d0413b852224ec937411ba6ee08f41b18fee820314fc3b840eba7de06c204cc02f007200d445887ef044606b202ac1b104a20d349bf837b086601544cf83e511910156762952f1ba2012e1b288bc8013258c48985b712e9001e0ca811b0666002402a8007009629c423a882d06224e5c04c815b07ea1a1c1ad84d705cd0266004804b08ea001c416939700aa065408d83fa809703ac0ca811b0666026426884d70202001c02580d7253217ac02a919507fa0fec1b88377272e06c48c2861681d7065408d83330132134426b8101000e012c06b92990bd600240b0815b04ea0b9c1ce8aa28133012c0038055032a046c199810100120d6c04c84d301d60b9c237905702c2021c0228a5f0d0e0fd48f78315272e1684505910508c209c2075c05502360654064800881330d6c02a81950236002404c80c982b60ff204cc101000e012c06b9299032a046c19984dd06b60154004846f02c2021c13a804514be03ac306861b0192209c4a480991161032606b872101920c84a64881a81d70404025819502360ccc26e8625000e0404025805500120d6c2378087008a297c0b0827500f2035c94c826f0bda26740ec876305c601645748253082607fc04d86bb0d7a416c36880eb0e420c8409d884e81d7209c4a48859116251fc3a3404b800e065408d83330202136c26c84d5009641bc94c826f0bca043ca3a8a210ec60b9c13a83190909012e0ca811b066613641ad84d509b6001c8ca800901b6012c17382b48097135426d85eb09b20d340ae815b02264b940d881e1119221cc458400782360024003815b032a015402583fc8193035c390937f0642279442785091421012e004800702b6012c02a9195032a046c199810106b649a41b8837709b2135c06b81b10aae17ac3d286db07f5001e0259195032a046c1998101000e0d6c934837106ee136426b80d703624f242ab85eb01921e94551872119560c8423e88691191001e025819502360ccc080800709b2135c268851301d6155e128824d0cb61792075c101001211bc0b08275232a17ac075439d8d0e0c62003c1010012012c237816104ea0154043806f032a046c199839d0a26011400382e70c1a1ef41fa861b0ec606c41a6939704a20f3c2c587c11582287a003c39d0a26012c02a800908de021c0379195032a046c199810120ae001c269834d0aae04d415b824d0b2a1a441e7826f0c491656022806f0cbe184433c86130e42291c6304557832a046c19980550012012c2378087000e134c1a6810120ae0e74022851300de465427c83c90d22197c30885950aae19e642d88e912ba259c3f884130186142401a91e68b2b15d4637446f80aa046c0ca83f709f2542a003c0090b2a47bc080905706320e740ca811b0666137421f8513009601548ca806f008a3724237824d0c22013c34e80071c5e397c5678d8a800f001c33c469d9026207c02e87da8cf32fd42bc8c28800f001c07f8e050eba37d2308c65f18e62e1c07f8c6c88df0adc223865d026a11bc835834a8b2b046c9f880088a27012c0ca811b066604042b080d501ae134c23282e7049e1e0c19382df264604d21cec04b032a046c19981010012136c26a82e720ae0ad4a3a848527e20e72242c4db03621f2c4f789691346233455e858307f23d22173c1010c0e19ec13a860a856b065408d833309aa136c88381010012415c15a80c98bd6) (ReplayFast.packedGroup 6 0x1a7462e825f16a9065e19e804507ca18b40cb836b0362110234ecc611b2607146dc465f84c609943c845c190561fc442d8939018217022add383179607145bf4555979e2fe40e28b808a93098c1329374888301140a988d9116a22f440d87e5109e1a3414880350826119c454844103b1119e166820b00ba027c5bf8755170111062c58dff0b3e236c460850b05a21e1c02f90e086d7065c19e80450ac21a5c521836b0882160c42f87f700be01744cc8fb311e11106406887100be01744e08fb312110e2e4b8858312b90dae19e80450d2e290c0cb83e518022f5c0e2836b0fe2216c474805f1f6625821b5c33d008a1a5c5f6877107ca4ef4131876506ae230c2b88c20832f0cf402283e5000e14cc1c583ef0b1610cc34b89cb0ee2290c5f68c0117ae065c0e284670882156c1b58795108a20ac356826525cd11065f683e512ba23c40c3875f0882245a1b5c4c50ab60dac3cd87f10daa098c083446797da0f944b68907030e1d7c4968441862251221b5c413098a156c3cd872b0af20daa219c045036222d445e881b0fca51b446a8035216e2fb4606879b04c61b54a7443ef808a06c40ec83ef117a206c45487e528da213c01a805d17050fbe0ec80450d2e1bfc3b88a430d3a272c5f68c01186e072448488f1120e23a420882650ae647921c5c04503624e5c1a5836f03b21b6c3488433117a53b41c3436f808a06c400385610b462a4c2d3865d03aa542406a8ad50642185c1cf8a34867b0f9400385330ac218b484d84cb0666109420f83ef01de1c94467833d06de0e2c09a84670b46169ca6c863d28ae1824493923b0a7e0d5c7bc8d8d178e11041d8446787de056c0ae8467000e03bc1c580d5067a1c942b0909b0a66132c199841f072a109431681d90d22152433c89270ec61a1c2f388eb093a12941f6890508da34cc4e3454993da0fba1c5c00707de03bc233833d06de14cc2658333084a1c9484d841f07ca18b40ae815b0ede29c4094838b119e054c2b083950d0e07e4252865f2306153c273889d10165044263882b104e1524417438b919e054c2b083950c5a169ca6c81d503fe0cc410e838b265a14fc2a08bc71c4a1c7c3079382875f03643b7817686df0cf43928467000e0fbc07785610a66132c199841f084a0dbc31d85a30bce04ac0ec856121360e5434880d5075e0d3c30b8a9718ca318c63383a111e90ebe21b909486df0cf43928467000e0fbc077853309960ccc20f842507ca158430491ef075e169c38c832f0cce04ac2f580d5086e4f2c1b794ca875f001c84d853309960ccc21291ef067a1c9423383ef01de107c0ec82e303aa4a5c566812b043a19cc06a923b109a13dc236834f156e155219ec0070a66132c199841f00e229c4003853309960ccc20f8073067a10942b085a30b16016423383ef0802426c1f2862d0c7a18ec1d7438b913a202c1c5896b12a221b44c443af862203bc0a98561072a14cc0ad92e50d0e12948c1854f09ce2274405838b075d139e10382130fd50ebe44e880b09fe145427383ae867b001c29984cb0666107c039807105c20164392846707de03bc0a9842521360f943168a2103ae07fc339814514e204ac09484750d0e22744059105093a12949e59183067a14541c584ff20be139e27387730e9d1c961f780070a66132c199841f0e4a01c4039872714424b145384727832205740e947258322001c29984cb0666107c2128725152618aa392c467000e0fbc077909b0a66132c199841f084a0764392832f0e4e47bc3338a710bba1a4406a872f13da249a39ec8f9120e16b4486472f83b2273a393c7250656001c29992c48e4b001c29987190e430c44962471983b2001c29984cb0666107c212909b08b60244493867914e21a4233cc1d918a6328c3918b5b192d119e00385610a66119c0c885990cf2093419382d3258a191233cc00708ce0fbc07785958b32064400391ef0b2a489a30ac5e301ad119e00383ef01de03742b0909b0a66132c199841f084a057430a80bf08ce00bc91d8379263a0a6c3bc81af0b4e01cca8482170b9e5414a65873d0bde04a433c865f27ce207c41b80610fb5197e32f89308cf34e549c288a50cf24f9c39189088cf3229499a93e70b7627fa30ac3ef02b6057400380ef0ac2426c29984cb0666107c1ca842508020f94316825125b2173c54981f5264e01cc99886910cf247bc2f287c90a261a1c14884c70bde1274252861522f229643d4833d0f8a0db48da46798ec61824493912b19a1119e003853309960ccc20f84250ac219e4a8484670b46169c16f90a303a9119e003853309960ccc212909b0ac20fbc0ad815d0cf254240fa88cf01de107c1ca862d264e119c8b6847523de1a4434384a510ae296409787c503621d0429f467987de0574003853309960ccc20f84250492092c549825308ce19e236dc1d9103e206c41b86110fb519e60ec83ef02b6001c29984cb066610940fc81b10451197e0ec89d1121227fc4e0880d00c216c43914467828a3dd21f7c0070a66132c199841f084a100484d83e50ac218b41f7832b03fe0cbc198816900f2024433982110b4e119c126824f017e173ca8291cd25ba0dbc1ba85ef20c6165446786090c4a04ac31d869112f2144c3e4809b24f249ba312c15300e615841ca853f0cbe1894308880d0fb6201c3fe84c72821))) (q (ReplayFast.packedGroup 6 0xd64493836881570304042808707ca001c29985610666109c2118429015602a41ce834b01a6249c1c681910aaa29c422382530606059c32292710b32177406a82598c2e09621c6c60906d306c43be88df116a2364a3685f307c1034e06080070a660ccc2138085073a02a405280ab02b6034a19ec8a52705046e0d8834b01aa4f2c50682b481a70304003853306660c4496281b107ca12a48d384f7029a046c23e80d3054d046e196887b084e10a40d884230696001c3168763145a0cd48fb88eb0bce0cf44e58b2111a6046c54f433d91b2130c3e143358852108c2b085a7084e06c41a58335067a0d5c42788c100c622a21abc9cb06d2234a19ec4290362108c2c791fb0f8a1bec04a803906ae16c44df433583620cd42c791fb0072290a19ac1b10e8251b4661414d84a644643b7813481830f9400385330ac218b419e80c101de133c1998401029a0e3403c839d095212bc3048311234e034429e846f0122105c19a82a1160606c40d7888f017e5414017821d00e21d8c2c485a70d2223ac3e28477990232a411e8cca866b034400384cf0ac218b4023906308fa0cc419680710ec607542d4842d066a1a44516942108ee1f1c53287e488df116c1088331008e418a1c6c14d000e030426780ef07ca14cc237926d0c1212aa144c7ef169a254a0a6c007018203bc19e84cf029a47bc2cc9201032229c49a380da829b14cc18886a50bfe12ba060c0c1071a034c144814c81a7034c12885e308e90536060814d062229c20c2c9cb0e3905360608a71234e0cf41a680450362150c00385330ac2053419981850d4a1c64210841b0d2e0e54328899a8e33272c2c946a58a660ccc1ce93f1094a05a234bc0070a660ccc19e80450362150c1f285610842106c1ca8359118e2fb43288a1d20f106161a680070a660ccc0c281b107ca158445e88c915921c64210841b072a23041ac88c5067e306460b83d7183d06160d88771181a22f4a36917d29c9053619e834d008a0e340d8854304661a5c35285e50c9605346078c090ee22fe45e781c7003222f4464833f0309053635284b30ab203041c682dd04660cf402283e5029a093438e85c50e3d1c862b58be68e3f272c38c471d97ae306c61b80192a1a05145c147198362206c45a88d928da0a4438c414d808a06c42598559000e11cc198827d0c424c9c2e6814d00e60e6c36a881b116a2364a3687198a922fb236ac3211396306c86b8c348d4b03041c6916d08e91a5e19e834d01820e3402283e5000e11cc2c5826f2a1211d4325862508661a5c4e5877118762f5c60d8c35088a1a92312c5590b9516562488686873f0114219869713964ef45ee438d81820cf41f280070a660e341728a7106220e7c06c83af06d617ac333939b0c4a16541994625923227dc15345958a664fc418880450ab20b9c248848d042205a48cd8090873f03045388311071a0b9419e83e5000e14cc51a85950cce0e7c05f86250322489a312c58b008a1b54219869713964ddc31289548dab170c2ad82528c4b011421986970ee22ad49bb8bed0cbe24e230ad33d0f3220ac2a588268b2b001c2b080c102564624299838d146a1324538831102520b9419e804507ca18b42e786590bba16540bb81d9017e54140d98a4112ca172420d83590952129c06e85ef03620d640ec80450c4a144c515868d13591726022842b03621bcc4e58a6c8b2b0b9402281530c5a05142e480730842105c467835903620a9c12981ff101619442ca45c9808a054c6ff81d7042a233c0ff821d0b2a1a5c19089cb02022fb475d89388b2b22d4458886d1171144e40d871911b10e3623a80c1867a001c29980c100e201bc28980d5071a18542f685c90c2e03542ca4615800e15842648333078229348bc85e7086e064432185ff0c510e3628980c100de06fc038839b00b20cf402283e5000e14cc6ff82e30b4244140eb81ff043a085430a84c9146a177492083c1082e0d643398763124e1df4a36838c8c2b035402286170642206c45a88d5117a1f9456482830822476a289c0c100de01c419e85130c9616642d09469220a185496c451380b2001c299862d051247bc36d84c906664c7c36a932724da542496c80dd0b9e02fc9f885130f9217bc38cc4c702751b6e06b85e504a11b561e184170ce64c9a363c1c517ad170620d8421072916562aa84668ab706c415345558322493229ec41b143a0242281c71d1161119e022844183620c8456a4197800e158432c826f20ee169426487a281830cf402281970512035406087db1026209c220805d0daa1a5c0d8881a888303040cb8007099a207c22081d923de196429e40c1867a065c14480d5000e133402283e5018211048f7853d0bba185c32c81d903621b1c4544441800e0dae29987208513001c0c885330b2a166412691ef064e4b12060c533099a0ccc2008191008a054c060893f127221643f7809905060174573846681830644022836b0182217c02e87f6818314cc2668333037e1a4420b8421058e0a2406a840102a6170426280c1006a01742aa855b296a218c437825f04ca17fc53f887481830b1c3ef88090ffa0304347869d11e604bc40385030a2a4d3a1b5c2c70512035402284410b821b5401c80350fca1f7c0d680c103fe0daa36ac55516fa08ec5bd4441858e0a244ae885f0fee0304105836b95ea) (q (ReplayFast.packedGroup 6 0x129c077812b0ac2108c1ca834b07ca47bc49386090cf2166447e80d50c2e0edc6fc945d1c1d028604a80c1000e14cc0508333084602c4095807481630304033814d000e14cc0508333084e0d64058809507ca13dc25484a702ba046c31d82e30c120644129411b800e0284299814d01820ccc2138359012a13dc25480ef015e10a4211856123de168c1b58f75023502860a6809500620f9400385330ab2132426684cf09960d6427b812b01ae059c0ae8491014201d4898923b0ef2185c343825882070a8c30b87c102061b3c82d8751027a217c430878910cd0966060803103f605348f78dff124e0f82050c00707ca00c40a684cd012a13dc05081678a664b7493686088143001c24884cb09920d340a69357012a04ac1ac84cf0a664fc4050414d800e14cc0608031083a025427c83fa812b00c406080070a66025420e909b0666547426484cd099e10ec05581672a16035c0a6848f017644c4550822325b217ac02a87a482cf001c29980c10062025420e80ab06661584538806929e60e5c2479082829b001c29980c10062025420e80ab015a053419984cf24761334264950b026a123c16c911907ee0a6c96585eb0ccd053600385330182025420e833323de0c442ca94f281570ccc2678166812b00c406080070a6615843168399012a11d48f786472a160c4407781fb01560ccc213842308520d642d193f1258a3d8424e8075016728b419a923b27de0a6c06a85e711d6283449783ed0f8a26da055c031012a47bc18880070a6611d42ca950a812b15841cc80c1000e14cc0558763012a108c0348333146a1f8c265834c812b00c4055926d01ba030418881fb000e41ec31e83e50a6618b404a842907062c641138dff066628d4017923b007e54dc1a48059216a053425984cd0922123c14d827d075e17342f5858b048602cc4118845105e207c413883b04021a3458b886c816717ac0b881070d9e1d4405984471d8a096411e893f0f12250a12ccddf0892113c7c740b3816609942ba8fa0816715b4814409581561d8c3b7803124da0374060831103f6001c83d863d0ac20e641f2853327e24b142f78491094a0ccc213834b012a06140bb85a7017e199c2e782590166088c19e89a10a26272c3be8e65266a300212cc5cf017e00c4003907b01820f94316814d016a0924017854f04b24f9c30a857d106509664b8898f0a96255204ac0070a6602ac18880c1006207ec2b092c524da4fc42488333084e12943b1876f20f618f41f280b1015e019c0a695350362199c19e85cf012a1ffc38c8e650ef902ae2b08399006203041f280070a66192418181fb01560ccc213842308520d2c12c80b1015e44640c880d284b30304018830303f610a4493842708460d642b0800720f60b6453883e5030a169c333867904b244640c886090302295a12cc429084615840c285a7124e109c1a580b30446034c2cc85dd01b2185c707947328ba37e2055c0c100621584324830303f6001c83d85330ab202ac0b3c0b9016e088c91d40ab94e200c400385610c920c0c83d84c901ae132c2998559167e34fc2478491099a12cc1cc83e50c5a02848988075075e48ec6ff8779124e185c6ea8e1704ca36c2050c0070992035c2658559078e0cec128825880630304050803102ce02ac0348762888f26dc4e389dd0c46278a1c6c26310d2252411589828157030404380a102ce18ec00380ab099e132c01891eb099a12cc31681b1071a2364462881b11822bb4468438d800e02ac26784cb006247ac0d883e50182021c04280a10146059c31e863b216a15841cc8533292e0d642ac8b3f099a132423981e10642094416f929103ae173419e89cb02b6195c07f8c37185a1b541d08c1a867b2e8419e4167800e02ac26784c90932001c05584c9099a179426784cb006247aca4b80c1010e0d6412881b1056900c600385330156133c2ac80c100624a7443d821f1c2248ea018c0070156132426680310bca14cca4b84cb0ab22cfc26784b307ca18b423a80d70db6059c1c6881f11d2242c47d890910a6239414185d31e4e099451c438d800e02ac26484cb0a66156459f9497099a00c42f284cf08ea035c36d81670c2e0e3406080870ac213942d285a9044e49443f1438d9b221be49af894882cf179406b86db088d00c600385330156028418894970182021c26583590ab22cfc26784c90ac218ec1cc838d0062059c0c2846f04a6088c053837b27a911be17282df0cb6035c223c61706d10616171887a82cf1f8c9c18f151e22322c748945d07460714a2788f50cba21ea018c38d0182001c05584cb0a66156459f80870ac2028431d83990fc618f43258311292e133c26684c9096602141f2862d02ce08cc2ab82df017e035c992825310f6056c2e792910446029c11392dd0bde0ebc2238263270611bc4e5818519263c8c74c8f452a1a00c4452446fa8da235446288ad0b623d1a223c6570a250ebe41581711041059e05080070156133c2648166871b030400380ab0a66156405084cf09920cc405e923b0536059e1d787628143030404380070156132c1ac8533099e13240428167247602841c6892727de0cb414d909102ee185c1f0cdb10af237c21c6c0c102ce029c31280aa86d31a746ef88fa82cf03040438085000e02ac26585330ab22cfc26683e501a6089c2e540d38c12) (ReplayFast.packedGroup 6 0x1ec990422d811a13a4543822d1acd105604687eb09ca1ff20f6ca33081210544e640a18ac20e5409e8071289209bc6ff82e3008e010c04a892706be00bc018808d00b2001c31684010aa60de41ba80a1234e033c8868a4d03da2a4c2ee81d70c120cc490d80dd08ea1ae451987eb0dde13963f8818709d22a1a24cc7ef0dde23cc69940a1808e0dd42a98401124e0d7c021802f011a02848e684a7221a03742f781ed08ea1ae451987930fd511d63db90cd23f225d44eb84e929d50ede018808d000e426c2978047066627ec20b83b708ea0ac42ef87eb006e245a23ac34b011a0f944e58191268e11d444f8809137e26a450289df0a4a231c34484bd06a242aa23ac58114e626ca1f2c0c118022f5c5f68c1b003244f21dbc0070a5e0ccc20089fb213600c404685610c761a1c9628a830bde11040fe85df06a224b43f58917126200dc14784c321750dae8fc8671114217cc44342cb84de0b8c6ff813d00b21f941b582150596075a1b5c8d5082a084c01888790c5a22b403d809b0d721edc866836b0c76234428c932086d747048fc88de862b344c6b381eb1a4d0b2e1378dff11aa1f940188879027a0164003858b0cb20b2c456944903f20ca403c808f0c562d3484d946c859723543f2807b169a4ba42d888c521361554a36426f827a0164018862d05460ccc1378421265e106c2128071011e0b840eb858b03f20b2c18a832913ee0f8493083350b0a236c46088d9117a23141b5868b09863a6a19ac08f03f227ec19a82b10fb90dae43c87e5115a236c46088b9040a01ec1628b64862b09bc09e82a30666108403882e108364cbc0eb842506b2001c2b081d3062a0c1433d864709ee446a165c2a3066604f4210932f03ae064450d862a84df0a8c199813d00b200c4003862d04de2884165806d076e105c04792e506d606449628a99124e011c4fd862b11b6213c2e78f9286d7105c223821d13ee06ba165c13d054609bc51083330802016401880070c5a01c417081d703fe0cc410e821507c24b1421883e5011a179c23a849905960dac4e089430afe12aa165c8cf113e27fc4048953140205b417c828f01360b2c95b436b8bce0dac4ab89550b1a15fc6b2436b895615fc406836b140d12ae69b8d03047a35a224cc90f125a24cc3f5836b123511d62f384e902ce0cd42ef909b121e24b4499891b1262245c4e5850b0b1a51320b3c0b32136059a1f2c8790fca22b446d88c111aa22c403d836b859616345b2426f8ac24c7c2d14185800e133c02284cd099203641b5413d827a07642d083b7000e06141378aa126120f92137c185027a07642d083b7054600c4003856104de105c1fb83930c86191c182868728920234237418583b204f42d0856128ae41d40c2864684df00c404781f9027a07642d083b70b3e001c2b0844703221334315862904de17fc2f081850c850ede00384cb076d111e22380b288df105c1fe8453891a0cca223c047011a0cd422088ad11aa16c446243f7967e0f220c2c00703b204f42d082a3030a0fdc40c832b0d0e1814962803105c221ec10a808d043a07fc2cf862d025a13e48db8f410166011c04683591016153c27485b1115a11064e580c087ef076409e85a107c315848f886428547001c2b085271b09061600382a307c204f40ec85a1076e0f941fb804721a6167c018862d06660efc2ec808f03f20614a2a8331024e04cc05f864101a6249c4fd865487ef0a841f6c21d035d0f960ec813d0b42158410f842328aa0f921f0c13d03b2168415183b70ac203541f080450092108ca2b83e5a9c60cca1f0c13d03b216841db859f0062001c2b08aa106d6064431586290f5a09bc30185ff06b203d4321843725550dae566836a876f001c2b0841f236e3614199436b83622b542a1877113962ad49bf8a43180230ec5eb8bed051a24fc4aa9517098a1522151c1d9027a167c00385590992133426784cb04de036c30b8221253a1102110d3ef008a0cb443d413d827a0884a2a8819030b00c4098413d83b200c400384730ac218b42d18a9329b20b8c0c281d5011a07fc198821d2a120a8c2a8852f0a4e14c4493811b06be04cc09e836b2552522c1a7836f075f13a444a87fd00f624721b7cd6f1a8e341c3ac8d5c86d7010c1b5916b06dd04f63f288c1081e04f21b7c0f5011a1e2c1b7814d1a0d0dbe274879f112a037c4b1436b8086233c4fd853e854707642b085a305c6075419881851526001c1518333146a133426784cb06de0d269928176867722243f9807b12290cd627485df12390a8e2ac840103b22a4c2b085a305c60754a84821d066207fc01894d9030a0234003862d012a046c84d8927027a27ec91d92f102ce09662748d67045a345a0b3c947152a3054777414d8ed22e7209ec92710f21f9446288ad11be230446a852523f202041f187d482370234023862b016647044e580c10bbe243c48b87eb006e4dda060c2b1173102ce02380b313963de477740b3811a21e43f288ad28da114a050c55902160dd42544095923e00c600385610a66030401880a1163202ac2118095016307640c285a2812b15840a680c1000e14cc01880a10156108c1ca842706b2156458c80950c5a169c27b812b095203bc0ae81fb01621d8c1b580b2816303040188007012a0534050853301561564213835909ee12a40ae81fb1632)))) (q (q (ReplayFast.packedGroup 6 0x9bca518ce086d700c4049814325fa0b340c881430062024c035822d11c2220448e89130a9624c4a6682c70a461a3415086cb104508b60f1823d045907ce018809300d6243c4a38885127223944aa826f02da0bd429182010d1a4c8437590cd0e1a1cb416781c312ae07cc31e85b712b10b360a18031012601ac3c191190446089c14082cd045a09bc11e8953128e24e43fc88b084df09bc683422d845a35ba166c8e111022474489890f115a24b40b682f50a4609fc16394ad219a055a140ccfb03c653344874143a6ae00c4049806b000e0ebc0cf828103c61054440891d06b20bd42a48531054614f471c82d90cce152c0a1858b059a1e0c88c8179044e09fc491836a859b00c404981e3000e0ebc2a48531126e14f444082f5123a0cc413e819121f20dac498805907ba17cc7dc42818062067c1d7809305020aa4115813102f20944a8482dd009a093c0a2829b26d602d2140c031033e0ebc03582811102247448a82f5056e0f6c2a5814306d609f413f878302f1050e47082c7059a050c0bc454b80d623840ff820d25aa24b21edc031123a24541d79357000e0f7c1ee83db054615241ac873a87b700c41d7863d0fea249a166c8e1075e024c2b082cf059a0b1c499885502f245b41289509009a54d40a2936a86d700c4440852302da001c3168a3f126e14c443b863d0c8217fc2a48933125224c448b868b0a0210142618736850300c40cf83af26ae01ac003862d0bbe0bcc2a5855f112a21f4100836b10f2061c140938316923cec74e83d907b6070c7998a3f06b2229c298854886d701ac018887d075e001c3168223223209f40c882a10536228440b81790d1a05c426382c70e5a43743db86ad06d6229c43b863d0bde4844451455f8bbe00c40cf83af00d6020447c87f5139a157c88c81910b0a06c40c889d1007e00ec4cd80f5107215f406f8e7e8b0b23140c38a951e8d157e2ef83af044654244628179030e05f474e454b911202044bf45498996109c199453d800e15842938f048a33177c18d8f7e895712ac18a890e8a17024c48e88951072037c3a244e9899a133c30480f525b905e648789470102221209ec0db02f2185c6ea8db11b8a361c66e80a184c6157a035c031000e04f4050806700d6132c21384e8892b09941338e3c833f221c4b18081122501ae09e80a100ce01ac10f80070696067c05784950a164fbc024832d0536075c28c80d5159a11c228cc50b033e4fbc050821f065a075c09e806b0ac2539c0cf850b00924fbc14a813d0142019c035834b015e1254003803101ea035c14d8617037e00bc13e8519066612cc29e853f012a182229fca471bb215dc6d2453d80b24e844b0882b1272143416490ca8a3314bc298948b06b21824a59450b827a0284033819f015e00c400384cf09d339841994495800e0644266921f27de0ccc2518495054605e447e859901b5105669981e31239067e09e80a1033e019c0189449060204c20cfc13d014201ac1a5821f037e00c420a83830176067c0d8841d06b2139448b892d115a2a7c2c088d30b3a0f92272c5df13f6124e462808110f1105609e80a100ce01ac018800705de024c29783330992133426780d7082a06c424983210c2e1b6c1288f751bfe2a4a249c0d70696213c464881b117a2304061833f08eb369c6f181eb1b75105603380d700d60d2c0df92e11236245c490893110460cfc0618da71752372c01c88ad0ada297c32f82951225067e035834b00ce087c1c180bb083a51ec1ac9301076e245c48e8a87036222b4060819f118d0ede1ac8373041e0a241b18d0d073f07ac69042899a1e07ac691420f935216c44cd40a18062001c0508559099a133c26580450512083a1b9cb8f03d62e32144c1dd011a06c4a2380b30676177c18a4215980207a45cc420f800e028426584cf099a1564107804513ea150c1b98bec841f001c05084cb099e01142a88559167e133426484b3027a01640188289036201140df854306e62f5c60d8019041e0854a2481f90b962884183830f00f2162c304839e86e70b2c10a85cb0677272ca36420f8a8601145eb808d0fd6245c4908823115a2e64107802500a6415481a42cb922e24c42c188ac8513132c26785510ab22cfc2668045036201142a18c01179a2fec0cd8bfd27d251b2137ccf903d633da12cc1dd0bbe0234116cd2d03d634620b3c4bd2155028613782e31bfe04f402c8031000e18b4050821d036206bc14a81d7005e0ca40c889f7053616841af909b011e46cc97283af02ce1824298863d0c760ccc20083750a9e12648c184e711ba202a0b3c16722e2249a0b3d3071a2d02861378dff027a01640df80070ac20b2c05083291442162c32c85a10c5641bc0b3909b0a5e011c8c689cb045a0c0418381f9061e19249278079261a0a245ee84a726ee10dc1d886e104562d344c5422d808e27ec194862b139600c4046811b08820f9431e830b0bbe0cec1d889130456243a0b3c031000e023c0fc8095124e09640b340a1859609bc6ff813d037e00c40039449076e0cd402380a100da07b68db8132814351241378dff037e0b2c1db813d00620cd40238043012a249c1af808d00b2001c239856100e20e5405083330a22051488681ed1c72124c1b984a11fe611ac51885eb02ce13a41b741ed866a00bc20a81ed0d724334116891d112a) (q (ReplayFast.packedGroup 6 0x499c072832b04ee4bac2518491066603c4197916b00d600c42b086450c92199c2e181430566169c0a5c045082e06c4366844681cb013403580070ac2039412982ff0a7a191432486670296073c27b826905660d6420b841b0b4d0ace8db84250b4d09a62ac91cd04e6129a0e7c333146a133c992414b81ca1584026825305fe191433386490a7a0c1c003916b00d600c4098817709f2052c2d392d500e5052e8db859b00d20f0c04681af07f6111a072c03101ca0b64172813081cb15840e740a38846107c210846680c7001c2b095090526545490c824f0c0a0b7c322404d80d6001c026852f04d2018c039841d01464e5c1fd40a3800e0134297806b04d2018c039841d0666133c2668075213647ac051832705ba0b940a581b107c20b9c34340a380c6001c026909b0a5e01ac1348073083a0ccc26791eb014601d407282530566051412842b3809a01ac134806300e6001c297841d0666133c266855a853f0904a98427d81ea221449c8949104e037c43440e580c6001c026909b0a5e01ac1348073083a0ccc26791eb014602cc01880f5099a13242b08329049e4c940d882e72232469c9478313067a169c04a86fd0cae26442d98a63129102ce04481f880c7018c0599509053d02ce003806b009a09a407280630166426c1a5803101aa036c26791f308d102ce92d869121360d2c297856104a202cc2388617099e0ccc13e841b053225242d39459128631e4a2d427d920a32141208c7681671a44830406381ca001c026909b04d214bc0358031016600bc13e833309921334267947501ea011412880ab0c2e018c1cf8c6880c70d2c1f2847507de50ac159833f00c623c2159c2511286258415989c087df50bc42f43e591c22154031891a873f15cc9d5427d8ac2100420e841b05de1a442d38679031a238442a892d0fd6246c28691e70b2202fc4978251121d06362ef8c4d03d6313a059c0e504d2001c026852f213601ac01881b101660634199841d083608a20c6c4cf01ea0632059d28f213614bc2b085a70aaa09f419d841d0d2202cc2b98c9284fb0ccc05e84cf07dd039613e80e503610dae10b8b2903590d2675381e91d390ae60e681c51f05096643e807b0fd107ce03089d481cb09f4003804d2136158403582690572107402282a103e6106c2d38559080200bc29780310c5606bc195832f042e05dc33384f3272e042c06783e103fa1a1c1a885ef06920dac1cf81e30bbe09641ed8745047a15b4442893927063134072936c873f245c498857d12590dae33c83e506d623843f5806112350dae0f1839f06d50f9633c83db1ab251746b6439f83d23d3c74e8e3d047a008c9b6436b8ada4e0a1a4c4ab0a32244c48b8921126212f414293ae857314bc84d83330992133c0228223035e0cb414d909102ed09f6003804d0a5e426c13e82b7808e48ec20e908a84fb001c15b924d000e013415b82b904d2426c03580310ac20d2414f808d04fa0b74172842d0b52456419d80b30bbe12aa13ec269000e0134297909b00d600c49cb827c853f09a4026806b0ac248b40fb85a7064e199c14f4349800e013484d82b7057209a41a5852f00d600c42b0832f02ee4e5c13e81f9245a169c19d866707c2495c1a4839d14da033c1b587c70dc228ac4cb806111e10dae45e88a911921f9446088db00c216aa1a4c52f066612341fa42b98a5e107419980bd0992133c1978348856f09a4003804d0a5e426c035803106520cc4196819103ee4e5c92f827d8ac202341fd841b0b92169c19d80b303e6199c25585df085909a6003804d0a5e426c01884172a3a0ccc26484cd099e09a41e483cf0726162c09b951b05724c9406c8331053607dc2e5923b067602f42a1808d08660f945c186c7180109a61348031000e013429784170666133c07a84cd0992426c034804504fa4c942ab81b10a860b9c9bf8885127222c441380df157909f6018832906624a1c12b42698062001c026852f082e0ccc26780f521360634099839307f61e041fb4257800e14bc3a6846f07260ef459c418d8992133c06b82510c2e133491d82e7064214fc45a404d80d600c40038561009a07e4366808f064e0c04187829f0a7a19243338143066613dc2744143885254ca026c06b0062024c0a1818d009a2384440891d12261fac0b682f50a46102410581570dd64334357809b00ba215412b81f3121e0b1c13f872d16222c2c11e8b0484af244c44080f510460f6c06f81c519c901360c681430062024c035862d03c609bc1168269056e09f40268947110a24e447287ef02da0bd4291820108124c8437590cd0d5e026c0e281cb27062c2412b872c84fb024c137822d01ea142c4b189390f060a6c2da8043029a22d2134c09304de08b4098827d04d207cc07a850a84d324f44a3888504d223920f9c2dd009906360a193570062024c03580070c5a07cc098853d0a920d6420a818d0a92244c48a822b121e0944a8482dd049e0a6c0668191247622b496a8440831b15241ac827d031a4c0a166c39f1a8d09f644388e912c6256c134c523058206d413441f38062024c0a182b7059a09f40c8836b03e6013414d80f50a96142c45a89630b6a062468b450b8126078c3a2850b04c616d468b454b8062024c07a83db00d62384440891d1226152c49888230a461a3406f86cb038633921edccf719f6) (ReplayFast.packedGroup 6 0x9842b3831483cf052c0ee804d00d600c4003909b0a5e0ccc0cb82ef083a105c039834b272e06320e4ccf91a4a34a4a2e8c4e8297177c03c804d00d6001c2b0814b039214bc2938531150650140dd849f225604720e4c14b03d207cc2ef804d00d600c419981971e96071c43e82590102107447c414b83e6177c03c81dd007e0134035803102960ccc0cb81c9083a105c0398259057219e20e4d38303e6177c249819b1efd052e9c181f30bbe0774026806b0062001c29785270a6214f4a028493030e06640cf8c03029621f404088f882970ebc03c82b90cf205f40bc80ad243100fe026806b0062001c2b0862d0326052c0ee81c90aa6144429785270a6214f40498a83280a0aa42fe892702fe0ebc11180bb007e0d640dd95451ee106ee0f981e91e963cec79981c707b223e20bfc1e304de35646b68d2b1a2e2c3402b81c703ce077c0dd890d0e02110c0bf41c9800e15840e484f9150507ce2ef8348839300c40a581dd06660bbc026806b032e001c0f9909b083a105c039834b031a09642ef872305723bcc0e48ea6831b07741378261031a073447a8897074a0eac6a041cd838a073469441f383e600c40a581dd06660bbc026806b032e001c106835f0a92107c1d7807304de09840c685b111f21bbc03089b484c335b46ac945d0cf108360f980310296077419982ef009a01ac0cb835904c20b1c22e8591041a07741d7808108462242163c03100d601340a58333032e07cc13081dd058e0ebc2ef8423136a16447c181e91e950b1e018806b009a052c199819703e609840ee82ef058e108c4da85911a2a34a40f58d6c858f00c40a581dd06660bbc44a82f906b2001c026806b032e07cc13082c7040e16e4200842b0ffa0f3402c809b0d7243341fd9505133606c44fb8315008a15f458189d1093a2bf21fdc4a901ba0542163c359040e1a3c0ee833305de0d2c1e081b308460ebc25a826f036227dc220802f008a06bc44a87fd193a443496c82f90d5e258c4a3827f058e1a62130c35903ba0bbc43e88f9010216c497f8a8683ef0d8c1b0940883e700c40a581dd06660bbc026806b032e001c0fb826107f64f4420d842906960d641d7807304de07cc47a88f9112e22ec543818d03d6517469241f3888226d40f987fc87f70774177889f120e26fc216909b083a0d2c039880907f60184391442d939a0204137844106b20dd40d8426183ba0bbc3a68421083e108c4e6890706b20ebc106c44104dd07de026806b032e0ccc0a58031000e15841308a8303ee1084a90841f08460ecc44f89cd06b2129c25485ef01ba28bc0d889f7140a011408581af0bfe4b649e541f783ba0bbc2b083952136107420d834b00e6227c4838809137e01ec030818d1175052e026806b0062001c2b081f70296098454184ed0666065c10685c112590836199856115062384106891d2a42107448d87eb00e616440309394841b0ccc440856107a20e5420f842306b21fac1d784a901ba06c401780450216327488686b912264334a75414b806207dc440806b11c20134003862d085a154c288852f0a4e14c448e9405126e0bf42fe892d124e083420386750faa1abc3cb814b241e164448d414b836200bc1518553009a22fc02c809f0fd601a40a5442d80d607dc470804d00620ccc0cb82ef085a109c2118429083a246c496891d06b2164422ec45d08d23fd41ee8fde88d30f7c1ec900488cf3bcc76f83d71da911762208d04885b0bbc470842d0e9a107c48e83af06b211046838cff07ae33f2220c4411a46071c6a744418882071c69583d71a49110698b8d6c885b1fac47080731236018439183fb06960de40d843fb80c231e49c941f7842e07dc19481ae87df239440f80c711f505b60b68171102d07b60f694770ba225521f2c10b02ed0f860c8914687870c04a49439f81ae036c14e878286d31324a8142b388764b72140c68b0d1a281a134cbed0aee30f212bc63d1171067632b819d01be0ec4422883304ce098c3bf42478f8a24bc22e847719363b24803823d07463f6a0f6c5d728ed0616474817d1271052e0188e61000d03969598ed2814736cc031c5791be5013603580070ac20134031926701460cc414a829701ca052c15183e10c8648ec19980d5225a12cc26586170642172c3e1414b81ca028c1988329009a0a5c14a832d000e018c8b5806b0ac2199c0a5818516c5073e4a385b7121d06160fb8031000e061404980b9254201a40f64185a13614bc02492a1066628d405e80d9077a0b9c1fa93a904f1052e051832d0cce0394198832903ee013414b8295000e499c031806b0062010c046814b0b36073c84d852f04ae061419941cf811a0ebc49383350502341c6b7823d1161052e051833101ca01ac2b08b6281cb028c198832903ee013414b8295065a018c003916b00d600c42b08e7305de039433381430296169c212841b0a860ebc19a8b8b116208b4456414b8b36107c20b844681cb00c40518331065207dc1778007009a45ac14a82971ce61564933806300d60f8406a9133016a47cc2368617282e0c8428140a3800e0134933806322d60954035803108e61584072832b065e4bac13b84a301e2124424e84a50666073c154814b0cce0f8432180d509be13e423686170146091c03a834f208e0da20a5c32b0ac2170c0a185a7083e052a0e7c04d000e))) (q (q (ReplayFast.packedGroup 6 0xb1475143cd82e629fa1e3c2c50f990eae23290b2845b08b413743a583fa10521cec41b0de50e4e13583f8870f14543984371898247fa1abc3712a310d267c694e4862f154c6a642fd88261b0a0f6c43f03d90826168820885f310fc2a342a3900654820d0c0190341098617b8a3a83870b64aa54141862e05020cbc60b0a621822059c1d9043a1c1204dc2671e5101ae3068609239a14cc026c4cd066500fe11d8d06806315b42b48be7091a2fd2003c007009a00fc26484cd0bd600c4542803101360134003803f099a13242f2864b0bd601ac2a881970996156459f84cf06d202cc53c81b10a86070a059c0b30089070e11981b123560cec38e403181360134003803f099a13242f2865b0bd601ac2a881970996156459f84cf0966158401888e11262208c48b82910386246c1e383cf07260164130824d017e44443f584130416476a130c91710460a6c91d88ad059600e412b41c3800e00fc2658031122e133c41184c91242133402685eb0aa2156459f833f0386155c14d923b129622b20e1c007007e132401889210a0a132c48b833f099e208c2668931052201342e780bf25a600bc01c81b1115900c60268007007e133426484cf0bd6132c018829b01d504f60b68817106620ec52988490d3620da072c069079d0256141829112e100c60188007007e133c0b684cb099a12cc2a8804d0b9e01ac91d8095091a123c5a08279040204f4467833b01ca21e446c881b116a0be4148861901be1ecc7258e29038644a2072c04d00d600fc2a8819704ae080400384cb099e133401889fb033a00e40724257944e2f5a0cec279102e06744154245833a223209ec03f00d6154402681970ab2171204ac007007e13342658031099e05b402684c90bca01ac2a88197096615642e785c5119e0cec04a8879115222f446c881b11aa0be410082910c3210443d989ab225247041608256812b00fc2ac8551000e1334265804d00d6065c2e284cf247613242f28b3f0efa04f404a8a6e827b080c003803f099a132c19d84cf0aa248ec026806b032e156459f80e506ae234c54f80c1038e2ff2072c007007e13344678031099e05b402684c90bca132c25985cf111a26a44d6883305f216bc148861913661ecc31e9129058225da060c8d30b3a2a7a04dc04d000e00fc266806b0aa2065c2658559167e133c01883590182039404d923b09ca23844988823122e2104456409b800e00c4035803f009a15440cb84cd099217ac2f2864b0cb6026c14d93ec81cb030403c81f88183001c018806b007e01342a88197099a13242f585e50c96196c04d84cb0ab2133c1198b3f018248ec14d93ee81830d640d880c1012646ac19d80e51fd615e47a240e583620d6407288a911e223ec4698a9f067e5092072c35901ca071c9c185791ed903060d8838303ce0cec6938d65038e340a04dc4cb06b215442ac8b3f099e023c02281b10a86026c1d781e717362e3c0e38b8a8137132c26681b1046615442ac8b3f2356426419d824d0e3a0da201fc031013601e4060803f027a10a40fc83ae839326d4448807d0ff5052e43e88f900fa1fa209ec04d00d604f483b803f0182026c03c8031066614f412c8ead075d04f601f804d000e10844ca83330a6250142e2403f8182026c03c814b007e01340358031000e158431681c90666149c29882a30a7a2a0ca0282a903f222b44708881123a24b41d78927126e1bfc20391f90faa1e5c81885bd0b7e245c2c8857f123627ec4988b6f007a064490f8603268e1664122813c839303042a981c88183026c03c814b007e01340358007213614bc1998197083a106c20b8073008e07e445688e1123624b43f5859100c21d0204dc14b007e013403580070136426c2978333032e106c20e804704c207e4456892d122e16040604261882e0d2c20d841d008e01cc1f4930d04c222a44788a2b0fd10986023807318f60bf413088d5117a1f94460838706ca01845a6426186961d047b2826085fb0d2c023807314b609843088591101109861a58561133228ac3fd409b829601340358031000e026c0e485270a6214f4a028261058f024c18086cc84c307e447089271a0e35b40e38d2a8393052c01f804d00d600c40038333032e072420f8423008e023c19a81f9115907260e48093011e54ec1ce86cd01520294187826111521cf44fd4261869615841ca8261118a27344da859105633d943a042618696098446089bf138a16b44fd426198f609844c6859118f226a41d588d284c33d9452a41c98ac20e540fc88e1123a246c496859108ba45441ac83750a9205fa04dc14b007e013403580310ac2026c1998197085206a42128421011e0d2c1ca81f902fd026e0a5804d00d600c400385610aa61444293853105462a0ca0291ab0b9a23844408093123a24dc0ff822705fa1fac20481570dd61abc04d8059117e08340e4425986024bda106c911038a071c62841e7915223c406082b1118d05fe03988ad11c2246c30887ea8297079c0a580070ac2083419985110a4e14c429e8a8305520134a02803103ba024c035862d02fe1714493417f9a2e06240bf420d806207740f38093029609bc01f804d00d6154c0cb820d0842107c2118359008e0cd445488c511aa073422085b12482314a106c561072a083403980af084e10a41ac834b076e4c02106c26f03ba) (ReplayFast.packedGroup 6 0x32740b98b030d761abc05f905b25be483448780cd10a9059e2bc816686d7059c2bc808902ce191c13581b10a8615c45f8426b949611c20b3c26b0c8e059c13583570c8215840ba8089075a11c45f3836b0a85190626f93830a5e0f4400384fb07ee3c4c79b93df1e590fde243930c86af022c32e813684d7059c2978007122e0fdc1d6891308e2208c33b930d07d6114c1ab9269099a19041358931126e4ccc2f98db51c8203fc5fa46779c662f9c06f80351102021c3f544718a5e001c267927120c64c34257832926550fde0b39383000e0fdc2678655261a2454a078f1287ef059c9c1852f000e13b48f5882305de1894440951d04d63c4c7198f371d2a323c06f81c5155509ae26480070ac205d424383f709f615fc49484711e3d059e13581670c8e245432a93ef0ceb001c33b465580f214bc00384cf0666189420d8417083a05840978129125a011c3f582bb1252215447782a123420af452246478112011402382a1042e06ba135c1670a5e001c1d6826b0ab2105c1f5841d095e0d2c323874906d6182493886750a861962323c007122a245c48987eb2a8219649388035104509ae1d6852f000e158419984cf0c8e09ac0ba84870caa13ec32e89171046244c3ce8039006a22b43f58223035a19de194832d05751976003808b270d09ae2978333099e0eb40b3826b122a256c044865c84d714bc19984c90c8e12b421d84cf099a54741d6812d06d206c41358089060219ea135c9171046244ca61826b093d191e2978333099a0eb40b380070c121d24aa08914875b001c13c8a4b0c06191c22983ad05fe0aec338c32d04e9191e20d83eb0c8d059e154865502ce09e497586030a4a199c1d6841b0c8f10740d885430ce10eb633392eb04f2180c2928007241614bc19984b3099212241d686770c8e0c1c33dc543143a19c233bc2790bde245c4988823011a1fac1488161082600d413a93af052a0b2a1d6c079000e022404380bd122e24dc4408921026e04c402c806924fe13ec48d857f0dce0e2420585050ea20eb2333d2eb0a4a012432dc295035d149629784cf14960a5c19980a9239d059e15486550a5e001c32d84cf066612a4257841b082e1074333891312ba25b44b087f10e92022c347860912ea04dc44392710a4a10dc017816712cd199e32f82631f3d196e15486550a5e199c1998417083a0d2c022865b0ceb0114489895d10561fc41b58035116a231c61046678552195432f84cd0cce244c4ae882b011201143f8922d036200d4338c33b1841199e32e8089010e208c06f88808cbf001c7298e47055e39ba32ec0450cb719640d885428cb3302c1318bbe8cab14bc003856102ea4c341f5848708a613ec2678279026e022c04384ed122e208c48987eb006a1e72324c2a12859191e303860909221ce22d6c8d511be16b4462464585be0b7436d41cf839e256229ec41b0a79190e003868526161fb2320c5350d0118f626a810f220d18ee74f8efb03d63aaa11bc68d047a08dc9eb462da28209e22a5c54b0125189604982ef0a5e0cca311cf7703d6402a1f4c5612a720fa421180908c2b0cfc4c145e38bc6224a208c4110afa4792308c19109a6186c4c1932510d118163de860b03222e9c30d834d27de4c9412885fd80aa09f22fcd4bd0e0620fa2fbc33b0b25178e4c380e124a516de9d19099049916362c685b70ad1172647f88e901ce21fa0f7c1ef1ab1170e90580f48b83001c74382af1c9916fe39489248b734bac8b9417b800e35446b98d5d19e234ac68b82af02f516ce49383af173916be1908bad1756550c5d4459fa92a258a1f7c3ef03ba06d4452859d9306031c49e4595808a06c419d8543181916462b0953903c5163e57c83328b1b27cc1a989b28b0f17cc78e45858be6397a2bfc91b12420cfc48b4569923a24941a989168acf25fc4eb863113a5157e33e827901d21f444b5455b869a0d3c26591088aaf09c449e45558af237322a5c3070d9906f602b81bc8a93057c19945478c0e488430641f1860a1a1200fc3e9003d07be2a381f103de3c222a3cd1103d6349229ec4290121142e2a8846c8a0741fc07d44f983ae4c640ec44f7972a2fa40f48bfe89e735746b1866b1ac113b60438044893f30a407f8df488a7127c22944c7869e46dc1a644c38b0e0ed44ca8a828977482c94580f4877f0efc25ac3790695129e936806a8347251452784a703463c8a106c20d17c9028615780a089570904455401d838a0072253c199149d12965fc8b9103d22f8a106c56d183507361068c4f039a33e2249c35906ba1284884448d89c20abc2fb82af09c243142fc912088fb012405e4477838a235a23ac57d098626aa083c291020d0696263813f0d561b740d2937288e33cac2708f2088df12849d3446989aa11f222ec301296d110e45788ad00091106150803b20c5055e2918156885b206c0024415898a12ec5534409884602da1f8c053276d00a60378071037e2b7a011d28b294e04da00fc3f10665007600e801f1572175c55f401f8baa174c55d401d95662ac42e88aae8037006c014801c8037006c671801f1711006e012802300362eda00ec023003a2e320e3c0b3008d00060e3800120a1026e131809a859b10241668d0c88131cfc0f481ef1e49101e26892f487f716b433b43f9884a00821e7c4c10d7d09ee195827a858b)) (q (ReplayFast.packedGroup 6 0x2fb4080cc3f180202845e1401b81d604149ac852f000e156420d8417083a0d44023801b056e150c0808071034207642ec82e303aa0cac912410181d610742979359020a156420d841706a20adc2a180470802001c0c48059028a4c6403981bf041a04042ec8a2103ae05a497282bb06624b6409b939d0bda15fc315937f09ee0cec4a183a1186d040600386630a86011c00d82f30cae04043b842f38b9e150c00388bd1036235446087e5098a084c19f809f11921af434985dd0d5a22c419d93ad11b104069d88321020215b49c18b8d1796014c9a6410197322fb4600810107e10626075841d0a5e4d6408285590836105c1a882b70a86011c00d80070ac206840ec881905c2162c2ec94d906564bac0bb8169057604dc27d843701b21664219833b034606242bf41a187a20e740d18541148606841d1805122710ade02380070ac2418c93891f702420ca4198832d0cea0cec0b4813100ca11a40ea85eb0b4e198c18e82df186e35947ff8f7d1dda288c7e940eb820a4d6429780070ac203ac26782a1147a0ccc20d8417056e0d4417981af06560cbc10e8169057601cc2d3813702621b9427d8a310bd20c7416f83e71332250c4db89c3138226fc25e8507063d0f9e7b2824711c90bce1509063005e105c20d812305e628c40a381451116001c2b085a70dca0ec62f692f086a314bc199856107ce2a0c27a84a8863b15842d387c521d90b7e00382de85e7105c20d8401017e0a8451e800728a6036c2cc90750bb2162434887c505bf333c6548c51194232540508c70856f14bc2678333000e223ca858437095204f61f384fa81d714bc0758333083a27d2075c1050a5e156426480eb266602ac4fa40eb827a03aa153c3ef114a2484063890e82d70c7424382a2827b04f4082852f065205a40d8832d000e1324266829b0bd6198c33a813102ee4264198855926b214bc2b08045216201a42d485cd07fa121c5a0827d125e1bec3e28ca703c608ac4b041678af209c209ed2eb0cb50416003816703ba041413c92eb2416180c23885ef0a4a0a9c14a81ad04ea00bc0b584ed23d60c9c3128137026212cc2648489054605dc05f93250b9e04f43da8a09114226b44f1873513810a9e08282790c064bac292816703ba14bc0ce8333099209241498275064e0584126808d266611f2124c4c900920364173419d8092106c20e833b0a86077a082c52f033a0adc12481a7020909ae45287b508aa2422082c19d049214bc153819d005e0414124816703ba001c2b084010ab2105c1f5841d239a0bbc02281610246492c05f86090c5606bc87d832f043a04ac89285a70d2219942c487c5194232540f58cc8833b04140b393590a5e09ac0ce84cd0bfe0ccc986841b083a06c42a181df04ae1c840ef81dd030e196445e91c106c2307a12bc95d116a16044b641df97da15cc61c419d84d604142f7816703ba18240d8819d048a0cec5f68c0d18022f0c0ef8ba104c615cc4ae8971082225b2122c0070a7a172c195924a831306245f6419d836209ac082816703ba4d642a182fd083a021c229815102ea22f443c80df07e6530a0bac0390cae037c4464151906621145d0881b0b063c8c1b18f30820b09240b380790a5e12bc19984b3099a133c264825703620b7c0ba826905fa0bcc082819d103504160d882fd012a0914464887901be054437486d1020a02fc06383431161091601c824485fb533c415426986d622d41c5826885bf092429784af0666133412b81b1099e059c03c9359010e150c16f835106d622d410182fc86d71e742c28be285fb25744b888b505fa1fc216fc4cd0362132426784ad087604ac1b485af0c2e093416f86da82eb14bc2578174854f0ccc26793ee84af14bc2578333099e09249f74175826e05d41fb84f507e905d60038561095a05d427d42498a5e0ca419681910cea09241d884af0666133c26484ed009247ac098829b01b205da124c647032209ac1248845105619d4417832902ce077429780070d0612bc42483330be6132441d82570536209c2f5822b0baa3efa12bcba110361acc5fa424984d619d40c8832d0662059c0ee852f000e15840d882a70c8e0dac2578333099219541b49333049211f40ea808d0a8604ac21d84ad24c62d0419d923304ad195619088b9116a161c1d644af8a5e15641f584ae86d706c4323826b02ce14bc1b5464783220ca41d8c007158d0dae1b580bf0cea0ca40038683076216144ad88b503120eb22c2c79d162a2eda1d8c1910cea150ca6780ff010e195c38788791172236446f85f3295d0dae05f819106520dac32386090caa0ec4a67858511b119563ce87711169191e1948641800e492a2c2c0bf06d6001c341879d11be03fc2c24587a9a24ed459743ad86d64e0c0038bf7055e390c07f8db686d738c45f180ff1b49059e003836b122e059c1d6826b1046191c48986410caa0ca40c8829b0cea24c44878915249608ac49b86090b0d190648b852f0886190401c84cd0666106c496858117d9195600381ad06560cbc11182bb0fd6245401a8bf717c5191e13c92eb0c0637bc320c91708860b2c01c8bec88e319d44dc43ad86d6245c03c802f075a13b44118881098a0bd4333891285eb0bd406f8b4b25810eb6017836b00f214bc267865506662454333841b082e1074489892d12361fac023868f0426) (ReplayFast.packedGroup 6 0x4c1f68072803f00c4101809903420a8451e81090036001c20b83330966136c54584d50362046418c82a3069a441c3e589e90bd6268c40289f3130e276458b841320e5004e084801b0406183404c81a1054228f41ad834b043e004c21f82f9087219f400f850500be01743fb87f108160cfc2fd82f716d2016a02fc67d12ea26cc3e8833f1f2e098c734405d8c1a0d6c21f84390cfa0be402f895b05ee017202fc2f90c1a0d6c21f84390cfa0bc402ec40f02e614143068ff30632016e2b982a4803f042400d82030c1a0d6c21f84390cfa0be4018809903420a8451e80070ac226644b087fb12f6271420985fb02e641cc3e589bd066613ec00f829912361b1413185908027087c1a580310212006c101860d013206841508a3d06b6158402f899912c21fec4bd89b7138a104c2fd82f702e613540689181019e0ccc4a18861083608ac13f82bf137e3e5c6568fa31e3a397c7af821300260d8402d805d2676416202fc21f013206841508a3d0212017c3fb88110fe6200425b840b0d1214740689181019e1fbc05f87df057e05bc286934e80bf00c4101809903420a84084817301fa25d44f3899309aa03448c080cf05d60ccc4ac80bf10ea106c115827f057e017c2868a0515f6091207ec21f0212006c101860d01320684150835b000e0974286829f0bf61f2c09182ab10ba0db443380fd0d2608ac42c42ab819a033c4c18949045603f214fc96710b6033c8c0425d843e1474344820301320684150825d12ba259c19c9181019e416c05f920d10b5097610f851d02e600c4084801b0406183404c81a105420d6c2fd82f70f96048c199841b04ba25dc4c58983096e033c20681311502245212ec2a1024603f4115825d019a033c4a4425d8542048c05f9063005e103c12e80d120ea23ec8f3886684bb1474344840f127e216425b82c326d103f62fd80fc843f00c4084801b0406183404c81a1054228f4402896913e626ec4c381730d120bdc10f89d909aa03448c08333129a02fc067841b04fe0afc43589eb0a1a09161099434843f20144d1841313760d2c17c8505067e087c47f821d016641d40ea881905c6162c4a6886b08a227c210fc68902e6001c030820b058232c46468cb30cda0972101c09903420a8497581ae8343042404c801b037e080c238829700620682101c245043e080a122c01b013204240df8007053a28c48318047083a0ccc2948f850061087e084801b0c1a3fcc04c420d81d23ea431194a28407042400d860d013206fc1ad83190406418c33a80310666106c19d8ff10af23d22101c01b013204240df80070ac2011c20e83330a5214dc01881330cea0b5c09182bb019e0514195834d0bd602e4a2a8663003e1f8c930831d0b4e0cec81041bf89b62a2c26a8607069a09e418c84850f96046446689ef1346276488385830bd62534778829f1c19042604c801b0a6a0674185810909b614d4003816a8213026429a8109033a0ca40d0c3331256418a0cec0070d0905ae30586808213026415084b10c81026604c810927da05aa0bac0171c8105ae4fa8098806b011449c893f104e1fbc01a836a8213006c0c886750062026404e8295000e0ca4305868306320d6c0d883fd09da03ae2fc9486813b10744fb409980360d6c04e84710062026421e84f501d6453c2a140eb81320274075801b021205ac0c8810104ea0c1c177416b8036027413c8153800e4992084c01b013210e421e809d08e200c413c80eb0092001c0b0808b010e04ac13a81910526067430380d50666091422b833b0b2a4dfc61f8c01055e24f204cc09d08e24bac13c80eb0092006c1ad8099021204dc1ab816104ea064430382450bed042600d80eb013a09e49758471013200c4024835b000e13ec151801f069649940c884d30c36077c992825126fe22c4463893e813300c4024835b000e150c20e8087017a0ccc0988065029249940c884d30c36093402a893f0132209a04ec0eb00f2012400d835b013a107404385f90cae206c45a8879082a0bd4084860b0c1a05d4080860514cd042600d88cd117a0d6c08485f511b204042e341099d020d947364105919a20fc01c89a28203491c2c7409d8a8603ac03c80490036001c4ce8101011a058404e924b0c1902762a181530092001c1b5928b116a244c4ae897510561dc4101828d098a104c34482fb013a1af436086d1064a042415e80bf0576256c5f082ab287a0eb2080c0eb0092006c0038749011648b430685f906d6095c5e140eb83f203ac0b5841b009204142a1801b06b604040c481bf0bf20dac29b88b50716257419984d3069a231a0c4c54300921d945dc8bb70ef62e22075c16b0836006c1ad847101d505ae02481050a86006c1ad8007031204040c8817502d6156420b8629069606840df847104ea0c242df85e3094a15b45fb41bf8c1a49b42fc41a18a8601243b28bbf2a862ef20bac1910aa214d4018862908e218320b5c01b29c1041600d835b000e107405d832b065e0aec075c3fd006314a429b81368037001c2b0852f020a03ac00d8333099a133c2648049006229e405580bb07064ccc195832f043e4bac96c833b02d20aec19e85eb020204dc33182fd02d6168c0ba86fc80630414075852f00360ccc26780490a8604042b580308203001c5cc8bed020230320c4c5430092001c2ca833b1732))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc0188131026e0ccc5ea841b083a03c40238139024e051c00e4139808e0cec1a5813709be001c07b80f50b2a150c2398255187e300460d90af055e30d44bb897b086e185200ec0e700ee00c4199841d0262106c0788047067604dc5ea8007024e1c4c03280cf0bd6198c2ec941f063a407c6618eed003a3df2078c0e7002606c40d793ef065e520c1f2407781ce004c00381390a5e0ccc20d8417083a01dc07a80f1035e05be195832f057503c6003833b008e049c07882d7019a04b406782bb270e17ac182811a81e3001c03880f105aa0566a2a832b057503c603885610d22169c5c18c9318fe330c0cc8a5a80ef001c07882ff008a0aec0d882d705aa01dc19d85430d222e0a09cc013000e03ec932856481cf004c84d841901ce299c199860702be0e9c01840e78026426c26c80f702ba480c00380e70526499413b40fd800e0b4c15d40e7a136004c90184d9271203dc0ae80fd000e039c33a93c70ac903f600387492132181c13b40e789a217ac009909b09b203dc0ae920304aa4e24003924b0c0e415c196866300f7006c03d80c383da51dc2e989e280f7181c2f580d90116030c02f807b0c7e2492061c6070bd603644c38597105e167470c408b9b8e3d7411d8ea880f706d403d8f1b03d234ea03dc007055e3c048818e1a80bf001c7df902f055e3e2200dc94d127a252448783bb12b2255c0f682ed0a0e0f1a009c0070026426c00d827908e200c45d3926480b7096c9c1401b8026426c00d860d0c1614d45d3401b8026426c003801b00b6154426b86810631016e009841914ce426c02d801b8036004c84d805f174e14dca438ff30e05017e02f801b002601ec0459491011a02641bb83930d660daa046ce411c5e066c740408b80f6017c009841921360ccc29b808b0bf2062c720408b802610641998031000e14dc294813305ae0aec1958675270e01ec00d812314623c1c06785eb28aa022c0ac81b7121d022e02f801b0026426ca43818701ce172474f817d110901ee00d80130832001c04580c3066614a429b9247006203f44b58133270e221c33a803d0272244c04687f1053e01ec2178d608187017c0c9801b0026154426c949106ee010c33e948d003619f402f801321361c0c775808703364c54371408b80be25c4147868d0036004c20c909b000e022c415817101fa0ccc268949112ce0424381928b12ea05044ad82f102d625ac151812b0772216c06182c3034a50d20b5c635085e406a0a0c007025e04a47c280d710a104267208e2f03322f2207ec013213614dc075408b8026106426c8125066619d4018405f8026106484d805f116a0a1c07e8319290e022c1998537006217e433a80410249022e009909b00be22d414380fd0632521c4ba801b12e212e42a884d9292219bc415870302e202540b48079010e022c3f88913040a0bec0d8802f06ee19f47758391046e24e414d81a712da15b48ef40fd800e14d4337868280bf006c00984192136001c02f853725160ccc02d948729221364071881b01320ddc0d84099890219f202fc01b0026426c003805f0a5214d4018813305ae0aec195809900b6521a04cc5f90c921a8a02fc01b0026106484d8007174e0ccc26c8703290e0c642fa86830cde236200dc0132136001c00d89f30a6a2e9c0b5401b8026426c334860d0036016e14383188037004c84d805b119a006c334860d12d21064003805f00ba136419980310a6e19d49c3889b29ee2494402808d030e01ec68d405f93d2001c09a8f851ece253416a82d911fe27c40be862f1e05016e00d8013213619a4306805b050e0c6402e84d900824f9202ec9e90cd218344b4800700ba261c31a8fc31eb2098c746405d93d2145c334860d12d20bdc00381290bf24e1c44d8e511c82055449281eb2939016e00381351ece19d400fc32f035d006e009909b0cd218344b484190a522e9c199831909b2134441f89d90036035c43580c31bb253446da401b8cd21834096812b130e17e444d8e51295e397a009c01b013204240d082a1147a080c009801f28ae016c1a5805d134620144f989bb11fe103c030805f025e04b444d886b295614340a0807900f6070202fc2a1147a20144dd80610d12103c0b98561072e27a463c851709fe553c4ec90672302033c01780bf23ce21aa02ed4570c1a0a8451e835b00ba25d44e289b31022243420584b700c2017c21e83ca80bf04bc09688a710ea147c0738af723ad0176a2b860d054228f41ad805d0bf6017c096869109e2326202fc43d01f9017628e8689069615844ae87f112c223a425b840b02e601848eb885b053e04b4aa7839718f1016e0d08013003e515c084801b0406183404c82a1147a0d6c003841700b6048c19995210a6e491c09993871462033c046805d00be03f43f8896b110e244c4b3807b085e13ca07ec67d0bf61204a42405f8cfa25d445389370fa2039c362405d934620144b489f313b225344f488ff1136104c1d4827f09fa082c59e401f81320684150801f082e016c09183332a4214dc783405b840602640d082a1147a042400d80070966136c54584d50362046418c82a3220e1f2c4d1880513e627bc4ec894d13d2104c0b98689097e13f428b91dc803f004c04c81a1054228f400d835b0ac2514c0398129025a0514987808d072e420c0914013813206841508a3d003e) (q (ReplayFast.packedGroup 6 0x12c1c492930666134c30d834d02064fbc9928055049e198c0d8894d127e24f44ab8951129222c44ac81b916420ab421784e2820700c400e8013004a03dc0af812b0ac2012c949833309a60d340c880f920ae186c21e812927120d6c1978149028e0b8416e93a325de011402a813a809700c4012801327120d6c0fe4031803a426c0188ba6804b007426d8013000e1584012852f01de0ccc20d8417083a012c0388131020617642d382d902b1040e009802501de012c0998131003a136c2978333082e1074038841b0322001c7b081c30d220c743e381030216041c21b813d02e5041e05f80db073e03f42e7832b035a510a081c52f0666105c20e807108360074009939d0342062c2f692d107c1012e00e84db004a14bc199841d082e106c00980ef0ac2041c09b804b0292051c17082e505ba0c749ce85a70bda072c49781ec8097007426d80250a5e0ccc20e84170322012c081814500e6071c0934103800e012c372801d03221c4c0bb80cf0761012e00e84db004a14bc19984170836004c07793590ac2169c04181b502ee53640ea810b05de0cac10e8ff30bfe4b4404382cd038203045fe8103009503061b383631fda03048e041c1917a29d44fd41b58ac2007426d80250a5e0ccc20d84170b4e10740c8814503a2473c09341a5a1e2027a083c01d09b600942978333002603bc0c880070ac204b4541938705de07f4968921e804b007426d8025066600c6018810705ae061a012c013004a042c00e8417083a011c0da81c1016601cc0d2817683db1fbc47280611285072e0038c81195250cc633823b127907060da8025083a011c2a9801302161764a41911e836b009420e8047082e106c2b08071036a17642d382e3111506d60128417083a01c4023841b06b6007400381d90d22062c33281a5865e1d4a0c5c1d90315068620b841d00e2106c00e819100260f440038599049a4a642ec82d30d220c740988ca12866053c64a402586b6007426d920702e600942cc80cd030e0ccc20d8417083a17647ba81d90d22062e18e86de830f061c0094173803a481c26d8013019e05cc199818782be14a40994173803a001c20d8417083a01c404181d90d221b7c18e85dd0cc1053e0a7815b26823142041c4170836007400385610bb217748ce4025803a481c26d8013000e158435b80db028e00942f68665020e0ccc20d8417083a020ca6c9136820f004c003815f006203ec073c2ff0575020e00e920701b6051c00380250bda19942e786b7017e064400980dd0ac2100420d8417083a169ca6c8a5f03aa0cac7f985ef01ce2d5c136805b117a232446a88c101061a3c50c812b0a3e21e2073c35b082e021c1a680e7020707ac0f480f08107020c46840f1859a27ec08a8b9d06ce22f2073c35b082e106c0258087869a245c221857f11a5020e46487e511aa23340b9896e8097001c925808313f63d1c799804b17e1020e8e085df0c1e2e32012d2f1003b039c00e8025099e0d6c0414025804a03c4113801d096615442ac80e7002603740038087005e012491a8107065a0a5414d80f501f217340ad84c90156162c84185eb00b20ef496586630256040a0bec1ed018625220a9d23d0c0e0b6a083c02501e2089c07390c7010f03c4012801d01ce004c1c19205010e4ea49c480f50992122c99981b1027219149a940f1803a039c07884cf008a06c4083413b929224f448788e5036a1be2083c013003a03c42488007091600942a8868101ce133c022848f09924d6425980dd0a8648b409c8645020e164c463857b1359041e2a18045117a236440d87e5115a237c3d59345020e104c10282fb0da6437c357809f00b2072ca0e88a8827317ac06c82b481e300742a8855901ce004c1ad808301934e241fe40898c0e0d6c003808917da30fc6068c21187a300461a82af2085022616584a501122e2c5e581e9179902261ad80070112231c0cd8bf712ed022646688d9103622c446f86f5047a17c409d4083803a039c009811315161354087863d0469009600e80e70026020c19d8089008e03241ad802515161354087863d069a17ac0f088c911623744762402581920224073801307a24e2407b814f0049032607380830112007400993590922123c8a5807681130074009800701120324267849109750326044801d0aa2004c003815324aa4a2c07d4089803a004c04484910c0d022607380830676007400980c901124ea4078804927124d6408a91c114ea03042b78c3c822b27ec61c8fd50f9e3fb2078c33b02262a2c26a810f0c7a07842f588c923823822064c01d0aa2156407380c9099e5382064c01301ce0074041809d0aa21564950832b04ee0ff424780f8813b156419881152541020e073801d0aa2156400981b1022648d49f78295019203d200ec0e700260f44003801d029e05740ad815f0666106c20b841d0696009407780ed06b629ec305831900ee0a8400980e7003a057c199841b07a2053c0ad841d004a105c1a580ef06b603b4305815d000e29ec18c8077290603c40d7821d158501de19d80471de23d247eb8ff1187a06643e74025800e01142ca81b10676150c5f68c3f18022e6410a82af004a020a00ec0e70026001c00e8331065a19d40188131026e0ccc5ea841b083a027409c8297021a0a7407d8177273a17ac03986630bb2075a00ec0e70026) (ReplayFast.packedGroup 6 0x93405f9333011a137408480b9008a06b42a18159061e482c1d787dd0dad0566194832b008a06b42a1801302b20c1c2e5844682b303d43048268821300941938329003a001c33185eb049a4ccc083832b00260e04047408d80265244265866f01ee04240498307061e18342fc8319011a144a084c0f700260d74195800701724dac084830f06160c141d785f90c1604dc67a8ce919c633cc6728ced19ce137c157904e821303dc30382790bf20c640848512820f009400383270cc60cac194801d02ca0584199810702b2134433785eb28324daa0acc107004a0ca49f74107800e0c9c188830d02ca0ccc184801d0c1205741818161004a198c1958329035a02ec08384cb0201041e0d684b30c12173c009835d0632040426894910bd6093405f80d72666206419e94872992041c71280330c7620140cc867c820f09ac60341018a8609a2012c007064e198c00e8025062205940ae8333099e136402081b1037d009600383270cc619941958329003a192c009802500820ccc0258107087e04048c08159026204dc0bb84df0a4e14ac23784eb01f611ac183918d012600f47cd83a5075e249c6958d731aba0abc3dc41598652041c0809181000e0c9c33180410cca0cac009845d05fe0c1404980fb092e149c250846b026605dc8c6803d1f360ebc0a7c92726010406083804b000e0c9c331832b0652004c08580cf08be519409881330552117417f8100820f012c00383270cc60cac19480130bd6522c88380cd04f6042ca32813102660aa490c8101860a137c293860b06320d744be811d02ea0e943ad80090e0e0834819915f1a35010626a8716804b0cac19481ad004a0ccc26784d509b217ac31e9107019a06fc1828130804b0cac194855120c6049c01085eb019e04c4099852705fe03ea010c0cd026204cc90c8024803b0644010801d0d2900c60af8007057609dc09b80258a4e03ea00ec599003a177401280070cca008401884d706660fe40c880131c720e14544837d0b420f14020803d017a07e4114825302ca020e1d793048083004c00380d9008605dca3290f906560aec3c7403189ae0ccc0c88013000e0a1c0d881af1c7201041be832b151203641e282bb02ee1e3a010c007004a199400e85dd0b320644009856106b20d3401884db0666522c02581010042020c0c981b1007606bc05e832b043a085c1d282bb0b4e0e6c1e486b72402057c1d781370a56249c66e8d071a8e42fc6ae408389b60ccc009804b069a0d642b081070792020ca6c85a70ce621ec0239271010e057c272813d876e03c2083c1910d6e4804903815f0946011c05680fb04e6094a080cff3006103260098179019208eca668dc503d236c2064c0071dc207cc76b8efd1dce187c75340c7800e0c14011403f807e3372041c56103aa48fa025c0130ac21ad201ac01306b20dac2cf8bbe8063020c2cc801d0bba0364012804b02ee001c33281910c524fbc90f81b100424204018806704f200d42a1836b12ce031c41540838b3200742ee80d9004a012c0bb834d00260d6400386650322186c19993ef0362008403380bd03f2020c90481d3010e059433f84e5066a16b407840bd8026058c0474083802606c41ac81f90452094c0b2867f066a0ebc2d680f11159019e2b0806900ce169a025c599003a177406c834d00260d640c886170096186c19993ef03620084190851128ca16bc462881b109e232445888bd11aa150c20284c50a120b2434780b700b24232025c599003a177430b81910c5200c606c819100261334840843927de06c41908279119a206c3c688b4804b00742ee859903220b9416c80db026204d4296833309ae133426d861b0c2e420482b93ef03620c8432a881a803b16640c88013000e198c330832f05ca0b6409881350a5a0ccc26b84cd09b6134c5808439069a185c27d91b300260d649f781b1017a04f2009c013003a00c4012804b030e03240838031004a012c00e80830b3203540c880070ac2106c20b841d0202169c02286910cc219942ee832f0c2e06b42a18b7a820f00c4012804b003a020c2cc80d5030e0644009800705c64824331834b0bba185c0838333083a01140d885430c524b442d74107803a004c266861b2101020e02581870062009400e80130106041c2ec80c8827b150c2d741078096061c0188025003a004c0ec810101930ccc266835b01910406025841728f1020e08085d90105040602581870062009400e819100260ccc25984cd09a60d6c07b80f90202035c82b861b27de06c402a8251127e209c472895710b225244588617051a00e416785070d55020e0258031004a00740c8801307a2001c20d8417083a01cc0228691063a1f1ca198ca1192a0e740a781ad01ee03d4195860327e5012e025808282072e1460e83a3185d012e025852f003a13341998417083615840a482e105ca169c0834083809614bc00e84cd0666105c20d80070206051409e80830dca0764083413d820605140188025009614bc00e84cd0666105c20d80d90b32507c2ec8107863a00c4012841d008a06c42a1839d17de2f640cd8c36820700c4012804b0a5e00742668333083a105c9ac81910026001c0bb824d00e618a43158603093a03d4235815d0bda074c332404b8062009400e81910026001c2b0835b01ee03e40af81290256415c300843d0bde))) (q (ReplayFast.packedGroup 6 0x714476402b84f204dc2b08013073214cc18c80e902e900960018145002e0ca4195816502c20c240ae8431066602e430480d909a201140d88100801b000c0a281470026001c094812d05764e1c195830505fe024c0ea860901ea02e41d783db0372070c69e8d1b04c633ca001c00701aa000c199878f01fa3e1418281650a4e0422001c0d7087e03541198013000e15842a8836924d21344232845908c60094a8a861d00560ca433a829b14f604d4024831909f607441ca800307360032015d5150466001c1278783064e04d453d84df09f60c640e8802b00063a3472f86f11cf9000e00980031f2e3f3404d859e8007004c2b083950736000c7d68fbf1f4608c486840038026098c001859f1fd100ae7288f5f1ef6000c7b540258aa2001c303925d0f7900762678a170c15006646488bd067e230200bc007002e009434285390a56023200bc025020e0074009802b0072182406580170a66156c19984cb099e0d6400c80dd02b607e43f080070316078c166815102da09949c182af1ea6177c68e41518026001c4b1882b12e225d44b3895d0012101404a868d0a420f3c19f885b12c20b9437285a10b36198c474896d0b9e080423a401980260d64299855b0c12041c2b092dd02d21eec21d84df0256035c00c815102ce0554024826905fa09941bd416781ae004c1ac86090bd6185c2c381671271054606b801306b205440aa86170aea36a20aac645053609320a8c01306b21824024826905fa150c0b68085075a054200cc0d700260d640038155003236d4918861682ab004c1ac80d7280205ac0aa93fe82d7001c75f8eab1e06072c157895a82ab035c30b8645049a0a6c024826901fe066440d40178196007401c8609005600940838439063205540e8816b009603a400b416b82aa00e400e8319019610e4009835d0c1200ac0128107000e0ccc0e981fb0bd607f4095948700ba02644ad897512ce05ac4b5405d80ba27ca0fec0070c8a19940098561026a035c27d83950b362a1414541fb800e198c91882e501b22a8a0e9c3190c12001c0e384d90cc63edc0df4155819610e401c802b003a004c003815f01f20ccc31e861d0bd60b9433140cb807200ac0aa80cb02be43d407c40cb80720074015815506321824a438039003a00ac0aa831900260d7400386930c12009408380e90666032c26884d50cc60b9406a809d034232d40e98f1d1d3e08f47aa41d38b0e098c7df82411d7d03a6003804b0a5a058c21e81d10fa603a47d48f770142403a0e8c01306ba001c9c1867d1e3a3d6415789868197004c1ae83330756134422b84d501f202740d08cb50196004c1ae8a47045608ec79c8986834339b479a82631f450276009835d1272167c6fa8fa304763b6a01cc02b004a041c00e800704aa01f41968295052e0a4c01c8663087e0554303827901ba057c0ad81f90666118425984d108ae012404e80898a8602220aac533146901f613b827501e6181a01cc007065a0a4c2f5866280570094083801d000e04c4172866303420ccc0aa8a350bd600ac1498277092209d2015c007020e04c4172866302aa156c26784cb0966173c009856109d203d43dd81d1005605b403e803913a217cc4eb4039807201e404081f9031501f645085f3114d00e6175807d02ae445c01c416d931e17cc4c9407d935a17cc4d9403980260d6403e884505ea00bc01c81b111b101f62f982850c32212406f82f506ca197a015c16d000e041c09882e50cc6173c372801312c620ac4b8895b12ea221c4b3895d0a420254346840500fa4d0c37490cd0d5a1ccc30c85050afa00aa03ec8870026258c03c807d033e07ec3f841d181ea1824003810702620b94331816d00260d642e786e5011a137c00c81d112c620ac4b8895b12ea259c4ae85210d1a49bc17884050f4e1ec43c287b70a0a0fec015c9610b3625b200cc0072706390478e8e9f1eb23cf479a8f29055e015c01580190c6e1a820e8c01306b252a40e5c263291905562e78013000e181c31680fb0632071c2fc8e8d1ca2397c72082af131e20bc4c3895b24a625fc937851b04be445c0aa41c789b2010424241a1800e0094083813105ca198c372808d003a154429384eb0c0e042431680fb063228c42f58469019e4aa48c0846b231a00f405e909902b1041e0039462811b001c099813705ca0aea012c01d00260c9c194832b004a041c0468333009606d40d081d50212149c09b845d05fe024c88a819701720ebc1ed81b903861f4c68d41c38316060c13387448373004c00488e918a60714695410981ee181c13c8108836b14ac182813683430cac194832703420bfc09b852701ee20f20d0c013222a065c0848527026e3c1c22e824d012605640c581e30326291c13282671c3a38f411d81ce8327004c04989390012067c01f418b926e24c42f98912830f099c0b9c23b127105660258013023a05d40e7820d1e3a3a7c11d8db48213065c88a804b0bf20c640ba408d820e009400383270cc619941958329003a004c2a8808d24d2134426484650d26115c07b8109236613ec09b845d05fe0c1404983a50f7a17e418c8e2f1cda29846c54109804a041c04684c901ee001c193866308ca0cac194801d002605dc098845d05fe0c1404987bd0bf20c6405c83af19e502360838025000e0c9c33185cf06560ca400e80130bd6) (q (ReplayFast.packedGroup 6 0x17a012c00d001e14b419984b3025604bc00180170026001c2b082510db6173c2308457087e44b493487bd09f64a2c18c81d1004a013c38d8e69246e38ba027c1d1000e0264131898713e227cc3188fc2804b20ac4b8897312ea256c42d80952075003e0068003002e001c00782510bca009419984570992134493487bd25160c64a00943b063201742188099053625c44ae804905fa22d42c18c3c804b059429c819701fa00aa007c00d0006005c2f3800f0aa214e42998197087a0c64015846d0281003e0068025061a005c0098003000e0ccc027928b011a022c1ae843d063204a402e800f290e134404c83911dd605cc008404f800e1824787860a804b005c2f3856100260e640068003004a04d4154804f0666022c30587bd02fa156c30b8341288a371c6eb8dfb1b12015c8bb408b8966179c0098007251602341ae843d06322a8c84a8195001e02544f789f113e621ac4a689e90ba646e2027c5390a66058c0cb831902b100960068129004a14e40cb802a804b003409480170bce000c0098333004a182430587bd08a61224936817d0ab6024444c808b00c6090a012c1290026001c945808d06ba10f418c805d001e521c26883911dd6006c11d8010801f004c1ae85e7032a1e3404e400d8006005c0098007001a04cc09b93870cea0b5c04984310576179c18282ff0c1203d4007815906660234075400f8026024c0c581e30326070c132817903e6177c0d5400d8006005c00980070ac20034293912d098e03a419985e506b209440be800f004a185c096804f0922122c27d8395253e022c18393f3009204e2045c25102760a9c045404f8006005c006912d0bca09440748527066605f400780250c2e004c003856104f24bac12484890e7206c427d8093008a0e5403480b8804b004c1ac80a2801f0034896801700061794128817d002603a41ac80a3002e000c006912d01d2149c199800f01ea1794263825102fa004c00385610c2e04b403e8025091213ec13e839501164a7c98582a6804b094402f80250aee013a065c04f04a20994157808b1271013e0659382801f03d42f2825102fa12cc26385270502004c00385610c1213a43dd800f002201f40278101a7063d5c065c2af1e3501f62ce882e809f15dc02f4025800e3f0474581871e01004630485e504a2001c008858712e225cc4ad89751272174c3188e1a8023179400393831b6636946db82af2861003e128801306b2137c154812d0c2e003c02c853f0026258c4b9897512ba216c168850f0a421014846400f804a032c008800f1b22363c6c9804f22ed0046008807d270636fc6dc805122ed032e1288c5d18c224142c3893880fb0044027807d1b9645dc6d3407da7c637f42ba8dea804b36046bb8d7b18b24f8c6bf400d8006005c009835d01ee0034065807d0bf2182c0808319004a39b46c58c731ca2390472f8e2f05520044027802d047645d2080c60b000e4964295813114f60c9c0bb40cb802e000c00680f700260d74065847104f24bac0988607204e0524185840704a2065412982950092036432b83210bc6298c07f83ad196a501a06cc25100260d744588faf04e1032e00b8003001a03dc009835d0bf2182c06581310cea49640848319066639b46c58e5f1c5e134411d83431969032e30585f9002e000c00680f700260d74003812d02920094295840714f60ca412685e70186197c2ab40c38026167c65a88350ece2054523406d80260d7445b40258c1617e407b801306ba005c003810906320ccc7368e511d1a397c26882af0ace25dc1a98986801b03dc00385e508720944012806d0bf2182c00680c302120c6427d8e7d036e3a2482988291291030e09682510026001c2b0852b0046536c1ca9053012601a413e83af19ae20d2036c5e504a210e400980070ac211c413c92eb0262181c0a4852b061613ec129839520a601b4034808f21320ebc09d80c319ae3422012c0f7004a01f623882790262181c0bb830b0ce1009607b80070bf2182c0068177025a0c9c1708100801b182c12881311546496418c4003802e001c0018147028a0034012812b00fa032c2f280d9264a5424149832903aa03d407485f90c16040601c9245063103a629394d6819701f4001802502561344896840702120cca03ec003004a04ac0a28017002601f40248089011e150c05583af213210c406c85e7225a03dc2dc860b047102ae0038b8f16f22e445c58b9f171a2e6400881c5009e066c157869e8113004c05b919f012501f60018025025600340a28147002e004c4fa822310f602e4049807d225a179406c829b264901f600380f70e7217e43058039063214aca6d4025800e009400681370a723e92012c00d026e009404480cb0c0e1824299807d06660a5414984cb049102260068137004a000c0a280dd02be0ffc19981f90966488c055825500fa054c91e833113fa0a4c9b580b9087e2c4c26880888157004c0fc83330006051400b80f9240613240558b3f0bca036402295090b96034a065c00d026e00940018145028e005c009827900560ccc0b4808d06ba526c18c805d019619cc01c81ff06620264218882b12e2256c4ba896b127205c483640cb84f2001c12981d50c4200e41c88eeb013225cc4ad89750c62017c7c5951719a9023600984c9056500e60038e8d1ca2397c7178c73055e) (ReplayFast.packedGroup 6 0xd8c04d8f9480bb09e41a6801306b225244138613196a127c43440558026135c1ac84d3099a017402a8321104e24f44a680e300c50146266843d0026135c1ac84d30aa204dc0c8800707fe03e4480905703f2186c992825101b201540e789fa809b00340018191002e004c0268051025614b419984d709a601f406b807b0c3a415c30d825127de06c4045407b80a204ac001852d0666134c06b84d7001a005c0469315010a2a1410880450a8601ea046c00300a214b419984d703224fbc00b8003001a0134028812b0a5a0ccc0098561000e134c03e84fb072a135c1a68191011a1b240d68a5f044616949d9408d89a6035c26b834d00260d740c880070116094496c92990c3648ac9458279124e070419e811513f60d24a6485c11171022e06b85ed0c2e01eca0a80d880f7035c2f6861717610146001804d01ee064402882750bf204c400980070ac21b34049807b0666135c269807d09f60e549f781b1031201a4204407b80a2000c02680f7032209d42a8852b13090146001804d0262004c0c8832b00a2024c183830f0c1a01ec2a8862880f7004c04788990006005c00385610666135c269807d069a13ec1ca925101c90146001804d01ee003400380510a560c2c19985f909a601f4340805d89ae134c1a680070c3618447458e4f055e3972028c003009a004c1ae81f900a10136293804c80a30cac1938131001a000c0c880170026158402883af216202e40a28069049a0e542d48179074a17344938ad70bda134c19984eb0ea60322028c013065601443a18d3880a3004c2b0832b09be000c028839509ea13bc19984cd01ee05ec915892680a30c4c009832b05d2137c0018017000e01446958d171ae635446ac82af0ace0f54929899302ae1bb43eb905d0bde413c13c8d5d01ee10dc03e405180261d0a012c0131a0e09bc67f8cfd07ae2472006c0030322173c971800c801f4c440098e3902be05940b18275094d003600685cf0006064400b8007264a01f4128800f12ae209c4a481710982141c0288e071b5a37046e7864f055e24f4045805d10b204fc36c876b00f60094141826306e101ee0098947032245ac2388565129a03742f7851b09050176128800702520b5c073827c80a3173c12889490322004c22280511b9636941a684d72a3e0ccc71c855480a3173c128801712ae01f44a4844500f6193400989470322017437c8dc3069a0d3c8d783c509ae547c1cd8dbf18be0ccc71c805109c20e3c1aa8dbc80f70644003807b1bd101762e782511292111400b89570a0e004c4a38561055e08bc38a87110e96412c81987a100ba02341cc84ef09be0ccc21a84d706aa0d641a68dda811b06440098ddd1b560d342bc84d72a3e37ac71c833280bb0abc27091bd091a06f481c863905f616d420182a4801f000c0c885cf264a003470592f2801b173c00180170026001c2b080bf04a20034007802500fa017441d8949018a08fc1208e911d423b0475a808b1d5e0d14759805721521d840c786a68117064403dca490699017600185cf017e003403e801704a2003c012844d089e112422584ab000601f40c8805d00f6189a03ec43b09d6013421c407b802e255c345882700060174199911500f6149c295860c80f717bc00989470322001c03d8533244e04dc4428959270e037c59d407b8026251c4a885150ac20e642f78171129a038c95e8e7107a639e202ec01309ae13341ac834d196a3f1a007c5cf017e0944001800d0c2e0644009856122d6003c1ae843901ee056c82b812b02be18041cc833303f20e9426b823f069a32d49f781b1039e252445881a3266e3f9a012c93912e6175c4b3400d8322134c006833308da30cc313400f8b9e02fc12880030322004c8b5847104f209d41ae8601064e0c241838131026e024c0bb800d00fa10e400783a503c6414c2df88691241003e00985cf017e094411f8885129a073c41380e10b810036269833309d611b2001c0170026000c006800f04aa0c24012847104f209d42f7832d052a0a4c2f3808b02c60ccc259807b02fa13242689269009203640ca83210cae03fc5318955127e160c02e407b8966179c2f78013011a01ec26484d124d2012406c81950cae03fc5318cb5184d02360038dd71b8e36cc70d8da1055e263c41788b903321ed203dc61700fa04ac0bb843b2696018c26582e680c7023403d80070146018c04a8c488147004c1ae8e5d1f423eac609847b01fe20fa04ac08d00f6018c1578c04811b001c75e8f01055e3aa2045c279247a49b4303407b800e0402031c1990de90096003800d001e0c240af80f3163a009202ec013196a251c4aa893f052210149d74025801a057c199800f01e6056c12a8003002e004c003928b05b6415c0fc83310cea0a4c2f3807b09a2012406c85cb0023249c4fd400f801a000c00b8013000e1584007815f02b603e419984c90922123c2f2928b04a207e40be8011025604a41cc83a5004a01f402f818b01963d5c5da902a804b37cc2ba8e1880231794128817d0c2e018ca22400f801a000c00b8007001e137c095852d066600942f380110c161ef4244847302fa185c6e38e1b254a375c8578e0280230094006800f0a5a0ccc095812f0006005c003928b00ba44b430b801080bb179c009835d06322a8c268819500da0274071898713de27c4027c94d0ba6)))) (q (q (ReplayFast.packedGroup 6 0xca788013003a0d740068031299a08b40d985cb027900c6009801d06ba003465a904d1a95008e00e800300461354199803102be03ec28182970aca033c3c7403189aa11a483186750f1d008e009801d06ba00340018017000e10e4011827924e217940189063024a047c2a8848503620d3418c819d2516536c193832b060a019412780bb03aa05f430983af03ce315423b8d088063005c001802324e2179413c801d065219d414e82a1008605f418c8c471dfe017ca0d8f548047007421c800d0006005c009800700621364199804b02be469407d8503052e159431680650f1e008c193832b01120754024871329e20ebc2f2817d0036342411694cc8063007421c801306ba000c00b804f06560cbc19880310666136c028c63d021e06c401ac5e50069013e1a6800d0006005ca7880bb009e136c9038a77066617b40af8020809f004c00e835d001a000c00381f90b96111c03b928b01da0c62024c003002e481c53b80cd0bd900760018017000e133c19985330a4e14c409b81330cea00a49c382d70e260074024804f0bda0144a7885cb0235014600e80490006133c19985330a4e04dc33a8029239d013e0068013003a0d6400184cf066614c42938533000e04dc9c3804b00920ebc01283a502660b5c0148675019e223c0bb849722f246342e6804d924e000601f8d731a5600046b640498006133c199804b001a149c2998007026e4e1c00985610a6200741ac83a50cea04cc16b87130052005c05d80b9113228f453e8f0700d2048c2d484a3092e17348bc892701920134683401d8006133c19985270a66001c09b938700520034009801d21420eba00ec003099e0ccc025800d0a4e14cc0038137270e14c400e84a1074a012433a813305ae1c4c014855d002e009402781271e0e033ca2a81b90bda29dc0be8d1904ca35d2027c00d0006133c199801d0942149c2998007026e4e1c0258025092e012433a813305ae1c4c00b810b009a11b47f985e6809b000c26783330a66149c09b867502660b5c38980130a62001c9c3800d002e17b453b8cd702fa073c6b7401d8092000c26783330a66149c09b802906be19d409982d70e26004c2988007270e11cc0068017111e418ca7b843b0bda0ebc256915324c60072024c003099e0ccc2998527026e19d409982d70e26001c014855d002e128caa0888f07610076493836e801b000c0098007001a133c19985330a4e5294049400d8006004c1ae800d09b20ccc0b180bd012600f410c8317003a2b8c8d295110a06220c0108065028a036c16a837f00e9007683181210cea0192006c003002e004c006801d09b60ccc3c78163026e024c295804914ee46942a292008093004c2a5860c803b00340018013003a182c3038297061609d41ff815b15c2449c295813111060ccc0a48113011100760098049003a0584049401d80920c1c187801c809300340018043003a0a5c82b862c803b0c6400e4043800e4a2c341852b026d007600b8ae3003a00340018043130e27bc02480d10bca27642e8805e809327bc2f3804e80872b8c006801306ba000c3e5833300961e3c0b180bd02ea22645188137088213ac3518099030a3baa00ec01306ba274c4f889af12e60074503400d8072003200ec3530bea0682006c00d0cea000c0098007012602441818163147a0ccc021801d2515010e33a86070aca2b8c0df40398052004c180845b0d9900d60f080d8801b000c26d80510665000e0018191007200340d78029800e05ba006c039001a000c0c880170026010c1ac804900520ccc26684d300fa0d34026805501ee024c23880350c361e0c99285fc80ab0134024800706024e1c07e812d011501360248007025204bc7c2808a806b000c0148333099a00e40c8856501f2134c03e80430092004c1ac8d3f0bf200d42a1810505fa02dc05d867d266608645d092d90f1900a600181910aa218a401c80510006064400793110096010c02480390552004c003804d04b20e0c2a183af172a2e7c5c78b8b171a2e5c2708b990156066ca118028809b000c0c8800f2622012c2a88043009200e400b80070ac218ac02682bb01fa0cbc16b82d50bda02ec06a806f0b4a442c506404d8086012401c801306560bfc05d83350dad010e0018043009901460098163058d013626b83330322004c75b86288087000c26b8333009600e40c880170026001c02186290c5638e4988800f06fa0134028832706560c1417f830121f20e9488a860d0b96149c49381331e0e2264033824d019235b41ed8d2b1ae600fc0004051800e0aec07e832f05ae0b542f690f9068e01d2026c0030322135c1998629001e00e40098093014e527a01cc0030322013409b803900a20ccc007862880a3064426b93ee807306c402681370ac2004c1cc80030322005c00380390666057c0b281630a7214cc007827506ba014434a83830a860dac4ba896b12b6167c31a8c2a80a3004c0fc83a5124e047424a8963105625cc4ba895b116a25b44898171051a081c1624039809a04dc09a856100260e6400680030322005c00384d7099a134c1ac843d069a014402a93252666051c30d83c9251609e4a0f85a90b8a1534644831d020604141bd82fd0cfa038c132803880ab064499c84d709a60d340098359099a001c2f680d900aa4a2c13c8ae900ba09c49bf859f0186) (q (ReplayFast.packedGroup 6 0x4c0fc833500260ebc0008401088623043f288d5118a21e446682050b62146c1f186eb2641002e00180fb052e004c1ae80010aa6001c00d800b0bde18b48d292550656024c49394f1001a341c6a8814d1f5d006e009835d0002158410d8429084253c40478395069645cc1d78025003622b43f58569122e00dc5c9401b80260d7416681ef002a3ebc0a68373002f0f5c1b1899a802b0a246a8400f80260ebc047835d066a110c7d7828901e1002e00180fb052e00042ac850300260d742a980070a9607e400582730d0a249c980800d80260ebc51e84e513f622b2005c0130a9607e40008553000e1594316925500ca0cac49380b5075e35c2001c0010026001c0ad80ed02ba03bc001800b0436003c94581f9124e07e4009835d14d606c400690e6801f00042a98007277d002e077815d01da00042a98007277e05740ad81f5000653c400980ef06ba03b40008007251600340058d1b1a2e3474687866b124e275c212858c8017056c07680ef000653c40ae81f5000e4a2c006938300260d74935800f00a63d445f88f331d3a005418c800b021a29dc12993f50496051c79f80db08f24122006c00d001e005c00d86f703d207cc1328c03033222d200dc937146e244a00bcc431f0e510477d400f80260d740008561124e00242ef8425084224dc48e89250ad20e541ee85fb1fc10036009835d000215840068927001210942108395074a09946a98d2f03d615a2006cb9d1ae2341c69c819904ca22d2001c0ef02ba03b40ad810b0222000c306800f03ea0034009835d2295005600393831e3236c468b8f331d3a3d4c0298015004e08ec1579174801b004c000800d08fe249a006c0070019003e30680010026001c10d81f9124e3fcc18c800d9c2e3d448168d711f7a3e1c77d80150e11000e000855303390006001801d0042000400680fb02261522006c0010042004c00e835d001a000c0038561001e4804305801b005649b401183330d062a2c26a84d90082005c1938305018e441c1a6861302620e541388177253e01a42cf8243075e09940c140238aa24e94011402b803600740008003001e4804305800d0632005c1998123053a056200bc01d0002000c00792010c16005c26a84d9038e441c0be806d013a3d541318fbe803700740008003001e4804305800d002e001c84c85b70246460457f85e70aa213640be94db037e0d3418c83c303a202741c68fbe801f00340fc802100060464199804b0002004c00e835d001a006c00781330a5613ac306802b0cfa27244929157113500ae000801d0042000c08c83330036003c099852b0c1a004c275802b14ee173c025835d001a0e9426f878f005202fc018802d0d62162c2e68927023a05ec132819e805b004c42d884b04ca098c191400f8042000c08c833300361e3c0258117017e0004009801d06ba0034003812f0a72003c21e8f67074a0af40158a770b9e00b433e8035006200fc31785010412194c42d87bf0f6e098201fc013003a0d7421e867d009600044b5855f04ca098c73a40318002003400b8973006224ca01ac001001a25d449b803184ca098c362402d803a005c4f8886b13e627a431782088057012c0008013003a0d740068319023a05d4004820d01321c1c0f28d1a8037008400181190666045c00b80cd028e033c2f6801b025214e4007852d14ee00aa00dc01b0047001c0da852b2159006e00b85ed003a10e402580010006004c306853b14ee04b400d831903a208340db4001803a000c00b82970046000413c847104ea181c18484db240204c406680cf008500060098023001a07e4000832b0e86000c076800105fe04c414b802102160c9c1268013001a008c0fc801d06ba044c199804b074a14ec275802d075e226451e80c88003008c00e80210006044c076810b052e005c13b80310262000499c8042805b0034009801d06ba07e4010800302260ccc0258025074a042c12a803f19ba345c6a88d2b1ab2005401680572275000600180ed006204c400e8023002600340fc835d0042044c199804b074a042c2b08017000e00d494f90b1288e168c1d789270002009201ac0210006042c08983330026007401180ed0a7613ac2358031026200340fc835d00960e940038035065e05dc0568073075e0d1c1e2802526fa013201ac01d0046000c14b82770c0e00840898333002603b429d84eb0216142c2f08031026200340fc835d00960e942b0801704a606bc9308149124e169405c86792216032401f81ec806300740118003052e09dc009800d03f20d7401081130666012c1d280ed0a7613ac26f810b000e0aa4014921905760b54018843f035e498449380c9007e41346ae4031803a008c01080030226005c021402380060a5c010830b04ea044c07683330a5604dc09980290ab9008600e80030046008493886070c160c2c5b540218046007400180172a2200c401080350666049c007878f026e033429580438bda151a01ac01d006210e4009835d0006005c26d84d900a1008600e80310872004c1ae8003002e00a4a7880210666136c26c863d021e00d2010c02900620074011951100061544007812701f600842ae80da80630074011951100260d740068003000e10fc26a8b4315e20ccc067804b001e4c443c7813301f60aa401484df05fe45cc05d83a505760ebc16a8025070a) (ReplayFast.packedGroup 6 0x421284290352011415081a68017078c00481dd000600042ac85530026001c005841f0846011402382a1035e048c19592eb043a05a434288e3075e249c13787451a2e098c0dc400b8012077400085530026001c2b08395001e002c0068427015e39cc9f7834b04420a6c194832d032219d40a18685026e199449384fb063a32242f383e70cf1003e00980090002003c215837525f64e140c0831a801f0774009800324da249c000855302d20c9c2b08395000e109c05783590696009c0a18665031a0c7401a400d80120004005842706960082005c01303ba002a004c1dd0002004c00684270012002e1d792fa80130004006841f084e0774004800b0362000c2ac8553002615840b4926d0652249c83189fb002a1f9403985a71152008c0e6400d83ba002400581b1000600042ac855300260034211854320c649c41948169088d0036009835903ba002400581b1000615841ca834b003a0b3493680c10381002e0d88003000215642a98007084a10a421085430696418c93883290cea0a5c0b48685026e1824007921d00310026252800b0006001c5ce8bf1180631140508bc48007004c2b08001001a10841ca8429224e000c212804506b207e401280090a86002c48e86511159002e2ef8372801300940098001001a10a4893856108420e54212835903f20e940058003008a08940d68295053619d400481cf0456470c4bf4025800200342148425000601140d8801300020034214912703f2158421083950006109402283590a862e746128c31004a0f643fe400d800600042ac84010026158c2b0800b001a109c211835906960e540198ae1124e00ac44c8027015e06c44fd81150382006c216884f1182235446288df067613140b8850d0d1e148417d81910c5217bc84f402b8026002c019892715c200342b0800108460e542138359000e050c0158075015e1b940d889fb23f6006c6b6803583763e0a019c00d0006004c0fc8a290a9603d2015c001001a15840a180030026108c1ca8427069600ac739803193f600b646088a914b63d94391402b800200342b081430006002c0098423072a109c1a583590ab2001c11181b1035e02a419681910cea0a5414d90990cca179c64480f901ea182433c831d07ce532a013c00108461584058400d8016000c009912703f2249c00a800c804b004c011891d115a389461283d91861008e009807f107223140198bf103d2300a00ac1f90026005402281b113f6150c3f288c5088601fc5ce401583f2004c00a81b113f61f94462844300fe4bea00ac0130ac2000420f839506be10040178e731e1619bc3bc821d016606bc2c5832d0cea0a540ea854f0932016410981a50b790036009912703f2002c49380030002001c2b0800d0362011420f80730b4e19e434886e5063a4e42005c0010aa6001c342831100150036009912703f2000c0008553000e158400a8543001a107c03985a7039a0ebc0ae8685124e1c8c15c809703e61faa00ac003000239cc009912703f200540ae800b0b6500560fc80010aa6004c0038685124e2e745f88bdb1822300c62282af03d22454a6680fd121d003640f87e9006622a2005c003000e170c07b40038016004c0018001001a108c04785590926108420f80dd0aa607e41d7802324820ed40ec81cd11f221f447088f1120e22cc16683610029008e000800d0846000c009808f03f20ebc2ac84930842008c0a7400b8002003420f800b0846011c0098003011e1564249810b0aa6001c1a683bf07660f040ec951b09f610dc8b480fb04a24b6c1d78025039a335c472400d8016000425a800300160444006801300020084a9d803d06ea07e40414023800600042a980070d021a140f88273026e03ec24e84fa8043004c2b08395000210ac054803b003b004c00d82cd003a27344cd88c50b02146418a401d8036004c1ac8017003a22f443c83610102005200ec1f900260d6400e888d041e020468b819b004900761b08581002a020444f401b83f2004c1ac891d125a245c4568581002f355400b900107b23fb200bc3df07ba3f72006c47f0001002e00180010aa6004c00385610016003421284290842023c1ca801b002e127427d813700520964a7880198026023c1a58359066a021c00c82cc802f004c2b0800108420e5400d8429084a15648698013011e0d6400381f927ee0ebc98080130ac20e541ac81f9074a0d2c0048017123a15fc54382651a91005e009835903de00541b980170599006e0008553000e1aa40008559026e04cc33a870a801b000c000801d083e00341a683b30782006c2ed951a801b00340fc80030026000400e8423075e1564249841f0016154c01081370036490426181d9039a238447887e9120e0edc00a81f7059900860fc80010aa6004c003802903e253c449381c1173a03046a3401d801a07e400180010ab2004c2b08395003604dc09986750052049ca788145019e02d440c834f075e169c0c6817e803700340fc80010ab2002c86980030aa6004c00384fb093610dc24e8ecd27ee249c00d83af2601006e0008013084e3fcc069400d800600042a98013000e158457091272a76190c36680390846029419381db026e04c41ca834b29b2076433280cd019e13ec18e85ed1912091c1f3893f1292255c2d588e48017000c0058001084a107c213953b0362))) (q (q (ReplayFast.packedGroup 5 0x148c8e8401b802e006400780090fd60004200800b005e003449684e7013e1b043cd85530026001c2b081d90b16168c96682e3124e0754195868480330004005800d002610ac1bc80910012246c2b08395001e000c03985a70031005e0098009123a00344968561072a003c00580030002109c05780a9004e050c1ac867905be16ec00b400d801a002a00cc8e118f20b7a007c00b0012000c00085530026001c006800f083e108c0228047054206bc1958029042e245404881690d0a0ebc4938d391ae60abc695400f80320164005800900021584007891b29b2006c05481f88037016494681d90026001c34886e51386006c0478129025625ec4de86331ded006e94680091236000c000855300264c540e481cc803301640058009000600042a98013000e15841cd83950032009c0ec842b0b4653641ba82e301220e940ea832b00524bac0b48685122a244c1d789270b82098c68b40198736003c0098561072a0164005802f0002001c2d3801908561a441bc86e51eca242c47c87e9120e006c03c808f193a04a409586b911da240c3b983868037002447080130ac20e6c1ca80030002154c44b9315029500662b0839b0b4e003c009839500160024000842701520d2c7b281f911c1003e02c800b000600042a980070b16076418e86650dca0b641938691026202a40b4400b8012000400985610362002c212842908420d641a58395001e24743f588ad122e024401b88c7002d003e0008429002607e450e8161011d002e0d88009000600042ac85530026001c005800f13f6110c3f288c511aa07e401c930b00f2023c0b088b911be116ca2482f106624bac4549063116a280c160881b11820a0c20f83cd0a861254608400f8362002400085530026001c0078443261616b2007c00b0362000c00085590aa6004c003833500b6195c008845b00724c2c19892eb20c6003c20f83590a86077c3b8833b04ae18a4315826300d62f2c5fb916910622b6a007c013002207e422d86730002154c003930b0e7a0cbc01c8561072a01cc2d3800f0cca454418e8c890e8201840e284670ff900460018013141e249a007c0130ac20e5400480010aa6001c03985a702fe116c01c930b065e1cf4332800e801706c400480010aa6004c0038561084e108c1ca834b0036190c05280270286002c49385ad0e7a28a401c81310dca003e18e82b11911002e000856103620024213801308460e5400d80a5004e050c1a58030801300042a980130ac20774004853d0c86024405283e9124e109c21180a9004e0d2c0a1800b036200b2005c009000207740098091015214f42a9864300210026004800b001b) (ReplayFast.packedGroup 3 0x4006800b083e108c022938b008d001e0058001001a107c211804708420024003858b002e199400c8217043a1bea00cc58b000e005400b866500020034210800903ae07e437d401780160004006841f0846011402382a1003d00560058001001a107c211804700260244108808e801b0034007800b0002004c0038561002a07e4054808f061a116ca24832f00e6169c332831d27290056006800f001600bc0048003000215642008013125a005c3f5809109ce027c360879b0032006c0388145002200542de81230b160cc427c4011801224b427387eb0026247400780010aa610040038927002207c444083af122a)) (q (ReplayFast.packedGroup 1 0x15ac7a34003830215c47984001800a0054003800b0002003420f8423008e108400780090006154c00980170656085c0b4892d0fd600441d792e8802f) (ReplayFast.packedGroup 0 0x1000a0cdc0014005866e4ab2001c0031e66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46420 : (runProg 6 (evenMask 217) (s46420,get4 s46420 0) p46420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h69 h73 h77 h82 h83 h85 h89 h110 h114 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s46420 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4022,(R (R Z7804 u116 116) u119 119),(R u1 Z4 1)⟩,⟨(R u32 Z1203 32),Z4714,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2030,(R (R Z6823 u85 85) u116 116),Z2030,Z2030⟩,⟨Z3032,(R Z7274 u119 119),Z3032,Z3032⟩⟩,⟨⟨Z320,Z4198,Z320,Z320⟩,⟨(R u32 Z1418 32),Z5233,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2209,(R Z6954 u82 82),Z2209,Z2209⟩,⟨(R Z3258 u119 119),(R Z7386 u116 116),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z586,Z4348,Z586,Z586⟩,⟨(R u96 Z1600 96),Z6081,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R Z7088 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3517,(R Z7565 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4524,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1867 u116 116),(R Z6720 u89 89),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2647,Z7180,Z2647,Z2647⟩,⟨Z3760,(R (R Z7676 u85 85) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4064,(R Z7835 u116 116),(R u1 Z92 1)⟩,⟨(R u96 Z1242 96),Z4793,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z6850 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3094,(R (R Z7309 u82 82) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z380,Z4242,Z380,Z380⟩,⟨(R u96 Z1456 96),Z5357,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,(R Z6977 u85 85),Z2233,Z2233⟩,⟨Z3323,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z613,Z4394,Z613,Z613⟩,⟨(R u32 Z1635 32),Z6227,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2409 48),(R Z7108 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3575,(R Z7590 u83 83),Z3575,Z3575⟩⟩,⟨⟨Z1001,Z4564,Z1001,Z1001⟩,⟨Z1930,Z6748,Z1930,Z1930⟩,⟨Z2780,(R Z7212 u82 82),Z2780,Z2780⟩,⟨Z3848,(R Z7702 u89 89),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,⟨Z1327,Z4945,Z1327,Z1327⟩,⟨Z2140,(R Z6878 u119 119),Z2140,Z2140⟩,⟨Z3147,(R Z7330 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z471,Z4278,Z471,Z471⟩,⟨(R u32 Z1521 32),Z5511,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z7017,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3397,(R (R Z7521 u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z695 u13 13),Z4432,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6415 u83 83),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z7129,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3654,(R Z7615 u83 83),Z3654,Z3654⟩⟩,⟨⟨Z1096,Z4610,Z1096,Z1096⟩,⟨Z1963,Z6771,Z1963,Z1963⟩,⟨Z2866,(R Z7231 u85 85),Z2866,Z2866⟩,⟨Z3874,(R Z7731 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z263,Z4154,Z263,Z263⟩,⟨Z1372,Z5113,Z1372,Z1372⟩,⟨Z2176,(R Z6906 u89 89),Z2176,Z2176⟩,⟨(R Z3205 u110 110),Z7353,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z519,Z4314,Z519,Z519⟩,⟨(R u96 Z1559 96),Z5757,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,(R Z7054 u82 82),Z2312,Z2312⟩,⟨Z3456,(R (R Z7542 u82 82) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u77 Z764 77),Z4478,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1821,Z6535,Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z7156,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3706,(R Z7645 u85 85),Z3706,Z3706⟩⟩,⟨⟨Z1151,Z4660,Z1151,Z1151⟩,⟨Z1998,(R Z6805 u82 82),Z1998,Z1998⟩,⟨Z2988,Z7252,Z2988,Z2988⟩,⟨Z3982,Z7774,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4034,Z7810,(R u1 Z37 1)⟩,⟨(R u32 Z1212 32),Z4726,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z6829 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7279 u116 116) u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z336,Z4210,Z336,Z336⟩,⟨(R u32 Z1425 32),Z5239,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R Z6958 u82 82),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7395,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z591,Z4358,Z591,Z591⟩,⟨(R u96 Z1604 96),(R Z6123 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R Z7092 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3525,(R (R Z7570 u83 83) u85 85),Z3525,Z3525⟩⟩,⟨⟨(R u51 Z943 51),Z4534,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1871,Z6732,Z1871,Z1871⟩,⟨(R u113 Z2724 113),Z7185,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3764,(R Z7685 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4072,(R Z7840 u116 116),(R u1 Z102 1)⟩,⟨Z1250,Z4906,Z1250,Z1250⟩,⟨(R u112 Z2076 112),Z6854,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3103 u116 116),(R (R Z7314 u82 82) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z386,Z4254,Z386,Z386⟩,⟨Z1466,Z5402,Z1466,Z1466⟩,⟨Z2237,(R Z6987 u89 89),Z2237,Z2237⟩,⟨Z3328,(R (R Z7509 u82 82) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u77 Z647 77),Z4402,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1644 96),(R (R Z6351 u82 82) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R Z7113 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3596,(R Z7595 u83 83),Z3596,Z3596⟩⟩,⟨⟨Z1014,Z4574,Z1014,Z1014⟩,⟨Z1941,Z6754,Z1941,Z1941⟩,⟨(R Z2785 u114 114),(R Z7218 u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3859,(R Z7710 u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4118,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1349,Z4971,Z1349,Z1349⟩,⟨Z2146,Z6882,Z2146,Z2146⟩,⟨(R Z3157 u121 121),(R Z7336 u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z478,Z4286,Z478,Z478⟩,⟨(R u32 Z1531 32),Z5609,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z7027 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3427,(R Z7526 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u77 Z705 77),Z4442,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R Z1760 u66 66),(R (R Z6433 u83 83) u119 119),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2466 48),Z7135,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3665,(R (R Z7621 u83 83) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z1105,Z4626,Z1105,Z1105⟩,⟨(R Z1972 u110 110),Z6777,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2890 u119 119),(R Z7236 u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3878,(R Z7735 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z288,Z4164,Z288,Z288⟩,⟨Z1378,Z5150,Z1378,Z1378⟩,⟨(R Z2183 u110 110),(R Z6913 u119 119),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3211,Z7360,Z3211,Z3211⟩⟩,⟨⟨(R Z536 u9 9),Z4322,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1572,(R Z5973 u82 82),Z1572,Z1572⟩,⟨Z2333,Z7059,Z2333,Z2333⟩,⟨Z3463,(R Z7549 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z775,Z4490,Z775,Z775⟩,⟨Z1840,Z6561,Z1840,Z1840⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7160 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3715,(R Z7649 u85 85),Z3715,Z3715⟩⟩,⟨⟨Z1160,Z4674,Z1160,Z1160⟩,⟨Z2007,(R Z6810 u83 83),Z2007,Z2007⟩,⟨(R Z2995 u121 121),Z7256,(R Z2995 u121 121),(R Z2995 u121 121)⟩,⟨Z3990,Z7780,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4046,(R (R Z7819 u116 116) u119 119),(R u1 Z41 1)⟩,⟨(R u32 Z1219 32),Z4736,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R (R Z6835 u89 89) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3054,Z7284,Z3054,Z3054⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4218,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),Z5256,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,(R Z6963 u83 83),Z2225,Z2225⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z599,Z4372,Z599,Z599⟩,⟨(R u96 Z1608 96),Z6159,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R Z7099 u83 83),Z2401,Z2401⟩,⟨Z3557,(R (R Z7578 u83 83) u89 89),Z3557,Z3557⟩⟩,⟨⟨(R Z957 u17 17),Z4546,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6737 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2750,(R (R Z7203 u82 82) u85 85),Z2750,Z2750⟩,⟨Z3826,(R (R Z7691 u89 89) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z155,Z4080,Z155,Z155⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4920,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6859 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R (R Z7321 u83 83) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z395,Z4262,Z395,Z395⟩,⟨Z1488,Z5440,Z1488,Z1488⟩,⟨Z2241,Z6999,Z2241,Z2241⟩,⟨Z3337,(R (R Z7513 u82 82) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4410,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1652 96),(R Z6373 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z7117 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3616,(R (R Z7599 u83 83) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4584,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1950,Z6761,Z1950,Z1950⟩,⟨Z2797,(R (R Z7223 u83 83) u119 119),Z2797,Z2797⟩,⟨Z3863,(R (R (R Z7719 u89 89) u116 116) u119 119),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4128,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5045,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2158,Z6896,Z2158,Z2158⟩,⟨Z3179,(R Z7341 u85 85),Z3179,Z3179⟩⟩,⟨⟨Z501,Z4294,Z501,Z501⟩,⟨(R u32 Z1535 32),Z5670,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z7032 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3434,(R Z7532 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z745 u13 13),Z4450,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1765,(R (R Z6450 u85 85) u89 89),Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R Z7141 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3672,(R (R Z7628 u83 83) u119 119),Z3672,Z3672⟩⟩,⟨⟨Z1137,Z4638,Z1137,Z1137⟩,⟨Z1977,(R Z6796 u82 82),Z1977,Z1977⟩,⟨Z2958,(R (R Z7242 u89 89) u116 116),Z2958,Z2958⟩,⟨Z3882,Z7746,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4178,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1396,Z5176,Z1396,Z1396⟩,⟨(R Z2188 u110 110),Z6927,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3233,Z7370,Z3233,Z3233⟩⟩,⟨⟨Z548,Z4330,Z548,Z548⟩,⟨(R u32 Z1576 32),(R Z6005 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2337 77),(R Z7064 u119 119),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3488,(R (R Z7555 u82 82) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4502,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1846,Z6641,Z1846,Z1846⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7168 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3722,(R (R Z7656 u85 85) u119 119),Z3722,Z3722⟩⟩,⟨⟨Z1167,Z4686,Z1167,Z1167⟩,⟨Z2018,(R (R Z6814 u83 83) u119 119),Z2018,Z2018⟩,⟨Z3005,(R Z7261 u119 119),Z3005,Z3005⟩,⟨Z4002,(R Z7785 u116 116),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4056,Z7830,(R u1 Z45 1)⟩,⟨(R u96 Z1235 96),Z4741,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z6840,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3078,Z7290,Z3078,Z3078⟩⟩,⟨⟨Z374,Z4228,Z374,Z374⟩,⟨(R u96 Z1446 96),Z5296,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R Z6969 u83 83),Z2229,Z2229⟩,⟨Z3317,(R (R (R Z7495 u82 82) u83 83) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z606,Z4384,Z606,Z606⟩,⟨(R u32 Z1630 32),Z6205,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2405 48),(R Z7104 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3563,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3563,Z3563⟩⟩,⟨⟨Z992,Z4556,Z992,Z992⟩,⟨(R Z1923 u69 69),(R Z6742 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2762,(R Z7208 u82 82),Z2762,Z2762⟩,⟨Z3830,(R Z7697 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,⟨Z1314,Z4929,Z1314,Z1314⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6870 u116 116) u119 119),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7326 u83 83) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z403,Z4270,Z403,Z403⟩,⟨(R u77 Z1508 77),Z5491,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2248 48),(R Z7005 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3392,(R (R Z7517 u82 82) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6389 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),(R (R Z7124 u89 89) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3620,(R Z7607 u83 83),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4596,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1956,(R Z6767 u85 85),Z1956,Z1956⟩,⟨Z2840,(R (R Z7227 u85 85) u89 89),Z2840,Z2840⟩,⟨Z3869,(R Z7725 u89 89),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z247,Z4138,Z247,Z247⟩,⟨Z1363,Z5071,Z1363,Z1363⟩,⟨Z2166,Z6901,Z2166,Z2166⟩,⟨Z3189,(R (R Z7347 u89 89) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4302,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),Z5707,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z7044,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3451,(R Z7536 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z749,Z4466,Z749,Z749⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6477 u85 85) u119 119),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),(R Z7148 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3697,(R Z7632 u83 83),Z3697,Z3697⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4650,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1990,(R Z6801 u82 82),Z1990,Z1990⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7246 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3886,(R Z7758 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z300,Z4190,Z300,Z300⟩,⟨(R (R Z1410 u83 83) u89 89),Z5198,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2203,(R Z6949 u82 82),Z2203,Z2203⟩,⟨Z3249,(R Z7379 u119 119),Z3249,Z3249⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4338,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),(R Z6045 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2341 77),(R (R Z7083 u82 82) u85 85),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3496,(R (R Z7561 u82 82) u119 119),Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4516,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z6713,Z1857,Z1857⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7175 u83 83),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3739,(R Z7670 u85 85),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4698,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R Z2026 u119 119),(R (R Z6818 u85 85) u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u51 Z3017 51),(R Z7268 u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩,⟨Z4012,(R Z7792 u119 119),Z4012,Z4012⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4024,(R Z7806 u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1206 32),Z4716,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),(R (R Z6825 u85 85) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,Z7275,Z3035,Z3035⟩⟩,⟨⟨Z326,Z4200,Z326,Z326⟩,⟨(R u32 Z1419 32),Z5235,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,(R (R Z6955 u82 82) u119 119),Z2212,Z2212⟩,⟨Z3260,(R Z7392 u119 119),Z3260,Z3260⟩⟩,⟨⟨Z587,Z4350,Z587,Z587⟩,⟨(R u96 Z1601 96),(R Z6085 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3521,(R Z7566 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4526,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1868 u116 116),(R Z6725 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2648,Z7181,Z2648,Z2648⟩,⟨Z3761,(R (R Z7678 u85 85) u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4066,(R (R Z7837 u116 116) u119 119),(R u1 Z99 1)⟩,⟨(R u96 Z1244 96),Z4804,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6851,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3099 u116 116),(R Z7311 u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z382,Z4246,Z382,Z382⟩,⟨(R u96 Z1457 96),Z5361,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2234,(R (R Z6978 u85 85) u119 119),Z2234,Z2234⟩,⟨Z3325,(R (R Z7503 u82 82) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z614,Z4396,Z614,Z614⟩,⟨(R u32 Z1639 32),(R Z6269 u116 116),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),(R Z7109 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3589,(R (R Z7591 u83 83) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z1005,Z4566,Z1005,Z1005⟩,⟨Z1931,(R Z6750 u82 82),Z1931,Z1931⟩,⟨(R Z2781 u114 114),(R Z7213 u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3849,(R Z7703 u89 89),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4106,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1328,Z4946,Z1328,Z1328⟩,⟨Z2141,(R Z6879 u119 119),Z2141,Z2141⟩,⟨(R Z3152 u121 121),(R Z7331 u83 83),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z472,Z4280,Z472,Z472⟩,⟨(R u32 Z1522 32),Z5530,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z7022 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3399,(R Z7522 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z697,Z4434,Z697,Z697⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6425 u83 83) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2459 48),(R Z7131 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3656,(R Z7616 u83 83),Z3656,Z3656⟩⟩,⟨⟨Z1100,Z4614,Z1100,Z1100⟩,⟨Z1966,(R Z6773 u116 116),Z1966,Z1966⟩,⟨Z2882,(R Z7233 u85 85),Z2882,Z2882⟩,⟨Z3875,(R Z7732 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z267,Z4158,Z267,Z267⟩,⟨Z1374,Z5131,Z1374,Z1374⟩,⟨Z2177,Z6907,Z2177,Z2177⟩,⟨(R Z3207 u110 110),Z7355,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z522,Z4316,Z522,Z522⟩,⟨(R u96 Z1560 96),Z5759,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2316,(R Z7055 u83 83),Z2316,Z2316⟩,⟨Z3458,(R Z7544 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u77 Z765 77),Z4482,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1822,Z6541,Z1822,Z1822⟩,⟨(R u113 Z2520 113),Z7157,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3708,(R (R Z7646 u85 85) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z1154,Z4662,Z1154,Z1154⟩,⟨Z2001,(R (R Z6807 u83 83) u89 89),Z2001,Z2001⟩,⟨Z2991,(R Z7253 u119 119),Z2991,Z2991⟩,⟨Z3984,(R Z7776 u116 116),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4036,(R Z7813 u119 119),(R u1 Z38 1)⟩,⟨(R u32 Z1215 32),Z4730,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R Z6830 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7280 u116 116),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z346,Z4212,Z346,Z346⟩,⟨(R u32 Z1426 32),Z5241,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,(R (R Z6960 u83 83) u89 89),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7396,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z593,Z4362,Z593,Z593⟩,⟨(R u96 Z1605 96),(R Z6127 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3528,(R (R (R Z7572 u83 83) u85 85) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u51 Z945 51),Z4538,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1873,(R Z6734 u82 82),Z1873,Z1873⟩,⟨Z2734,Z7186,Z2734,Z2734⟩,⟨Z3813,(R Z7687 u85 85),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R Z7850 u119 119),(R u1 Z103 1)⟩,⟨Z1255,Z4911,Z1255,Z1255⟩,⟨Z2079,Z6855,Z2079,Z2079⟩,⟨(R Z3104 u116 116),(R (R Z7316 u82 82) u119 119),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z389,Z4256,Z389,Z389⟩,⟨Z1471,Z5416,Z1471,Z1471⟩,⟨Z2238,(R Z6989 u89 89),Z2238,Z2238⟩,⟨Z3331,(R (R Z7510 u82 82) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u77 Z648 77),Z4404,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1645 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R (R Z7114 u85 85) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3613,(R Z7596 u83 83),Z3613,Z3613⟩⟩,⟨⟨Z1015,Z4576,Z1015,Z1015⟩,⟨Z1943,Z6755,Z1943,Z1943⟩,⟨(R Z2786 u114 114),(R Z7219 u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3860,(R Z7715 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4122,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1352,Z4979,Z1352,Z1352⟩,⟨Z2152,(R Z6887 u82 82),Z2152,Z2152⟩,⟨Z3158,(R (R Z7337 u85 85) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R Z480 u9 9),Z4288,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1532 32),Z5611,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z7028,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3430,(R (R Z7527 u82 82) u119 119),Z3430,Z3430⟩⟩,⟨⟨Z714,Z4444,Z714,Z714⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6434 u83 83) u119 119),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2467 48),Z7138,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3668,(R (R Z7623 u83 83) u119 119),Z3668,Z3668⟩⟩,⟨⟨Z1112,Z4630,Z1112,Z1112⟩,⟨(R Z1974 u110 110),(R (R Z6793 u82 82) u83 83),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7238 u89 89),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z3879,(R Z7737 u119 119),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z289,Z4166,Z289,Z289⟩,⟨Z1380,Z5158,Z1380,Z1380⟩,⟨(R Z2184 u110 110),Z6914,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3222,(R Z7364 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R Z538 u9 9),Z4324,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1573 32),(R Z5977 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2334 77),Z7060,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3464,(R Z7550 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z777,Z4494,Z777,Z777⟩,⟨Z1843,(R Z6577 u116 116),Z1843,Z1843⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7161 u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3716,(R Z7650 u85 85),Z3716,Z3716⟩⟩,⟨⟨Z1161,Z4678,Z1161,Z1161⟩,⟨Z2010,(R Z6811 u83 83),Z2010,Z2010⟩,⟨(R (R Z2996 u114 114) u121 121),Z7257,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3994,(R Z7782 u116 116),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4050,(R Z7820 u116 116),(R u1 Z42 1)⟩,⟨(R u32 Z1221 32),Z4737,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R Z6836 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3066,Z7285,Z3066,Z3066⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4220,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),Z5271,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R (R Z6965 u83 83) u116 116),Z2226,Z2226⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7491 u82 82) u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z600,Z4374,Z600,Z600⟩,⟨Z1624,(R Z6177 u82 82),Z1624,Z1624⟩,⟨(R u48 Z2402 48),(R (R Z7101 u83 83) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,(R (R Z7579 u83 83) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z989,Z4550,Z989,Z989⟩,⟨Z1899,Z6739,Z1899,Z1899⟩,⟨Z2754,(R (R Z7204 u82 82) u89 89),Z2754,Z2754⟩,⟨Z3827,(R Z7692 u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z158,Z4082,Z158,Z158⟩,⟨Z1307,Z4921,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6860,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R Z7323 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z398,Z4264,Z398,Z398⟩,⟨(R Z1489 u13 13),Z5441,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2242,Z7000,Z2242,Z2242⟩,⟨Z3339,(R (R Z7514 u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4414,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1658 96),(R (R Z6377 u82 82) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R Z7119 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3617,(R (R Z7601 u83 83) u119 119),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4586,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1951,Z6762,Z1951,Z1951⟩,⟨(R u51 Z2805 51),(R Z7224 u83 83),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3864,(R (R Z7720 u89 89) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4130,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5055,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2159,(R Z6897 u119 119),Z2159,Z2159⟩,⟨Z3181,(R Z7344 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z504,Z4296,Z504,Z504⟩,⟨(R u96 Z1546 96),Z5685,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),Z7034,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3436,(R (R Z7533 u82 82) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R Z746 u13 13),Z4454,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1770,(R (R Z6451 u85 85) u89 89),Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z7143,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3675,(R (R Z7629 u83 83) u119 119),Z3675,Z3675⟩⟩,⟨⟨Z1141,Z4642,Z1141,Z1141⟩,⟨Z1980,(R Z6797 u82 82),Z1980,Z1980⟩,⟨Z2959,(R Z7243 u89 89),Z2959,Z2959⟩,⟨Z3883,(R Z7754 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4182,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1405,Z5192,Z1405,Z1405⟩,⟨Z2189,Z6930,Z2189,Z2189⟩,⟨Z3234,Z7374,Z3234,Z3234⟩⟩,⟨⟨Z557,Z4332,Z557,Z557⟩,⟨(R u32 Z1577 32),(R Z6007 u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z7066,Z2338,Z2338⟩,⟨Z3491,(R (R Z7557 u82 82) u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4506,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,(R (R Z6658 u116 116) u119 119),Z1848,Z1848⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7169 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3733,(R Z7658 u85 85),Z3733,Z3733⟩⟩,⟨⟨Z1172,Z4690,Z1172,Z1172⟩,⟨Z2021,(R Z6815 u83 83),Z2021,Z2021⟩,⟨Z3006,Z7262,Z3006,Z3006⟩,⟨Z4006,(R Z7786 u116 116),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4058,Z7832,(R u1 Z89 1)⟩,⟨(R u96 Z1236 96),Z4743,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z6842 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3081,Z7291,Z3081,Z3081⟩⟩,⟨⟨Z377,Z4230,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5312,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,(R Z6972 u85 85),Z2230,Z2230⟩,⟨Z3319,(R (R Z7496 u82 82) u83 83),Z3319,Z3319⟩⟩,⟨⟨Z607,Z4386,Z607,Z607⟩,⟨(R u32 Z1632 32),(R Z6209 u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2406 48),(R Z7105 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3564,(R (R Z7585 u83 83) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z993,Z4558,Z993,Z993⟩,⟨Z1924,Z6743,Z1924,Z1924⟩,⟨Z2774,(R (R Z7209 u82 82) u116 116),Z2774,Z2774⟩,⟨Z3831,(R (R Z7699 u89 89) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,⟨Z1315,Z4940,Z1315,Z1315⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6871 u116 116),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3134,(R Z7327 u83 83),Z3134,Z3134⟩⟩,⟨⟨Z404,Z4272,Z404,Z404⟩,⟨(R (R Z1514 u85 85) u89 89),Z5492,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z7007,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3393,(R (R (R Z7518 u82 82) u89 89) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R Z692 u13 13),Z4424,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6393 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2453,(R Z7125 u89 89),Z2453,Z2453⟩,⟨Z3632,(R (R Z7608 u83 83) u119 119),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4598,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1957,(R Z6768 u89 89),Z1957,Z1957⟩,⟨Z2841,(R Z7228 u85 85),Z2841,Z2841⟩,⟨Z3870,(R (R Z7727 u89 89) u119 119),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z249,Z4142,Z249,Z249⟩,⟨Z1368,Z5072,Z1368,Z1368⟩,⟨Z2170,(R Z6903 u82 82),Z2170,Z2170⟩,⟨Z3191,(R (R Z7349 u89 89) u119 119),Z3191,Z3191⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4306,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1556 96),Z5709,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z7046,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3452,(R Z7537 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u77 Z761 77),Z4470,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6509 u89 89) u116 116),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),Z7150,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3701,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4652,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1992,(R (R Z6802 u82 82) u119 119),Z1992,Z1992⟩,⟨(R (R Z2971 u50 50) u57 57),Z7248,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3974,Z7760,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z308,Z4192,Z308,Z308⟩,⟨(R (R Z1412 u83 83) u89 89),Z5200,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2204,(R Z6950 u82 82),Z2204,Z2204⟩,⟨Z3250,Z7380,Z3250,Z3250⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4342,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),(R Z6059 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2342 u110 110),(R (R Z7084 u82 82) u89 89),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3505,(R (R Z7562 u82 82) u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4518,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1859,Z6714,Z1859,Z1859⟩,⟨(R u51 Z2637 51),(R Z7176 u85 85),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3756,(R Z7671 u85 85),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4702,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2027 u119 119),(R Z6819 u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3018,Z7269,Z3018,Z3018⟩,⟨Z4014,Z7794,Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4026,(R Z7808 u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u32 Z1209 32),Z4718,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R Z6826 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3044,Z7276,Z3044,Z3044⟩⟩,⟨⟨Z334,Z4202,Z334,Z334⟩,⟨(R u32 Z1420 32),Z5236,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,(R Z6956 u82 82),Z2214,Z2214⟩,⟨(R Z3261 u119 119),(R Z7393 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z588,Z4352,Z588,Z588⟩,⟨(R u96 Z1602 96),(R Z6115 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),(R Z7090 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3522,(R (R Z7568 u83 83) u85 85),Z3522,Z3522⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4528,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1869 u116 116),Z6726,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2712 113),(R Z7182 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3762,(R Z7681 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4068,(R (R Z7838 u116 116) u119 119),(R u1 Z100 1)⟩,⟨(R u96 Z1245 96),Z4847,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R Z6852 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3100 u116 116),(R Z7312 u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z383,Z4248,Z383,Z383⟩,⟨(R u96 Z1458 96),Z5374,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2235,(R Z6980 u85 85),Z2235,Z2235⟩,⟨Z3326,(R (R (R Z7506 u82 82) u85 85) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z616,Z4398,Z616,Z616⟩,⟨(R u32 Z1642 32),Z6285,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z7110 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3591,(R (R Z7593 u83 83) u119 119),Z3591,Z3591⟩⟩,⟨⟨Z1008,Z4568,Z1008,Z1008⟩,⟨Z1934,(R Z6751 u83 83),Z1934,Z1934⟩,⟨(R Z2782 u114 114),(R (R Z7216 u83 83) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3854,(R Z7707 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4110,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1330,Z4951,Z1330,Z1330⟩,⟨Z2144,(R Z6880 u119 119),Z2144,Z2144⟩,⟨(R Z3153 u121 121),(R (R Z7332 u85 85) u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z473,Z4282,Z473,Z473⟩,⟨(R u32 Z1523 32),Z5571,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R (R Z7023 u116 116) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3418,(R Z7524 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u77 Z702 77),Z4436,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6426 u83 83) u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2460 48),Z7132,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3658,(R (R Z7618 u83 83) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z1101,Z4618,Z1101,Z1101⟩,⟨Z1969,(R Z6775 u119 119),Z1969,Z1969⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z7234 u85 85) u119 119),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z3876,Z7733,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z268,Z4160,Z268,Z268⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨Z2178,Z6909,Z2178,Z2178⟩,⟨(R Z3208 u110 110),(R Z7356 u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z529,Z4318,Z529,Z529⟩,⟨(R u96 Z1561 96),Z5800,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2318 u13 13),(R Z7056 u85 85),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3460,(R (R Z7546 u82 82) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u77 Z766 77),Z4484,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1828,Z6543,Z1828,Z1828⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R Z7158 u116 116),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3710,(R Z7647 u85 85),Z3710,Z3710⟩⟩,⟨⟨Z1155,Z4666,Z1155,Z1155⟩,⟨Z2002,(R Z6808 u83 83),Z2002,Z2002⟩,⟨(R (R Z2993 u114 114) u121 121),Z7254,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3986,Z7777,Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,Z7815,(R u1 Z39 1)⟩,⟨(R u32 Z1216 32),Z4733,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R (R Z6833 u89 89) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7281 u116 116),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4214,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5248,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,(R Z6961 u83 83),Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7397,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z594,Z4366,Z594,Z594⟩,⟨(R u96 Z1606 96),(R Z6153 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R Z7097 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3540,(R (R (R Z7574 u83 83) u85 85) u119 119),Z3540,Z3540⟩⟩,⟨⟨(R u51 Z954 51),Z4540,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6735 u83 83),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2748,Z7187,Z2748,Z2748⟩,⟨Z3816,(R Z7688 u89 89),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R Z7851 u119 119),(R u1 Z104 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4913,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2083,(R Z6857 u116 116),Z2083,Z2083⟩,⟨Z3105,(R Z7317 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z391,Z4258,Z391,Z391⟩,⟨Z1477,Z5432,Z1477,Z1477⟩,⟨Z2239,(R Z6990 u89 89),Z2239,Z2239⟩,⟨Z3333,(R (R Z7511 u82 82) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R u77 Z654 77),Z4406,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1648 96),(R Z6361 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R Z7115 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3614,(R Z7597 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4578,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1946,(R Z6758 u116 116),Z1946,Z1946⟩,⟨Z2795,(R Z7220 u83 83),Z2795,Z2795⟩,⟨Z3861,(R Z7716 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4124,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1354 u82 82) u89 89),Z4985,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2155,(R Z6888 u83 83),Z2155,Z2155⟩,⟨Z3163,(R (R Z7339 u85 85) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z497,Z4290,Z497,Z497⟩,⟨(R u32 Z1533 32),Z5636,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z7029,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3432,(R Z7528 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R Z723 u110 110),Z4446,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6436 u83 83) u119 119),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2469 48),(R Z7139 u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3670,(R Z7625 u83 83),Z3670,Z3670⟩⟩,⟨⟨Z1114,Z4634,Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R (R Z6794 u82 82) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2892 u116 116),(R Z7239 u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3880,Z7739,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z293,Z4170,Z293,Z293⟩,⟨Z1383,Z5163,Z1383,Z1383⟩,⟨(R Z2185 u110 110),Z6915,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3223,Z7368,Z3223,Z3223⟩⟩,⟨⟨Z544,Z4326,Z544,Z544⟩,⟨(R u32 Z1574 32),(R Z5979 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,Z7061,Z2335,Z2335⟩,⟨Z3465,(R (R Z7552 u82 82) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4498,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1844,(R Z6585 u119 119),Z1844,Z1844⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7163 u119 119),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3718,(R (R Z7654 u85 85) u116 116),Z3718,Z3718⟩⟩,⟨⟨Z1163,Z4680,Z1163,Z1163⟩,⟨Z2014,(R (R Z6812 u83 83) u116 116),Z2014,Z2014⟩,⟨(R (R Z2997 u114 114) u121 121),Z7258,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3996,(R (R Z7783 u116 116) u119 119),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4052,(R Z7821 u116 116),(R u1 Z43 1)⟩,⟨(R u96 Z1229 96),Z4738,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R Z6837 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,(R Z7287 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z353,Z4222,Z353,Z353⟩,⟨(R u96 Z1444 96),Z5275,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R Z6966 u83 83),Z2227,Z2227⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7492 u82 82) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z601,Z4378,Z601,Z601⟩,⟨(R u32 Z1627 32),(R Z6183 u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2403 48),(R Z7102 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,(R (R Z7580 u83 83) u89 89),Z3560,Z3560⟩⟩,⟨⟨Z990,Z4552,Z990,Z990⟩,⟨(R Z1920 u69 69),Z6740,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7205 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3828,(R Z7694 u89 89),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,⟨Z1309,Z4923,Z1309,Z1309⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6863 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R Z7324 u83 83),Z3121,Z3121⟩⟩,⟨⟨Z400,Z4266,Z400,Z400⟩,⟨(R Z1490 u13 13),Z5450,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2243 48),(R Z7003 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,(R (R Z7515 u82 82) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4416,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6381 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7120 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3618,(R Z7603 u83 83),Z3618,Z3618⟩⟩,⟨⟨Z1044,Z4590,Z1044,Z1044⟩,⟨Z1953,(R Z6765 u82 82),Z1953,Z1953⟩,⟨(R u51 Z2806 51),(R Z7225 u83 83),(R u51 Z2806 51),(R u51 Z2806 51)⟩,⟨Z3866,(R (R Z7721 u89 89) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4134,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,Z5061,Z1360,Z1360⟩,⟨Z2162,Z6898,Z2162,Z2162⟩,⟨Z3182,(R Z7345 u89 89),Z3182,Z3182⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4298,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),Z5691,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),Z7036,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3437,(R Z7534 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z747 u13 13),Z4458,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u51 Z1782 51),(R (R Z6452 u85 85) u89 89),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2475 112),(R Z7146 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3680,(R Z7630 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4644,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1988,(R Z6798 u82 82),Z1988,Z1988⟩,⟨Z2962,(R (R Z7244 u89 89) u119 119),Z2962,Z2962⟩,⟨Z3884,(R (R Z7755 u116 116) u119 119),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4186,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5194,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2191,(R (R Z6946 u82 82) u83 83),Z2191,Z2191⟩,⟨Z3235,Z7375,Z3235,Z3235⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4334,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z6035,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2339 77),Z7067,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3493,(R Z7558 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4510,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,(R (R Z6660 u116 116) u119 119),Z1851,Z1851⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7170,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3735,(R Z7662 u85 85),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4694,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2024 u119 119),(R Z6816 u83 83),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3009,Z7263,Z3009,Z3009⟩,⟨Z4008,(R Z7787 u119 119),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4060,(R (R Z7833 u116 116) u119 119),(R u1 Z90 1)⟩,⟨(R u96 Z1238 96),Z4768,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6843,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3082,(R (R Z7307 u82 82) u83 83),Z3082,Z3082⟩⟩,⟨⟨Z378,Z4234,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5321,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,(R Z6973 u85 85),Z2231,Z2231⟩,⟨Z3321,(R (R (R Z7497 u82 82) u83 83) u119 119),Z3321,Z3321⟩⟩,⟨⟨Z611,Z4390,Z611,Z611⟩,⟨(R u32 Z1633 32),Z6221,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2407 48),(R Z7106 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3566,(R (R Z7586 u83 83) u89 89),Z3566,Z3566⟩⟩,⟨⟨Z996,Z4560,Z996,Z996⟩,⟨Z1927,(R Z6744 u119 119),Z1927,Z1927⟩,⟨Z2775,(R Z7210 u82 82),Z2775,Z2775⟩,⟨Z3832,(R Z7700 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z185,Z4096,Z185,Z185⟩,⟨Z1316,Z4943,Z1316,Z1316⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6872 u116 116),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3135,(R (R Z7328 u83 83) u119 119),Z3135,Z3135⟩⟩,⟨⟨Z405,Z4274,Z405,Z405⟩,⟨Z1519,Z5495,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z7011,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3394,(R (R Z7519 u82 82) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z693 u13 13),Z4426,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1712,(R Z6397 u82 82),Z1712,Z1712⟩,⟨(R u48 Z2456 48),(R Z7126 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3639,(R Z7610 u83 83),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4602,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1960,Z6769,Z1960,Z1960⟩,⟨Z2864,(R Z7229 u85 85),Z2864,Z2864⟩,⟨Z3872,(R (R Z7728 u89 89) u119 119),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z261,Z4146,Z261,Z261⟩,⟨Z1369,Z5091,Z1369,Z1369⟩,⟨Z2171,(R Z6904 u83 83),Z2171,Z2171⟩,⟨Z3193,(R Z7350 u89 89),Z3193,Z3193⟩⟩,⟨⟨Z512,Z4308,Z512,Z512⟩,⟨(R u96 Z1557 96),Z5713,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2292,(R Z7049 u119 119),Z2292,Z2292⟩,⟨Z3454,(R (R Z7540 u82 82) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u77 Z762 77),Z4474,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6525 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z7154 u119 119),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3703,(R (R Z7640 u85 85) u89 89),Z3703,Z3703⟩⟩,⟨⟨Z1148,Z4654,Z1148,Z1148⟩,⟨Z1993,(R Z6803 u82 82),Z1993,Z1993⟩,⟨Z2984,Z7249,Z2984,Z2984⟩,⟨Z3976,(R Z7770 u116 116),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z309,Z4194,Z309,Z309⟩,⟨Z1413,Z5202,Z1413,Z1413⟩,⟨Z2205,(R Z6951 u82 82),Z2205,Z2205⟩,⟨Z3253,Z7381,Z3253,Z3253⟩⟩,⟨⟨Z565,Z4344,Z565,Z565⟩,⟨(R u32 Z1582 32),Z6061,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),(R Z7086 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3510,(R (R Z7563 u82 82) u119 119),Z3510,Z3510⟩⟩,⟨⟨Z894,Z4520,Z894,Z894⟩,⟨(R Z1865 u116 116),(R Z6717 u82 82),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2645,(R Z7177 u89 89),Z2645,Z2645⟩,⟨Z3758,(R (R Z7673 u85 85) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4706,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R Z2028 u119 119),(R Z6820 u85 85),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u51 Z3019 51),Z7270,(R u51 Z3019 51),(R u51 Z3019 51)⟩,⟨Z4018,Z7801,Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4030,Z7809,(R u1 Z36 1)⟩,⟨(R u32 Z1210 32),Z4722,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R Z6827 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7277,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z335,Z4206,Z335,Z335⟩,⟨(R u32 Z1424 32),Z5237,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,(R Z6957 u82 82),Z2217,Z2217⟩,⟨(R Z3262 u119 119),(R Z7394 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z590,Z4354,Z590,Z590⟩,⟨(R u96 Z1603 96),(R Z6119 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R (R Z7091 u82 82) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3524,(R (R Z7569 u83 83) u85 85),Z3524,Z3524⟩⟩,⟨⟨Z941,Z4530,Z941,Z941⟩,⟨(R Z1870 u116 116),Z6729,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2713 113),(R Z7184 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3763,(R (R Z7683 u85 85) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4070,(R (R Z7839 u116 116) u119 119),(R u1 Z101 1)⟩,⟨(R u96 Z1247 96),Z4861,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6853,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3101,(R Z7313 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z385,Z4250,Z385,Z385⟩,⟨Z1463,Z5376,Z1463,Z1463⟩,⟨Z2236,(R Z6981 u85 85),Z2236,Z2236⟩,⟨Z3327,(R (R (R Z7508 u82 82) u85 85) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z617,Z4400,Z617,Z617⟩,⟨(R u96 Z1643 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R (R Z7112 u85 85) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3595,(R Z7594 u83 83),Z3595,Z3595⟩⟩,⟨⟨Z1010,Z4570,Z1010,Z1010⟩,⟨Z1937,(R Z6753 u89 89),Z1937,Z1937⟩,⟨(R Z2783 u114 114),(R Z7217 u83 83),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3858,(R (R Z7708 u89 89) u119 119),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4114,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1333,Z4962,Z1333,Z1333⟩,⟨Z2145,Z6881,Z2145,Z2145⟩,⟨(R Z3156 u121 121),(R Z7334 u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z475,Z4284,Z475,Z475⟩,⟨(R u32 Z1530 32),Z5592,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R Z7025 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3424,(R (R Z7525 u82 82) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u77 Z703 77),Z4438,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1749,(R (R Z6428 u83 83) u116 116),Z1749,Z1749⟩,⟨(R u48 Z2464 48),(R Z7133 u119 119),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3660,(R (R (R Z7619 u83 83) u116 116) u119 119),Z3660,Z3660⟩⟩,⟨⟨Z1102,Z4622,Z1102,Z1102⟩,⟨(R Z1971 u110 110),Z6776,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7235 u85 85),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z3877,Z7734,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z287,Z4162,Z287,Z287⟩,⟨Z1376,Z5146,Z1376,Z1376⟩,⟨Z2182,Z6912,Z2182,Z2182⟩,⟨(R Z3210 u110 110),Z7359,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z531,Z4320,Z531,Z531⟩,⟨Z1570,Z5955,Z1570,Z1570⟩,⟨(R Z2319 u13 13),(R Z7057 u89 89),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3462,(R (R Z7548 u82 82) u119 119),Z3462,Z3462⟩⟩,⟨⟨Z767,Z4486,Z767,Z767⟩,⟨Z1834,Z6557,Z1834,Z1834⟩,⟨(R u51 (R u49 Z2576 49) 51),(R (R Z7159 u116 116) u119 119),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3712,(R (R Z7648 u85 85) u119 119),Z3712,Z3712⟩⟩,⟨⟨Z1159,Z4670,Z1159,Z1159⟩,⟨Z2004,(R Z6809 u83 83),Z2004,Z2004⟩,⟨(R (R Z2994 u114 114) u121 121),Z7255,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3988,(R Z7778 u119 119),Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4042,Z7817,(R u1 Z40 1)⟩,⟨(R u32 Z1218 32),Z4734,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R Z6834 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,(R Z7283 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4216,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5250,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,(R Z6962 u83 83),Z2224,Z2224⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z595,Z4370,Z595,Z595⟩,⟨(R u96 Z1607 96),(R Z6155 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),(R Z7098 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3553,(R (R Z7576 u83 83) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u51 Z956 51),Z4542,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6736 u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2749,(R (R Z7202 u82 82) u83 83),Z2749,Z2749⟩,⟨Z3823,(R Z7690 u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,Z4078,Z7852,Z141⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4917,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6858,Z2084,Z2084⟩,⟨Z3108,(R Z7318 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z392,Z4260,Z392,Z392⟩,⟨Z1484,Z5436,Z1484,Z1484⟩,⟨Z2240,Z6996,Z2240,Z2240⟩,⟨Z3335,(R (R Z7512 u82 82) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u77 Z660 77),Z4408,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1649 96),(R Z6365 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R Z7116 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3615,(R Z7598 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4582,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1948,(R Z6760 u119 119),Z1948,Z1948⟩,⟨Z2796,(R (R Z7221 u83 83) u116 116),Z2796,Z2796⟩,⟨Z3862,(R (R Z7718 u89 89) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4126,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5014,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2156,(R Z6889 u85 85),Z2156,Z2156⟩,⟨Z3165,(R Z7340 u85 85),Z3165,Z3165⟩⟩,⟨⟨Z498,Z4292,Z498,Z498⟩,⟨(R u32 Z1534 32),Z5666,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z7030,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3433,(R Z7529 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6441 u83 83),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2471 48),Z7140,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3671,(R (R Z7627 u83 83) u119 119),Z3671,Z3671⟩⟩,⟨⟨Z1121,Z4636,Z1121,Z1121⟩,⟨(R Z1976 u110 110),(R (R Z6795 u82 82) u89 89),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2946,(R Z7241 u89 89),Z2946,Z2946⟩,⟨Z3881,(R Z7742 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4174,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1385,Z5170,Z1385,Z1385⟩,⟨(R Z2187 u110 110),Z6923,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3232,Z7369,Z3232,Z3232⟩⟩,⟨⟨Z545,Z4328,Z545,Z545⟩,⟨(R u32 Z1575 32),Z5995,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2336 77),(R Z7062 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3467,(R (R (R Z7553 u82 82) u116 116) u119 119),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4500,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1845,(R Z6629 u116 116),Z1845,Z1845⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7167 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3719,(R Z7655 u85 85),Z3719,Z3719⟩⟩,⟨⟨Z1164,Z4682,Z1164,Z1164⟩,⟨Z2016,(R Z6813 u83 83),Z2016,Z2016⟩,⟨Z2999,(R Z7259 u116 116),Z2999,Z2999⟩,⟨Z3998,(R Z7784 u116 116),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4054,(R Z7828 u119 119),(R u1 Z44 1)⟩,⟨(R u96 Z1232 96),Z4740,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z6839,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3077,(R Z7288 u119 119),Z3077,Z3077⟩⟩,⟨⟨Z354,Z4226,Z354,Z354⟩,⟨(R u96 Z1445 96),Z5290,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,(R (R Z6967 u83 83) u119 119),Z2228,Z2228⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7494 u82 82) u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z605,Z4382,Z605,Z605⟩,⟨(R u32 Z1629 32),Z6193,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R (R Z7103 u83 83) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z991,Z4554,Z991,Z991⟩,⟨(R Z1922 u69 69),Z6741,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7206 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3829,(R Z7695 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z160,Z4086,Z160,Z160⟩,⟨Z1312,Z4924,Z1312,Z1312⟩,⟨Z2110,(R Z6869 u116 116),Z2110,Z2110⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7325 u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z401,Z4268,Z401,Z401⟩,⟨(R u77 Z1502 77),Z5464,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2247 48),Z7004,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3388,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4418,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6385 u82 82) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),(R (R Z7122 u89 89) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3619,(R Z7604 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z1050,Z4594,Z1050,Z1050⟩,⟨Z1954,(R Z6766 u83 83),Z1954,Z1954⟩,⟨Z2807,(R Z7226 u83 83),Z2807,Z2807⟩,⟨Z3868,(R Z7724 u89 89),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4136,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1362,Z5066,Z1362,Z1362⟩,⟨Z2165,Z6899,Z2165,Z2165⟩,⟨Z3184,(R Z7346 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4300,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),Z5703,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z7042 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3439,(R (R Z7535 u82 82) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R Z748 u13 13),Z4462,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1812 u115 115),(R (R Z6469 u85 85) u116 116),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2476 112),Z7147,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3684,(R Z7631 u83 83),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4646,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1989,(R (R Z6800 u82 82) u116 116),Z1989,Z1989⟩,⟨Z2965,(R Z7245 u89 89),Z2965,Z2965⟩,⟨Z3885,(R Z7757 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4188,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5196,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2193,(R (R Z6948 u82 82) u89 89),Z2193,Z2193⟩,⟨Z3236,(R Z7377 u116 116),Z3236,Z3236⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4336,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),Z6039,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u77 Z2340 77),(R (R Z7082 u82 82) u83 83),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3495,(R Z7560 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4514,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1853,Z6703,Z1853,Z1853⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7174 u82 82),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3737,(R Z7665 u85 85),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4696,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2025,(R Z6817 u83 83),Z2025,Z2025⟩,⟨(R u51 Z3016 51),Z7265,(R u51 Z3016 51),(R u51 Z3016 51)⟩,⟨Z4010,Z7789,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4062,(R Z7834 u116 116),(R u1 Z91 1)⟩,⟨(R u96 Z1241 96),Z4782,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R Z6844 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3088,(R (R Z7308 u82 82) u85 85),Z3088,Z3088⟩⟩,⟨⟨Z379,Z4238,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5346,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,(R Z6974 u85 85),Z2232,Z2232⟩,⟨Z3322,(R (R Z7499 u82 82) u83 83),Z3322,Z3322⟩⟩,⟨⟨Z612,Z4392,Z612,Z612⟩,⟨(R u32 Z1634 32),Z6225,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2408 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3572,(R Z7589 u83 83),Z3572,Z3572⟩⟩,⟨⟨Z999,Z4562,Z999,Z999⟩,⟨Z1929,Z6747,Z1929,Z1929⟩,⟨Z2776,(R (R Z7211 u82 82) u119 119),Z2776,Z2776⟩,⟨Z3842,(R (R Z7701 u89 89) u119 119),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z186,Z4098,Z186,Z186⟩,⟨Z1317,Z4944,Z1317,Z1317⟩,⟨Z2136,(R Z6873 u116 116),Z2136,Z2136⟩,⟨Z3141,(R Z7329 u83 83),Z3141,Z3141⟩⟩,⟨⟨Z459,Z4276,Z459,Z459⟩,⟨(R u32 Z1520 32),Z5506,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z7014,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3395,(R (R Z7520 u82 82) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R Z694 u13 13),Z4430,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1723,(R Z6413 u83 83),Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z7128,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3641,(R (R Z7614 u83 83) u119 119),Z3641,Z3641⟩⟩,⟨⟨Z1095,Z4606,Z1095,Z1095⟩,⟨Z1962,Z6770,Z1962,Z1962⟩,⟨Z2865,(R Z7230 u85 85),Z2865,Z2865⟩,⟨Z3873,(R Z7730 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z262,Z4150,Z262,Z262⟩,⟨Z1371,Z5100,Z1371,Z1371⟩,⟨Z2172,(R Z6905 u85 85),Z2172,Z2172⟩,⟨Z3202,(R Z7351 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z518,Z4310,Z518,Z518⟩,⟨(R u96 Z1558 96),Z5716,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z7050,Z2295,Z2295⟩,⟨Z3455,(R Z7541 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u77 Z763 77),Z4476,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1818,Z6533,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z7155,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3704,(R (R Z7641 u85 85) u89 89),Z3704,Z3704⟩⟩,⟨⟨Z1149,Z4658,Z1149,Z1149⟩,⟨Z1996,(R Z6804 u82 82),Z1996,Z1996⟩,⟨Z2985,Z7250,Z2985,Z2985⟩,⟨Z3978,Z7771,Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z310,Z4196,Z310,Z310⟩,⟨(R u32 Z1414 32),Z5222,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2207,(R (R Z6953 u82 82) u116 116),Z2207,Z2207⟩,⟨Z3256,(R (R Z7384 u116 116) u119 119),Z3256,Z3256⟩⟩,⟨⟨Z567,Z4346,Z567,Z567⟩,⟨(R u96 Z1599 96),Z6065,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R Z7087 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3515,(R Z7564 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4522,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1866,(R Z6718 u83 83),Z1866,Z1866⟩,⟨Z2646,Z7178,Z2646,Z2646⟩,⟨Z3759,(R (R (R Z7674 u85 85) u116 116) u119 119),Z3759,Z3759⟩⟩,⟨⟨Z1201,Z4710,Z1201,Z1201⟩,⟨(R Z2029 u119 119),(R Z6821 u85 85),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3031,Z7273,Z3031,Z3031⟩,⟨Z4020,(R Z7803 u116 116),Z4020,Z4020⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46420 ok46420)
