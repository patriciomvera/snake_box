import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s42619 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3424597) (lf 945863679390810148) (lf 1138821)) (node (lf 131403519221903) (lf 131952334995534) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556295) (lf 9298239987019668127816) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731804368) (lf 891787497707962376) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 43432789811215) (lf 3375485) (lf 127556905664586) (lf 43432789811215)) (node (lf 12416622745) (lf 900814493675225112) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 882794047046451212) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 1107962482066227212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10330573028833030774792) (lf 981874339434151964) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499761) (lf 8855355976573503766558) (lf 499761) (lf 499761)) (node (lf 138003676356819) (lf 91262015537185) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 111060204470286) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1368227) (lf 900815593925050414) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 1135009372222488634) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 1157555959406379078) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 1098987168514752532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989886728962057) (lf 3473761) (lf 108862791794726) (lf 1188989886728962057)) (node (lf 11879702701) (lf 1117012565295038554) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 1135043453861691470) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 107761266884616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898509) (lf 878288798419763216) (lf 137454926381166) (lf 44531361898509)) (node (lf 137451705696443) (lf 7822131141761518780444) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804653068499) (lf 10805690382) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 134149814779916) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 87421711769739) (lf 89620801503262) (lf 87421711769739) (lf 87421711769739)) (node (lf 2105533) (lf 981879288041783336) (lf 2105533) (lf 2105533)) (node (lf 8389369947) (lf 11141128230) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 7748542316153569624078) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 954862087988478004) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 119858310889550) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551554600) (lf 1157562557281550418) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309867) (lf 7305658335394219212826) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10403029131) (lf 3342701) (lf 9076689888258703278118) (lf 10403029131)) (node (lf 12617973941) (lf 774706006990241808) (lf 12617973941) (lf 12617973941)) (node (lf 7718215763) (lf 141300800765985) (lf 7718215763) (lf 7718215763)) (node (lf 1135043461982617780) (lf 8781559980984648679432) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674566190327676371080) (lf 734172511369134104) (lf 9224480031222948347974) (lf 7674566190327676371080)) (node (lf 12685058221) (lf 9371765730346996776988) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 107756703195156) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 747675606019375118) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280084) (lf 819747502097350696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178126521434181) (lf 9298140890235679752232) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604047) (lf 13288611910) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 1044919782924828692) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402121) (lf 1144014371850010678) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173263995074) (lf 9150666020136072118318) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040943819) (lf 7305541231908302716936) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 9076680874462378754074) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95117487743109) (lf 3309941) (lf 108864805060676) (lf 95117487743109)) (node (lf 1515577) (lf 9150485859658302554128) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 1157532865501102088) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672215) (lf 9395404812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46732801155093) (lf 1080953530968047640) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 1135001674701570078) (lf 8523341871) (lf 8523341871)) (node (lf 9150562459341049888920) (lf 1157532866709061658) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672658288700) (lf 909805195020763150) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966579355) (lf 102266125443130) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 98967589863476) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 17249026170) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 1098969576328445972) (lf 3424537) (lf 3424537))) (node (node (lf 12617883788) (lf 981894680869027912) (lf 12617883788) (lf 12617883788)) (node (lf 5167947789) (lf 8855392020763685584954) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735787) (lf 8781289765007005958152) (lf 140203907735787) (lf 140203907735787)) (node (lf 3539273) (lf 882796790993436708) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 945864778902454308) (lf 1597579)) (node (lf 855780697969049742) (lf 963886879429279828) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 1080976068271784012) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011328954544) (lf 1071931485487136776) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1216014783430770703) (lf 3473789) (lf 137452510462026) (lf 1216014783430770703)) (node (lf 16711622809) (lf 963864888458526744) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 1157536164304470028) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775325369) (lf 7748380185467472363532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139161) (lf 1144003926019784732) (lf 14564139161) (lf 14564139161)) (node (lf 1056825) (lf 8855419026968287068190) (lf 1056825) (lf 1056825)) (node (lf 138003676356763) (lf 1056804) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204310388959) (lf 134149948997646) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 160532187643941) (lf 954858789453594670) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485861384) (lf 981894681473007688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128658162860194) (lf 1157540566511796298) (lf 128658162860194) (lf 128658162860194)) (node (lf 3309861) (lf 1071984262045827092) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001325701) (lf 3162467) (lf 130853024677926) (lf 92919001325701)) (node (lf 11879686313) (lf 1135039058432458864) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 8855419057754612645974) (lf 14027432137) (lf 14027432137)) (node (lf 13724918087124272185396) (lf 127552476479496) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 82209907429036952849072136) (lf 810737552788455440) (lf 7748524331441874059332) (lf 82209907429036952849072136)) (node (lf 137451705688218) (lf 9150296715071022415900) (lf 137451705688218) (lf 137451705688218)) (node (lf 16577650899) (lf 1157533965415399438) (lf 16577650899) (lf 16577650899)) (node (lf 69827243696219) (lf 8781532961585907662860) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 120407194820747) (lf 981874339568369694) (lf 120407194820747) (lf 120407194820747)) (node (lf 1450145) (lf 8043618178033072422952) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 1044926379994693665) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 8781596013080202592270) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241189) (lf 1116991674574110772) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 1080980470345105492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 1157562558757945448) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 107762474844186) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624369291) (lf 3285391) (lf 8781596026274342125606) (lf 13624369291)) (node (lf 16376103093) (lf 810742500590780432) (lf 16376103093) (lf 16376103093)) (node (lf 7718264915) (lf 141303753916449) (lf 7718264915) (lf 7718264915)) (node (lf 69827109511283) (lf 8781695088973470040072) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 221205) (lf 756694357796782104) (lf 9076843030437243453514) (lf 221205)) (node (lf 16980091053) (lf 9298113862040845713436) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 115454224113684) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663447770) (lf 693632410356760590) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 87971467575436) (lf 92369916117032) (lf 87971467575436) (lf 87971467575436)) (node (lf 112713432342661) (lf 9372026945722454507560) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 13557047370) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 107756703219732) (lf 3211535) (lf 3211535))) (node (node (lf 1044936280432255142) (lf 102265520767034) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1053962173196812426) (lf 8043618184630142189620) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 200119438671948) (lf 8781280757807751200776) (lf 200119438671948) (lf 200119438671948)) (node (lf 3195205) (lf 9224263834251578359834) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552868493) (lf 3375481) (lf 130855037943876) (lf 112711552868493)) (node (lf 8120639543) (lf 7526974227183351070744) (lf 8120639543) (lf 8120639543)) (node (lf 102762089264516544363790356) (lf 1157552656710696968) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139654621749462) (lf 945832893064839180) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 14429905049) (lf 734173611149213724) (lf 14429905049) (lf 14429905049)) (node (lf 12819325087) (lf 8855220868584682405918) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978123) (lf 909815645750247450) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975676) (lf 91268994875406) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14966579343) (lf 112163273670732) (lf 14966579343) (lf 14966579343)) (node (lf 179225630408775) (lf 1080962878159061044) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 945863679390810145) (lf 1827025) (lf 1827025)) (node (lf 3375389) (lf 13556596756) (lf 3375389) (lf 3375389))) (node (node (lf 3288719375) (lf 1144024267454660680) (lf 3288719375) (lf 3288719375)) (node (lf 112713566560397) (lf 9298140900131284402234) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374702) (lf 9126969352) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3293515) (lf 1098969576328445988) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 13221601413) (lf 3359067) (lf 1044950569250865188) (lf 13221601413)) (node (lf 1071961176664227982) (lf 1135023665269669972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465358) (lf 9298113888429124780108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255365235) (lf 7305658325498614562824) (lf 8255365235) (lf 8255365235))) (node (node (lf 783713206245908618) (lf 3408255) (lf 135254024044626) (lf 783713206245908618)) (node (lf 8254890043) (lf 6198817663272125448220) (lf 8254890043) (lf 8254890043)) (node (lf 12618104419557713788998) (lf 1157555955514064908) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445854497302812360920) (lf 9076545758776975998988) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50029859676187) (lf 783715955963707422) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 9298239963929923944478) (lf 1564861) (lf 1564861)) (node (lf 138003407790235) (lf 141300800765988) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 7453367389375915655182) (lf 2105473) (lf 2105473))) (node (node (lf 1324087980348211239) (lf 1116988376039227438) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035271) (lf 1144024268058640456) (lf 128107132035271) (lf 128107132035271)) (node (lf 134155989721284) (lf 1157559258209747018) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227943) (lf 10335059994) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187435657) (lf 3309923) (lf 7305793449980110340134) (lf 110511187435657)) (node (lf 16174686377) (lf 1144050655733727352) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 9372026973210245202010) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 137448081276936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 89619861979152) (lf 9076843027138708570180) (lf 114908697059469)) (node (lf 8389107771) (lf 837764099160358940) (lf 8389107771) (lf 8389107771)) (node (lf 16577650887) (lf 1157560353694859278) (lf 16577650887) (lf 16577650887)) (node (lf 13946306041455445950554) (lf 8781559983183671934988) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 981886983952629915) (lf 1116982328389730334) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1614019) (lf 9371783751342576058408) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 1157555957258895398) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8781695092272004923406) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128485) (lf 900819991971561526) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 1117024660526923888) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 1157560360539963508) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473723) (lf 127553684439066) (lf 3473723) (lf 3473723)))) (node (node (node (lf 147339658526733) (lf 3408241) (lf 9076843010646034153510) (lf 147339658526733)) (node (lf 12416639143) (lf 94567664304144) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 74775447896072) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528440148023) (lf 639588115316588556) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1946361877) (lf 810737553325326360) (lf 9076843034835289964626) (lf 1946361877)) (node (lf 4228341815) (lf 9372026939125384740892) (lf 4228341815) (lf 4228341815)) (node (lf 16711885015) (lf 134148203487252) (lf 16711885015) (lf 16711885015)) (node (lf 1144052309766652090) (lf 8559982882616152113166) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1302559) (lf 1080956280485314600) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 95669054980142) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 15570108449) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 130849265975316) (lf 3408145) (lf 3408145))) (node (node (lf 19998916654) (lf 1080966176089964602) (lf 19998916654) (lf 19998916654)) (node (lf 51132458688581) (lf 9371846809433940754486) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 639585916293333000) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 9002956948562189631514) (lf 3162439) (lf 3162439)))) (node (node (node (lf 6346382602072256233604) (lf 3473785) (lf 111063962566726) (lf 6346382602072256233604)) (node (lf 3825541145) (lf 774706007527112728) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 1157503178955145228) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 84671790792716) (lf 2039929) (lf 2039929))) (node (node (lf 14362787992) (lf 783715955829489692) (lf 14362787992) (lf 14362787992)) (node (lf 17114325175) (lf 8043591150937750011934) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694859) (lf 1044923634571608090) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243729007) (lf 7748380186566983991310) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270367) (lf 119858311487578) (lf 270367) (lf 270367)) (node (lf 13423403202) (lf 963870387358842934) (lf 13423403202) (lf 13423403202)) (node (lf 2105561) (lf 1098986069003108385) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 16375513108) (lf 3490077) (lf 3490077))) (node (node (lf 7449468967) (lf 981896879892283468) (lf 7449468967) (lf 7449468967)) (node (lf 114362968260748) (lf 9298276008120105762874) (lf 114362968260748) (lf 114362968260748)) (node (lf 1974385) (lf 1125974681820758024) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 13556596772) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 40133852274697) (lf 3318163) (lf 1099005860212703268) (lf 40133852274697)) (node (lf 7583703087) (lf 1117010366271782998) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 9150666036628746534988) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867123) (lf 8781397851398063046664) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95668115988618) (lf 3539327) (lf 135255500439656) (lf 95668115988618)) (node (lf 11585104751533025091610) (lf 6862900449926877265948) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384979) (lf 725164211931660302) (lf 14564384979) (lf 14564384979)) (node (lf 9445854496202495295672) (lf 111060070252556) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3959676955) (lf 837759151492251678) (lf 3959676955) (lf 3959676955)) (node (lf 2105535) (lf 810742502201393192) (lf 2105535) (lf 2105535)) (node (lf 1126021967331803290) (lf 141303753916452) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056881) (lf 7453376396575170412558) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 837768497676632116) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 1080976072298594380) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 1157555960211685458) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 1044919782924910618) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900803498022609028) (lf 3309929) (lf 9002893904764476096550) (lf 900803498022609028)) (node (lf 64325524299813) (lf 774702708455309328) (lf 64325524299813) (lf 64325524299813)) (node (lf 50033618231379) (lf 9372063014101892137072) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461493) (lf 8560181037701221892104) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114908697043081) (lf 1080953530431176720) (lf 8781695123058330501190) (lf 114908697043081)) (node (lf 12685107381) (lf 783712102304301084) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 270356) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140459) (lf 8781695091172493295628) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 15944730714125) (lf 94569275613224) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9298077839840896450600) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 13154394180) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 9224480000436622770190) (lf 3178761) (lf 3178761))) (node (node (lf 97318121824393) (lf 981884785264377910) (lf 97318121824393) (lf 97318121824393)) (node (lf 181424653697099) (lf 1144052855360962684) (lf 181424653697099) (lf 181424653697099)) (node (lf 1080992018976014504) (lf 630578717038575624) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375425) (lf 137449289236506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112709673787531) (lf 3506545) (lf 9224443984833743274022) (lf 112709673787531)) (node (lf 135802505322663) (lf 1080958478233501712) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369477) (lf 747672307484598280) (lf 48933972369477) (lf 48933972369477)) (node (lf 13798732086666477846614) (lf 9076437672385918910476) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 5704491029) (lf 89620398850072) (lf 5704491029) (lf 5704491029)) (node (lf 4228309039) (lf 918828892587393054) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 10335821850) (lf 14564368537) (lf 14564368537)) (node (lf 8389615709) (lf 747675606019506190) (lf 8389615709) (lf 8389615709))) (node (node (lf 86441664369572614550798350) (lf 95669055676462) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7822338331541218279556) (lf 819754099771097140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1056863) (lf 15972966510) (lf 1056863) (lf 1056863)) (node (lf 3522833) (lf 891803990382395412) (lf 3522833) (lf 3522833))) (node (node (lf 103365905588364) (lf 918844286085726280) (lf 103365905588364) (lf 103365905588364)) (node (lf 5167996941) (lf 9372080996614564446262) (lf 5167996941) (lf 5167996941)) (node (lf 69826438094895) (lf 7305550239107557474312) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342663) (lf 9076897047244492931098) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7527046286980775231620) (lf 3219847) (lf 134153707094086) (lf 7527046286980775231620)) (node (lf 12416639145) (lf 774711505085333528) (lf 12416639145) (lf 12416639145)) (node (lf 118761551708356) (lf 88520081571852) (lf 118761551708356) (lf 118761551708356)) (node (lf 113643749955258445950812216) (lf 891789696731217932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945329673) (lf 918823944650850332) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 8043618172535514284062) (lf 516157) (lf 516157)) (node (lf 104575551798932480008470554) (lf 1098966830100152346) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138711704186634747966) (lf 9076545759876487626766) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319071) (lf 139649520787582) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 102266124746810) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153043564894748832) (lf 909835981346619425) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3440927) (lf 1044942872669356052) (lf 3440927) (lf 3440927))) (node (node (lf 61026049777679) (lf 1144026466477916236) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 1135017065582280776) (lf 61028331806795) (lf 61028331806795)) (node (lf 111225898279995991730552880) (lf 8559982879317617229832) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3227987) (lf 16375513124) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 1335429) (lf 3473749) (lf 1044942872669356068) (lf 1335429)) (node (lf 105015105872015) (lf 136350381572174) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 9372026963314640552008) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731804336) (lf 909801896485879816) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 43433863553039) (lf 3391869) (lf 130855440597066) (lf 43433863553039)) (node (lf 16711622837) (lf 918828892184739864) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254355) (lf 882782501436162060) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554745) (lf 91268860657676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107194376) (lf 1080953531236483100) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499745) (lf 981871586225799198) (lf 499745) (lf 499745)) (node (lf 122610245066907) (lf 141298384551972) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889951) (lf 115458251046926) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 160532187643941) (lf 918829992434565166) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485877828) (lf 1144016571477246010) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 1157559257941311558) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1071967769371164692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 111061815083046) (lf 84122371432581)) (node (lf 11879702697) (lf 1135026963804553306) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 1144050653250650190) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 108860778528776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361882121) (lf 756694357259911184) (lf 135256305746036) (lf 44531361882121)) (node (lf 1126004373065261210) (lf 7895918118056491204636) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038163) (lf 9530515470) (lf 14967038163) (lf 14967038163)) (node (lf 68727732068443) (lf 135249326424076) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 102815008792731) (lf 107212987547678) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 1080958479844114472) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 17248337958) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 8560199055398266290190) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663461) (lf 963869287243235380) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 131952938975310) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598065704) (lf 1157555961688080488) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326251) (lf 8560036932408750424090) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624254603) (lf 3162479) (lf 9224263840848648126502) (lf 13624254603)) (node (lf 134153036562613) (lf 8855148803294062952464) (lf 134153036562613) (lf 134153036562613)) (node (lf 63228026216531) (lf 141302814277665) (lf 63228026216531) (lf 63228026216531)) (node (lf 1117027413064843444) (lf 8560235080896750436360) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 7674638256168252850316) (lf 878287699444989976) (lf 8560235117180634153034) (lf 7674638256168252850316)) (node (lf 12685058205) (lf 9150485866255372320796) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 141300398063636) (lf 5973385241) (lf 5973385241)) (node (lf 140204578791643) (lf 9529622542) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 85837127663781805736280076) (lf 837761900606865448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521466949) (lf 9371927866530652176424) (lf 178126521466949) (lf 178126521466949)) (node (lf 6375989279) (lf 17248600134) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 1107970178647539732) (lf 3244301) (lf 3244301))) (node (node (lf 128104984289417) (lf 1144021519950659638) (lf 128104984289417) (lf 128104984289417)) (node (lf 981896882577490058) (lf 9298239972726016966702) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16846250187) (lf 7453115184498247565320) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 7748524308352129875994) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112709673787525) (lf 3211639) (lf 111063828348996) (lf 112709673787525)) (node (lf 3825655861) (lf 5829873772398985314328) (lf 3825655861) (lf 3825655861)) (node (lf 64327403610181) (lf 1157533965012746248) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672183) (lf 882782497342128140) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46732801187861) (lf 1116982327987077144) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 1144008873956327454) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 891797393312587802) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 945833992576598030) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014032031887) (lf 109962706837576) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 954862088592457780) (lf 47834058006599) (lf 47834058006599)) (node (lf 663585) (lf 891820483057057825) (lf 663585) (lf 663585)) (node (lf 3473689) (lf 1125991174495322132) (lf 3473689) (lf 3473689))) (node (node (lf 103365905588364) (lf 1080973872671359048) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344237589254090412032012) (lf 8855401027962940342330) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735727) (lf 9002650693891923230728) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162443) (lf 891803990382395428) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 106663500660868) (lf 3473751) (lf 1044943972181000228) (lf 106663500660868)) (node (lf 1071961176731410598) (lf 981901277938794580) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61029271330887) (lf 1135019264605536332) (lf 61029271330887) (lf 61029271330887)) (node (lf 7986913395) (lf 1107960283042971656) (lf 7986913395) (lf 7986913395))) (node (node (lf 87420906365067) (lf 3506557) (lf 127557442535506) (lf 87420906365067)) (node (lf 9150418326558640242840) (lf 981879286968041496) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103367511432038939215151174) (lf 945844441829752844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238745) (lf 8560036924712169029644) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972878685320454280) (lf 756694358199435294) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 401441) (lf 9298140884738121613342) (lf 401441) (lf 401441)) (node (lf 138003407855819) (lf 107762944606244) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 135249460641806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 19596214309) (lf 963865988708352046) (lf 19596214309) (lf 19596214309)) (node (lf 114912455614661) (lf 1080973873275338824) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 1157552661139882058) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 1099005860212703252) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110511187370117) (lf 3195235) (lf 134151559610406) (lf 110511187370117)) (node (lf 11879686289) (lf 1144046257687216240) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 9372026971011221946454) (lf 16174948557) (lf 16174948557)) (node (lf 13724936101522781667380) (lf 130851011411976) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 82209907429036952849055752) (lf 819744752043212816) (lf 8781541999571487998020) (lf 82209907429036952849055752)) (node (lf 1548349) (lf 9297870667660967264284) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 1157552657113350158) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243696187) (lf 9076680866765797359628) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 120409073901723) (lf 981891931754414110) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 8855274917277769089064) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 1157552658723962918) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 9002956941965119864846) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663433) (lf 1135006073083625524) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 1135023665873649748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 1157559260625666158) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522871) (lf 108861986488346) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155085) (lf 3309935) (lf 9002956955159259398182) (lf 1155085)) (node (lf 134153036562613) (lf 837764098355052560) (lf 134153036562613) (lf 134153036562613)) (node (lf 12470512453668972429395) (lf 630578723279699976) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528440377431) (lf 9076842994153359736840) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 679957) (lf 94568939978776) (lf 9076870052035007725642) (lf 679957)) (node (lf 16980091037) (lf 8855401011470265925660) (lf 16980091037) (lf 16980091037)) (node (lf 103972048106303450790821912) (lf 141301337702420) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1144052860663447738) (lf 84671925010446) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 103364831715482) (lf 954855490918711336) (lf 103364831715482) (lf 103364831715482)) (node (lf 125908377215173) (lf 810743601981456430) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 17248632906) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 108856349065236) (lf 3244303) (lf 3244303))) (node (node (lf 1044931881915957384) (lf 954865386523361338) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 24428642416) (lf 9002641686692668473352) (lf 24428642416) (lf 24428642416)) (node (lf 3227973) (lf 8781559990880253329434) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112710479093893) (lf 3408249) (lf 134153572876356) (lf 112710479093893)) (node (lf 3825639465) (lf 702645109988229144) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632852) (lf 1157555955245629448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139654621749430) (lf 1071933684510261260) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 14429905055) (lf 878288799225069596) (lf 14429905055) (lf 14429905055)) (node (lf 17114325179) (lf 9150368773764572102686) (lf 17114325179) (lf 17114325179)) (node (lf 51133398212635) (lf 1157536165243994138) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754468946108) (lf 7231871352502177021966) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14966841503) (lf 11544059982) (lf 14966841503) (lf 14966841503)) (node (lf 179226167279687) (lf 1116991675178090548) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 1157540566109143108) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 14093533204) (lf 3391773) (lf 3391773))) (node (node (lf 7449485359) (lf 112161125417036) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 9150666026733141884986) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268718) (lf 1044909887320129544) (lf 131957436268718) (lf 131957436268718)) (node (lf 3342667) (lf 1125991174495322148) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 107761535877253) (lf 3391835) (lf 1071972167417741348) (lf 107761535877253)) (node (lf 1450033) (lf 1144030864524427348) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 8855401037858544992332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896979) (lf 7453232278088559411208) (lf 7986896979) (lf 7986896979))) (node (node (lf 86871083442314) (lf 3441023) (lf 137453047332946) (lf 86871083442314)) (node (lf 4228341787) (lf 774706007795548188) (lf 4228341787) (lf 4228341787)) (node (lf 12618104422856315822150) (lf 1157559254048997388) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854497302812360888) (lf 9224119711366920847372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959660571) (lf 878297595452440606) (lf 3959660571) (lf 3959660571)) (node (lf 1564857) (lf 9372026940224896368670) (lf 1564857) (lf 1564857)) (node (lf 1126021967331868874) (lf 141302814277668) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056895) (lf 7748515294555805351950) (lf 1056895) (lf 1056895))) (node (node (lf 161631296618535) (lf 1135002774548742190) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455614601) (lf 112161729396812) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1157560357721391178) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 882790193923653658) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261177481) (lf 3342691) (lf 7748515307749944885286) (lf 110512261177481)) (node (lf 16174686353) (lf 1144052854756982908) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 9298276025712291807322) (lf 16174948497) (lf 16174948497)) (node (lf 136905641205973) (lf 7748515291257270468616) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 97316511015049) (lf 954852740864573456) (lf 8560199086184591867974) (lf 97316511015049)) (node (lf 4094074909) (lf 918828892453175324) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 1157562552718147598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445950522) (lf 8781596011980690964492) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 981886983818403978) (lf 1134996726899245086) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1630403) (lf 900812289685913640) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 1157562554328760358) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 9076842997451894620174) (lf 3514795) (lf 3514795))) (node (node (lf 31338833158153) (lf 918834390481076278) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1135039059036438640) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 1157562559563251828) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506491) (lf 130852219371546) (lf 3506491) (lf 3506491)))) (node (node (node (lf 147339658625037) (lf 3441009) (lf 9224416963235979001894) (lf 147339658625037)) (node (lf 135802102669479) (lf 954857688666898448) (lf 135802102669479) (lf 135802102669479)) (node (lf 119860996235458) (lf 725164211529007112) (lf 119860996235458) (lf 119860996235458)) (node (lf 69826975260759) (lf 6124958620587021942796) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3556974613) (lf 819744752580083736) (lf 9076897078030818508882) (lf 3556974613)) (node (lf 4228341807) (lf 810742501530304542) (lf 4228341807) (lf 4228341807)) (node (lf 14564384921) (lf 141303619682324) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 8781343811501069385742) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 1116985077504344104) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289221) (lf 1080959579624177710) (lf 117111747289221) (lf 117111747289221)) (node (lf 778333) (lf 15570313320) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 134148203511828) (lf 3440913) (lf 3440913))) (node (node (lf 2441262) (lf 1116994973108994106) (lf 2441262) (lf 2441262)) (node (lf 5167996997) (lf 9371864823832450269238) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574799) (lf 6124958618387998687240) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211591) (lf 9076743924857162055706) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7526974222789667537028) (lf 3506553) (lf 115462009143366) (lf 7526974222789667537028)) (node (lf 8120639529) (lf 6420178589958019465240) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 141296639574028) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 747674506507878412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14362787998) (lf 810737553593761820) (lf 14362787998) (lf 14362787998)) (node (lf 12819226783) (lf 8855247890182446678046) (lf 12819226783) (lf 12819226783)) (node (lf 50033349713947) (lf 1157552657918656538) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243728991) (lf 8560036925811680657422) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270365) (lf 131952939393136) (lf 270365) (lf 270365)) (node (lf 14362927298) (lf 1144014372453990454) (lf 14362927298) (lf 14362927298)) (node (lf 1777825) (lf 1157559257807093828) (lf 1777825) (lf 1777825)) (node (lf 3522845) (lf 16509747220) (lf 3522845) (lf 3522845))) (node (node (lf 4228243471) (lf 1080976071694614604) (lf 4228243471) (lf 4228243471)) (node (lf 112713499443340) (lf 9372062984415078187066) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211049) (lf 84671522357256) (lf 7584211049) (lf 7584211049)) (node (lf 3408207) (lf 14093533220) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 40134926016521) (lf 3375457) (lf 1108013059601661988) (lf 40134926016521)) (node (lf 3288670225) (lf 1135024764781297750) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 9298239989218691383372) (lf 7583965263) (lf 7583965263)) (node (lf 66528306159701) (lf 9002758780282980319240) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187857) (lf 734170311808974864) (lf 137454523727976) (lf 1187857)) (node (lf 138001394393243) (lf 7379409283991684235292) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384967) (lf 141296773922830) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 115458116829196) (lf 2056315) (lf 2056315))) (node (node (lf 6107160603) (lf 878304192522305566) (lf 6107160603) (lf 6107160603)) (node (lf 1548473) (lf 900814494748966952) (lf 1548473) (lf 1548473)) (node (lf 1126020317460381850) (lf 137449758998564) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105599) (lf 8560181040999756775438) (lf 2105599) (lf 2105599))) (node (node (lf 95668787273890) (lf 900818892459933748) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912455598217) (lf 1117004869317623884) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 1098993765584617505) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162411) (lf 1071941381091786778) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294115631236) (lf 3178861) (lf 7748524314949199642662) (lf 900812294115631236)) (node (lf 64324987297813) (lf 5829873768000938803216) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 9372081028500401651824) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 8781541966586139164680) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114910844559501) (lf 1116982327450206224) (lf 9076843028238220197958) (lf 114910844559501)) (node (lf 12685107373) (lf 8043564128240474112028) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 1318932) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140443) (lf 9076842996352382992396) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 33537051025421) (lf 783718705078321192) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 8855392010868080934952) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 17248583748) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 84664811470868) (lf 3211529) (lf 3211529))) (node (node (lf 128104984289447) (lf 1080963977066709046) (lf 128104984289447) (lf 128104984289447)) (node (lf 181425459003467) (lf 1080959575597367342) (lf 181425459003467) (lf 181425459003467)) (node (lf 1117020815994978472) (lf 6124949611188743929864) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408193) (lf 7305793443383040573466) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293049483) (lf 3539313) (lf 9076897053841562697766) (lf 95118293049483)) (node (lf 16577454263) (lf 1116987275252531216) (lf 16577454263) (lf 16577454263)) (node (lf 51132995625029) (lf 747686057956655112) (lf 51132995625029) (lf 51132995625029)) (node (lf 13798732086666477846582) (lf 693631310173995020) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 5704687637) (lf 954852741401444376) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 981879287370694686) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 17248239642) (lf 16711885001) (lf 16711885001)) (node (lf 8389615677) (lf 9529753614) (lf 8389615677) (lf 8389615677))) (node (node (lf 10551960982613844549646) (lf 98967590559796) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412634141899923931268) (lf 837768498280611892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778273) (lf 17248927854) (lf 778273) (lf 778273)) (node (lf 3522835) (lf 945847186716147732) (lf 3522835) (lf 3522835))) (node (node (lf 12617908397) (lf 109962102161480) (lf 12617908397) (lf 12617908397)) (node (lf 5436448837) (lf 8043699252721969889338) (lf 5436448837) (lf 5436448837)) (node (lf 1648386740367253550) (lf 7453124191697502322696) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3424585) (lf 9224470999834437779482) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7527046286980976582788) (lf 3244411) (lf 135253218738246) (lf 7527046286980976582788)) (node (lf 12416639129) (lf 7822176175558769311768) (lf 12416639129) (lf 12416639129)) (node (lf 134154915848402) (lf 141296639705100) (lf 134154915848402) (lf 134154915848402)) (node (lf 113643749955258445145505848) (lf 945832893064970252) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846101) (lf 89620667285532) (lf 48932092846101) (lf 48932092846101)) (node (lf 516153) (lf 8855274911780210950174) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961242) (lf 1107970178647597082) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634616894) (lf 9224119712466432475150) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 810743601377476654) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 981886984891613242) (lf 40136939708425) (lf 40136939708425)) (node (lf 2900082) (lf 1157536168196784198) (lf 2900082) (lf 2900082)) (node (lf 3473695) (lf 1098986069003108372) (lf 3473695) (lf 3473695))) (node (node (lf 91277957943850287122137102) (lf 116559171977294) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523139599) (lf 9150548940839411433544) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192074449) (lf 8781343808202534502408) (lf 132507192074449) (lf 132507192074449)) (node (lf 3277139) (lf 16509747236) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1597573) (lf 3539285) (lf 1098986069003108388) (lf 1597573)) (node (lf 131403384938639) (lf 138549404860494) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330891) (lf 9298276015816687157320) (lf 61029271330891) (lf 61029271330891)) (node (lf 1153054011731607728) (lf 945830694041714696) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 43433863667727) (lf 3416479) (lf 134153975529546) (lf 43433863667727)) (node (lf 12416524441) (lf 94568201175064) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254343) (lf 1157532865769537548) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775456473) (lf 7231871351402665394188) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393353) (lf 1116982328255512604) (lf 12416393353) (lf 12416393353)) (node (lf 466993) (lf 1080950779504345118) (lf 466993) (lf 466993)) (node (lf 138003676356811) (lf 294945) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824415) (lf 127552879132686) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 160532187643941) (lf 95668451000366) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135164195684672269221896) (lf 918844286689706056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 1157560357452955718) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 1071972167417741332) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 115459861659686) (lf 92918464454789)) (node (lf 11879702673) (lf 1144034163059310682) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 9298239993616737894484) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 111059801817096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907356971112272592904) (lf 94568939913232) (lf 137455329034356) (lf 82209907356971112272592904)) (node (lf 1126004373065261210) (lf 8043492070646436053020) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116164807) (lf 882794047180668942) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732068411) (lf 137448349712396) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 120407194837147) (lf 954852741804097566) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 1135001675372658728) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 1157532867514368038) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 8781559984283183562766) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 981883685752750132) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 138550008840270) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 1157559260223012968) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 9076545766473557393434) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403045515) (lf 3211631) (lf 8781559997477323096102) (lf 10403045515)) (node (lf 134153036562613) (lf 9297870661063897497616) (lf 134153036562613) (lf 134153036562613)) (node (lf 6107619411) (lf 141303216980001) (lf 6107619411) (lf 6107619411)) (node (lf 1135041811574325428) (lf 8781596009781667708936) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7674638256168252850312) (lf 734173610880778264) (lf 8781596046065551425610) (lf 7674638256168252850312)) (node (lf 16980091061) (lf 7822338307344378200092) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 108856349040660) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 1071934784021889038) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736230924) (lf 900812295390167080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 9150666016837537234984) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 13556596769) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 91262015537172) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160329) (lf 900822190994817082) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053954476615417994) (lf 9372062977818008420398) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 137454927306954) (lf 7748263089678137262088) (lf 137454927306954) (lf 137454927306954)) (node (lf 3547567) (lf 8781541976481743814682) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 115461874925636) (lf 95118293082253)) (node (lf 3825655849) (lf 774704908015468568) (lf 3825655849) (lf 3825655849)) (node (lf 64327672045637) (lf 1157536164036034568) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775308983) (lf 891789696731086860) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282224793) (lf 1134996726496591896) (lf 12282224793) (lf 12282224793)) (node (lf 12819325111) (lf 6641611579735509680158) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278219) (lf 891801247240732698) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946164) (lf 1044913185855143950) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 122606218076303) (lf 109964250415176) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762757857351) (lf 963869287847215156) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 1157533969039278148) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 13153894420) (lf 3490073) (lf 3490073))) (node (node (lf 1433647) (lf 1117002669690388552) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 8855419042361449857082) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 74769206771720) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195211) (lf 945847186716147748) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9463472261) (lf 3539287) (lf 1071965570347876388) (lf 9463472261)) (node (lf 1071953480082833550) (lf 1080980469741125716) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028197523471) (lf 8855392030659290234956) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255348851) (lf 91268592222216) (lf 8255348851) (lf 8255348851))) (node (node (lf 96216999387275) (lf 3359103) (lf 130855977467986) (lf 96216999387275)) (node (lf 1531963) (lf 9371765728147973521432) (lf 1531963) (lf 1531963)) (node (lf 12617996333166656897094) (lf 1157540562351046668) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 136905641238713) (lf 8781397853597086302220) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 94568940027934) (lf 1269787) (lf 1269787)) (node (lf 1056817) (lf 9371927861033094037534) (lf 1056817) (lf 1056817)) (node (lf 120410684874907) (lf 141300398063652) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099197104318) (lf 137448483930126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 981880387217866798) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 1117002670294368328) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 1071967769371164705) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 1099009158747635732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261111941) (lf 3228003) (lf 135251071254566) (lf 110512261111941)) (node (lf 16174686381) (lf 1144046259834699888) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 9150666044325327929434) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028069) (lf 134149546344456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79724190736521) (lf 900809545336029200) (lf 8781596042767016542276) (lf 79724190736521)) (node (lf 4094124085) (lf 9371657643955939688476) (lf 4094124085) (lf 4094124085)) (node (lf 14967038151) (lf 1157555955648282638) (lf 14967038151) (lf 14967038151)) (node (lf 69827243499579) (lf 9002902897670079692812) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 837756402579759242) (lf 1080953531370700830) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105505) (lf 9150422822457658785832) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 1071947978161569825) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 9076743918260092289038) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 1144013272338382900) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 1080983768879988826) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 1157560360137310318) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 111061009776666) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143965709) (lf 3342703) (lf 8781695105466144456742) (lf 42333143965709)) (node (lf 1499191) (lf 900814493138354192) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 1157502079175065608) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 9003083039456151584776) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 679963) (lf 107213927677976) (lf 8781695129655400267858) (lf 679963)) (node (lf 9298010295745849426076) (lf 8855419025868775440412) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384981) (lf 141302814277652) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 7305604285601620901902) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 846764701413228684) (lf 963862690173468712) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 117111478853765) (lf 900815594529030190) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587351) (lf 14094180434) (lf 17114587351) (lf 17114587351)) (node (lf 3293455) (lf 115454224138260) (lf 3293455) (lf 3293455))) (node (node (lf 1044936279962468488) (lf 963872585778118714) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388921925) (lf 8855419039062914973748) (lf 44535388921925) (lf 44535388921925)) (node (lf 24428544076) (lf 9076428662987640897544) (lf 24428544076) (lf 24428544076)) (node (lf 3293509) (lf 8560235090792355086362) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112711552835717) (lf 3424633) (lf 135253084520516) (lf 112711552835717)) (node (lf 3825639449) (lf 7895909108658213191704) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400518164) (lf 1157560353292206088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136356019486902) (lf 1098955282677137420) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 12215107736) (lf 756694358065217564) (lf 12215107736) (lf 12215107736)) (node (lf 12819292335) (lf 9297942726354516951070) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 945844442769276954) (lf 52232909905995) (lf 52232909905995)) (node (lf 140754468896956) (lf 7305658328797149446158) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 8191210140627843104910) (lf 116559776604244) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328839) (lf 1135006073687605300) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 1157552660737228868) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 15570108436) (lf 3440925) (lf 3440925))) (node (node (lf 4228243495) (lf 954875282128011340) (lf 4228243495) (lf 4228243495)) (node (lf 114362968260804) (lf 9298239979323086733370) (lf 114362968260804) (lf 114362968260804)) (node (lf 139654084812974) (lf 1071931485487005704) (lf 139654084812974) (lf 139654084812974)) (node (lf 3375437) (lf 13153894436) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1122313) (lf 3490139) (lf 1098993765584617508) (lf 1122313)) (node (lf 3288719401) (lf 981902377450422358) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 8855419052257054507084) (lf 1712209) (lf 1712209)) (node (lf 8255332435) (lf 7748380183268449107976) (lf 8255332435) (lf 8255332435))) (node (node (lf 95667176464522) (lf 3473791) (lf 130857453863016) (lf 95667176464522)) (node (lf 8254906427) (lf 6420178592157042720796) (lf 8254906427) (lf 8254906427)) (node (lf 119311441748167) (lf 1157560353560641548) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 107761535320076) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107144219) (lf 810737553727979550) (lf 6107144219) (lf 6107144219)) (node (lf 1564849) (lf 9298275992726942973982) (lf 1564849) (lf 1564849)) (node (lf 999919527894007962) (lf 141303216980004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056893) (lf 8560172033800502018062) (lf 1056893) (lf 1056893))) (node (node (lf 161631833489447) (lf 1144009973803499566) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906183) (lf 963882481986748492) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 1157562556744679498) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 891797393312612378) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261243017) (lf 3178857) (lf 8560172046994641551398) (lf 110512261243017)) (node (lf 8855234388183685070992) (lf 5756068777307456864272) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080978823225868432) (lf 9372063002007264231514) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 136905641074869) (lf 8560172030501967134728) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059465) (lf 963859940119330832) (lf 9076707920249398837318) (lf 114908697059465)) (node (lf 8389107765) (lf 1080958479038808092) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 88521021014036) (lf 1777753) (lf 1777753)) (node (lf 13946297033705831219258) (lf 9002956940865608237068) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 981886983952621706) (lf 1135014319085289502) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1663171) (lf 8043681228427855724584) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 13153894433) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 9003083042754686468110) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 100066497511478) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 1144046258291196016) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449416) (lf 1157562559697469558) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522875) (lf 134150754304026) (lf 3522875) (lf 3522875)))) (node (node (node (lf 86321394720907) (lf 3457393) (lf 9003083055948826001446) (lf 86321394720907)) (node (lf 16577405111) (lf 963864887921655824) (lf 16577405111) (lf 16577405111)) (node (lf 119861130453186) (lf 74769206878216) (lf 119861130453186) (lf 119861130453186)) (node (lf 65428660084791) (lf 78074720927756) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5704458261) (lf 900809545872900120) (lf 9003083092232709718120) (lf 5704458261)) (node (lf 4228341791) (lf 837764099294576670) (lf 4228341791) (lf 4228341791)) (node (lf 14564368585) (lf 88521021095962) (lf 14564368585) (lf 14564368585)) (node (lf 8389615733) (lf 9076491716680959082510) (lf 8389615733) (lf 8389615733))) (node (node (lf 10551960966121102983182) (lf 1134999476013858856) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 125908377182341) (lf 1135002775152721966) (lf 125908377182341) (lf 125908377182341)) (node (lf 778329) (lf 17248878696) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 11140382740) (lf 3457297) (lf 3457297))) (node (node (lf 2441274) (lf 1135009371618508858) (lf 2441274) (lf 2441274)) (node (lf 42336231399437) (lf 9372026953419035902006) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 78074452492296) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227975) (lf 9224317877447106904090) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7527046280383705464964) (lf 3539321) (lf 127556637229126) (lf 7527046280383705464964)) (node (lf 8120639513) (lf 8855148807692109463576) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771141) (lf 725164211797442572) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306077785) (lf 9395535884) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1253401) (lf 837759151358033948) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 9297978755151535980574) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694811) (lf 1071945232335880218) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243663455) (lf 8781397854696597929998) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 270361) (lf 136350985904248) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 900822191598796858) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 1157560357318737988) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 16778215444) (lf 3359007) (lf 3359007))) (node (node (lf 7449600047) (lf 1117004868713644108) (lf 7449600047) (lf 7449600047)) (node (lf 114362968211596) (lf 9150503904843137646664) (lf 114362968211596) (lf 114362968211596)) (node (lf 7584211025) (lf 7305604282303086018568) (lf 7584211025) (lf 7584211025)) (node (lf 3440975) (lf 15570108452) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 40134926082057) (lf 3408225) (lf 1108016358136594468) (lf 40134926082057)) (node (lf 7583703081) (lf 1144031964036055126) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 1117024657037197390) (lf 5436465169) (lf 5436465169)) (node (lf 68727329415253) (lf 9076545756577952743432) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 134156391448686) (lf 9346855575561)) (node (lf 138001528610971) (lf 7526983236581629083676) (lf 138001528610971) (lf 138001528610971)) (node (lf 16577667287) (lf 1157516373229092878) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979507) (lf 127552744914956) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 50031738740763) (lf 900809546275553310) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 954857690277511208) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 141304022384676) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 8781541969884674048014) (lf 2105597) (lf 2105597))) (node (node (lf 100066833784994) (lf 918833290969448500) (lf 100066833784994) (lf 100066833784994)) (node (lf 128107668906181) (lf 1135019267827138636) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098120) (lf 1157559258746617938) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195179) (lf 1107970178647621658) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812294652502148) (lf 3244397) (lf 8560181054193896308774) (lf 900812294652502148)) (node (lf 11363464596172608667668) (lf 774704907478597648) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 63228026200147) (lf 88521021857818) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982748884) (lf 7748542312855034740744) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114910844559497) (lf 1134996725959720976) (lf 9003083073541012045894) (lf 114910844559497)) (node (lf 12685107357) (lf 6862999529118679597084) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 1056788) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140411) (lf 9076870017950147264524) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85835946946058649289785356) (lf 878297596123529256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463857270853) (lf 8855419032465845207080) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604055) (lf 13288128545) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 747682203089190932) (lf 3293449) (lf 3293449))) (node (node (lf 101716168335497) (lf 1116992774085738550) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459019851) (lf 1116988373153202222) (lf 181425459019851) (lf 181425459019851)) (node (lf 1117024664621220008) (lf 76974940848136) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440961) (lf 7748515301152875118618) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552835723) (lf 3178869) (lf 9224471006431507546150) (lf 112711552835723)) (node (lf 16577388711) (lf 1135001673762045968) (lf 16577388711) (lf 16577388711)) (node (lf 64327135158341) (lf 1157516372826439688) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798705064518622036022) (lf 76968230027276) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 29139004497941) (lf 963859940656201752) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341879) (lf 1080958479173025822) (lf 8523341879) (lf 8523341879)) (node (lf 14564270233) (lf 882794047985975322) (lf 14564270233) (lf 14564270233)) (node (lf 8389566557) (lf 882783596853886990) (lf 8389566557) (lf 8389566557))) (node (node (lf 10671579279) (lf 107214464712756) (lf 10671579279) (lf 10671579279)) (node (lf 8412670170696942895236) (lf 900818893063913524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 17248977012) (lf 761937) (lf 761937)) (node (lf 3375385) (lf 1044926379994693652) (lf 3375385) (lf 3375385))) (node (node (lf 11812577420) (lf 954873083104755784) (lf 11812577420) (lf 11812577420)) (node (lf 5436448781) (lf 9150503897146556252218) (lf 5436448781) (lf 5436448781)) (node (lf 1648379043718479918) (lf 7748272096877392019464) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3457353) (lf 9224480007033692536858) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171471) (lf 3277179) (lf 137452242026566) (lf 1171471)) (node (lf 16711622839) (lf 810742501127651352) (lf 16711622839) (lf 16711622839)) (node (lf 134154714497220) (lf 747686058225090572) (lf 134154714497220) (lf 134154714497220)) (node (lf 113643749955257345633878072) (lf 1044912086343516172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573015638421438472) (lf 954852741669879836) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 516129) (lf 9297996769550045495326) (lf 516129) (lf 516129)) (node (lf 104576584825608357357895706) (lf 1107970179386490906) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186097745982) (lf 107761669537806) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319065) (lf 819750800632234030) (lf 1319065) (lf 1319065)) (node (lf 57729796874311) (lf 1080966176693944378) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 1157552660871446598) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1126007667169984532) (lf 3490079) (lf 3490079))) (node (node (lf 97318524477583) (lf 117658683621454) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 8855419050058031251528) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 9127100424) (lf 132507191877809) (lf 132507191877809)) (node (lf 3293523) (lf 16778215460) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1335435) (lf 3359063) (lf 909835981346619428) (lf 1335435)) (node (lf 131404458745999) (lf 139648916504654) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104534031) (lf 9372062992111659581512) (lf 52232104534031) (lf 52232104534031)) (node (lf 9445818464106941382832) (lf 1044909887320260616) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1216014783430656015) (lf 3441021) (lf 135253487173706) (lf 1216014783430656015)) (node (lf 16711622825) (lf 954857689203769368) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907539) (lf 1157533965281181708) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775456441) (lf 7305658327697637818380) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877001) (lf 1134996726765027356) (lf 14563877001) (lf 14563877001)) (node (lf 466977) (lf 1134993975838097438) (lf 466977) (lf 466977)) (node (lf 122610245001371) (lf 1318948) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578824383) (lf 130851414065166) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 19596116005) (lf 107214061289518) (lf 19596116005) (lf 19596116005)) (node (lf 99135754527527676485877768) (lf 963880282963492936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 1157562556476244038) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 1108000964973576212) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110510650499205) (lf 3539297) (lf 127554489745446) (lf 110510650499205)) (node (lf 16174686383) (lf 1117024659922944112) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 9372026969911710318676) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 115457848393736) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 783715955024183312) (lf 137455463252086) (lf 82209907429036952849072140)) (node (lf 137451571470490) (lf 8855148809891132719132) (lf 137451571470490) (lf 137451571470490)) (node (lf 14430134471) (lf 1157532865903755278) (lf 14430134471) (lf 14430134471)) (node (lf 68727731871803) (lf 7748515293456293724172) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073885339) (lf 963859941058854942) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 7379535391378320605224) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 1157533967026012198) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 8560235084195285319694) (lf 3252619) (lf 3252619))) (node (node (lf 22542605918217) (lf 1080962877555081268) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 139649520484430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388457) (lf 1157560359734657128) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391797) (lf 9224119719063502241818) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624270987) (lf 3244399) (lf 8560235097389424853030) (lf 13624270987)) (node (lf 16376070325) (lf 783720902826508304) (lf 16376070325) (lf 16376070325)) (node (lf 7718232147) (lf 141303619682337) (lf 7718232147) (lf 7718232147)) (node (lf 2023543) (lf 9076743914961557405704) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 878288798956634136) (lf 8781695125257353756746) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 9298077833243826683932) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 141300800765972) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 1098956382188765198) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 103914386186381) (lf 918826693899681832) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840344261) (lf 9298239969427482083368) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 13557309514) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 294932) (lf 3326221) (lf 3326221))) (node (node (lf 828759099802173576) (lf 918836589504331834) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8634058123378647646346) (lf 9371765743541136310324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389533773) (lf 8559919828922833928200) (lf 8389533773) (lf 8389533773)) (node (lf 3178821) (lf 9076689881661633511450) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112710479126669) (lf 3277175) (lf 127556503011396) (lf 112710479126669)) (node (lf 3825655833) (lf 7379400274593406222360) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 1044909887320236040) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 909804095509004300) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429708441) (lf 1144003925751349272) (lf 14429708441) (lf 14429708441)) (node (lf 12819325103) (lf 6862972508620426952734) (lf 12819325103) (lf 12819325103)) (node (lf 51133398278171) (lf 891797397272313882) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606975676) (lf 1071934784022020110) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12819095695) (lf 112161730093132) (lf 12819095695) (lf 12819095695)) (node (lf 1468220762757857351) (lf 981883686356729908) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 1157536168062566468) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 13288128532) (lf 3522841) (lf 3522841))) (node (node (lf 3288719399) (lf 1135017068199903304) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 9150566947541339553850) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654084813034) (lf 747672307484491784) (lf 139654084813034) (lf 139654084813034)) (node (lf 3244363) (lf 1071947978161569828) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 13221568645) (lf 3211609) (lf 1071967769371164708) (lf 13221568645)) (node (lf 1071961176731410574) (lf 1117009266760155220) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929465414) (lf 9150539935839179931724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679251) (lf 7231871349203642138632) (lf 7852679251) (lf 7852679251))) (node (node (lf 96217938927759) (lf 3383707) (lf 134154512400466) (lf 96217938927759)) (node (lf 4094124059) (lf 9372026936926361485336) (lf 4094124059) (lf 4094124059)) (node (lf 12618104422856315822162) (lf 1157552656979132428) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641107641) (lf 9002758782482003574796) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 32437673631771) (lf 107213927727134) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 9150666011339979096094) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855771) (lf 141300532297764) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881518900173848766) (lf 7305793436785970806798) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 30239724216359) (lf 1080959579020197934) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 1135017068803883080) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1157555959674814538) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 747682203089272858) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001391241) (lf 3260771) (lf 137450094542886) (lf 92919001391241)) (node (lf 11879653521) (lf 1135043456478969976) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 9298239996915272777818) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 135249057988616) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015053) (lf 918823943845543952) (lf 8781695121958818873412) (lf 97316511015053)) (node (lf 4094124061) (lf 810742501396086812) (lf 4094124061) (lf 4094124061)) (node (lf 16577716439) (lf 1157559254183215118) (lf 16577716439) (lf 16577716439)) (node (lf 67627683373115) (lf 9076689873965052117004) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 981871590655615114) (lf 1080971123556745246) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9445588753034933305504) (lf 9297996775047603634216) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 1071947979437228070) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 9224317870850037137422) (lf 3449251) (lf 3449251))) (node (node (lf 26940786647049) (lf 837769597188259894) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 1135026964408533082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 1157562559160598638) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 115459056353306) (lf 3391803) (lf 3391803)))) (node (node (node (lf 147336437301261) (lf 3375473) (lf 9003056034351061729318) (lf 147336437301261)) (node (lf 1396180759832100919) (lf 918828891647868944) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 981902380739748034) (lf 1157503178686709768) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827109511223) (lf 9076870015751124008968) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 150638596145172) (lf 783715955561054232) (lf 9003056058540317540434) (lf 150638596145172)) (node (lf 1564735) (lf 9150666010240467468316) (lf 1564735) (lf 1564735)) (node (lf 14564384969) (lf 141303216979988) (lf 14564384969) (lf 14564384969)) (node (lf 1135045110511911098) (lf 7453178238191565750286) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 103364831715468) (lf 981877088682983464) (lf 103364831715468) (lf 103364831715468)) (node (lf 125907571875973) (lf 918829993038544942) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038111) (lf 17248698450) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 127550328438804) (lf 3375377) (lf 3375377))) (node (node (lf 1044936280432255112) (lf 981886984287633466) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5436448843) (lf 9372026952319524274228) (lf 5436448843) (lf 5436448843)) (node (lf 24428642380) (lf 639585915219591176) (lf 24428642380) (lf 24428642380)) (node (lf 3342661) (lf 8781596019677272358938) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 137452107808836) (lf 112711552966797)) (node (lf 8120639541) (lf 8043483061248158040088) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 1157562552315494408) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654554370230) (lf 6125012663782550487052) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 14362591384) (lf 94568940011548) (lf 14362591384) (lf 14362591384)) (node (lf 12819292319) (lf 6862999530218191224862) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195851) (lf 1157540563290570778) (lf 67626341195851) (lf 67626341195851)) (node (lf 2089087) (lf 7453232281387094294542) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 117659288232022) (lf 1318945) (lf 1318945)) (node (lf 117661167575234) (lf 1144013272942362676) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777873) (lf 1157555959272161348) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 15972810772) (lf 3473693) (lf 3473693))) (node (node (lf 3154436111) (lf 963882481382768716) (lf 3154436111) (lf 3154436111)) (node (lf 936861435992506508) (lf 9372026955618059157562) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139654017663150) (lf 1098953083653881864) (lf 139654017663150) (lf 139654017663150)) (node (lf 3539277) (lf 13288128548) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 22541666230281) (lf 3539291) (lf 1071984262045827108) (lf 22541666230281)) (node (lf 3288719377) (lf 1080981569252753494) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 9298140910026889052236) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 95668115996815) (lf 3506559) (lf 134155988795496) (lf 95668115996815)) (node (lf 8254873627) (lf 6641539521041959993372) (lf 8254873627) (lf 8254873627)) (node (lf 135804250415315) (lf 1157562552583929868) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 108861046964236) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738724379) (lf 819744752982736926) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 9372080983420424912926) (lf 1564833) (lf 1564833)) (node (lf 1126021967331868826) (lf 141303619682340) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056889) (lf 8781532962685419290638) (lf 1056889) (lf 1056889))) (node (node (lf 161631833538599) (lf 819754099167117364) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147913) (lf 981896880496263244) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 1157552661676752978) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 945840589646364698) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756688309946753156) (lf 3211625) (lf 8781532975879558823974) (lf 756688309946753156)) (node (lf 1482805) (lf 5829855753602429288464) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9298276037806919712880) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 8781532959386884407304) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114910844559503) (lf 981874338628845584) (lf 9076743949046417866822) (lf 114910844559503)) (node (lf 8389107741) (lf 1135001674567352348) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 84671052595220) (lf 5973401685) (lf 5973401685)) (node (lf 13946306040905085960250) (lf 9076743917160580661260) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 1286173) (lf 1144003926154002462) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8855355982071061905448) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 13154656324) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 9076870019049658892302) (lf 3383707) (lf 3383707))) (node (node (lf 89464347826477860678582280) (lf 963870386754863158) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360290627659) (lf 1135043457082949752) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117024664621449384) (lf 630578715964833800) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3350935) (lf 135250265948186) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95117487743115) (lf 3482023) (lf 9076870032243798425638) (lf 95117487743115)) (node (lf 12819292327) (lf 981879286431170576) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 141296371269640) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 8781289767206029213708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3557007381) (lf 918823944382414872) (lf 9076870068527682142312) (lf 3557007381)) (node (lf 8523341883) (lf 900814494077878302) (lf 8523341883) (lf 8523341883)) (node (lf 16711885013) (lf 10805788698) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084829) (lf 9224065669270903930894) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10551960982613844549658) (lf 1144006675268616232) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8412670172896167502018) (lf 1144009974407479342) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778321) (lf 15972810785) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 882796790993436692) (lf 3490065) (lf 3490065))) (node (node (lf 19998916654) (lf 1144016570873266234) (lf 19998916654) (lf 19998916654)) (node (lf 6241755211) (lf 9372062982216054931510) (lf 6241755211) (lf 6241755211)) (node (lf 62129856700463) (lf 7231763262812585050120) (lf 62129856700463) (lf 62129856700463)) (node (lf 3293511) (lf 9076870025646728658970) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7527046286980976582794) (lf 3187075) (lf 130855172161606) (lf 7527046286980976582794)) (node (lf 12416639157) (lf 9297870665461944008728) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 1157509776025010188) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950943320) (lf 882782497342259212) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 31337759285257) (lf 900809546141335580) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 67626072629275) (lf 1157555956453589018) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634747998) (lf 9002758783581515202574) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270353) (lf 138550009159804) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 918836590108311610) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 1157562556342026308) (lf 1712289) (lf 1712289)) (node (lf 3408159) (lf 945863679390810132) (lf 3408159) (lf 3408159))) (node (node (lf 7449468943) (lf 1135019267223158860) (lf 7449468943) (lf 7449468943)) (node (lf 44535523139655) (lf 1080973869248528456) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210993) (lf 7748326140072920563720) (lf 7584210993) (lf 7584210993)) (node (lf 3457359) (lf 15972810788) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1188989886728896521) (lf 3440993) (lf 107763280150566) (lf 1188989886728896521)) (node (lf 7583703057) (lf 1080983768276009050) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 1135039055815114830) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415221) (lf 9224119709167897591816) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 26939175854093) (lf 734173610343907344) (lf 135255903092846) (lf 26939175854093)) (node (lf 104466222637210) (lf 711654508266242076) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976631495) (lf 9529729038) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 130851279847436) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6107389979) (lf 918823944785068062) (lf 6107389979) (lf 6107389979)) (node (lf 1548449) (lf 963864889532268584) (lf 1548449) (lf 1548449)) (node (lf 6241869901) (lf 11140382753) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 9076689875064563744782) (lf 2105593) (lf 2105593))) (node (node (lf 100067236438178) (lf 98966985883700) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502109321) (lf 1144026467081896012) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098088) (lf 1157560358258262098) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3244331) (lf 91269800181786) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597722763) (lf 3309933) (lf 8781541983078813581350) (lf 9597722763)) (node (lf 11363716799950966136852) (lf 7822122127965194256400) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107603027) (lf 141300398063649) (lf 6107603027) (lf 6107603027)) (node (lf 1135043461982748852) (lf 8560199052099731406856) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6493974569610265067656) (lf 1144003925214478352) (lf 9076870049835984470086) (lf 6493974569610265067656)) (node (lf 16980091067) (lf 8043591149838238384156) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 2105364) (lf 5973385289) (lf 5973385289)) (node (lf 139105067163867) (lf 78067741655054) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 85837127537679366701088780) (lf 810740302842593320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 178125984563269) (lf 9150566937645734903848) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054815) (lf 13288874054) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 10334978068) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160359) (lf 1135007172595253302) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314784459) (lf 1135002771931119662) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846282987) (lf 7231754255613330292744) (lf 16846282987) (lf 16846282987)) (node (lf 3473729) (lf 8781532969282489057306) (lf 3473729) (lf 3473729)))) (node (node (node (lf 86321394720901) (lf 3277173) (lf 9224480013630762303526) (lf 86321394720901)) (node (lf 1107989974287311014) (lf 9371765723749927010320) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 46734814781461) (lf 10805641224) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086116386258998) (lf 747674506507747340) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 46731190542357) (lf 981874339165716504) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243487) (lf 1116987276192055326) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 882790198017556506) (lf 16711884953) (lf 16711884953)) (node (lf 8389566525) (lf 891790796242845710) (lf 8389566525) (lf 8389566525))) (node (node (lf 12819095707) (lf 100067102187574) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 918833291573428276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056861) (lf 17248993398) (lf 1056861) (lf 1056861)) (node (lf 3408153) (lf 1071947978161569812) (lf 3408153) (lf 3408153))) (node (node (lf 103365905588364) (lf 963880282359513160) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755205) (lf 9298077849736501100602) (lf 6241755205) (lf 6241755205)) (node (lf 1648386740299874350) (lf 8559928836122088685576) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3490121) (lf 11140382756) (lf 3490121) (lf 3490121)))) (node (node (node (lf 25840603766799) (lf 3309947) (lf 115462277578826) (lf 25840603766799)) (node (lf 12416622761) (lf 837764098891923480) (lf 12416622761) (lf 12416622761)) (node (lf 134154915848388) (lf 10805673996) (lf 134154915848388) (lf 134154915848388)) (node (lf 136905775554793) (lf 1098955282677268492) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330573028833030774804) (lf 963859940924637212) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1056831) (lf 9371783745845017919518) (lf 1056831) (lf 1056831)) (node (lf 122610245066955) (lf 1125988427864424474) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711701987074490430) (lf 108861181181966) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319057) (lf 837765199141748782) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 1116994973712973882) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 1071965573770756166) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 1071965570347876372) (lf 3522847) (lf 3522847))) (node (node (lf 131403519221927) (lf 119857706909774) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104534087) (lf 9150666034429723279432) (lf 52232104534087) (lf 52232104534087)) (node (lf 132506789224625) (lf 882780298319003656) (lf 132506789224625) (lf 132506789224625)) (node (lf 3391829) (lf 891820483057057828) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p42619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x300e52f83811805483e38e871b241e2ee290ac043001545ce8b98340a42735d41e98d92a423159433e91b7103d483e390871b241d300e1bd8d7c96931c8438f85bd0e3630e45478b491806166c00e8c68a41f171c5da520b8e421c7c2ba8571075216d2901c76501fd451e3119146a2730c9c1908240a1f70e841ad4c63868645cc0c44bd98e421c7c0e085b697af1cd43ac4b9f95822e7a5ead0fb0af52f4e38f871d0c7d2f46020814a973f1c6c5cf4bc78af644e41dc4b73867e2bde8b981868ed71dac442875e90ab1cc442a4ac186560c840ed4a8d8e421c7c2db80350b69297e6318c6106f231a24e1c8710fbb215c3ee4799801e073a397c7350f311cb63968bc71ab91cb638d872117aa1c745ec871f17ae1cbc5e885950b8e2f4c5b98617098a27044e18571065a0c9c57b804b00d201bc02e8a5f15821cb413a8a8c95ef1c6c5b9832b0642077a546ca8d165a042a397c71b0e422f5438e8bd90e5e480a436c71f0e3a163c31e472f8e3627044e1857516e6482c1f683f5008601b4005472d8e3a1c6c5ec82b70a5e1c845ea8427043e05dc38f8bd70e220cb433e886b10da1cb4397876b0ea6207c0a180a70aca04340a9807d23be2bda905c71b06922dcc4e089c306560c8490581dea41b0124005520b80ba002a904c36b240f0d04902d1130fa1480e2e38bd2a40321ac441c88511052f1e38e871b0e3e2f5c5ec83270642185c3118bc6a3ff43ac0ea50f7a3fe0d0a391d0f710521c8c3c0818aa3ff1f3c8b1818aa2e71e243e6c8190f991e2e3c59173068547f62e8820ea3f721bc44347678e6a1d9a669c45f19a547e63118d5c8f8f15ec3e391f790ee20a25e3c245178d36be6c384011b5d47d60228134a3e7057409751f18e3e1c6c33451ef8082002a896c3d5225947b62ba8571002200341d851eb87aa0274527473990ee1ce28b4c71d0e361b242878cbe8f2b1e548b4836aa3d3129c1b951e7808a002a8f2c23b0315333e66780cb1b31478e291853323694786187867b236e1ef21b9c33306e546d68da8144a3bf0c642b5816ca3bb010403a51b18aca46c423651db8e26147435691d58aca475437d51d98ba6475e2b2918d23ab46a440d488d911a223c44051d382f60af4172832ea3a3114428a50db86460c4c86d51cf8442077a642c4d508f51826390842f0c1132066408c85065d47362b5856d065d472e1a283eea3931c8430447bb8f760c3a874c57b21d2074a8e3c5f30bb90d76198835ca35b46b418751c58302071a8e1c77105321ccc3d951c18666002a8dfc5c50b1146f60208070a37712ec8da51b98e6a209a8dbc72f10d946d62b2876b110a20728ced19d027908f6168823ca36705ec037814ca36320743ffc8850ffd208e39988230ac946be187918d235b1ee48d4c88f111908f61568263061e46a411e47a7910a1e9a8d5c30f23531e9c44287baa34f3434685832ea34b16341ae51a38b661a6268dcd1b1a3a0cba8d0c2c10485467e1608229065d46763b8830f0e661f028cdc2e5053d46661dc9129a252075243fc81910fd453e2bd914f0325465e044874b0fa9465687187e48e9721943a551938e0219ba3d6c88f0f5946462df8588a31f0ed41f1436f86660dba37fc7130a821bfa8c6c7130dfd462e442876aa3131c642fc830f10aa215c3df51878e2a1c642e5518590ca21ea8c1c5651022223c40d4807911e201a8c0c84f0fe3223c3f8517f8f3620ee43b883aa2fb44a41dd517b8f361c8c41d85cea1ef18342bd4b2d8aea002c007800d07e92cae19583210022078a593c7210e3e2cb4593859516551e4e3c983688faf20643eb47278e4e43da8bcc1ef03ad45de8a1878c8f4700fc8a4472b8e561e8a8bac7a3067e45ce39587cea2e30ef489481d6a2df446c1b4516d8e561e528b5c79506da45a639587d88e9321e43a45167880644ca8b2c7210e3e16d42db837503420da40c987938fae20643c9515d86ea0de41bf8d7518da003c1ad5133a26615ea3f3c8650fcd455e8ab915ca2c71cac3c5516186420c6414f86caa2bf0cd400883e906bd457667780c91995456e0c59159a2861e6a8abc0cd19b51ff640c87fca2ab15ec41787fb90921fea8a9c1f103a545462bd914f8f1e21e4415514d83f2065a8a5cdad080236128a4c0110015442e38f871b221532fe66d80c9197d451e0708cd2a28b11cc31e514390ee1e028a0c71f0e3a44fe1938321227b090431f474190ee1d0289dd123077544e687387e6a26f00fc04a51358c32307a394c7e90e5243fa899c8312263449c1de4b558e421c745aa512f87a644b61dd912ba22a0cfa894c7a1224f20643f4512587a60eea891c7e90af61ca63948830a243100488fc3bd223b0db488dd0f90fc944661e9911787760d0c88ac7e3222721dc3e351118e3e1c6c2528668a21f00fc0568094a21b09340cb510b895219a25aacb550b8e2d4a392c79d0e4a1e3c0c9510987b2441e09c8052a20700342c28583220544160069103807e002a880c3d3068543fe305857aa1fb15ec1b690fb905643e643c87d2a1ef1e7c0ea50f58af643a40eb50f390ca1e7a67bccf71b1e13cc6cc50f18e4e43be416857aa1db129c22a50eb8af643a63cf90e790ca20b2872c79d21c721e43c750e19a9e183c6ae50df83e2075a86ec1f11b45436e0c08208a1b3108c10e85990bf1) (q (ReplayFast.packedGroup 6 0x836106831504214bae1e9833ea4172f6490552c38b164b0a974c36925cf43e43c152938c224a4a972d1f7030d4b8e414857aa1fb448c1de84e321fa115243fc3a7001e0eba3f4c4e322651ade35b887f0fd143f624090fca5c3138c22ac33708a94b7e902836aa5bb0094048511ba2360ef268dc1a91a354b6e30a8d4ea40f481c1b452d9a40a0cfa96bc6d51b494b56226863ca3eb05748fa52d3801a47ba59fc71d0e362cfa968c45d068145ae38f871b0cd619a4126848122d51d3640c874c865b0cb42ba832b018a003406152cf8be63602405c7f710ae202a966c50d07914b1638e871b0a161b22433c84910cd21f6424887ca57f144465f4b3f8a221b2259ac71f16692cf696292bf1b012cd659e8b3f0b2a2cd2965c63d1b551dd60f78774a5930db4963d0f90f394b16204840d1af54b0e36a8d82a5830f4c89d52bf8806363a95ec02901e14aee0c591f78af647dc3c052b98f0a061a95bc32b064e07225a1c71f0e36078c61a859716852f96390871d03c630bc3508be4a56b0db42ee92b3a55a1f52958c62116751ad630686d50af61ad48c2882c8fa721e43e952af8072297a611cc230fa94ab64328846a55721dc3c0818690f71844378887aa553438c3e452a78f8e0d0a952c375034216f2951c4f7226543c627b83bc90f71adc878887a97fb06b46374b3d8e421c7c5fe8c2d0b362cf2950c1a9030d4a7e3ea86f11847219442385de977b308c5de85d518394a7623c863ca537362c9189170a53307942f652838e421c7c38e9282a52f1f5c1b6529582ba03ca949c6151b3d43fe41590fea523078c5dc928f8b8e2e7a417c82f0af545468a88194a51b1bc42ef528b82ba0262422c879108945ae8b58196a51336c46cf8d311ae94a1e8a88196906720cc2bd5285905615ea941cc37168e166c60052818c22357a93fc6ad0d4e2ee25f4c6ab0d4a2ee25efc5c717d12f6e38e8b9f17be1a7c5ed4ce187a633823e9c7d306d12d4e5a985d316a12e4e38d8ba70aea0ecc1f8872117262e8c5a885d5192149f61bc833e99230f64648527b96f61a845d74c9787b2325a93cc5d90bae078a93bcb9f0e42302493ac5d3172549ce31b8588829f15cc161814ea4e317741dc926fa24e212a936c5490e1d49ae2a684b2875b10cc11980c487570eac2b783aca4d30b2c3755267801a0522932c4290af117e638c85f8a4c710c406146e98c761ba2930c17b029d497e11581dea1f7003c2c690faa4bb15a41f8525b8b5a16bc01d525982e2105c04292298aca48a40ad5257823a1a9c7dc5255897e0cec1c2522782e60abc08b81408eff055c27d92270efd494e25e80fea4a305dc026852d0289493e18f831d085a019c063524d84763d9a925c27509921d562b2875501fd492602183c28f2b1e540ca524787e20d62615c7210e3e0e34615524595ee0d02921c3e9008601ca3acc7590f8a1f82920c0df0a52451a91fc8590eaf20943ab523d843e109c053476590e620943b2810182ea040291dd1ed0015463e28f918e97731c7438d8ac1177148de2c58588a43f129c077521b864e0c84120921aa41f0ccc007838f06b534c62c78d30a40705d413a84c901fe48dc33e520191161dc64128770a3bf0d141fa50ed866643b266dccdb052e358239ac7350efd31de1c7803a9663078c38f871b17e6165c5984c3b8b1e162261cc29703a92f3e390871b0bcd2ed61c7803895a333ac1ec8c76945b05cc5164a8f898205cc13a80df145b040c3b5814084970adc29786e1240219e20f1c24b0e421c6c195832103c62ed2396d20f173d092e38e871b0e4230ec38f8c3900961cb45478175099209d489c8bcf15a20cb4190814b0e361c841258a2b145a47ba8a3c175243d451638f871b0cd534c638f871d22892d2618781010f7a1d86437876084971c6c390872d151e0cac1938321001a00441258b49039e162c1208bd284971c7438d872118761c7c61c8571064e0c841254b49801a1cb4390871f169247b42c585b6986311e43204ad195a214bc06e8c030ed603fa613c7bd061d092e23f824b184e451c5e74c2b8b1a16d25f7c7210e3617b25e8c175020602ac3d5c76110de1d4a399c17510e61ccc90147378e6a1eaa396d23b00961c8438d8a2b145a0cb41908319001600fc020804317a2477c5688b13247a30c439680e9185614fc91f87368eeb07dc69847378e3a1c6c3908c3b056e14bc0b9871106420c640a187690ee21cdc39987751116055c37082d50d360a945f74c318e3a1c6c3908c3b056e14bc0b987110ad60b6c92081430ed21dc439b87330eea222c0ab86e10a721a6c28c8c30a4831c6c3908321063248fa3d4c88f0f5148fe087829f17dd48f638d87210e3a30ec38f8c39064e0c8430b8623048a2f3a91dc571065a0c9c006810a97a30cb41908bd0a47309d433c8103246f21cc91ac8250ec9349e91a8d2706f2437686e8d2a9a4f349c0f88d80a46b35bc0f88d24a467011c00552319afa362c2008da2a45f09743354c03856e051252fcc0314be35941bf8d6ca45b0cac19381cea45715940ac9229a446206a3aac76110de207a398c7310ea9489e39a8816a44b213c911c88f0ee947ee8fd8800a443159440d87370eea055a90fc1030ed60512431c87910c5487638f871b096219a290dc71f0e3a160431f52198b6a072290bc0570015) (ReplayFast.packedGroup 6 0x3982732c6ef1ac74bf432f44878b7e4bfc1e783d703a607bc0ea828d230e174424084890906121c9878e65233e3c3c6b187bf0fe2104c1de84e309e647d47dd4e658b7e4bfc1ec83cb0b1a490499d835b000600440c58c3b1d5a08ec732533b83a607942df839d07322f3c2f7870526754d663fb881aa6774cec2bc5241871a0dba8d1d1a326be4d647f193631fc20f4c88e8ed90af643bc89390f3077603342718f8fa4823e3a9b1d34d26be468c9ac8fe326c60dd49b2cbd506d54d8e2df858d21de43cc413935500060d6c1e592fea6bf468c9a6935926be0dc29b0c3d3178d4d7e1ba838d1fc24d763e392eaa6b34a1487792e310c643cc4139143019a07540e9918703ca46d4377865f0cb209a4169869b0316061c15682150532347c9ac535b89a21a529acc7af0f754d5e86c86e1110621429aac3310b1a162288ad11507714d4e12f935184f603ba9a7c17b0af14d362e884370d361e040d8534ba1de07bc3c74f3b81963cea9a4c3d3268f0d0c21f83baa68b0f6499fd33f09c60eea9a1c1ef03a54d061bf836aa67f07542e7828d10554cf60658f6ea6430dc41ba92ea8cbb1974990824d0342067299dc17d02f203ba99cc29d26654476201911d07714cde0ae8090a66b21542fc429d85360a72999c5bf0da21b3c38386e3065d4cc621680c4853b0a741974f4181963d02997c2cb24c14cb643588830dc14cae1ec9329813a01427a8c0cb1ea14c9e11b8642a64b3fbc6018edaa6470dec1b553218cb2167c37785f10bcd4c7e0cf824d263b197c37785eea6374c3498b531986ea0dc298bc0cb1e8d4c5611891c8a5db0f4c22f83428cb7196c2cf86ef25d94c4e0da8186a62309340cf530da1de43cc0e981e525c6450c986530f87a60d0c21c83baa61b066c985c1a1030d45260209148a61308140cd530786e20dd419f530585921bb2981c19f033a07940d081d3260345640c352ff83a617340f28828a5f7081488f52cd8f121e8492a512b87a644ac1dc526d8f9649a641385cea4cf1cac92ac18703a606840f2819aa4a701040088331001530ee1988c3aa497208c44b52478da617c42e45241a23e47d40f2828d03ad48e61ec85ce836306c47ef520386ca478e1dc837507960d6a8edc33323dd0b661ec83b883631a6c8ed90ef25c643cc413914303a607548c380cd204e347c95d82d904c60ab414c87ad25ee06c40c351dba50a43bc43190f303a607948d1865f0dde40a48dac5bf0bdd468e2449021233f12041b9519d846e062a601c40306d92a3e42a881a911f00c4062477f82e21dfa442c173236921e60b9919c90ef05cc8f1486f85ae476a432c331248d092e38a824a90bf05d4925485d8e2e48e242bc4c3248121262948a8e907b012496648378e2e480a41ac41f24a920960ba9252903305cc601481584fe467a3e2c71f234519f638b867c8cf71c5c33d46778e2e19da0a1c173028505060b98140827b05cc09e413f82e604fa0a2c17302891bee38986fa8dfb1c4c37e46f78e261bda37cc7130df102960bb80a48cf31c5c33c40ab82ee02aa053c177014d040e0ba810281fb05d407e40ff82ea03fa370c7150dc1033e3e280ce8f6b1f143da47738f8a1dca3efc82510291ede41287de8efb20943be47478f6e1d1a39fc7b70e7d1d1640c87448e7b206439e47f790ae1fda3d2c8570f4920264378808900321bc40047db90de1f6a409c88510251ebe44287ae9023223c40848319092217a413c86510791d0e4328742899721e4265482190f220da39dc8790e75207e43b885c903b21dc41a457b906215ea2b2c8270ac9206e4108564901f207c2b247c1903a15923dfc81b0ac9132e40784ca861f1f04187475b8f7e0c3a067c75b019d1e8e19887a282ab05c40aa415782e2055a0acc17102b102a60bb80a882b705c40ad526382f6499a924c71b24d91ba638e86e8a4871c74934523d82fe498a913c0112485472e19a9248a37305dc91e51b38a46489a8d2c429239543ee19891a4818f05fc06340c182fe030205fc17f017d03160bf80c4829705ec0a5435b86620d6a061c17f018505260bd8148829b05ec0a643c5866a0f12303c7210c0d181639086048c071c8430146018e4218021acc33106b10d7e198835e88a30cdc228444f866e113a86cc71921b10d5e198835686e30ccc1b84453866e114a1e0c33507810f2619a83c8821705f4085419b8302066a1e1c33507850f1e19a83c68ddb1c7437646998e3e1a620cec1810339067e0c0819e8e1f1c6c38746978e3e1a5a34ac71f0d291a4e38f86928d231c7c348416d82f205b2386c71b0e191c2e38d870a8dd71c7437546e78e3a1b9a372c71d0dc90eb60bf83ac9aa70cc487d482d858e46ca3dec1b7061e1ef43cbc86f0f2d20ae36986ce905317c42f547c3861e15948dc87c28f031e048458ff30f3f06a497247818f0243a23c7c8650f3e074a3c0d2fb0af620ac416882910f2219443b878f0f3e1e040ea8d5325fb063c0c34d5383da079c94581951aa2354c0d2818b055a03343dcc30f05321eb43dc52fb83de079476d80cd25f3447c7c852f78f720c3a97ac30f0f8a1f0a979c15d01254bc601f80ad00e94bbe2df86d0a5db17c42f44c77815a31da945c1a90329447e022928a908f211c85386152121439e24484f1223d211e3098611212508462bd90e7108d))) (q (ReplayFast.packedGroup 6 0x257a5b8d24906220c5417b8b1f83b624320c2c647030a1b2c3768311063a0c6c16481c9163e097c0c78b7095af191c1b1848524b22b5c36586ed05922e343268b9095af4924188831505ee076c56b4b258fae0d6422883750902133c1b58d7f1c760e6c2bc46598022003c6e441858c8e1bbc35d92490cb2197c1888313062a063c0ed81c9030a2c94311909ca17b0f6402980512472061c1dc85cd02e60adc20e81a9034a4622778d0ef21e6074c0ea828d25c6450c9b8928510c615ec3eb88270c8e4d7c2be85851de20f2c2e785cd0da61b3422984731efe115437784810cb20dac2ca90949de307bc3eb845308e63dfc229847308aa3bc4240800f06d60dd41ad4f7f9efe479485e535f83aa0a3436886cf08a611cc37683110e1e153422a4d63a1de43cc0e981ef03ca075414692e322864a1443188270fce16fc99f93450796358c744ce891dfa443c74a4e89a6e238826e5c5bf1d121b2a6b1c5bf22d207949b88d631b9617aa6f1cde306b60d5c00784731de1378e1ba8de309aa0d342398ef1073640ec0be832902fe0c940e480369de3373c3d18db69bc711441af84810022003c1b58dc09b973bc46f1835906ae003c2c78dca9bc711bc2398dcb001e4d7c8e483292075372e6e78db700221e8c2c0835a9b6f36dc8f28dca9b9f378c8f28dce9de3182421783291de240ea6b1cd6325dd46d60d48dc69ac71bbc22a84811ac53a163c0904721de4b8c87987e72286074c0f28e85207e4dfc82693131c32415422984e30776459c1ec8ef5221e3a3282ac47320a940ee2808578a0631b4422a854d0af13a1682390ef21e6074c0f281d5051a4b8c8a1928510c615ec3eb88270fce1e042df933f268a40ec81a90311d0a4c4c70791b509c60ed497786cf0dde1b4c2e58455090219642ca8364a36b459c8878eeaa0774b8c8a190ef0fce16fc8798827268a4e1499f83cb03a607940ea828d20760d6c1ac8581236a1b3c36988290b9546d623793850b7e138c28083bd179e17ac8da935f0af20ca48e4535f886617f401d8039050a07228dad35f080646d43d19366a70b00440079366a69f0ca418f817b02fe076c03d503b8b7e43bc87981d303ca2f3c2f585ef0c1210bc38283290af23bc62378e15899e11423c0d04703621a6c70a8781206538560d8934f0d361e0470a903a9d131b4c2f685f10b95385697191431c2a003c87790f303a6209c2bd87d70b7e4bfc1e583d91d123bc41ad858f209647947ad4ef183ca0dd41b484030bd63bc430480af226d411e1b981b1208e4e142538fbb21594e1625390eb0b7e43bc971882722864bfc1e583d9270a4dc41b8838d072e38ca9c2d0331d1216341c6801106b5411e1b99047094e4d3a9c1c6cf0dda0c443875055a0aa47947af5047a1d60dcc1b884cf0b7e2f3c0e981e50bd617bc304842f0e0a0ca42bc4e15a08e4c4c70a53818b1e0d6a789d03303de3c4a9bfd037254242ba9bdc47308a14d3e0d8869b0f02412298dd0ef0af61f9c3e69346a62315ec2019296a5fb4c4497e530f837e09440ce50ab88064bec76e4fc588022f1a7c7c42b0c0934be1988d2e951f43bc94290f30fce209c43181d303aa0794146819f049a197c37785d90baa2a3c1de4ea98fae0daa697ce7922923e52696c5bf18752a3e27186cd0da6172a3a6c5f30b4106c698d81b083ff07fc0ddc1bb033513b69a7812e890f032c7b2445b8e9a1e8222cc0cd1f5506c60d8848708b24dac7a8445983624a142bd90ef25c6218c89390f3104e450c0e981d5051a11641dd85cf09c61b4c36686ef1ac606c42bd912721de43cc0e981f10f9a3f14243848109124c3c1b990aa88b306c487790f303a607c40f781e525c6450c9b88fc5090e0f641e98ea91e2e443c71b41b19f8a121c0d88fe71fc20f4c2bd90ef224e43cc7c741b19f8a121c0d8857b21de449c879882703a64d341e9901e836334bc0d88d2d206e164c1e9845b08b2074c9bd92e288b30f4c3d0879b0f9a449c8a1883b06860cfc22c83b888b70f4c0ea91990f421e6c3e69127228620ec1a1833f08b30eec0c385cd08b2116c20c90d909da2a3a9bec7470f9d4dee1699143222620ec0c58187067e1734156826b042a108c8c44fc5890e4cec9b58fc4a6f3089410545c98be64a142bd90ef108a449c87988270bb60eec0eb85c90dde138c14686d30d994dd639581d2a6e709d43e1536f87160dc29b5c1f121d13f167a884370d364a1487792e321f243cc413914303a607540f281ef03e207b40f3936f26e24dcc9b580cd0b263f141b5836d06ea10649ba85cd0b9e17e4158884f26ef1eb414c53758b1a0f2c1ec8d5306b600446e44fc5819a3f1478e5373a5c6450c9b8936f21de43cc0e981f103de07942bd9127086e122478e936b1c76354c1e583bb09e63f1688f8fc4a6e3069c0c3536f886e4db67dd936b8d361e029b4c1f703a543ee00790fa9f1f0ee41dd840909c613cc7c78ed8a6cf3a2c9898dbaa6c710041b6535fa07a4c4c708534d8772175c2e6533b81963d5298ec0111d1946d677993131ba5468e27183bc890f4d348d1848723694bf6431931ca5f346dc44951b5a1de43cc06681d303ca07bc97c8eda9f770e341b84f0f8532055c3be87b29ccb07bc0cb4487a50a15ec87792e310c61f3489390f3104e450c0e9848703ca39948da4ead8196) (q (ReplayFast.packedGroup 6 0x15ec3e690ef0fce316c5b881b10f020ee41dd840109c6372c7ff478180f631dc2bd87d721de1f9c62d8b7103620f4c3c08ffe98ef43bc87981d300f643bc41387e7269a0f6403d81f718ee06042bd87d721de1f9c62d8b71036231e43d187811cf131e63c08ede98ef43bc87981d300f615ec3eb90ef0fce316c5b881b103e21e047f14c5ba3d22dc60d88fe4951f074c426c72b1099196e0c087a2836301ec0d8930d21de1f9c41390f303a64d341e981f1203d06c60d8807b0cb643bc3f3857b0fae43cc0e9930d03e240843c0c401077a1976271845509024d8a32dc1b100f643bc3f3882721e6074c9a683d9079607dc0f881e525c6450c32d919f151d196e7dd9385204e4c4c32d84730cba47940c38e1b1dee3a3c0d08c768cbb397c760910f1bcd196e228903106b2125462e8c5b07162dc20d8c07b21de43cc0e981f103624c348124395874243ea03dc07b1bc63fda0c2c45708a501ee03d81850cba16fc6f1839521de15ec94290f30fce209c3eb87cd208e196c63c84e308a6115422b84811a161e048808edd040a4bf263cc181066e16fc2c4857b0fae43bc3f383bb07a63ffc3c08edd040a066c2d385ea8cb7060419b857b0f9a1f5c32d84571a161e048808c791cee441476e4d0ba2023ffa63cc7cd0fae44047ff90031e9237fc1bf8369215603247c9465b8b7e4a14431857b0fae43bc3f3845308a2138c24083bb263e0f4c1028fff0f023b721cac07b030a19740c083370b7e16246f19355187643bc2bd928521e61f9c41387d71042218c823839506aa31e432d87d71a1634ba32dc181040a1e8c73f8e7d0ce6196a697c7d701923e543c08ec89a170cdc086914923ce34bc3c08e5098f33d2c72e87810f463afa1cac1850cba16fc6f1807b250a218c2bd845109024c7c10287d7264901ee0c2865d1bc643bc2bd87e70f9a0e5463c8e051a16115c880807a9a17114c98384e3224931e60c2865d03020cdc2df8589072a1644942886321de43cc742863720aa1b3c22a828d0902075c0f2931e872b061432e8181066e16fc2c490ef21e61f9c41390471bc60e541a58370872b4dbc2df845309c60eec1e58bcf06e24bfc1a7934f18f101ee70285bf03024d546858d0d094e0dbc22a8395207501de03d800100ed4c1e6858d0d25ff114c228849520754b8636786cb05e2492292cc6d10d9247de15f86eca3c7003401e516983324c0a8b3c2c50dd941562268372a01309f434a4ee3a0aa01ca742c4a708a138161c883709bc74c340c2465d830a06c498690130cba4004877857b26c243cc3f388270f9a411c73d93212012100c7718205221e38141bd92ea8cbb16fc0c081b1066230ec80a90ef0af643cc3f388270fae411c73d80110cba40447dd90091d0a100c6f14e858b1a3a1232ec673250a218c41090ef21e61d2c0c0865b03ca08140eb8ee30cba12041b990090806459c04491ef023a3e5a85ec37503422dca824c4031d09196e0cd819f0342093432d5031871e0dc2742d1e306d1372e1e98e84830b40c487787e7030a0f4c1dd84e30af61f347424185830a40c47f68dcb030a3fda6e5c1851b9643bc87987e7104e411c73a857b0fae1e042df9169217a004468390491db542f600885bf22d20cdc1ba836b0902114422a846f068a0d2c280934f0b1215e4003842f086217ac03a80730442415616381da9b97372c0c28feea0931e8c2c0835b06ba0fac237903b0af2128c22a50478b7e4d12818c1851fcb06c47f94f7f87a63c4e877857b0fce1f34778c3bb1d13138c7424e3389020daa6e5ce331b953a162298457068538ce1e98db69b97372c0c28e329c8b11cc1ae4b71a0762dc422a4e33a3d238ca3bfc5390efd38ce0d8936d2001378e3d18ee29b9706140d891e91fc936de2bd87cd260d31f6287845296e3127c2bc4ad78b1e11cc1af41858d3606141e990ef0af64b8c3f388270f9a450c1dd85cf0b9a0cfc1a1818b030e147415a862726ad1e06201916718fa0db232cc48108a906168fb81b1030a1e043238ad721de1d0c87987e7104e07540e982d303ce42f432c8b709aff0ef463ec48125c12dc687787430fce209c87981d503a60b4c0f390bd03de07947444659a6e216345b8865918fa0f2c1dd85cd09c617c4229834508de11cc6b1c5b90b6a0a1c34a4c7d8b1a354c1af84731bda47947264b718b1a07541469371066e16fc8b4933f0b120f2c0018d5306b60d7c1cc839d08e636dc9a7903b20612b5e0d881850f02407c2c68ad720aa43bc3f3845309c60eec1e583d9263a0d7a56bcad7164b20ec9714ad7a1d6448c2c683370b7e162400181d503a64cfc9a2828d03ca0f2c1ad8399073a2f3c6e587050af24d3c63e4781a1de4b8c3a190f30fce209c8a181d503a6079416987811e2640cc9b881e71c6642f48878ea68f0343bc87981d503a60b4c0f292e32286209c3f387430f0241249b881ef03ce391479490bd221e3aca3c0d2e3228616fc812937121de43cc41392ff0796354c7134185a08e191c3c083371d0a43bc2bd928525c61d0c87987e7104e1f5c431914303aa074c8c39371051a0b4c0f781e71ac64dfc85e8ef109c6143c28083bb077a32fc1e583d70cb22c942378473089a3dfc34883ff030a15f42c28de2830b191c0c2848515ae49641a5858916e21b2c376831106360b2412f89790cae) (ReplayFast.packedGroup 6 0x2c9e2c992b716692b3638e871b0ad60c845664acf8e420cac193818103922542566c51523361b32565c59b0b2a0dd42c986d907962b3436d883322c6061c68846db87a620cc2bd872b224e074c1de929924f235ba36cd13b1a950bee1ba871f0e3a1a6c5db81e317da1a8434f869d0db21b6c36a82fb15962b3c593913b0c7a3642593c7210aea0fb49719113182a078c38f871b08ae2fc43348c130c9a0d0c6ba4acf961e2c9c567882f0ff6115c6988bc50902112c89d8d88978b078c390871f0e3630a432686691abd2c9e34d856b0a2634c45674b0f8aea0d741ab801107e12b3e89d8d909597078c390871f0aea15ac6168beb18321464093812b07e204345678b0f00960b8c2a286f3828648b43b442fb97da2edc0f186a10d361c8438f82fb17ba2faa17dcbed176e078c34f869b0ad60c8418c82fb021a14641528be485f7164c1ba8bb707962fb42cd8acd03c60bec2a086f303c62f146b346f38b260dd45db83cb17da166c56681e305f61bcc90986d50e3e1c742b883d327163644888929c85f7164c1ba8bb707962fb42cd8acd164e2f34262841f0db21c443e082fb23162b2a5e6cc3f07a63102593cce119d52b36390835b16564f1c5914acb8d360dd45db81e317da1a7c36c86db0b362b3436a85930e3e1c7456583d32716364431e8bf106dd2b2e0f187210e3e1c7438d8d671ae60f6431e814317e219a4565864d24252b361e585930e422cd456693c702860f841ec8d6685f72fb436c84c50e22107c3df922310461b545db81e30d3e1a8417d8bed176e078c34f8721164e048c0938b0905c6055a593c59b07962fb436a8bb703c61a7c350869b06ea164c390871f0e3a2c9c5f293c7242619345f18bf10c7a2f8419d8d7285f721cc44b81e30d361c842b586470cf20bec137918d0ba22f342898127066e27448df4bcd8e420c9c190824117992fb65db869b0e421c742b58bed0a2630bc9bf93c8a45b488c0ab4bed8e3a1c845db8a290b260dd4941869b06560c8418c93cb17da0a949168bf303be2eca9e5cbb717d24f269718c359076172a5f9c00d1d692f76190831905412ede5ee8bb697cf003c1ad4bdd8b2a17cc36a85c717e630d4350869f27921a6c190831905421a6c38f85750ad62f745f383ed1a62144a61ac69b0aea15ac1908319173e0fb49e48d310542144c61a53c9a78a36aa5f9c69b0e3e1c6c190831917d21a741508bf2976f16545db53c78f320d6a9e2c8330e564a66390871b2532074a5dbc71d0e3e2b045db479986560c9c3cc53c38c1a35729e0c1a903254efe0e4803aa77b08ec0c44ccda3ca33329dcc60b0c1e369c669d1111b2d332e6c98d911987182c2bd4c3399a635cc6658d6b08c2330a43fc5750ae221fa5f8c56b089a144a5a1c1a9030e2d068bb8192965f06c41dc4b2996522cba598c7210e360cac18c858503024ee2597cb3124fe2d0a594c7210e3e1c74594927f0d3e2fb45f88597165d2ca638e8be517ce165c5a086a116512f9e38f871d18661a845f352898c1a4a2261ac71f0e3630d493f8bf2a513184430a9288a7771c8438d832b06324ee62f3820aa76f38cc33452bf8e3a1c6c95f53b588fe11429d9c7d706d14afe95f86c8a76315c49d7c44d08ed4eb60fc8192a757183c22e844aa75325444ab85d512754e9e4ca85d3131d3686305860f1b6a44446d053a5a20632ca9d1c1f103254e8687987e703ae49e41de5301a60207529ccc1870f124e643c2432d866615d419580c3065a47ba9cfc027018d4e7644187c0a7371f1c1a04bc1a2621e825decbc10e421c7c38d8bbc9787174c5e15399a24e43cc1de927f03a9334e6658cd31b39332e22e846719954e5e25883729b3f367c3788da0a72b4a1441085a2a72703ac04b516fa2de0ee29c8c409080232a264ec1f703e232729c7c18122912d5e390871b16ad4e3642a8894978b1a7434f9132978349e4390871f0e362f042e98bc4a717362c6bd83791acd4e26879861921dd4e1e6c38d7706f236a29c2c7e70d3a43ba9bfc6a30d522ee25abd36d16a62d5a9b6d2790e421c6c5d185d5174d4d9e1bc8b72a5b3458c0c34c5d86f23172634d20506d1317696c836898af02b40cd8c5d18ae340c0d68d1298bb4d9c63481a918b94d9e0d381b51a554d7e3118daaa47700fc91d535784fa1a5a9a7c1771036203c398876101520c14081534d844e18129a2c20d041e088c0ce533f85e605b2992c035050a042a98fc5f3263b2c942e64ca783ee43a2652cca5194e15e22cfc6730b3d4c1e1ba85b8a5ff0bb497ec27b04bd46b604c809323070894063518189120db2892c401077143ee3a387eaa157220c3dd5055a1e64da2824c3bb022e014a823c08301513ffe174829e9fcb12047f1c45708a13efe28784549f270a7c3684f8585720a7a778c3d31de13d2e0648f5c9def472418e86ec9d93143c8764eb5866e47ba677c33723cd323673484671d69322e6468c8b065d33b66778ced065d3b0620991810bf13afe31d86ce9d1f10ac8e44e8581963d9a73fc3d907a63a5273ec45d1ec139e6877857b0fce1f5c8244e7781da134c2594e5d9dfa0dec6ea4e51870216826f1d18309f5372e0648f849a5f100c1dc4d0b89120daa63cd1ad0df931de0668fbe98b717ac119809496e31f8c88991008f031e8c1f841b1a6ea1faa03dcc7700f6)))) (q (q (ReplayFast.packedGroup 6 0x455a567cd5f0c26353a530cd610afa2cfa52fc1a70f2901b65bf857d258a15fc41e91e914c2010c1e285750ae216042bf8b2d07520c6419082a50afa2f3c66d800b00da2b3c5ba858b14bd29865bf857d258a0c642bf883d06420a94390871d0aea0cac1fa81df19b629825bfc57d258a15fc41e8bcf0b1e2b3e190832b03b60c6415287210e3e1c7438d832719b6090c5bc8b8316fa2dfc5c08b5b0ba64d7a547c04307d20f12530cb7d16ee171c5c0487f80322f423c0c5f30f0249e42e4c7210e3e1c74195832103b62ecc2e48bb08f0317cc390871f0e3a0cac1908c1f183a186487792ad0f02471a40cc32b0632083c190878f83b62d5a2cec71f0e3a167496546dd86560c840ef8b928ceb0cac19081df149e020c5a7459d8e421c74305860f0b3a17cc2049135177916766d691111b31132e888847a86cb0bec2c987210e36352c43f859d06ca132c40c85ed0bce07942df86750796298436e8cb308060da43c787d48ceb1c6c39085e70b7e17b40f28a8f158619d46594ac3880645ba547c71b0e42179c2df85ed03ca1c7c10286751a662a3c3058db523e219ac240824d22062ff43ca4a8f86560c9c19083191a36453a530c03f002215d42b8832b06420d6c5f083ae90330d942ce87210e36179c2df86dd1b0d132e1b2859d1a9615d41f887210e3617b42f381e50b7e132c64b86dd8c1a4f1233ac60d21de44ec879927f03ad132e195832103be1c7c2658b9b0b934e240e944cb86560c840ef871d17390d962ce8d4b05f615d426583f106ca2e3c1ec8c8686cb2a3c195832103be1c7c38e8711192231141b28b9f07ee0ffc5ce86751735132e2ba859d10fe352c17d85930e421c7c38e871b0e2215c40258011159e0ebc587835b08ae0f2c2e48b8518d631141b283f708060ffc5db8bcd180e301436a86dd171a01bc0348ac314c246e43a787510e6246a48c5881b0dee206407c860b090a132c9424bcd8b2615d42b883af00220d6c1e58365080632b438e86731b5a2f344f387a2979b1c7c38d8619250a43e49db4bb78e421c7c38e871103c630045ff86758daa1b74339867524961bda2e4c7210e3e1c749678d8118022ffc2e48bf6959f1c841958319159e2edc9678d8117ce32a4107840917992f9e195831917cd2ede008832b06322a3c5db871d06560c845f585c703b62e925f5c7210e3e1c7438d8c1d183e19cc30c8dad21de4a143f390f90cd212049014b8f8e421c7c38e92cf1b02306460d8c090b931b5430c92790b9236ba567c32b06322e3c9678d81159e10246548be7a21e196c1054acf8e421c7c5674b8f86560c645c78365176f100c656910f041606045db43658e3e1c6c5e383b90c161f946d690f90cd212041b24b8f8e421c7c2f98401159f2b3c60e459d9a9616746c18b8f1b562a3e2008b35151e471a5c7cb8f27892f860568b9183b601d25c7c7210e36179c2df93c31b652e162f9840117ed21fe17d857507da15c42c983a71a9621fc566c3d31a7521fe1958321170916766a5859d159a34c4877857b21e61f9c3e681d303ca2fbc43f8ef11add2b362ce93c50b3a333c43fd0ef0d8f43cc59a81d28b3b1c7c6a582fb0b261c6c2ba85710d8e0e9c43f83311a62486c2c492db1ac216fc6ad85f303c62cd40e9879d0f362084422883b0b3a471c2e686490802452c1ec8669159a321a59ac32b06421e060ed936c8d8f0bec390832b06421b1c0ed8b8a8d8f0bec38e86c706560c842f9878103b62e3a3c0c78106560c8434e85c7166a2e160ed8b84966b1c7c38e863d0e3615d41f883ed06a60cc490d8589159a19a45f08db4959b34c419885710ad612cc6b0914523de2b323c0c7210e3e1c742ba85710ad6191c329864917f62ffc60284b30b8e34c41f68bf48d8f1c6c195832103b62e421bec71f0e3648ba17dc7210e360bec363931906560c641be85751ab62ef4105820f0302164c5f3938b1af60dfc3c08b3497cf2f9c2008d4297cf1c8438f85f318390bee17d8d6097c706042c44be18b7e36b23bac77519592b2e390871b0d8f16fc2f3437da6321c7c38e913f15961c6c38e86c709c60df436485bf0e3e19ac366828d0b260dd42b88be121c20974419872b17c611ec5874be39a4e075a5f0d10b06f92f360fb8bba976f1e8c6564acf8e421c7460f8619178d2b2e1be85930b2a166c56782fb06ea1c7c38d85751b2a4e1c6c3833106fe31bc007835b07960fc42c48669090244749d2437d85f6358438e86c709c61c6c3648d430b0616fc1be837f0b2a078c324859325c620ec565807b166b0dd49c58be718c92b2e1e585cc86fb16540f186c70a6e131417d87210e3a1c446248d931b0a36b48a5837d22ba307c1e5852124e2208c17088970df51b1e2c985950b362b3c0f182fb0aea2b2c32493190d8e36d46c98d8506f20dfc6ba8c6d066216248ae85bf07960fc46d6914b24e207940fb910f19611b1e98c85930b2a166c56782fb06ea1c7c38d85750cd212046a586c7270e361c5878bf1166a4f1c1e583f1223a1e8c65946c7a2161b1a593c86923521bea363cacb0e361c7c334866b2632164c2ca859b159e0dd438e857121c2097407480eb0c7a2b3459386c7066211e2363c57106560c642c485bf0d8e082c88f8bb724a611e25dbc57506560c841f880c3176e00045e2d26102592ede1ba835b255d) (q (ReplayFast.packedGroup 6 0xd2c5dc85f5067a17241b0806d0e2213141be87b70fba21cc1c1858f1b4a4ee48778b830fce36a41db86f509d2206a1c1c06d0e3a15d41f685911672185c139867c86fb1c742ba838306720fb4605434f86960cf4390871d183d0d2e6ad837d067a0d3c2e3857500da0d2c1f68b9f07b71754597437d869e15d4036834b07da0cf43908d3b07a630221a5c34b069f01b46a5434b8b1e35746ad85c9067a16342c7834b06fa1b541a78da11a3a43bc97192ad103a471c0f287210e3e15c40cd8d3303522d142cf86211b6a132c59d434f8b1e15f438e871b0d920f6c28790e1069d0f6e38d871d0afa45821becda50daa4ee46d4834f8e361c742be86cb051a1b2427193a121dd0d2e2c7858d067a17240368d5b0afa1c7438d85f30b8e362c6d286d5277236a436484e3167d0cf62e48d5b067a0d3c1a58b7f068e0dc21a5c34f067a163c2c683db0b9216041be8371068e0d2c1c784050f46172c6d28c8f07b22cb22e5c5810e422b043d1857f07b22e62202c72115822c8a1bec34f067a163c2c68d5b07b610242e487210e3e326c6558caf06e20d2c1c78bb1189d0d3e19e858d1ab60f6c20492790b921604390871d06560c645dc837d0ba62d1c1b88347069e0e3c60d83d9080a47042bf803f041d15fe63d81b51899101665583f98f46323a19ecd5b00da1c8438e857507da0cf45cf83f90ba6306a19ec33d0aea356c1ed84090b9216042bf85710ad60cac193832106320f4c1ec8ca5190248ec1b843f99ab615d403683ed16fe15d403683ed0e420cac19081db17310cf62ba806d07da0f6c2e48d5b0e421c7c2c9858b0b7a0e5c1ba85cb16fe15d403683ed07f21014195832706420c6419e91a71a2e0f4c30c433d8aea01b41f68721067a2ea459b8b3b07a6186a19ec1e30aea01b41f687210e3e2ecc1e98c190c320cf25d9c57d0e3a1c6c6b986d51aee0dcc9d886c897531c8419583211766076c5d44bb38e421c7c38885270c360f4c60c8b2d04e6130462392108c3f46dc407461b9ae6187431392ba8b971c8438f871d1772174c61b8b4718360dcc1e983b51a1a35cc6308c2f034e4ec46928c250c364c321edcd5b0b9201b4390871d1882344430f8bb90ba615045a3837106ea2ecc6b383db1b16162c6c885cb184a119c66345cb80da359c2e4857108ae11dc1a091110f9a332a1edc7210e3a15d403683ed18360f6c1ef871f186e09cc2c98591176e115c1a087cb104e172a5dbc6170e3a1c7c3908c3717721c446128641098208dc41188730cf2192495d4bb380da16341c78d8b036a319230fc06d1a2217246ad87210e3e187c2c6858f1b1636442f9837106960e3c6328bb1836a4ac45a2461f9ab601b42ba83ed0c3e2dfe2e9928e8c3f01b46888d670b921c8438f861f1b2216442de837516fe2e9e307860b1b1244446c94b7f90664b8c8b191130316189c1a046198e421c7c60c833f0c321f1a30fc32b0642076c036858b1b16078c6888d670aea0fb42e487210e3e1c745cc8bb116460f842cd8c8906e247b430f92e32576444c11b8b7f0681187e03685810afe15f438e871b0ad61a743248d951b261b2488891ef0a2917260368d5b0afa1c8438e871b0aea15c4195832103b62e9c36486cb09c60a345db9279179a2ecc0e887a10f3643cc89391430b9243bc5e7818b0c3e2f0c6c84bcf8e361c742be8ba70d960a346ad8bb724f201b40e890f30d92138c3d091270b9243bc190832b03b62ecc390871f0b1a163c9188d910be618645d845c986420cac0ed8bb324f210041dd83d30b8e35942c785c91b052f3668884011a1d2ede190832b03b61c745d2871b0e3a15f45d386cb051a1b2427183210656076c03685751ab61c849b68ba30be6171c93b83ed0b1a4a6a5d3c3210656076c036871d0e360c645db8d95179a2e945d386a105422de25e6c06d176e3654190832b03b6356c39085750ae22ecc36a8d910b1e2f0e2c583a724624e2c2f98b8a97671c8438e8bb2976f0c8419581db1ab61c8438e8bb724f210046d781d321e62f0c5d9cbb90ba62eca5e1c06d1ab64b0c91890ef0be61a740f14bb786420cac0ed8d5b26da0c8419581db17571c8438e8ba51746171c5974b93a51a18441084b858f9a0d025c1c71b0e3a15f436484e30ba62cfe89183b6867b35cc2b8845708ee0cf488887cd1b6219242bd4b2d8e421c7c60c862118192c9659285ce80db15f45e7806d1ab529862cc818686fb2ee4390871d17862efa036ca6100da0df40f18bb9170217cc36a8b2d0c2a2cfc530837d17721b542c58d5c965b365c2c58d9c86fb01b46a78b2d14c22e0c30a871f0e3619ac126837d1a462e1498e4b8f904e17325c2c5d5250d2e0e195832103b6298434d872106420c645c185c70d420a845be4b838afa1c6c38f8b2d0cd61c8438e8bb30baa2d5412e93ba965b2984036869b165a2e046cf86f125261c742b8832b06422e0c6d886d5170a16346ba847708ba076c5d54b859b4e17cc9e44b838e3e1c742b8858f1a324aec11b8c309703078c2e38bb8965b4a4c390871f165a1bc45dc86d5167e16342c58d731a2e4b8c8a19113030e4a9419f4b3f83c617cc38f871d167e163c6b68d1325c6450c889818b068608dc5bfc4570c812cb69498b2c967f078c5dc85f325ad2cb6971931f1076369c2e7858b0daa36c2530c06d14c2) (ReplayFast.packedGroup 6 0x21544384405835a064a1fcc45710da324c2308c72854b101434d802d0ad60a948f48512854b352c38e8575054a0fb41fc83bb173e4e1460b43f9854a352c1fc83d31ad6185436d43f987f21a6c6a582a517ba2f9401691110be60f4c6b7928927890a960168339054a172c888928909960a348ff44cb86560a941e584cb0642077c38e927b0e59132e016806d054a0f2c90785cb07f21a6c38e832b064e00445ee8b2917ca471475a8cdb17bd0a9634d832b06420c6430d8b97099627c415281de8c371b1c1a2861a8d8f0dc4016461b9a96186c89d42a5a4a60a9230dc06d0e3e1c7431e93c28b972e04016806d0796483c1fc8d4b07b2172c22b8b0f06be47b43cc8b2b0afe2c822e5cd4b06560c9c190831907b2172c645861b25b647fa30dc71d06560c9c1908319052e1a846768a2324a5172e016861522aa467c22543f99a9600b40368373090210142e583390c361b1c1e58b8107b2323c008835f08ae1b646cb83f908961c9c3fc46d9a3d200b2363c02d0b960ce430d84050db1186e30a8cd32511172e202802d06e20dd46a5912f1ad9101693f937f23fd0fe66a58d9709e21a6c2b58513005a0ccc38e82970d4233cc511914886cb0a5c0eb402d805a10140c68d4b0e421c6c1958319041217b42e5402d86420cac0ed8405031a01b41b28d4b0e421c7c2ba832700fa00b41fc85b70b6a186c0e3801507420fb40e88383169e293c5cf8b990432175421386198bf248fc05443f9805a0c8419581db00da0d94390871b07f217b491843f9880a01b41b286191b5206346a587210e361b1c86e85e9278a16145f483f923311b1e5aa8b2e805b1864202818d00da0d946a5832b06320794105802d0d8e35f46d48b2f278a0f4c8b592888d8f01b4390871f0b6e45940d08d0f2732361a016c71b080a0634195831904161c842f385850b06186403683650e3e15ac1938321054235542db85b50d8e071c28c802d23cd1b1e190832b03b610140c68d4b00da1c8438f871d0e2215d419385b70b6a186c0e38a8d07420fb40e88383149e2a0c5cb8b9f16ee2e6c5ce8b9902ee107410f84c904ea14d429082d705621f0a30ccacb0c32101465f818d06560c64105911e8c3701b4390871f06560c9c2db85b50066071a30cc4051a962b2c2e5c61b031a0cac18c82090e421c742e58619177d186e6a59391167a32b21fccd4b07a60f641fc8d6c880b01b41b284051a56186c03683651a961c8438e832b0642076c5d28ba30b8e2cbc0f2936d17de368a30dc06d06ca35f46a587210e3648c420185ed040a32aa202cd4b080a01b4390871f0b6a0dd42db81a106560c9c68181c707420d3c692440580da1c8438f85b70e3610142f681e5040a0664190832b03b6352c5d58d4b2606343c2018c9a880b0c8419581db00da1c8438f85b7080a186c5e6916916ad186e2028b3d1a9601b4390871f0b6a0dd45ec920b06420cac0ed81810b6e06842ba8d8118d6345465683ff030e4c0c3c1878503321cec879801f03a6075404d87a3042e0b4c0fd939307e232443d28b95173e2e6c44a864d2319101603687210e3e352c190832b03b616dc0d0871d0c3634545d18ba5030e171c202461b80da1c7c39085b703421b1c3ea87850c36061c687461b80da1c8438f85b506ea0da230ccb2f0b8e2eea2e5cc9d0ee9172602292f28b7b18442bd406d8afa1c8438d85e700d9167e27b829722e1132e38e8b9f182e1a845ed43b790761f8a1c1c32b064e0c8418c83d907a632021a7c3d316e501b6195832103b601b21a3c3f10f460fb219ec32b0632083c5ab41d1801a4bc2036c06d068e344419e81a1030e1e148a190f300da363c2be871d0e364db40e892e3051a2fa43658d94868f0cf40d0806d0aea0d1c2c6858b07da0e0c190832b03b61c7c38e8dab1a2a35bc1e98b9d069e2e6a1c1c34706420cac0ed857500da16341f6838307a60eda202c3b9224e1e221dbcb9f0e4249d45cc4383868e163469d437d8eb20e1a1a7c6230c42318a1a3c3470b1e0df468a834f1add0df61c185f306f90e0e1a3858f1a260d3c6b6437d867a0cac19383470aea01b42c783ed1582073c39083210632078c1be83d307b2320400692f1041e2cd45a9434f868e15d4036858f07da0f4c38f871d069e190411b8d5b173e0cf40d0857d0e3606243c487852286449c41385cd0be6174c97183b709c64dfc3648da8869f0cf40d08457069e345457b9100869f0d1c2c78ac108ae0f4c2ba806d07da0d3c1bec72117310d3e2ba806d068e163c1f683d3173e174c88a910086970f545e343479aaa0d2c68b833d068e4f0c6ad81a10afa1c7438d834b1b661b2436584e3051a4e8495c434b8f02356a1a3c3471a2a345c3c08d12868f4b8c8a1930b067b01b4390871f1ab617241a785f3068e0cf42de8d131b160f4c6b6858f1b4a4ee4419916319990cf61a783471ab60d2c5dc85d50be6172419e83d306fa35b42c78da5277243a21bec58d15990cf61ba834f1ab60d2c2f9833d0b9201b438f871d1a22362c2c6858b1ace36445d3857b10661f348b183410316189461043479ab60d3c2f985c900da1c8438f83471b1616342c585bd1ace36441ba833f174e1f1a1a3c34b067a1c741be8c0b00da15d41a383ec86fb0d2c19e871f0e3a3084390871f0b7a0d2c19e871d17f2356c1a785f31886))) (q (ReplayFast.packedGroup 6 0x13e0b98177009d310e1408c4189b2042a61fcc3f18ce06a462c4c3f834e06d46944c3783ee1772619c70b0f1e1c3a618c4b90a761592617c0c323c60312616c06f24c130ae11580c6985311d418c4c2786e62cb41b84c2584ba2d1a610c2c10481307e16491ce983b003c1ac4beb87b22faa2d0c381036a4c4c2d08c1b90421e0a60cc38f06dd305e0ee8966982b00048f94c138aa21c2a607c50d08a930362be863d05061912605c3e9078530262e19258980f17041e44c05a1de4ab48e34c0183b601da5ffc7010bcd2ff60bf817901252fee36a860d08ce2fe611d862a9683069c5a0937097ef45dc0c34bf586f6069c5b94bf182f205f490f4bef8cfe18fa5f6c6d50c1a2c925f5d12907752fa63b08c2697cf1514171815897cb0adc3704be18b162f7e33f85ba97bb15ac0a24bc5a226450c1a080e1031121b62a3886c872f01140ae8bc483c30e5c1b841dd83ba0c740f04bdb807a00dc267843106312f6610f84270bf12f4e17985510bc61c3a5e7c27509921eae08087ab01512f3626784b2979701fc16f815a978f0f341e8880e978709d433c4bbf89aa13341b746e9858a1ba25dec047078917b61b985eb0bda16fc36c4bbb969e0dc25dcc60906e12ede5a78607176710cc01d4bb18b820f125d7c257033d2e7e5cf8bab9756102420690709757420c201907697530bdc2a8816c974f10a41fa4ba584f606725cfcf071dfe10047804b9b8a921b143854b9585e21c2a5c1c5e7170317bc5bfc22723912cb62a38b2c96af17cc2e64b5587aa0cfa5a9c54f267d2d3e2178606968f08140cf4b45a0ea0dec8334b3f896203c259ec02f02152cee335866f09a21a6259cc37b067d2cde14280ec95972b2c2d14b358a161152598c1c103352cb6267832a965710241de4b29857a049c0a54b1d8aa217ba58dc09b01292bde11482bb05512b462338340959f0a840964acd8f064dc2565c7d710712b06217860093e31c043344861a1f21cec871836b0042065424080f5049a03c240cc3d30771205687190f906d619440ca47f9858e052a3e2c0470b860f1a3e1c66520111e6626886968f1f16fc91b47218952114238fc2870f891c7606e88248e370b4413187ba8deb09bc31186788db3153417886670e151b1e16486ea8b3b137c144810a8aff08cc0634579899e13740784575801a49822b8c10b1aa611fa2b5c76b01fd13b626f869887f30b142c485bf0dd50e0e1ce85ba869b16042db43478a16114a129c07900e608ac06241bf837e094c0ce402d805a4ce219ec02d26650cbe01684ec865b00b481d429d805a0a72195c02d24c90c9e0168814864300b48e94319805a15e2154c02d065d0a9e14b8f3e84930a9c18882a8848f092418d824680db195c2ef402d805a01b42e192be85f74b1c1b442a587960f12108c2110bbd06463e6886080db3584016833500da1c7438d832b06420c6415081910b12076c4b089790d4225da0c8c191005a17046ad41e3a71a17e20c8cd61054a1b545dc86f10e3e1c6c6af866b05f617cc2ea8d5500da1c8438f85b703420c8412681e3065620cc8b681911a4606643c742fb9ac21b540f193c8854b0c84036871f0e3a0c9c89e8d5c83c73584940910b25b500b61528d6100da45040f1832d005a0bec2538af6865b15d41f8801107d90bee0f182fb002215c423c8d4b00da44e45e98c33159a1c7c38e8c11181e47e45e542fb86560c840ef81e305f61bd438f8b9b2522352c390834713e22b2c6d642fb805a352c036832b064e0c8418c83d90706322c615920f16561e641fc8c8f0afe0bec58d834d1639078e0168d4b0e3a1c6c19583210632078c1968585000e1fe40ed921d0d961f0c14f80790a1e2b3c4b383d906790cb60f1802d0666352c2b5832b064e0c8418c800b065a00fc02281df0b3a0f6456886d90a2a322c27986c68b3b00b48f4802d0666002c196804515960cac190803f03be078c9488d4b0e4215ac28a86c719ee0d1e1ed8b98865b2b2c196433d9a9601ec64a432d868e0cac18c820f005a352c19091db065a077c19e83d916aa32440fb8c70868f00b42b591e906321c7438d83210a2a0a7c36641e3805a15d41f68c2b07e20cac1938acb03c60d1c560803f03022cc43fc81c90f8601c462b893883c700b42ba83ed1856352c1958319041e16741b98cad195612c45de85f3196227c40f1459d805a15d41f68c2b1a9601b41958319041e20641b883731b460d14258859d00f636b2590c54505c64752587c2e30df90f6e2e983da8f3330ac3cc4af7805a15c41b78451069a11fa55ad28510421d3236ed1a90df919d6287812e867b0cac19081df0632083c33a833d195919d62ba83f11a9619d436e4a8d96ee2acc0878ad893e3192403d486d889a14523fcc71d0e36161436447c38e3a1c6c19083190b0a1b2c093829e8f03020403f8b2e8eeb1614364812b0d951d6605680388e5b171c55a43478aea0d1a393c14323721c46398876e8deb487401646db89e244ea363c7210e3a2e5c5d785c717590a966a586db07a615d401682a518560fb438e832b0642076c3638b9c8db70a940168c2b1a751b1e152871f00da0cac0168d4b07a61b54363857518560fb45cf869f0d361c7419081db172e18f45f883728d8f01b4390871f0b6a0dd42db81a116e6345a30dc275099219ec2e5c5f90997) (q (ReplayFast.packedGroup 6 0x5561e583c281f7010c0238c75013a3262050c3cb02fe05ec18f8329076618e204fc11502f205ec098805d0aee027c0508ce907e21e040258c99007e1e0464c817f02f203ec1dd87eb0e562a840e940fb82aa1e0429c80fb0b99055641f8841224e1cac1dc83f903a503ee8dc874f24460552050c329063e076c04f817902f604c408a805d0aee03ec1fa869f01420d243e28c9901022de23e2c9610e4f0cd4919434982fa29fc007834918a61b3600c8b748d3f05f4545869f0d9a003c1a48c5300322e22366c04712e20cd4005469f993202045d040fb82fe05e40bd92270086337466a8cb50126326403f81d30f421e6c3e691430686034606d818a8143017429c82d5076605e40bd8131022a028464c81590eee204c06880fb22f6074a07dc04702fe05e455040d18a421a9c27e40a1822a05e40bd813100ba01fc0e9879b1076173c35380a10b8633fa050c17902f604c44158cfe813f04540bc817b0262017461e816f063e0ca40be869f18ea077c5598a83172e2ddc291853905aa0abc0688ce90d9a1a6c3e284fd1932205c409809f01421dcc97a87c101f60502366c31f0dd633fc3538b9c81a31e040ac8777231603440a0469f82fe05ec18f8329180117d61388be88bb7162c33f85b487b7162c33f85b6861f09b442b409783524d9a02ec11502f205ec098805d012e0c3c1ed85db0bea0cd434f86b9063e1bb436685730e020c9434b872719e205fc0bc831f065233540ed8a4115be16542cb863118ea013461d8b7319b91c9e0bc831f06522c7a366c31f02f20ca458f8c608d3f0c7c3768179065233d42f98cf1163e318a2fac5db07b60c3c0bc817b026204542fa8c4d0e4d17d618f832903b60c7c37686b902fe05e40bd8577121a17d403b4639980231322edc05d0bb60abc187809702f205ec09881150c7233d436785c319d21a7c2e386cd19322a64393c179063e15dc19483f103be2b62366c40903ee2cba34fc17f02f20c7c1948b0b148a2b8429181df00961c9c2048b068c9309d426491e08c7318e4187463180860f222facc3b07d90f6e1878097022a05e40bd813125de1b4467a85c30bea2bfc2ea83db15cd17d60bc817b0262045404b830f25de1b442e186cd0d36017434f85f502f20c7c19481db15c517d62918cf50be617dc2fa831f0dda30f40bc816f02fa0b5c29b85d521d20f6c5398c7315ca18c457586490c3d0f6e67a8ce906520c5c1078bfd007e31341ed469f99ea05e458685d316050c3e0bc817b0262045467f830f063e0ca42ed86a703b62b6a2edc179063e0ca40ed8ad4861f05e40bd8131022a33fc18f86eb012e017461e8b0b15fa148c35682af0d5e2c5c2ed829502f205fc522821f02de0c3c3b88143009a2c922edc17d02f229dc499893504ce09d457a8c6d16290fe60f2817f02f2210a04bc11502f205ec098817f063e15dc19480970dd633fc1fc86050bb62c2c57e8a450d5a2c5c635891310862bb22edc3290aee05e418f80970dd604540bd813119fe0fe48e486050daa33e44378af91236246434f85db15fd21be0bc86a70d4224ac4948b0d0bb7178491b43f995f62c243538b10812f025c02e811502f205ec098831f02fa176c437891314ea24b44978b1107f21bb2489c1790aee0ca48e489231242318458345db812e05e42bb83290c0a2c1204bc05d022a05e40bd81310aee0ca418b8aa5012e4bbc368860519ea170c5848b130bb233a457483b5041e2a74580409782fe05e42bb83290bb618148e48c6b012e32644898a4501062bb2489c17f02f20c7c37689130106227c4508c609227244c488878e8bb705fc0bc8a430bb62ba4421c0971901176e18f817916221bb4497892d02fa29d437781e50bb633d41fcc3f915e6037465a45db8bb630d44214aa5822a05e40bd81310aee0ca4369886f0c0a33d458486cf0b8633a41da84091602326454ec3f1153300fc5fe486f8da618e202ec11502f205ec098817f0aee0ca44748a99154a23ac51d805d154e18148e48c6115561a9c67f86cd18d6321a02ec17902f62a9454c8131022a15dc5bd8cf510de2aac35385c719fe2a7454986cf0b8633a41f8805d191210245fe8c98991305e40bd8a9e95430794048486f82f205ec098811516f633d42f98cf102fe28ec213821f11d605f45318aa5153223a461e816f063e1bac3768c630d362ab416b85370baa43a46398a970c6218ec5548aa1099219244374c73855a09b43dc4b7b82f605e408a813116f631cc5554c87952a025c54f8c8181063262639c31f0dd616fc376817b02f223ac0be8a6311d20fe49398a971542038465a4b7b82f205ec5528a990262045436986a719fe18e62df86ce87f318e41fc4115822a047c5bd411596f605e40bd8c73022a2a6263dc8730cf931ce08d8b7a961f15145874c71a65a19f2630c31f0dd61e3c3764b7b98c20c7c19481db16f530ce619869498df18c43764c6d8ae615b419283170cc61a5c619900898d715dc1948c678bc61812630c11318c12fa600b821b17d2040a632c31f0652076a631c6b9246d31860bc817b02322a923d4d2f70f52093a62cc80f1012123a30fc71704ea132430f867a98af16bc8e44c4f8e621d6a626cce907b231d2624c0c9019a3d32623cc471ea6117c8024c4788ba11847a44a9b82e605dc0b88a3b00622a6a622c37926c9) (ReplayFast.packedGroup 6 0x2ba26ccc00d015a00ea6cbc507079136560218afc977308c45dc4d9384520b240ef4d9185760a7a6c7c3350302170c91b4d8b8382067251ec047147935be0c087269ac335846b74d89a38e4acc1b44d6fa1f2438c1b48d6f03250f1e2e183c6990f170c6434d878ce216ea12cc2590406067a6c2c67f0786176c2dd8d83885635f2359c7130e2a1aca6c0c5bb1afb08c43024d7b8b8216226bbc67f0c7935d62e086049ae706a49224bdf83422f7a6b7c1a1260d35b60f78f289ad709e412f4d6785ee1c3a6b2c03d007208bc0e44d618be217726afc4790c8935760fb81d69533201c249459f83e2167a151c317063e0a8c54c4d5b9fba184c68d4d5584560b025bccb79030d353e23c8a7e947b0dc451e837298eb08dc63a4d4b8ce24c9a6a1c613213d219e4178867014134ee8c68d3382b62ef639a889894ff19fc3214a3d947a29fc5de4d318cfe19a2695c4790c8534a6786860d1e11349e175870e8bdb08142f68b469a4b191431e82830f312bf62e08afc9a47170c2c44d1d9eea18447b94d1b9fa618447ea4d199ff618447fe4d17a122182c8474d159e1618447864d13a05e18448164d119f6e343e3088fb89a1b427c30890a09a07184c8434cff896219b239bc73710e929861f08a60938719ec4e1838699f345fc2e64cf799da4b325b8cb71103133d683c858b20e9306e60d874c99e71dcc4024cf18f1233b63e6932099d70c540ed4ce9881244ca1e3c511078d339628a86ce99c30f8409c8c9d0685337630a907c99b72e3c1a14cd58c2601ea5fbc1a903e22fda669c373040a2d1c984939300660dc2667c2090bd533361768208881f4d642074ccb8c062b0411982310075331e1ec910921f60eea65fc27d0d3132d6201911b180532ce2c5908e9963294c5c085fd0c1132be3f88410995b1bb43654cab8a763162654c80108d532963a28788993b4df40294c9b87c2014a64ccc0b0b1e3fb25fbcbf72781323e64792e295db207c5764c9788be11747c54c95845a4722649c45f08ba39b242dd0d9036e1cbc42d4c9187c249f2600c4571801323e889927c991708ec95d4c8984761c8a643c5110791320613b824098d30dec6344c758da62e5a639c1f7081a4ad23a5c74b011131b60cf8279033531ae24e89f098d331a459c4c6386f2381a630c19b033e09e40e74c539fea06b47ef4c4d83524ef261ec61320d930c61bd8368985b0e040da8b72984f00e485e803694c315ec87792e30f9a209c8a18a61067d2de65bc85cc982718547864c0b8c1e3fe2568c37b15a12a863808aa0971f2e3c3e54c0186f6481a437c5dd10de4f025ffc2250551298653085cc970315f43808b8114a52ff6266847897d30f2c9534be5845a08cc03a4bc98a8e145a5e1c071266201e2160c2c103b52e763e3892297370974981419183222fea121c2b904852e5e0c58b7b8b9e2de64138784962f0e8c01d4af187da01e2577c2e505512af61f383188ff31fe403a4a9785ca2c5a1a4cabd06922a5c08b8af0869304741a44abd957a2f240888aee96ef0af40a54b7586f64d725a4c3d31f892c861288b3703392c5e173819e962b01040994b138ade11fa588c7010d912c367678ed308023b32585c073058e01d2584c25d03392b6e56d8f08960f1f3c1a14b0585ea1c32581c4a90cd92c06380866a95ff1f1c9764afd8792309c1e24afb84ba1c048c9819d0cd612742d582870d312be63808c0895eb0a5c86f4af386f60d02576c6710c512bae2a485e695d3010c573c3e707892b9624c845095c707940c94adf86f6482256dc23b1d852b5628583c8957f12c41b7443f887e44ea3c3c8310f0d2aae1e992a6954b0de49cd4aa18afa179c2d2866a953b032c7614a998a2e017253fcb2d079129de113820881f705d407d465f82ea197a324c1750c9117d60bb85f48ae313642b84a7582e22c82197c041065d098e16882628c3f05d430f4a73883230c238dc2ad0e350cf602e833c90bf1c5c42f485d82ea21723ddc2190f751c76136871c870716341c14759801a1d6252ec417231d1a7e264869e839b14bc5f241cb839a0c8c0e54a538b7e2ffa527c4c9178529160218c0a907b0cdc41e4a43858e30b251ec04717f924d617b8c128e3f136c38f44ed851213b23e1c4d10f8515fe219857e925f0bac5cd492b89ba4c9240ac8150b45248e1c0834092270ccc5f140a18c220282437d2ad0f21210e12e819e905713142ca867a8fa7088410447c5843217e2131c2ad04c61d6a3ddc5d70bf11e9e78d8f3108023c8a0ccc22305da0664104478186460c7412046f38a921c3234fc2750cf5197e2648275169118e60cc820a87f31eec3d3823e8693043c55f43298efa055a192c4a908a909162528454822b21342ef40fb89924dca050c6f10cbd027e239845280bb0c7c19481db0142012c04f811502f601740bf8a4b14ae28f416a85390a460abc37940a1813e04540bc817b026205fc18f85770652077c05083f1189a293a050c17902f604c408a809f06520c7c0ef817f1496295c050869b147a0abc291805d0a7205f451c83250766170c27e88170ee6050406e80df1492294c75f8244814305fc18f86eb19fe1a9c52e409f822a05e40bd813100ba05fc0be809f014233a40aa80010086011c07d8c751932314c1f0807f010200e466e81d306ea2ed43ce87d319c9))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c02e817902f60c7c18b829f152a04ba151c4e302f205f42b982a31a8e2a6c5388ca1153e03ba151c50d0a220a8a54fc48117e232d469f4a9b9a9a032c65d4a71808a29c254ac31f062e012414f435386a6114a549c18126a92a060d381928adb06b455a42a3854605e40bd831f062e2a04150804902590a8e2b682a2950711cc390472d8e5a2ada528c3d903de2cba523c3d917d929060bf817914a22a0c5208085148d2a0e0bc817b010201345494a5194a201345414a5182fe2942548c045025d2a2e0fb8b92951310240fb928c950b4d0c8728e64950705e40bd8ab900fe2a7a540c56d063e0c5c150851300b929c60bc817b063e0c5c33a8ace94df2f040e94a6d838e16e2535c1ef168529a612e84b28f174794233878a94cf10341b64a65825e0a7a2b9ccbb0192335a197c5730ada05e418f8577062e0174197829e94c707c45a04a3b83e210045974a3982fe05f46134a378b1a16ea51ac379241123ae0238098919b0674111819e918f06e40fe819a9187134c26c8450911b08bc06348539dde3bd42008eec8feb0a5c7c847b782da0c440a545638082010c28c456186260c44120455b85de03c2209c5410e26087c2e991ae86fb19b4385430b8d7a24d2183c53d0d421bec44686e085fb11e49c0847a82df131400d859b06fa02a2090c3352419016e1da851f0f82015e40984fc80ab015c072805b00aa05cc0bb81711476402447588e902420234005412986c60e1a090c17300aa05c402b8177147600bc548805b016a02cc54d85630ac20c2c183855b002a2a540908aa702521fd417e841302de2a7a209c07d070e1f8439781b703e2104c54f479786c6104a094c17102e6015400a8057153605dc51d802f1522158c2b08307236e1f6c54f81290f2e2ab432386631552166c33d42fd8b264722094c7db236e01540b98171152a015c0bb8a3b005e2a4402d8a9b00fa09ec2b18561060e0bf42ad80150bb21e5c323918d112a1fdc2098363154604a4332867b15511e5e0b783870b26166c55484df26ad04860b98171152a158c2b0830b060e166409081b703e217e43db8a9e824316643cb88530f762a7a02dc05700aa05cc0bb8171002a016c0908a3b153600bc5e28a91154e2a7c2cc817702e205cc51d85630ac2230c55682f10f6e1eec86c8a950ba2089410748c38b3205c40b985630ac20c2c2e985f90f6f21643db838702df0d8c0b748a18ac60c2c17e855b0aeb174c2fc938d0df9016e02d817302e2015402b80e502df03a455141298b26166c55486650f31016e240805b00ae01540b9817102422a6c54f836300aa05c40b988e911d64b4c662412181ca015a02dc05700aa0dbc1ba80e51535015e02a805b02e605d40b88a6301d629b409082ef118205dc51a88c3001629941158057018648f42b4842d14d60dbc533816d14d20d8c02481291af20ed4537412182e605d400681dd14c9016e0b9817500aa23040bb8a3502e2298c461808b14d603ac0ae800b14da009c533836f06c6331202ac055118e05bc02d815d119a231c0b7805b02ea022c93188c480ab231c0b7805500b60bbc0ba817701d615d418e8a39018615a40b68121024a030c91e842d07860dbc450457580b6231c0b7805502ea05340908575118923360ba81771471231e02a81dc82df039402d405580b603940b7805500ca00340ba88c591962334005416f801a016c177817502de05dc6688a38914305d45458a8515122a0c54083b506c635e202dc175114205c451b805b0082003446388c5001528de0b88175114228dc5388add858e076251bc17702e205d44508a37045629c256cc2ed17fd243e21683ee914322849978d710046228402d817124c20c74163890f15c201140618bc5085a2b742e38ad89b3710b41fa4d71914205dc0b89261058e29026b4c43909f5228602d88a1008200346cd48a180b605dc0b88065113e2284969405b9ad235c4011805b029201546cd491b9232246c0054d9b82e2243e486890f001535c602d817102ee290202dc17702e20b1c6b8889f11420534006805b001535a60ba817702e228dc6b48d71858e01940a64d6982e205d45384ce3857a0a7a668c03704f240e2664c42d00ce0fc25e2c4331789331666280c919c533066608d691992119c6cd4cc199a233042308d7099a3117422f8cd0a0770b0c1205039858e0aa4114822b006d40ce1619260a01305d40b9817702e2298c0118a3aa00b0b7c0ac4aef84ee2bba67cccf903a53d6e2c683990b713d5e2a483189cfb39f4819903908c23d5a73ed0051cfa3d6a802c46708be412a7c5c2ad1f153f1621986069f1709ac97b4bc58466030a39cc739034e2f140104f2985da089c1544f23821603b2769c9f12322464c13e858d0d312c462df8b109d9f13342a383189d9b18f416282409b5336a41ae4eb589a21a046d84e6d87aa0eea6dac5bb1b6716d411891c49b631a3c26f80f101de36be177825e990318fc33682c3190136b612482a105d204ba6d5c54d0da136a61af8b2d08a5369e2c0827f050616ea6d2c99b133e0d8c4d14da386ba368626683189ac716046b14d9f825a152c0994d9d8302002a52fc37b14bd29d63898a749a470cd46914ad58b862b525f7c58b17dd35de2c58d7697e706045f947bb88361eea5dac00f17690f1e02483c6990f01246434ae98b82) (q (ReplayFast.packedGroup 6 0x6048a2514ba29625148b0cb4522bb388471183791c512d165a2915786fe0e0483051559bfa3fbc1bf8ff4a297452400e8962a29306046fe91459c1a06a4714514188620ebc81c83189c8b000c2c08e44a25f250400e89b0a1bf437c18c46838d061a3c13e8289225e0dc407680f1227f153c259513d92d60d8c4b7513991ee23fc1b188faa26b038406e88fca25f4454346868f0302001c2c28323062610c418c80c5075e0dcc2a7854d01322e0c10551299192063c467511585120a1c347827d2229448e2568372a22b000c01e80370862443e18c90fb81e2437e2a780eca183060413c90dea16f08c40c084d3050a0c642fd81c89ad706046b54bbd82ae2ef437d4fc78e32087497b4f398a7e151450e4ed58c4a09bc33c4a8181e603bc17292fc82d705ac0b48a8102d6001c85e80989503001c0b5854f0132079404982250a9a151c2c28ed50da21b2414682e7057e075c8e6879d21c644342a780ed020a3fec5408e2e9dab153c2a380071daa06f6003824905ce06f276ac135216d05ae0c080070b0a3b540b585470a9e153479c820d0bce089c10482e70da204d48608d37095a3f1a860c4ad218142de8538d371f6d3ce60b58ed51e7212b478f4f398b0a05ac2a685ef1daa07bc4c28409095a42fa0b5ced50b0a0dcc78f81ef02d6261420490bf0bde1c142a490c108aa263427890b69dab443c0b58181041a001c2c284810a8e153c2a685e7044e082417386d1026a3b542018cb51242281c4e486ad023a3f7276acf391a6e3b520b5c181041a161487d855102d6444653b85e6a21f443c0f78f0aa21f16144c2840308023cdc2f787050a9a152479c8455131a13c4796510b87220c62881c7810302158410550fb8302161407790bd01e617bc870c27b21bf0bc412f50dd8446082270ac4d51c2942f60c080ef25fe03ca825c4510a8e114a81cc49f06e540560c080150032005c4cd893f201316cc0e55001a2e6062a7abc1cb127d3d3607180e111812b9e003858515cd34fe69f895a9e9328bc508862513553b362c0824705023b32088c003000e273c088891a9e531604214842b0b6936ce0c081cb0b0213741428db29d9f06047a28f491bca3d3c1c081ad128939961d58dad1d9e37fc70083791cc93b3e0c08dad035a3f841c08e6593ca165c4f14dad92a2254c2ca89449b5308a48e24da394060d8c4f2455b8ab605b26d0c2bf0541365625489349af34c5c7f94d718fea3ff2623cc47200240542338f4c9ab748040a04d55847639826a6c3d9182d34de27b8d369a8f032c8474d3f92da038c4774d37852e273a68dc3e11d31341e1428003000e01e40398229005e4712680cf6d0476425a66bc2c919a308b40ed4cc58006001c15d81dd00e608ac0ed4cb7882e0ed42084ca984760a5c4cc4c559356038c5084c3f830208841054bad83de069c49d4ba1a40207325c5c00717152e3615c824097170ae46d64b899d4a0a5c7384b8793aa274c31089ca96fb23f419d88f8964701344b34b158a6610e425b8ca9101d296e29a841700b52966001800700e6355403c4a578d360a82526c2e91f0921de2c9818100aa30fc68081ad18a91b3613985970cf50c2625a856f02ea120418480dd01be2d9c5ad8b6316d214cc08b84d70e3215945b587730ece09d40a1804b149a0402184c4b50ade0c2400a86cd175a295c38c80c70096221429d8ba08d9b005425a856f02ea14cc52c88770aca012c3b980c723661b345254a59802a15bc38c8b7d1716045c00e80191646296465b8b1511190c2625a817514b614cc5c385650e320c245be811714592e1e3b987672366040c1368b5a94b712d40ba8b6717122eb4136871902061d9c5398ba094ab087c0544a4d802a031c52a8a4d14ae148c2998a5b10be03745ae80191491296e5c6801914b5295e5c4801914ad29365c38b8b084e29325c3c0190846296252acb870032295265dc7cf22c61f2c652d0f324a932860048007232129c607780f309b229c263fc15d01dd06f609782bd054106e60dc81bd05513196165814a98bf37f4615ce2d047637a2614c47300b9309e6ad86151a352ffe278913297e3170c51e405d80ba11425edc42f14a5017602e8da895b3017456c4bc180ba368a5dac05d1b412e4e02e8f28965b01747ab4afd80ba3b3a577c05d15dd2bde02e9038957b017455e4ae180ba3652567c05d15f92ae602e8c28956f01745ed4ab580ba2cb2556c05d15ed00b602e802c865b0174196429d80ba0a72195c05d06550c9e02e83268633017418c42a980ba0aa2554c63309ae13b434c825501e12a9e12e819d0cda16ac143863309ae1a62551c047180d2a7e0348c2a953701140b291ac952b057494a8a9181de29c613d810a9483091c4cc4a39994a4ca2315c3310b1e2f8a2bbc4a51f7d15ce0078726865f449c892431f808e2ec218bc6a10c550a8e0f7895882ff0a3443d417d8f4220fc0ea85cf0d4a15ea0bdc78926e105e60d3818880bb0a8c02e832f18fd0176151805d063e0c5c0be829f02f205ec548417d994205f42b982a300ba0a3462f81d50f421d14995417d8ae615dc632817f02f205f4076800f176a03bc01b84810332328469f8a41223915ce2b98d468aef15dc2b9804b07de3194151805d02fe05e40bd831f062e0a7c6a38d371a0e328409791eb07aa000451c8c5e8ae7) (ReplayFast.packedGroup 6 0x55c3bb918b0e6a488c2b7841505962abc0b982ab0a5a050c0268a49086610c45b48b5d16c21c6453987bf16ca13142638b6b14fa18bc8f9920d895211ea66fc10f022e2b4c5b3854b02d9219615587772316050c025873505920b14071895d08ae2a1c1658d3f06360c74906810b0062008c5ae84bf2422159438c8b6908662f148f38cdf10ca0fd2908c2c9058a0c7420a841f08462d7c5b4920f9d1e0e541fa520d89be13742698b6b16ba2d9438b8a7316c1482e5ad82d5021e055a66fca8701c62d7c3bb92232316050c02580c7006230745ae841f067612fc66f87be950f2a1c53e80df16c52a1e07180dd150d480e03f821701513b562608ed4a3f305c420e808123f1480621c853318b147e62a192288ce3017c338810b0ade498418e80c68ce30c6c9304641846e19c422b86250c820cec0718f7a982b30548f341d1801a00fc0e882c700e547ce26f82890d2947c632b86fa8f2f14ec3cb51ed82ea132441151eb86c6124a8f1c66126b530ce33084d10a9a30ca52ac42714a9219622b8375001e1c9c4324c3398661e628f0c69523ab128422a51d38c2a1b6a8e7c61517fd46fe1ec85f316f145ee0668faca1bf48e480ac6a703a9306e0da8c1b26253d1620081f122e1342e3098bd51a15358e0cb90e503a534260648f469a0b195c4c5468da2821a3444d4997a05206a484a47098b0a1c242f348d3843a25ca462c9851402175450347ab8b0a001c1e48691973e27fa343c003000e23120d5c1ab21bd1a0e25583728c330ab415a89d4850f225c3be8be68507178c1054263a44a056a0d5c26305060a2414381ab11a2405400e88a90862266a143c289050e08f42b782630d06000c2c080070b0a0a0c8bd899f0c320dc44cd8687086610b44d385b9078a0d6c4ce85991c6a38e471f833b1b4a0ed44d093af13491a1e1448283050e08f48bd88d10c32266c263827d132e1054131826111521a1c10d90db00fa1eaa30cc28905060a1c11e917b04fa265c2b7841504c61a0c0c0858506460c4c218842f1152269c10d8687041618642f385930d22198407846879152267c0c0800712f602540c780831ba518660c083230626436c105807d0ba2186211ec003006e10c401e41ab882a098c341828704fa0a2413088d31ac617448df81e5239e10bc7a285930d0e474c0d381ab047a3fec7fc860b21e908f616882ad1a0a34248c4823d01a623828e9c181205640b430590e89e8b3d1413151cf9ac60a1c1318181172247362c085fb0b7146fe6b1826303021ea45c84d6384c606046b18b90a35f00748a089810866175c4f151a791b200744ed515d919e005c453512fa09a06d47f34d6385120a1c131832306260604105827d11a6358c0038585225e0dd42188429072202541e2915d173e314a8aec181002e236489488cea25f16040c080070b0a16e41b884330856450404a83c511b2233c44d91298106214a469c8d3225e005c21888aa9ac744a40c7801d002e260421888a68f5316142fd85ea8d1316142fd85e684c71a0c0018181050e0a0c13e828906460c4c49f87a90d124574348894921be15a40788263156e082c387893b12ae176471546898d120a1c3418003000e0a2418d83131ac6469c01e8431063246bc38185490aa21b9c150894f121625544a1813524ad46be3448d630512000c14391a7007a10c418c827d095e19ba8d3c7a905060a1c49f917b8d06317a6b1c2870f520a0c49f868300060a2401b8c5e8f530a1c14488c902ea0a0c49f827d1282098418d83230626437c4a48d630c8e1a1c8bd8431085210bc451894712a2087c38c918f0cc2253425e91a712860b4415687a8a34f0a7c15086c5021a1a6c52d894ea31f254445189490302001c2c289570bce174c105893b012a020c783517b9192000c2c08371128a0064451842d06b62d126b1c2870512232486f915d050624fc13e86830b02060419183130d22098c1058d630b722514219917a9ac725240038585086210a41c88095078a2e7a131c593119205d44a0858506360c4c2e885fb0bd625446b190db01da1c64218815d11460a7c10f8bd91286215413150df851209f4078915d051209f486f515d851209f426880f0a22b00644a24f4f889a19127a2c1811721314e4ed843111612e4662981a7036a409a346c01b11a91a0e341868c8d1f3d140d68f4e8d1b0a2418d832303b6232a341c28706360c8c8c7868303b224e2341c287231e1a0c13e915d222a1a343478289172246bc4a34b918006001c18d832307962e428c7d18f22ba1a0c88a868d0d1e000c003827d05120c6c1918017234e2e448d7c429075e437c1b951a783b22292701c1a91c05463e88a868d050e0a0c8c749bb937e171c4dd519f92aa251c2e38950a31f452449f80d31bd145be2568318a2bb1a0c88a868d050e4574722916f22e600748bdc019114545ce6f480cb1c4d45761b88683222a1a34143917322aa228c00c915ca2ef38841bc8e229c2306a470783791c2138060d48de698c738046318dfea2e74454346828722df25148a09148a29725244a283631299450600b801d11591a0e88a868d0d1e0a1c144868322820dc4722914b11aa4554464516b8a9a1b228aad155168a45128a5c31b0646076c8a55169856604f28b2c4c3098e27728a5c2870d1a4454347868322820dc4722914aa28b))) (q (ReplayFast.packedGroup 6 0xaac2128349087229f4263830d15a6120e2a585510a9e2d9c5b78b6116ca1ab438982d70f6a29ca186c53105aa197c0ac877b24461cc43df830d015110e616582c9058a2abc15f8b5b01462d7418d8349084a14c40b9831d08722b4c905865f0ef63f743988b6b14aa02a45b4821b18ae2c6221cc5310a9615442a780e516ce2dbc5b28b590d5a1c4c16b84b9249647c21a4c5670653005400c810b14f9028e16582c9058a2abc15f8b5b06360aac1a48a4901460c6421084830282050c025804d16be0ca400a810b23be2a1a194c2ab058a0b2415f8b5b05962abc1a48a4901460c642108483028601345af84390a620c741948b6f0aa22b4c5b082d502b210743bd873114aa480c5b48c6716950ca615582c505920afc5ad82cb155e05cc1a48a4901460c642108483028601345af84390a621c4c3ef854b156a2b4c5b08b6517ce0ca420e877b24462dac3df8731096e12f452a8b6314fa2da431785ad09d91f7e15582c505920afc5ad82cb155e0d2452480a3063210842418143009a2d7c21c804b0a622d9c35687df09fa0ecc92e47df85920afc1628b5b05ae0c7440b87df17ae225c52a86fd16d21744302443980960c64298865f15a6152c2a8854f16ce2dbc5b282d70d5a10e440b87b58f6a0a6232fc08116c110e627d84fd08720ecc8d28b6289072d6c5578319084214c43b491a924462044241865f245a2b4a32fc5310a9615445b38b6f16c20b5c76b44838ed2204491191a90ee62d6c55784210a6205cc9138b65244a2b4c2a5855116ce2dbc5b0871305ae1ab437d841d09f6120c2b240a3858a0b241a48a4905962abc15f8b5b05560c7418884b509b613749078b6b14fa09d432f807d0146451c081804b009a1d8c5af873114aa2da48e4839d07e9197e1fe856b8ad605021fec10d19bd028e16282c909ba29f426d8b6b099e2d941658aaf241e0aac1fe80a310be140629d8b6087fb137453e84db16d609d490784b517b90d2616582c9058a2abc15f8b5b05560c74188921314fa0d2425a84db099e483c5b58b6504ea0ff400a80c7009605143b6876110490ff613a8717145a451c086810f0096337c56980c7011e00cc5a58b1905a6085432f4349858a0b249098a7d05962abc15f82ab063a0c641a4923d018e01f400a8033163209c428083fd150d14065ad8aaf084228b40a084bd0ed22d9491192268843043c08b8ad30a962d9a1fec2c9058a0c741a480c700662c6418c921314fa0c6c63d83fd08fe0d146a98b5f0d322dac38b84c9086e14c416582c9058a2abc0b982bf16b60c7437291c90d3614045b48b670842045c6f143fd858a0afc16582c9155e2d6c18d82ab063a0c44371862f07fa2daa63dc271063214c416482c5063a11e464283451aa6185c3178b5f23922dac5b487170b2e132421091ed18f50d2618c82c5059225744ad921314fa012c1a48015006602b458c827125a60b2416282ab05962abc15f8b5b0622337c0a187690eda488c3b0922f15a6153c5b284bd020148be29882c9057e0b145ad922d85aa055a1a4c2c505920b2c15f831b05560c74062803f00fa0c644ad8aaf12ba002c3d18063075248b45af854f0a8e127c913834908f21ddc8c5921ea45b0dcc1d452278a622d6c2a7854715a60d24912c2d502b1484e18d84dd2425487e0a18141009a2a1c52492138062042a907c4d509ba2a1a7eec2c9058a3f241948b609f930b2415f82c516b60b541658aaf021e0c442b4856f1f9214b42918b5f16ce0cac216842b16ba29245b48b610b2a02040ac877b10aa2f642e885d316de1aec3864fc9882a0b2415f82c516b60b2c557810f0e2e05cc432920b24461efc2628b5d0852484c5af48658e2e05cc5b184c11fb90ca616482bf058a2d6c16a82cb155e043c38b817305560c747e48b65065221943b4918b2352488c408815900fa020452480c5002a483c5b184c110921f0453e841900622d72907c2c9057e0b145ad82d505962abc0878afd176a2d9c2a68b6f1daf1ab437e840909f90ca616282c91f922d941658aaf0a520ca42668b6290cb0b1416482bf16b60b541658aaf021e1c5c0b982ab02823b5c5b184c1241621948fc8a489daf0b141648fc916ca0afc5ad82d505962abc087831b055613345da84a31dad3f2616482bf058a2d6c16a82cb155e043c38b817305560c7425d81570eee488c39a918b1f92050c53987bf00962d7420e841b082e29245b48b5f018e477c9074fc9858a0b241658aaf057e2d6c08782d502ae1de440484bb062214a42918b6316ce0ca42b384d516ba0d8c24986470c9a2dbc35d870a86530b2416282cb155e148c5b3831905920afc1628b5b05aa0b2c557810f0a8e15245b28b6f0c9a3f2437f8329112d3f2616482c5063a3f227eec7bf2446482a1fec3190a620ff4569810f05aa055c3bc880916c23f7421b84a316ca115425d848f165a19345b7521d8c9a1bea7eec3190a62055c3be88971dae148c5b38afd165a2d945b7864d0dfe3f262e885d30c0a2da276bc1570eee462c911871702e6050c23c8ed70f7e13142648b5d14fa0d140858b5f006201345244ed78832105c5ae834516bd0ff638b853102e605a40b0854b0aa2153c66f8b6716de2d845b2852305ae1ab425d864d1dae3f7437d9397112e3f241fe8822a43718bc34a521385920afc1628b5b05aa) (q (ReplayFast.packedGroup 6 0x2d6c4ae82ab06222d941828b6f0e1a0df42c485e516c22d2c29d82d304323f2407d8ad30693039453e430589761c64051841505960b241628aaf02e60afc5ad82d70c9a14f435c91d6826318bc372831b014615bc90d86470c5e1a6416482c512b60afc5ad895d0d361aec35f858916de4d542d482d708ee2d7421b844d16ca12e429e86fb11262024245836316c1028e16282c912b60b2c55782bf16b6257418d831d0146154c2ae85290a462d8c5b3813116de0b5c1828b6b09ae18bc90d86990c8e164c5b0834916d2174c8c6889510aa17e410e86e516321afc2d5858886930c3430291910dc90c1616482bf058a2d6c0988b6f05ae0b2c55780a30a462d9c2948b6315fa2d942968b5f0abe154c4ad895d05560c741888fdd0c9a2b4c2a5831909aa136453e830916d23a3c18285930d362c9c34f430984ea2d745b2864d16b60b5c2ca882b0c9221a410f8219235229245a5918d011e47f2182c6e524e62ae46ba83ec82630b2416282cb155e028c2918b670a5a2d7c2948b6312b6257418e83110a922cb435d84d509ae13643868b5d16d629f40818b691d1e178437f410386220b2416282cb155e148c5b385490d761c3438586470ba214a45b1855d12b625742ca861b04322d2c2f292730dc9028e098831905920b140818b6f01462d742108b69084604c41658aaf057e0aac18e8311060a134426f8b6514fa0c2435d870b0d021b92182c2c9058a16945b184b502062dbc24180a316ba10845b4842302620d241658aaf02e60c445b585950b4e208c3df887310b220442fa8b650c3e1c3438585d10c8e17e4182867a8c3f0b2c16482c5155e0afc5ad869b0d762d9c08b8d688beb0b2c16482c50bea2aba2d3c2c9058a028c5ae842116d22dac2ca85a509060b2c55785a716ca17d62698a871ed9169e16482c50a01169616482c502062dbc0518b5d08422da4211813106222ed426b85f509b22d945b586bb14fa165438586470a02187a081c2c9058a10845b4813101462d7418c810309ae2dac2ca865e820704c418c82c9058a028c5ae842116d2108c1a482cb155e0aac18e85a516d6165408145a5896a05cc26884df16ca29f4543853d101e22143b0804b01fa005400c80c71491120e2d282c9058a028c5ae842116d2108c098834905962abc0b982bf16b6169c5b5848316de0b5c18c84b50d1613443728b650d3614f441188970dfa1ae62e98b6089070c44241870e8b4f16942c982c9058a028c5ae842116d2108c098834905962abc0b9895b057e2d6c1558311098a040c5b785a70e1a1c3c5b386b90c8e045c18c93550fbe0fd402581430eda462c8db87c10d3e14cc53e84d316c91f7e5ad8b67022e0c44386869b098a05cc5af8a5b16c1040e098831905920b1432f82bf16b60b5c0518b5d098a10845b4842302620d241658aaf02e60aac18e87df16ca134c53e8a87020615045b0410384ea05cc40780fb110a1d8410f804b0206292400a80c68fbf14f43268823112e21cc37d86770d361ed630b86e48cbf0b2416280a316ba10845b4842302622ed418c8b6509b214f4326861f14f917d616482c501462d742108b69084604c41658aaf057e0aac18e8bb50cbd16962e8859305920b140518b5d08422da4211813106920b2c55782bf16b60aac18e831116c217d45b385a5176a0c6432fcb6509b20c2453e45f58632169c2f3857d0b7e16d434586e48b4f1aec38585db0dc916965b184bf084605cc08b85351046159442c877321b22f648d9814316322924543804b005e2232210c13106920b2416280a316ba0b2c557817312b60afc5ad895d063a10845b584c50bea2dbc2d285d10bc2178c5a58b610832169c8e485930cbe2d9437f8b670a6a21942b28ad30ee646cc0738a868dff1aec91b86e48cbf10641b1853b101e1efc3ed87f1070e1e5c00a807d01061bfa2d3c2c9058a028c5ae85f516de04c42d2842116d60d2418e8bb506322d9426c8a7d04ea472416582c9058a2abc0b9895b057e2d6c4ae82ab0bc2178c5a58b6105a629cc97a8589042a169c58c45f5863a0b2416286050ba247242c9813106320afc5ad82d701462d742108b6b098a0d241658aaf02e617d45b2853d0c9a197c8eb45f585920b1415f8b5b09a629f42fa864f16b203ac56985451fb91bfe1d68a488beb0b5c34f886923521bfc5b045a5863a1812210c31d0842472221cc76701fd1086098834905920b140518b5d12b625742d78b1908422dbc2d284390d160c622d2c13109071a1418c443985920afc1628b5b05ae0b2c557817306360aac9ad869523e62d9425a84d714fa2a1c29e8b63003a09c42fa88570206292402587610afe48444074421863a0c34188842106310d2616282c912b6257418e83110e321c4c38b8b6916de2dac18c830d06921086342870b0d7216221a4c31d23910c362d291c882630b1416482bf16b60b2c55784210a62028c5ae817305560c34524834915a60b5421c8899090604c42b2865f88322d82098c2c505920afc5ad82cb155e10845ae871316de15242a68b6102622d941b1836f19cd120e2b3853105920afc1628b5b063612fc26284b916c62dac5b2921b0a8e15343238b6716de1ab437d443985560c743b9873502864894025807d01850d26210817309050c3616282c9057e2d6c1658aaf0842028c5ae81730636) (ReplayFast.packedGroup 6 0xb14051804d149210c45ae80fb16c610b45af833b08662da438c831105560c6c15f8b5b05962abc18285290ad210540b980770aca203c3b98801028246cc234810d021e0ff45b3843715a6022c28a85170d7e0f1203bc2c9058a028c0268a4916c210c45ae843316d20b2c55780fb16c614a42b4841502e6256c15f8b5b12ba0c6c15583110a8214ec29a854316de2d945b38ad30d7630cc36c870d0e162dac5ac85d10c8e09a42ca82d110564624435821923162d2c0a0808f07f9013607d80a3058a0b244ad82cb155e0afc5ad895d06360aac188813100ee15640818b5d085210bc5af8b6116d2013492885410a7614d410f876f16de2d945b387310d7630cc8dc86d916d601f45ac826907fa0b4443c410386220aac18d82cb058a0b2415f8b5b014603ec0988077155e2d8c294810307fa05043b691b706122da45b080a30ad20b14164895b12ba0c6c18885410a7614d42a18b6f16ca2d9c56986bb186603ac3858b6b16b2191c134882a86130aac16582c9058a2abc07d8b630a520afc051813106222d6c08183fd02821db4400831b00ee0c142158b6116be150429a833b16de2d9c23686bb0f69040e18882ab06360b2c16282c9057e2d6c05180fb026201dc2ac8569082a2abc0b9895b12ba2d842a0853b0a6a2dbc5b28b670d7630cc36c870d16d62d642e8826905a2040c5b4842b0bc62d7c18f8b4b009a146410b810d10f1040e10f8595231101de557830516c614a42b78077021629f4081871918a22da400c842f16b9040e2b7841502e622142b2804d0ee62d7c0a0842907fa2d7403e8329269d01de5578b630a5210540b9801500ee2da438c881b0aca1cc43b98a550206050203bc09b16c62abc217842b16ba30745af807706760134731413181360c44155831b16b62abc1828b630a5215bc20a8173150e042c00a830916d210bc2158b5d183a2d845af807706760d240268c8302621592184ca87063615bc085801506220aac5ad830516c614a420a81730e320c240268b5f08522d745b083490f7e206c91188070fba482c56980e716ca0d8c1c2845f09190d2629d854309062d92184c21f0e322d8c294841502e604c405585650ea2462c0a1810f15a6039c2808b64860b2d8c294856f12b625742aa84bf0982130c25b8b5d16d629f45b28429086210bc6198b5f16c229245b48b6f05ae174c182921f021e120a182c7690ede46a442a918d17b2191c2c9869681f7028c16482c5063603ec5b4842f08562d7418284c5098e2dac53e862f0ae213b2182c2cb05920b1455780a301f62da42158b5f0a5a10cc524804d16c201dc2178b5d0ade10540b982bf16b60c6c1558311065204c43f783050fc20ce41c28a5d07c60d8c5b383ff16ca15942268c4b001e0bf2182c31105560b1416482bf16b60b2c55780a3082a03ec5b48433149210ac5af804d0a5a0c6c2b7842f16ba0ca40988b6102e62c4c23c862f16d61c5c2b28a730a6a2d942268b6682631dcc5eb8143014a040e03e83fc81f7028c2b7841505960b241628aaf02e60c6c38c80fb16ce148c081842d085229245ae8b610a6a04c45b284b906c6203c3ed8329070a0e1c19c8595162618bc5b5413185920b1407d8b670146040c5b0853508522d742168a49057e2d6c1658aaf022e148c38c856f0ad210540b98311060a2dac262859510461efc42c881117b217442e98b6f0e1a1a6c3718130860b028c2b7831b0c5e483490d410385920b1407d8b67020614d45b0410385920b145af82bf16b60b2c55780fb16ce045c2918719014610540b982ab060a2dac7e48ad3020629240268309028646ec5b2410386220b1416482bf16b60b2c55780a3082a15a42b7871901f62d9c0818b6f022e148c0b9895b12ba10c45ae8b61098a16541da88230f7e296c42c88110d361eec27c870d169610dc2f2927308f50c2638c8173009a050c8c587c101ce132453e430585920b140818b6f01f6028c4ad895d06360c443178c330ade115423d410385920afc1628b5b05962abc07d8b67022e148c051856f06360b5c356853702062dac317921b0c8e1bec4488813026313ec21b847a820714dc16482bf058a2d6c35682d705962abc2918719014610540b98fc915a6040c44b882323da12ec53e80e716c9040e37d864d0c9e0c245b240fb814615bc16582c9058a2abc15f8b5b02622dac07d869b0dc61aec5b782d702062d7c296830516ca113423d430981d62d62081c415085a10a45248b5d16c2087c2ca85410ae903ee37282c9058a028c2078b6108522d74216813116d61c642b78569057e0b2c18d82ab063a0c4431b83490a261464239844d07e62d9407d8563237a003429d812d021629f4081830916dd0d2631b82c9058a04c45b580a3081e10a45ae8595085a292410f8b610ad210541658aaf02e6256c15f8b5b12ba0aac188842116de0b5c2a085d31f924624569826904ea0d245ac440f85920b140988b6b014615a44ad82cb155e25741888b5f0a5a1b9431b80fb089a144c2108b6f081e15542648fc914fa120e0738ad2881f0ecc22682cb05920b145578b5f0a5a1c64051856f0ad210540b9848309660d845b085410ba6103a241c2c9057e0b145ad82d705962abc5af852d0e32028c20a81730c8e2d842a091d8884335ec38640fb85920b145b58719014615a420a895b057e)))) (q (q (ReplayFast.packedGroup 6 0x152c18c4a498a4e2922707c01d0e6737ac71a81a91c1d1a7e34f84c90e652a2e2068a8a9fc335dc92385da9d533aa42de4cff957e097458485b319fd3f762e1850b07812e563318b949f93011c5674f5d83ee2be242dc59910b53d3e16c83d9013a1f8c3a080508e4b07bc39293428c73088c17686389def4e8c87291528f2310349d681f90f224ab42ee4ec18d5a177a726c0c91ce136c60008c298b1e30a257dcafb232121360fb9369109a471a64bc1a7036a3d72637c1b51a013046449880909251d76403875c88730384136846b087220125adcb6d056a0ac45ad4ac9884a1f0251fc17702e628fa563c53d192d2b165648ac50a4e14a45634ac595922b142978c1095931494295852d15912dfe14d86ca92cb023c5a94005a62a0012349c62f08ed0016637800512ca0ccc1988693074e2dfc01d823323912dfe198833322c12596637833306621a4c1d391c9045a2592349c6931c9a4c546d88b7f033536c62688db08d27393426f84d10d2609f40784e4d8d023bda721ca7d18bd325e38991d698df03d45e5c2c518dd0ffe44887770dee24dc4ca8bcb117d028e0b880a2861b26b44cf89151b1225ea07ac30d19ae0ffc07a8c9709be232a64bc1ab0d2e0c6433086630aa203ca07ac1ab01ea325c34b83190cc643ea64bc4d10356060472680f509a22c7633180f087ff0c340c081ab14ae000c2c08ec107fe03d47a78b1d09ae136c340845106de0d7401e8fc91fba317c4d0899b188e384471a8c971c853f76001858106ba060400e8a7d13b93f2666b8938963b3d3c07a8585063247241138b1c9f1306048a08de49e9f3b0426886650632153c2574ed781ba037c4d044af81ea03b21ffc30d1d823b5c26f84ed063212bc1ff4ed7861a335c4654b3b835643ec59d86810631295e11881c887ff3b04337864703561a0412d91c9044e295c4d688d112f60394170891507fe267a52bd1c9044e335c4bc8cd712b24724119831d04260c642988cd705c23b5c072810b00aa3d3c52b890d1796229252bc71324461df47c588970df6295c4b04f4f846224e276bc3190b0a2c760778b1d0c013b060d581810f321a5c726cdb10d25386e2c28b830c0138066f58c6307020dec8054b4d842a2d326ffc215002e411a6f5cdff200606b47f04de59bd638046f24ded863a49826cec55b01dd244e6dc8dc71b7e06a41bc8dbb12263702051c41f0a4a028a63cc71318f129ee25f84c714f50a2626f82890d2d362617083fe9ad33fa470d81b5209d34ee66f912f1c31337e0d381a91c912cce5cf8b4517222cca647d0d51f121184866462d9c6e37b42338e4c861b0c3418e86ed191e18b48c88600861b323c18691910c0d32867b58f7108ba3d92647d1c9063a1baa36ec71305ae1b747c54c838d821baa63dc2e30df52e865d0814298cf2ad42a3801107d62f0262bc7e518a343e49b14c4b87ca0c62619c54b0131307630a92e2981f142c8764be7808e2b525efca7108a1127e24f83188ff31fe40394bdd8d823d3a5d7c78114592dbe2be864296d710c40494b6986ba176c2158ab896cf12bc18c4b658af6103494b43538b1e11cc1ab835306b92d869be83429003305440091f496bf140c8ea4b5d81e22d662ce866c9697162c5ef4b398b7e294c2f7822719992c9e1018bae9633151c28c4af9881a3622577c0ed093a042a569c337232101660e080589587152c28b4aaf8442076a553c54b267d2a1e847845f20d51c6e156871b0f5e0a6253ece7d034e311a524c6e123f611aa516c2b915dd12363df88070919257635d866891330e34252836e870b010c56a405983360cc41d0800f1aa600ec2168d9d011a01641c248858c1601ea43cc311063a0822432c3e10b9d217e22884970631209628683e907ca01242378319102e153c6074817826a204e0978801857a49823f7d36905f7103417d47e187c22ce2339c60b0ce64e523efc40907aa0ee23dac7010b7e294c5c185fd1d1d168e010885f0b451e5e1bf92e926251dce0d582550cd91d562548b3484af2ebc12b82f301d91d46991920516711cee1f092a68dff115422884e30d73115c88c465f86f619262f2857a8c6f100c87e45598f9a156230fc4a90e420f4c2fac45708aa138c88b45e58fae1f341b584811fc60d022d5c3d3191d169e1e98ac28b4b10041e98c5c8aeb12c412e80f109da19b22b5c3cb078d0a963e682a5067d007e39d90f906fe007c1b445638a222be22afc4a9154e1c822aec37925be49f22acd1271de115562be883c8a6f0de496f8c90803f020c00f4501816a024a27dc53d243913e629e91f0890708c413c82a888db037c294856a88d31c042df85e8884310643cb440f82ea14a406f87548117189404543ff8a8a02142ec8d3a87fb0a140e342638f76021416f826287c7106c76041438a5e0adc0a1438985b6150c0ad438786220c741074385844a030a1a4c2f50e150ca60c587890f0a449c879882721be0eea184cca1159d0c162678318843318547dc413197b248fc52a400980124bca081c60f1c5903ee11885b1169d028e25f833b2361022e137867c80ef18bc34c404d85920b1415f82cb06360aac1888b5b155e05cc05184150ade03ec5b18529060a01345248433086210b45b48b5d16c22d7c38c833b00ee2a1c0858349002a00bc40d8b190fba16641c440778592) (q (ReplayFast.packedGroup 6 0x3e2c4a4489192fe3e2c49d487793ae26b44ab82d5055a09ac43b8cd712f121de50381710302294c5158fc72446056c03e8085041a265237dc557053619a40d5869b0df6242416582a9045225e237dcf390cde191c1ff82e318f6043444b877d02b601f40cc8c650df1155e334829b179606ac33786470006001c34d891b124e24dc4748921122a0b5c29e82cb0df60aa48d48557121608a4486455784261c4c16b8f8b02ee21dc450889f046624b2282c18120110f7e337866901de0a6c36086470006001c34d83df0a0a224429e892b0aae191c0c0869b05c631ec087889713921df46c4815b12fe01f459c820c92571a6c32388910a7a0f7c07786690cde000c00383ff0aaf246c16b86fb112a1cc44908181000e167449580150062242c44f8093083a086c59c820d0152020c4884505853624dc36089d7021e0b5434d82af143a14fc78743df87be287449b89d7140e27a429f82d5021e0d8c25c8157092620243bc43df87be224428289c50aae2472448c927139a155e08783fe8a0b000c00384b90a0a246c49082d706c6304437d450589720ffc63d810f1126272440491ea853719a433786470b0a1a6c36586c905ca03bc26f829b06e6284c093850507be22442ab89e7143624cc50284b906c6304463d489191d223fc1ef913911ee31ec25c8c10824f049c67143df8aa60f7a2abca130b0a1b24334866f0d960b9407784df05360dcc323869b026e14bc282889107bf155c29e854107be277a448c6690b0a1b2c364866f05ca06ac07784df05360dcc09b85050a5e05cc50987130c8e060434d850907fe0b8c63d8891112e220c3be81cd02b6185c03e86991672043414f8d91063a01f42c08181199a3e3c4ac85b91b1201fc0e3802f116114264938921118a2472282c1ab0b0210a419585090a0a0a7c6c8831d057229d434c900b068a191253ac4290006060400385ad14a6082c1f883ed01320d141ca8bc29427161436486690cde1b2c17280ef09be0a6c3238a1d126e28cc29f8171142636444bc48c589720d8c20c88c494271c545038509024e0cac18c890913d2105429784b906c6231654c87be853719bc2c286cb05ca1b24323869b23b20a6c18e829f021a24344bc83ff9e720b8c5de429b853617442c2866903561b2c364866f05ca060410583ff23da15c21ffc66f0b0a1b2c172829b0ba20604105866907fe180c2b8c8c5274e17642eb8a2a87bf27f449083df140d0ffe39080ef035619fc2b843df897229d214dc5850cd206ac36586c90cde0b948ec80ef09be000c00383df12ce0a6c2878721053e0af403c83ff0ae21a62234c5fb14a50ffe2c286cb0cde0b94364850f053e0c7433481ab01de137c19687210c8e06040038d3108e607242ce83ff041611a40488ac71426244445380811309284e509807f01062482563ce5707c23c5a509c89f117e36246294469813610c4629891d13d236244c043ff80062f6c5d98a52853719a42c286cb0cde0b9436483df01de137c0c0800705360ffc698846914260a7c18e8a53239210cc0498b389427000c284831917b60bf2234c581175e19121ffc1ab0b0a1b2c36491d909be1a6452985ad12c50a6e2c0866901de137c001829b06be11ec001858106b61a6c33485850d9619bc17286c923b2259c07784df0c8e060400386170b3a2ca41cd80311a660c64298850901260a7c10682ab07fe220c3708976853719a42c286cb0cde03bc26f858105362ebc6af429b8cd21614365866f05ca06ac36491d907be03bc26f8181000e1a648f88469063a0aac15c829b04162b1c1e285150a62284c4864ac78b66258a509c1710b3a137c0d586990c8e160434d85b912f200c4171830d231e09ac4698c7888d3137c0d586990b020a7c154850923f20c642dc841f874616721efc41f06ea000c2c0835b0cd203bc26f847f0cd219bc0d585850d960b9407784df0d3211a4001858106ea0d6c36486470d3611448f885b90c7247e414e8321238a2b140178a1307be27cc2118ac6942731dc85643df86760f7c50982e1131147e626f81ab0d32070c2ce51f1a3da0c742ff829f0a120c628f6c0070b0a0a74302856923bf0f1428a441f8b0a1b2c364866f05ca4764323841ea3b336440938cc4883f185c2c286c90d961a6c4868f3923be476420f51df93f227dc1718b0f1122225c441877d039a055c47c810d19c5107e20f8b291a6511a6334866f0356161436582e50c8e1a6c23482a906420aec4b38d3323b2243420fc41f14ea25e28ecc4b912dd34ce295852d120d11a6334866f0b0a1b2c17280ef09be000c1ba86c9063a0a7c28483190bfa11a4112822300761672563c9ed123e34cc4fc41118222045c087892887bf107c19d8a091166284c25c817707be2b1a8e3c7190e2e289a8dec1811c0246f40da81a7206946f60c08c631c693ad675a8318a3770bd417386ca98c7384463151b38a86098a8d8c54b05d204ac0b64d278a9a349a8d2c5d701063b128c6c6cf0a921b2a8b0c2e504bd451e00e85991c51446616f91f89b8f371c09c8df8a1cb14ec4418ac89bcb3ebc64bc0cb1e7d1a3e6f28c970d1d4356481913911ee23c447d85d70b3242e2827c07f1e6134ce25f8a748df324244788d8911f515162a28d330df12b260bb84b91591411e2a38318a017136c1d350038a8e03ca7f4c4df01e6) (ReplayFast.packedGroup 6 0x1c1e48415085210ac2168f290df213ac284c4bb09722792275d1c7000e026417c81350a12288449884eb14051426003809905f204d41818509123a2484496889f122216541b180831e35142627589c91162261450089db023a01fc2ca8ed089d7139c4bf88a7023a020458644e782e20b7c0429229161a13ac2738f20860724a44ff89e1143e0c0c4c64263a1aa23b20abc56f082a16042c286cf144628bc5c685330e2e12ec31f8157085210ac37c852482af24cc0b889f70a3e480423d8a10826f056c079818105e203bc13d825f0cc61c0445084fb0ad20a0c00385850d361aec36287770ef2098c0ab8137025a477a131c7350ade15a420a832b085610b437c82f9238e1494284817111d2098c50787f914051426492889f0a4e05dc284426382e223a41318a0d0ff22802474c9dd1302276c45685272231098e0b8859504c626244c287f98a4e2312131c17105be098c4fd88b10a4e01fc9144525926628bc4f38a051452264c181c59504c5055e39a80f301de09ec20a8157126628444838a2f13ee05c429f852520761c5c40789ab236e3b520abc73505f203cc077827b0ad21054003858502ae04348ef40a38e2a26a44d089151336188405141578b0218f40ab903b234223ba0abc7f902ae05c41818931124a245437a862126591cd625d84b7141d0be629f891882af1c543fc8565101e208c39a91b71116055c49886f51229055e0ab82f905aa2e1c37047f98a4e14ac4f647798ade15a42c080070ef214540968c8108f51de62b780070b0a11e41f283c48eef056c36286bb01e6060417880ef04f6097c33188a109f60a0c34d84371f7e1c843bb87790ff223a448381710a7e241438b856f0ad210540018181091e201c43486f50f7e23cc2958c430f0223e4195842d1e524efa3fcc0030b02001c6408a7102922c4c05c83eb0ff11de60018007097612e448289e5086210a43fc81488eef1054484892b0a7e043c16a81570eee1de44418809091e12ec25c8a2f13ca0734538861707362c4a495c173082a24c44998717097614bc62c89198a762482484c1731232274c4ea853f0e2e12ec2978c589143056c0c0864701e643840774893844a082227dc4fb01e520ae1bd89448f2b18846384703800606046b246fb88aa385419644fba6a2056c17880030b02060412f80ef0e06198c18c84dd11861364083836f1d9a0d746d986430b760f7c4a9893f1296251462f8c470c4a340454383811ef50f7e2c0864300060d740c083df188e38044ee43df8b02190c001835d22aa266c6378c5e8507056c0c080f301de0bc413d825f0e060a0c18c88c307bd0a0e0ad80f303020bc4077827b04be1c0427d892705e2060412f86470cc6286437c898b05be105438b8171000e1e5415481c70556253413982830eb64bd439888750f5e224c50b86fb105622845b589de91273f145a788b513be006c90147af8b0216ec217834c8f2b262c3ca87af129a224c45085ff069922860c0887703de07dc8974877830221dc0d681b51db1224e00380b7012122460f781f7209921de0c08ee5034e3bca3d7c22912dd1e5618e898b06e6093449385810302001c3d781a1090608bc0e588b5012216d403f83751ba61e546ec47af93160dcc49380030b020604003894d0df617fc560842b13be27f404c835b18c602146ef46fb929a28642c08181142e16dc2cb8e4903e2385a37cc181000e0834105822501251b7637d81810db913ee0ad818101e60bc4077827b04be1c0427d898b0df21bec36ec6dd1dd11bee0c081ef03ee40a237cc0070df113ee0c084fb04151be605a80908dbb07c478344fb817a000c0c08007041a088c5b5803a8507060410a821d13160a0c50b43ff932a19344c8429b93ae19344e9425b935a19344d441e786f62e120adc15b04b605c479c829b07fe13ec85e80ef01e6093413d830d0302097c188831503ce076c4bc864d12e9079e2c286cb0912060434d84df1796486c22881db204a25e44b0895912b6194c0f881e70dba4542360c64d0ca227022abca310cae26f227dc15b030242f407980ef04f6097c188831506e613ec0ed895889f70604810858503e217bc83b43ff82b6060407980ef04f6097c188831503b625ba1efc0030b02060407784d909ba041c26f8ecd14120d746d989a30c86390c4a6429b853603ca167c4330bcd0a6e0ad8181205a096c34d90bd01de09ec186825f059e0f7c08c829a87bf0604077827b04be0c44167830d1e720ffc0ab89d70eee09043d789ad055a0a6214dc9d712fe07c40f7854484b7096c4928937124e056c0c08585217a03cc077891104f6136418686cb243624c4326902d03e2427c4868cd70bd1096e0ad858507be096c14d86d087bf056c2c2829b0d950c360c0916085370604540425b924e24dc00180070d361b0448d82d704b624c432684fb112646dc76a891501de115c766425b81e606ac0ad818104be0c4418a8b1e82b719a414d81ab0cde191c00385850d360dcc0ad86d107920afc172829f021a096c2f78099061a0ffc5cf8a06861b001c04c85850bde0f241b98b9f1241096e0c0800715b22e4c0498a530419056e337825b05361b043348bcb035619bc32381810d360f7c2ab81711e721bec43b871305c631ec44b91a90efa056c03e8b39041a1be418682cb0552084c4488d891392))) (q (ReplayFast.packedGroup 6 0x72a328c02d026e0bdc2b48d670996029418d83230c96171c0ed86ed12ed192e18d832303b625ca2e5c9730b8e25da299c02d026e0bdc2b48d6709960c6c19181db1149132e21988e8814b00b40d5831b026e0dcc00380a5083f10ac2178bd319a20254452896f0617161400383c512c625d44b58959227a020c78f841f1e310296016831b0646076c05288a482df172c33e40a582de1aec09b830b0c2e00b42b481371ace0bdc05285d106360c8c0ed896f0356098426589750a6625cc4b78261035625d425d91c70c96194433c887512b6087c0bb8961055a0b4497a464b92820a140784533850225ca265c31b0646076c4b9827b04f20c6c19181db035609842e8821f099625d4140c4bb0b2e0a0433e44cb83560c8c20a81810b0a254c4a788c9097614cc2658bcf00fa333a265c1770356471c2e884150b0a00642f58949128a436c214807d1046251a20fc64b00f50a062658bd882df00b40d585810c7e029613b828101e100b62b481371ace174417b81810d36097c0b785fb11d2222430b802d175203c403e877705521a44371841f0b2610542c08181085216e40e380150e6a20b40a4804b114a04c40528a171402278c3a787f108411cd639a88ff1172227445e88b1115a1c640b9852f039a14ec25c939c91ff04c44818a291402278c29781cd0e2a4392180c89d174222f2016c569026e359c0b782f70bf606042c08585005a10a42f585b904460574104402d8ad204dc6b3816f05ee17ec4748003000e00b418082a9058e01cc0ee430184421ea2016c569026e359c0b7888905ee17ec474800323ba0c040928ded0059107e20f843490b726cc4f989c710b62672445c97312e2259c4b687190a3e2c52180c569026e359c0b788890c2e0bdc45083008b6f17ec2c085b704461ea2444c5fb0ade16042c286950b6e214434843018bf6043409b88e90b26174420a869b12ee0c044778771974207345918889266a22e2180c10d0bf6164c2e8856f0d36084c18082a9053a1a4416686950c6a2b143708889111621543b888ff0286241e59188a491ff240c5ec889c91d31614407808f0bd52286003830b0d7604ca44fc9b5140227244cf885b8e321956168871a82df060409b82f704be15bc00180f102de10cc2178a5704d300ec085416f830204dc17b816f0ad2359c32a82690eb61f4c4b9475b8b0a17aa134c80f0ade1a5c2c2826910b617aa132c21f031e09943ad485b83021f4c4ba480f8302161444985ea84d309a42cb880e90a3088c2f5480f830216142f582090fa61fe6111893884d3060412f85d1082a161413485eb03021f4c4af42698976060413486511e66414433d81ef10e221545ec85f9114e084c10446558b0a19542f5475b8036216a32ac13705ee06043e9896e82df15bc34b8181026e0bdc12f85691ace17441b9807d0eee072415482ab0ef207945e9808f0ff205bc50c894d142e22d42cb889e82df471c0c0880f02de26f45018a27117614ec42886550eb6227e5c881308eb705dc10e8265140610542cc89e5085227d4208875b05a243d2208c7310fee029c1ec841090a30604428902d03523fea428c18110a105be450816f136a227c50048a1915622e43288597213105be20a88a1085205bc4d889e3113f194444f416f84360d8c0b7489f8302227a450c181000e16141e288e9136622844f948e982ee14ec25d8569082a208c47486bb0a2a10dc47f8651137523fe25d8c59091e14ac4038a2910d21b32474c1811372287c450c651113f165c428d0512036069c098480fa38e10544a089531292254445184bb0ca214ec0bb880f0852251c2e3895510461aec4a74823996e147c9ac480f928a36b41b190ba8ff3057409b4779800e161404a84330bd51dde0038201016e025239aca17116a286c5ec88ff10a2220c0e646918bf616040c085b70b6a0e8c0e34525839a14bc6ad45218302001c11181c70a020822284c223041513ae27589110106227a27dc429078913ae0428081114d12be25788c8896f06ac0c084b689cf10cc0d5800303020b5492d8a56896f16bc52b430383523b9a17cc181000e161448b8911031e0be42188429113e24841e2912885f324b42c08181123a16e42cc88911de50b560018433085e00ea141c3631385056e2c28707055217f42f54157800e026209bc8a109f60dcc2b784150506056c2c081810b0a1a6c07980ef05e209ec12f87010cc604dc22a82d50d9e055c5c687150c7e0be44948a21134a05c429f84bb0dea21cc411852708f6282a17cc56f082a148417c84e7097612dc18144e782e214842998715101e48048db83030dea11ec4d0430388f6283a17cc931122a12ec15a86f50c464cb216ac2f10d361af42758007026a16141e484150df20c0c219842f19ae25c4003809905f20b54498891f123a248444f87170a3e05dc46242d58a120b5438b89d31b460474673430385f2001c09a858507921054181843109ce12ec510893113a6264450189f5144e04741da85d71f95139e8e38007013204d4348800701320b5448f8921125a227c48883b50bae020c7924303a38e001c04c82f9026a1424292830305aa247c48e8921125a244428f83b50bae363446242d582e2139c4e489eb023a0b5428f922089cf05c4273897f1306047402d4525800e026451089311322139c50144eb8b0a) (q (ReplayFast.packedGroup 6 0x206e016813d0cc615bc2c08d2b005a04f4331856f04ee09042c086e325391f6e0b9802d027a198c0ec8701026e0bdc1b9856f00060604003869b00e201cc61f84291e520fac89b8255175203947df80390396098c3ed8c210b0234aa3edc1810396043402591a1260a11dc1ef895312aa24fc3118ba082e700b409e866303b21c04323813705ee0dcc2b780030b0206040038431085a0d6c2da87db0d7605cc31f881b00f202c405c8c3f1752072c1318fbf08ee0f7c4a98945127e252c320894690371604016813d0cc61f6c35d81370c8e07640b9863f085a10c42da800306b615bc0ee93b5103505ce2c28007085a0f142c08373000610c41ad85b5238e15a420a818104ee296447481dd01ca23bc38181730a5e072c49c88350a2a10dc8aa89df13ca276c25d8caa906b05743c080be8fb707642c0802d027a198c21885b5000610b41ad81370b0a11543ed86cf198a2ebc40dc3730ade160431f847701ca206c11e82790e05206e0c081cb04d11f6e22a81d90b0200b409e8663086216d4001842d06b604dc17b83730ade060400386bd02662ea43b980b7016a0aa40e486e305920b1423b826987be24e209ec02d026e15bc003866d035604f435d86bd103604cc5d480f104d21f6a38dc97312be23bc4b088a512b625c438c821f05a205cc08b871a8fb704dc17b8007027a1aec35e881b026603c45d4802d0cda2f2c0d581d90e0215bc20a8003030202541058c3f04460c743ed810b00760e8c21486990c2e25bc4778d3f02e6222a40dc585000e04f435d83c9005a19b45e586bd03560764380813705ee0dcc34d82cb0552084c40d8ba9021a20d4115889e915b05dc52d483586e600b438081d9027a1af43368bcb0b0a001c35d83c9103604dc5d4810d05ee060410681ab05960aa4109869b106a08bc44fcb9f110f22c40bb889e906b06ac17b82cb055208d405d9260903704dc09e815d18c91f6e31786ec8e6b0dec0d3903c827b00b4380813705ee04f41328ba90e6a02c40a447358302001c2ffc0950a67082c18e814a84cb16140928734827b00b433681ab03b21c04323813705ee0dcc2b780030b02001c34d813d034209942998c3f03ba012c03984310b72435434c81730c2e17fc50d8a2913ee28144f387191a6623ea299c69b026e00b438081d90cda04f413285330862192e00388ad000601e440d453380061a6c09b802d0e020764336813d04ca001c03c81a1035615bc2c084350b7223a44778699056e14bc30b86e1110e1f6c2998015016a2ea47df896305fa25b44b3913d106917fe2b78ba1021a2ea40788269816a042a132c1a103560dcc2b780030b02001c214842d0b721a6430b826500e2229447788e90e2a14bc0e6888312de192c4b54265834216042dc82f7000e30fc0ee809521aa012c5d4810d17420c045148a0513ce26fc4c985d704c904f6003813d005a19b40d581d90e02191c09b82f70ade000c45e8429085a17fc04a8ba901e20a7447f8071045209a247fc1dd11de05cc47487150a5e25bc4b5896311f714ec46248e983ba25da45ec003000e331403c88598b96305a09ec1d90006001c09e843108522162456c003000e01cc60b485980e6213e60b882d8006001c039881b83ba25dc0ee85c712e51fe64528019119504f6016866d03560764323813d085a03c43f88951129a251c4a4894511da1c6429d8d3302e623123f8c181045e00bc0e3476f816e02d405891c50ca3077449c413d826e0bdc01687010bfe001c04a8ba9021a04dc00382f7005a1c040ec85ff012a2ea47df866d035615bc20a800303021a6c29980150076194415481c90556164c33f824708f60b343f881dd009604f43b6876f0fb61cc405588b5116222b425c8128815702ac10f8217131d04f609e814318a91fc644e88fb120623c404185d702611946001803b035615bc10981c304521e0434c88a50c2e05dc44f89770e2a23bc29781cd110625bc325c9630a762b222ffc181041630fc3fc4533805a19b40d5856f021603c20ecc02d0e0204dc2b784c10ee6076433680f109ce042a0ecc7010cc603940ec44c1800e10cc001842b0b0210bc1ad8585078a0dcc5f2822d046217fc45282d51272258c2c081810b0a006c8de8e011c22244c69d8e391c2e38fc20fc3e1147507662198003085e00e48e287af0c0502960c08227041500b609b82f706e615a40038d67005a0c6c0d584cb083e00b40d580a506360c8c0ed8974814b14cc0bb802d0356471c09b82f70ad2359c265831b0646105400180070ca2216442a87570fe20f2c416807d109e029425d8fbf08aa1aec0ed8075029a34cc40d40a5805a14cc32888590eae1fc4416807d109e15a409b8d6710aa06ac8e382f70996029418d83230ade105426081d9009646e432541d982ee076437689770a56206e40d853b12d5213e18d8323142e46e402581d912dd130625d84c108f62822416c13705ee15a46b3802d064606042c28cce8fe31944299802d026e0bdc2b48d6709960c6c19187f103b6259a3f8c8590eae213c3f881ab0ba210542c284291e5217ac86d807d117a1a44416894c8d23000c0c08690917b0c6c191821b014e02a4025801b03b2258a416c9490842251239ac1230d9d194629981370ad2359c016831b0646174432881db12e6259c5ec84290b2a258a348c2850072) (ReplayFast.packedGroup 6 0x104c114807110360f8e69f8e6a846b04dc016856f00b606ac09e85930d321a5c33782ef01ca1b041b980030b02060400384290e06072c0b98bcb00ee1b8c1ae82a9046a0884521809504c6213c76b88d51136232400d8c62846b06042c981cb12e608d4106815d18ca24e4477868f0b323b5c46a41738302001c2c286cb0d9204ac8d88fff012a0c74105413d827a10a41e5802d00b61b040d5837300061604003817307ce0f8c03885330ec230fc2dc8571012a14f23b0c585155a08a436582c9055114f60c08f31218e42e42018891165d14ce1888cea87c700b42b48137000e104c1f180950f6d0f8e09b802d08261b040c082f30a6505ce09e8429026e00b402d86c1035615bc001858103ba0f8c0b985b9007624e434b866f01ca1a344bc897312d6174c72443e3805a04f421481dd114a15c44bc896f12e625ac4b189590a7a087c89e808307c504f609b802d00b61b040d5856f027a19bc34a876103ba227c40d866f12f225bc4b9895f0cae3af42e9896a913f1614209814d0dc60af436547618ad2000c003807500e60b1c20981db062a088404a816c827b00b409b8003000e04f40ee8073058e052c209c585024a048c368413d80b604dc177802d0d8215a42c38181000e16141e2813d012a0574105831d23361b2c36886ed0c5e474209ec585000e0f1421a800300ea00b43608181041a15c409e83a3218e353475c413d826e0bbc2b4816d1f7e00b40c0805b0d8208342b881ab01ca097c323856f082a161434d8505046a0aa414e82ab0d962f2c16586e30d3211ec7ad8979231e234c09e8c5f04d6457453e82e1147e22cc506841313f504f64d189a70a7a04f2360c5850bcd016e01685850bce00b409b866900b6155c25e8003000e161436087610ae20bcc61f8173069a227c21483c500ea22d475d8d4d219122d62f98972915b280c2cb8a00913f04dc016866900b6155c25e86c10ec215c40b9834d05e630fc001803b12d61f6c6d681d91462174c51347db8302414480d8a631c9517564f489e30baa26023b0c4fb0302415c80e82f3187e05cc1a690d7035224e227dc007012a13ea2abc18105de4bf227dc3730302001c2c28f37217e415c0f7898b130a0d8c201898109f6432a25ec4bd0aae286237bcb9f14051b0630d85710d820a143f846c1886216042da8509043a4252284c5810b6a19a4360405b805a19a41b98137000616042c2805b086210b42da835b0bce142411e861b0ae217fc360c95712a625346d6864d21ad186e0c082f326f117fe0c08d3b1cca405a02dc02d0cd204dc02d850983c603c225ec6c1143a193c4db41e385de35aa0b9c18105e6142209ec1e30ded016e016866906e6105400385850d3608f402d84290bce0f140b9813d12ae228c4a8894d1292251c29e821f0c9a174c37b90bf219622542018410827b00b411e8173069a19a40c0813d1456285c45c88e10c9a005c30d8e0b0352387209ec02d047a016c0b985850bce0dd41a686690b2e17fc30d88e7027a12f446c461b802e38a22ffc8bf116a314c32684bd8ba6435a0b9c5850bce0d345188a271176238c4a98a03002e174c140405b847a00b402d8173043b0764513859913c907662cb859b13c505ce016823d00b61a341a68e28827b2374473864d11c5016e1a6866912ae254c451894d119236b44a2864d0032392a016c1370302001c17b802d0c8e1c040ec813d0cc605cc02d8ba901ca1dcc30d84bd043a17fa34fc2750d3d1d4e0c08e3f1c06384a140c1811c12337c70c421d847a0d3420a8431016202dc0478add12e61dbc465821d0502452230dc581030218e430d8431045e486230dc007012912f600384bd012a060429944bd816202dc56e896a80b704dc0ae805a850300748d789e50b2e186a02dc173026e099416581251f7e04340ec802d027a198c380864705ee0dcc2b78415000616040c0820d01ca1dcc15487db0456290c57b8229086a0d341d5835f08f61a6c30b81dd0096016c46c88b1097a252202dc34d238e227c14088bb115e22d445c88b71136132429d85971aa2016a140c4bd11ba238c47088cf04e6175c14044bd84e2005c0558753236e1d845278101097a286244fc953114623244a3894f099222b2427c181041a1a3c4518951127646944a447db82e604dc13282cb05ee00b43b982a91f7e04f4331856f000616043ed80bb23ba0fac37682411a551f6e0b9813704974cbc1324173805a04f433181d90e0204dc00381730fb6092c79487af0c7202545d4884f1117001c44f424b8fb6077412587db02e604f40ec802d026e000c0c0888b0852039401c81cb127222f63469148913f1aec35e813291171c0417b80030b020604003835b07360954445820b012a2ea414e81330d76213a445c0e50b02000c1af831d0c961bb431d88358302072c49c868f105b23bc4ad80dd1195092e0b9802d027a198c0ec8701026e0dcc2b78181000e092c21483ab04aa039411e86390392025418e822917523efc41686ed0c9520b62c087811a55206e48388ee84971f6c0b9802d027a198c0ec8647026e000c0c0869b10362cd422a80e50d7600e40e588350c2e0fcc41689f5128e23e44ec89f704e6131412548358ade4ed240dc173005a04f4331813706e615bc40d8477048e000c0c080e50072072c1ef88a3128a24fc464801918bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eec4c9416f826e03d4078818100b60bdc12f802d0e0235f42c0813701ea03c40c0805b05ee097c331802d0e0216ec30040f5805a180c18c805b026e161c0c0841310ae19bc33486811672137c34284db09ae1c0c123816f01ea0eb409e416f8302072c10683730ae2098c450868f1ebe05bc76248a189da3b5c4684857826e104c7df802d0c060c6402d87dd1069213e1ad847c906b0dcc001858101e215e426f84d9020e0d746d98ecd0b76190c1ef893f11da252c0718ca08fbb06046d745578c8e137c2ab84bc8c0704dc2c2854b0aa2180c36482e9057e058414f47db830216142f3820d0f2315c47b7405b8f22016c016813702121e560b083188f23016c18d802d026e3ffc301810906311dbe36086fb8d1a228c88a88c88d8316042dd8c5f229224fa33ec181168a2e444a2462d82e612ec62f855b91b6252c00b88b28977060473e830b1192254c49d80e10c4a07c47c6430b830239f46238a7d0352317c1d28d0082e713540c0893f12f6268453e8c471cfa06a40f88c8f074a18b20b7c1ef127504a62c085bb000600f446489451b5a228c00c8e2880b7016c0b7830b025105be09b88b50ab504a601681ab0b020c8c09491c90b76016c18d81370aa20c6426a816f04ca1bb40b9864282df0c6c0a5412980b60c6c09b81290dda09940a54129861605cc0d5834d0c2e016c18d832303b6000c2c0863f0c861b0401e8939043a234c0d582610df612ec0b7867d142e278c50088e110e2007420c87dd025112ee25d84c513bd1bee1b98a1913ca238c6d1801d1c7105be4b582610cfa21c442a87dd06460c4c0c0841b0f7605bc2e8820b1302262c467801d02511b06016813709aa0c642a888b48a13370c6e68cd51b89016e00180f104ee0c2c18d832303b606ac01681370b02016c7ff85090c86180c18c84d5007a16ec41a46038b0a152c2a886d08a1304dc18d805b1ffe03c413b830b0646076c0d58261005a16042c2869b0dda156c8c68ba906321dcc25a92e10a1247242c985bb074a0e7437d84d50c061a564d488f313562d6c4d085290f29180e18d86ed0646076c0c0861918be16bc53e89388b5f06ac13088fd1422283c297862318e1142600181810b0a17ac1a6808f006e256c62f89390d1a1a3c26a84ed9e9a44d446d405b81e209540168137035603c40b08319190e000c13b830b06360c8c0ed83130b020604003858502ba0824276870f114217ac31f91c90b760e941ce80c517860fb440d805b12b513b60168137035603c40b083191f7e000c13b830b06360c8c2c081810b0a156c2f786ed0c0a190c1a6857109aa22dc01e8d3b0a1111de3ed90d6861709e4078405b9d42355473a402d826e000c003802d00b610ac219842f061611dc189831b0356156c66886ed00ea227c40d84ed090603c2276c003007206043d789390d1a36ec8da8db888ef016c2198003085e0c2c01c84c1085616041ad8585000e0f140168373026e06048e2847709da335c37180750552232c44f893905e6450440d85ef1b8636fc6e08dbb1b9213ee1e98a3a89db016c2608433000610bc1858039238a10ac2c28007005a04dc36586c905d2049c8ec80731036232c49c91411b7911de02d84c10866000c217830b00724714215858106b6161400383c5005a15bc2b4858708ee1b2c364829d08fe474223bc433000610bc01c842b0b020d6c66b86ed22ce0aac16588cb1272206c47782712282215c5898c5f13410c2e02d84c1000610ac2c0842f06b610cc01683730ade15a409b8181000e1b0427d85af19ae1bb403a83110596229440d84ed0bf6082c04a80e502da19bc7df869508ee0c2c25e89df13de282419d8eaa89db000c2158007086601d40c08a5709da0b5449c86690aae12f475d8dcd036a3a022d7c4fb00b610cc215802d026e000c00385850d961b2409e82e9024e4764344807310360394276866f097a3a8a27dc6c100b613042c2800708560f14219802d0ad204dc2c3818109f61b2c364813d053a1a248e88a5705aa310227dc6c100b61304219842b005a04dc001800719ae1b8c27d8075113d13062fe84c089f710ac2198cd11036000c00380750b0a17c41b9818105520bbc179866f0bde0254301876f034216bc25e84fb1d223abc3c88e588edf15bc16a810a8d83016c219842b005a04dc0018181000e0c8c18d81ab04f60a140ed8669097a1ebc03a89390ab61bb444f881b1d023a440d48eba8ab70c6c18985850d961b24095829e82e709dc078413d8b0a1b2c174817280b700b42b78569026e000c2c0818100b606ac360813d086210b430d835b0ae21dbc5e5884f0b721fc411781c7016a02e42ad8fbf08261a4c2c28007078a364c47788cb1dae3e0c6a68e6a916f3d44809484f8ede00b409b805b0d8204f430d8571086206ac2b781810d2e1a6433786e305de03941548703045608bc11a89388edf00b409b805b0d8204f430d8571086206ac2c081810b0a1b2c36491b10ede02d40d085b9046b34ec1408fe7035a405a09ec137005a016c36081ab0ade04f42c986970cde0bbc0b98235026e00b42b7805b035604f42c986990d2e19bc17780e50d820dcc0c08bcb00ee1b8c15488b702ba083442748b7805a15a409b8587000e16147ff86d1078a474245ac41318c9213e001858106be15a400384350ae202541d5816d047a) (q (ReplayFast.packedGroup 6 0x27c43ee80fb01ea00b430183190b02161436586cf175214540788107106a0c7c26c8db3029201bc2dd826885070c64137c4d901e103ee019802d0c060c6402d813708a2230c26b851c806700b43018319096a016c09b869b09f2191c0198437166a115422888c31c2a11c423784d7177e091c334895d0d8a029407d8a191352368c0b9c17320f103ee12380fb1436268c4e686f50562188c43588830dc214ac1f689ee81f709d412380fb04de266c3b28da502021d74248426f8c46279c502836302e749347f740fb949e21a44358807110612442478da50aa614ec30c86e11409029612388dd11c6234446a88e511b2188c1b1907880670dcc09b88710d36016c301802d063213e444d866d01ca191c25a85810302029401988dd11c609bc07d817303b216ec4648b91229105ce46a80150e06164c46c8419050503ee47182370b02135446d86430c4a42740b9863901f6233c47085d711b105ce47184d511b6189411b85810c860604464830b07060e7c62f8d6918de06b480c4033846e04dc07a869b00b6180c016831909f2226c33680e5175201f432384b500061604136817309c2190c019867b002a0e941cf8037020202cc30d9235176e12ec4398a0d141e1b344a5467b80b600b4301831901ea1a6c09b84f90c8e2ea403e889b0cda03940b984e1006608dc2c08643000e161462f867b09da03840a5814918ca0af42ad806723be1b3a33dc26d096a060407f923510e61a7c76a867b1296164c347469f846e16043218181141e254c18583830d1d00ce0c080fb006647140e58da9063a164c0a584ed0d3e25d2019c26d096a060400a8033074a04040e48763246a08a4398887312ea3b545068a55116505ce18c84f9113619b407284b50b0213540b981d90e06070c33b41d98b0206048e281cb046216d20b9c647000616040c0803d0b7607644f2894502e61a3c34680dd11ee052c632924f1902213a0ecc2370b0206040ec801d0d1e317c0b980dd0c7e319448241d992a625344a483630a76124c40688070ece21a438e86f511da31944aa417384da317c0808617246a21cc52740a5826e21c434d805b0c0600b418c84f9113619b40728647096a0604052817309aa07644d488d1133609d43b28101246a21cc33d85930b361c0c7ab4765802a007400c893f115208bc8e241d9805a180c18c84d5026e1a6c02d84f9113619b40728647096a000c2c08c2104822ebc123878122060aac30b8765007a16ec0ec91c7119621d44f28953228e289a43ac175149e09d44398875246a040449c8959003a2d344e282d325e91d962c08181039219de30285b4875719dc13a876482e718b44d040a5826e21c407a869b00b6180c016831909f2226c33680e50c8e060422b862d1352138446880a502e60724114895a82e706042c983a50d3e071c76b831d029623ca052c05b026e180c01683190d3613e4438889b0c5a0bdc33680e511a213842c08643127e22d41d58383069a02940b948b580060e7c01b861b02e50eae07a8603000616040c0858507561a3c1af8ed711e6052c0a48c65057a0fa4672489b89be2c72438c69b026e016c301802d063213e40018581030219bc33480e509b6135c342868106ba215e38182470396155c4cd89a1127e234473e8c470d1e383c0d4845f08ce433a2abc1810396000c2c0835d0cfa317a27cc5810fba359c078857906e6137c46184d9020e3b342ab8db30b760f7c4a589531282253449f89571daa0b7497c84f8906f03247b947bb936a25f42ec89c08def1c0412f451d93e21472316c581048e0904371863c8c03190c376417782ee05d444d451d8fba03c207ac13702ba03d21f7c2cb04c90806003822b044202520b7c5850dc62dfa0a1c0070b0a080462d40f586e63efc086802d0c060c6402d81370006160434d80f505ee050c26f84dd09b2041c072835d1b663b3441a85bb0c86048c13283df059625044a9893f1296250c15487171982084c32a4143826e03d417b802d00b60604078825f0e02050c0b787810c09076601687810c0d05be0a18247026e03d4078818100b60bdc12f86630286321c01686030b0205bc31e888b059609020b7c18105ee097c33183190006160400384d50c762ae42da903b0f02308438180c517860fbc3254143830203d402d813705ee03c412f87010cc6321c1b98fbf005a180c18c80030b02001c0a186170c862ae431f86e309aa0fb4445932f05522f942da870302de07640c081cb173e2ccc8a2894883b306040e58e65019640420b7c1810b0216d40e5868f1192254c6d688368287060407a805b026e0bdc078825f0e02198c3238c8706e63efc0168603063212d40a184d502de0764131840f973e27ea131c181041a2e7c50188d9130a1894070909d03ee3b1a0ecd1c7134626a446889a1133e269c13a81750a76106c20788f3024a269428e920082df000c07d816f006e0e941198fc482df03ec26a8181041a0eb4560839d0c59050e09b80f501e2060402d82f704be198c3808c8706e6160437b816f0b6a1c0c0e5814302521a340ec8e288287060409b80f501e2016c17b825f0cc616040b785b50e06072c0018fbf005a180c18c84e108fa0d6c1b98c870e021bdc1068647021a12d461780c10456019c025888b04c624e413981d90cf638a44358871234e462c42a81431452) (ReplayFast.packedGroup 6 0x99a134c003007205dc2c08cd703b6471c2da82130452099e45e8941127e19544a1422d827a3194100c13d01f6000c01c802d0a9e16040c0858504ca08042668319045a18fc0d58b770d960bdc5d481370cc21ddc34b81c7239908b6132802d099a000c2c0858502922ddc23f86cf18ce0d6a100c003007200b42c081810b0a19140a58b77063a0c6c36581c723c61dba09ec0fb000600e402d802d0a9e1604003813d009601cc03882c104020e2c3228267045a10ac0ed8e8f06320c6c2688da90b75099e1378269042608a4133438b805a16042c284cd06320fac2158b1317fa18fc22681ab0d9236a433085b90d2d08061608007000604f403880730796012c07d803900b600b42a785810b0a335c1648533260a076c1098229044216e413384cd176a18bc55e83eb06e208042f5816d111615c42ff8dad0a79099e2c085b9000600e40c0826f0d1e23244a08951128a228c53d8267084621fa160c007000604f4038878105810c2e2c0863d048d09a600180390b02060418085b504d2072c14543018b0206040d584d114da1a62134c003007216040c081d90b761a3c094413d83ba0c2c09e80fb000600e44b188ef0ff20c04134893912c616041238de901be25b431a85bb12ea166c6e34301905a37a2134c18104fe1e040e3413d8616000c07d813d03be00b4268803904d21dd4180839f0c5e09bc1c5439f8356000c01c85810d320e7c66b8da90b710e7e001803912c6256c3fc8c5e8717060433f81dd03963e2449c4301805a13440d5810d00b6486c8b281dd12be256c477896d04ce0acc2364269805a153c2688319082a06ac08680fb0b020604003869b0cc20bdc8f1813711161a5c30b85d106e219142c991cd0bf644fc6d481c715aa11cc477897704260fcc3b841df805a13442a78247179618d43ba8c7d0cc20dc4259413d81f6000c01c813d04d219440ec8231063609fc0ef80030072258c41687f91bd109a607d82690602166c1c1c1dd12c50c060ee897484d303ec00180390b0206842dd868d1c5104f607d8181000600e42c085b50396077449c85810b6a000c01c88bc81f704f40ae815f070600b4073838b060203ec2c280070a9e133c18c8429078a10bc2c081dd103609a42f582a30ae2222c387863f12b612a4258826308f6103a134c38b005a153c26783190602077409e815d02be000c1c180e701f6060410682090b6e088c55b8268827b0e2c09e8301005a153c2678319085e03ec1c180e70b0a001c02d869b073e3ffc36786d11752025460f871a873f000c2a784cf0632060418e831b073e47143d781dd04d320b4134438b8602092e1258148827b0c0407d8383005a039c2a784cf063210a42c0813d0d7618fc1c5812502910e2e0ee8585000e0f14001858110360e2c1af826f1cce398c1e9896687171134642413d860203ec1c1802d0a9e133c18c842f00b616042c2866b0bce04f41d2831d0dda190c2268d2b071644fa180c003000e00b42a784cf063210a403a8073058e012c07d838301ce05dc217805b0b02161434d853303b6084c100822102da17ac0868413024a048c132870f10b6221c98284a9096234ac3d583390a6a0ed428f8a5d09fa20443f640fb8b0a001c016854f099e0c64214842f000603ec0398075058e14cc0ed8201044205b42f58137082503ee1c1802d0b0a153c2678319085210bc0ee80fb063a0c042f3813d0dda227c317881b07c612464b589730ba625e21f1c1dd07c50c0607d831d062a07740d5802d01ce16142a784cf063210a4217869b0cc2478c09b86970c2e17ac3bb83a31c0a16cc99f830b179a043463e921b24c2206c8cf8dbd002e0c0207dc1dd035600b407385850a9e133c18c8429085e000c0c0839f074a0bdc09b82a90bd621e40ae8149103603ec6de43a583ba00b42a784cf063210a421780070b0a179c07a813d012a15c4151881b08260b2c0a642a383ba060472b82a31d1903ee0d58181000600b42a780e7073e47140ee84cf063210a421782f723c60aa437180fa870700b407380070a9e133c18c8429085e000c0c0838303562f2c61080750f0240cc40d839f238a36f407dc30b1272172c07d439f899e0c6455b83a303910e0e1c1802d0a9e133c18c84290006001c1cf80750a660b04100816c873f0e0c0168585000e153c267831908520f142178581073e179c17b8247074a18f44368f851d7d0e960ee802d0a9e133c18c84290706161400383c501ce10bc1cf85e70292206c1238a530c761aec229862d227e09fc1c98391061609a4284855b01be23b400b889c873f001c1cf910301290e7e016854f0ac205b21c1c15d02be00b42c280070a9e133c18c8429078a10bc02d80030302091c3c08209058201d4819881b0c9616142f5863b111631f433585711d7a3ac466a8eb286170774465426f89da2284479426983021a3c49c41378cc21c3a07dc017115d03d60c082f30415016e075802c80670f7c2ab893e805b000c2c08181026e00b402d8603063203ec01984df09b6135c078836f06ba0bbc12f86850d02215a019c13700b600cc4f887dd005a180c18c82690af203d2134c13700b600cc4f887dd005a180c18c858104d21b8c120826f0c8509a62c0826f0c7903d609b805b006627c43ee80fb01ea00b43018319106a052c63282bd048e0dbc09b805b0066))) (q (ReplayFast.packedGroup 6 0xc6421883710176023c02d850f0966057c07e86bb059219ac0d582a881fb00b4057854f01f60c642188371011e143c05c8433085a16043ba826714b216d40bb40af8096023c01980fb005a153c0018581000e16142b784b5099a134426984cf06ba04f4086812502be127412580af00f2094c1158015156e0c9c137816f11161c3c56285eb2392164c09f80fd11ae238c46088d111b6190446a413f8ebe48d48c58873027e23cc482808b11f905be07d8033049616143ba85ef19ae1e42057c13d005a13340018581099e0d7464380ae827b00b426784d309a215bc01980fb0a9e16042c2896502da2ea42f78313062a031433b8702816f0c642698260811f023c01980fb005a153c0018581000e16141e480b704ca1dd436782f701ce092c09e8319086210b421984cb06e2359c09b8cc5095200762da8963003a2adc381827f0c7e256c17e82630b9627b209ec0fb0066023c05b877505ee092c016854f01ce161436780030ade127438785eb075a08cc55b828b053902de2c280070792023c07d802d0a9e000c2c080b7111604f4216806706322ed448784cf06b904f601980b701f60bdc01680e7011e153c001816f08660eb41198ab7027a0a2e0e291c883bf3284230846720c905be04780b711160fbc01980fb05ee092c01685850a9e000c2c085eb1ace127418c843106b64984016854f016e0bdc07d8033049616142f581370b02359c24e8319086216d4258808f1116039c0c080b900ca072c0ef40b78b0a001c1e4808f006603ec02d802d0a9e000c2c086d105d2092c05b8319086210b4219835b051602ec05c829d035605ba145c0fb00660ba412584330ae2000c2c285ef005a039c15f841300b6153c1c586ed05460a2c14e80bf156e09fc41687da85171604219842d0b0a15c4001843106b617bc05e816f179618bc140c26f1a9a3e0a05bc0fb0066161436882e9049600b4073854f000615bc05b8261818603041178ab68497060444940b7811e104c0018033005a161436882e901ce1334267854f0b0215bc5e08007079217bc057825300f22adc66b83270ae20c02057c56f07d9023e019802d0a9e16140b68ba905d21b42019c02d0a9e000c2c080070b0a02dc2b784cf1782023c01986bb07920fb401680b70496134c26787590066000c2c084d1000e09842da85bb19ae076403c831b015d09862c28007011e00cc35d83c9005a02dc26984cf04961d642a780030b0215bc5e084cd0302072c13089451292252c4a3894f06760ed48314261805a02dc26984cf04961d64019849906e2134426683df058a2964057c15d029500ce01680b7099a13442c0863d09a6133c125875909320dc412380af03b216ec01940af805a02dc26684d10b0218f412380af09a6133c12587590a9e023c17b8499000615bc5e084b500b6060434d831b04c20a2c0e5859302ba052c14f826f0d2a186465085ae815f03ec12580af03b600b405b84d3049603ec2c28007099e1d642b78a9f078a153c24c82bb0d9e057428a424b83ba00b405b84cd09a21604160863d0a9e023c26780030ade2f0407d80070b0a0a04123824b059a1b141e4890f182e258c4b6897511de19044ad4281805a02dc26684d10b020b042a78499099e000c2b78bc109a60a04132814c8503160431e830b05010b06016854f016e023c17b849901f6133c1b880030b0215bc5e084d309a2133400385850d760f2416082c307160e7c154822f0166050c2dd867d1c56452477b439f85960b14371828087170b2492f42c3921e06048118d4d1d050b0607d802d016e133c2a780030b0215bc5e0849909a6134426683230636031c92f8ab704fe190c125828184de0b02047c0fb005a02dc267854f0006160426984d1099a023c2c285ef05022adc05682c30b6a15c4381831b04fe4984180c26f1edd0b0e07d8281016602dc2c2808f0bde15bc30242c1994225b2140c0fb0b0a023c2f7802d016e133c2a780030b0215bc5e084d100b605bc100c2330c0905be33585850bde0dc42c081810b6a15c414040b781f6023c02d802d0a9e000c2c080070b0a0c64218842d086602dc05a83710ef20d6c1e282010ae20b040d5830102de059c154416f805a16042c286e302de1b2c36482b917ba1452160c581030216d43358281839617fc4ab894112a636b432784768403161400380fb005a153c18c842d078a000c218858106b6023c3bc8371016a02c4219818105ee04dc6b385b50396039c254815d0a2a05dc52686cf058a497c0efc939058217fc8d391af0d0d05de0c081cb000616041ad8d2b05fa00ca00ec1810862160421985b5039610b446589390b9625644b5801d0502175c4f9413d800e0aa414e83ef026503ee01680e701f600b42a78585027a05dc161838b040206ac26881df17960c6452686cb05ee04dc5d4877705510e2e161814b048e18ec13242c18302072c8a48e29128a0dc48bb42018006160407d835d030200e40bb822d03961bec11b82010c7a1b4c71091491bfa25144a5826986762e5a116c5811b4e36d2100c24702ef04f407d802d0b020804165822d082605dc63e860104cf13443308371227d05de09e820105961bb4016813d045a153c1008bb508260bdc09182cb01f6016c3179261021a0b2c001803902ee0604003869b04d201d42158f29238e072c14582a90426) (q (ReplayFast.packedGroup 6 0x15340b780bb19ae17ac2b8811d2129043e01681ab09a22d9c3cc408b83ba00cc03f80b900d21604032802d0b0a022c2da84d10632151c2a68cc50da1028e5cf86dd1309022e0ee803300fe02b405d802d0172335c0b7831909a2134c03284cd061609bc0348ac5096a164c00a804b003a334466282ab0116267c48a899d1356150c051408b800616041ad810f01163d92087c8d511ee0c3c4ee408b96fa05143b4876d244646dc0458925131227ec4e580850a86043c912408b8676022a03fc1371b5201fc10e413783ba00cc0ab80bb016200b42c081370b7216ec66b84d102de0c6209bc157026e07740198157017602c400180690b020d6c032802d0b0a056c4768945128e08842f3854d0632133426884d31296047446480df06763de2110c1dd0066055c05d80b1045647220adc03301760774058822b2392077401980b100ca01a401681810b0a179c2a68319099a134c11040bb830202ec10641578006077401980690b020d6c00e802d090206042c28157075a056c10e85b906e217ac1198981131e24ec7008599237a1cd48a4423383ee02bc4a480851215055e00e815684431a3c52c826e8117022c4fa415b800601a42c0835b045606042c283ad018a2b9c1b885eb02b6029c4c0898510a6087449d85b9011e06b4631421d8b0206040e58da9035616d2053c3710302029c0ed821b06f607c4775421b830207c477641db93c6175c4ed415b9bc23b9c77a8f171e3a069c0c392e72645035613c80ec814f06040f88dd28067007400380d503ca02440168033099e000c26980390b0215bc26880a70b761bec0ad818f192a04720c7c1ef1bbd056e016803309a6133c0018039014e1bec2c084d10b76060470b811d005a00cc267858109a2000c2698039014e16ec2b78c94826f14cc61f411d843a36b206ac02d0066134c26780030072029c26884cd096a0774025801d000e03540498221005a00cc269801d0302333407640d58df6229c4c089891322233c49d821b084a09cc06a8bd0817706042c287d323761c1c66b85e6815726044c8859b1275029e26784d10b0206040e58da90b6a01fe18d8cd0806702ec66b82c900662abc3ad407383e23b62037cfb3019a4232019c0bb19ae00740c080070126083407e80330ae23c1a019c0330176335c01685810a9a01bc03985b480df00b405d854d063200cc1648cd7074601bc016854d1b520d34039c533026d01be19181da806700740c080330452072413c8b36806714cc08e80a701760b240ee801d005a000c003858501f600ec019807300de2ad40978f9280e7047461f80bb19ae029c0ee82c9003a03ec001803b006e00cc2b88007009600b42c283c500e60c6429885470da2364408680e9095a03ec00a815b01561d3c911818f130a248403f9004831f001c048818109d6214c1818f3082b7001c0488181114e056c45840ab815610742138a0080e7161400383c50006077461f80bb19ae0b2401d8037006615c41ba8015003a0244025802d03021a6c20a839301d20be4039874f0156229c629815b9156063c275885280e746a49118b0f1382281c2758388806700b400180070a9a00cc18c842900e5047605d8cd7003a060400385850a66024c3e985ea80e7052c03940a781760b2466b81dd0096228c5578951084e087c00e890b0d3624ec03f80a70e9e46a4911815b0d7a1aec4a1894f0a720474802415ba7522c3c4ab413f83023bcc0f88f3081770774001800702de0c6405d842b17ca3b8a07dc181000e024c10680af01f621dc0478dd10352374a05dc16f06320774025801d005a000c2c08181000e161434d8533017601bc09f80930fa617ac0ad81ab026e1b2c3b085711b2200ec2dc810d015e1a644aa88ed0c2e2e820adc5850bd60604794805b04521a440e440bb83ba05bc2998319082a012c00e802d0006001c03982c703b6084c19182290442056c0938137207602ea093c5850d92049c36540bba33e001c048834d017608cc129823513ea165c7824253a38e24b451388b9134e28a40b882df04e6029c15a8c4e846b3c142cb85c7145d02ee27580bb03ee08ce4c789930b8e260a05dc34d0175056e00381dd02de000c03982c703b6088419183190b0a056c2f4417784be3c8a09fc02d099e04fa02dc05b000600ec1a68007012203ec0bb893b12a2175c4a44177843a023a0b7c02d0b0a151c8b5416d8646042a09fc02d0b0a10a455a916b063104f62c081810b6a04a60e581290df6452207ec4eb124222c403f898481f713ac0fb8984817706044568997202d02be0c08234811f21dc6ef405b8b0216e4001803b0302016c10e8d3b202d016e2c085b9000e024448588a3127636b48274033803a001c35e86bb0269007605781dd0b0a001c07d8003005a153c01980af016e10b41e2843106e215bc5e2808f0b0202ec28781250966039c0af8a530496016c44582670039016e07d8033005a023c05780bb0006153c05b856f08620dc4287815f04962f142598a5301ce04942c28007085a0f142c0835b00b61dd42b8866b05462f2c34982808177161400380030a9e02dc21683c5178a25940b68ba910da039c2f58311062615c40a48241060102be019808f01f600b42a78003000e02bc18c842d017601e409287b6817700b42a78033017614cc0b640bb81f60194016854f015e) (ReplayFast.packedGroup 6 0x16142f3870704be015c1614143846a00cc00e800702860534103813702de026417386f8840f08d402b8033003a0c642c0800702de02640498b6b0df202d42dc82f512721244057416f830205ba0a6c143046a00cc00e8181000e053418c8433012605be1068958829b050c11a80330ad24d344ac4143803a00b40c080070b0a050c0a6842b0632411c2a68137051609941e482e71992089c0498208829b050c1e580570116007401684810b02001c2c282dd14a6179c18c8707085210b41b882c90b72024c25982531c8a04746ef8f1b0ea23c520a1c057006600740168581000e16140a68143012605bc16e8a530bce0c640a2841506e216e4259820704a6099c35d821312cd099e045802d0b02161496a86ce84a706ac3cc42138ba2022c019801d067a06ac8e3890d12d6258c4b8897502e2150c2628822840f00cc35e826682df001c00e814d0132081c04981430ba200b434d84330bc60c642988547026e05bc14f82a9021a06ac143414d80ae00b40c08585029a0c6409b82dd04ca05661738a76829b00cc2c280070ba200740018181082a094c52985e70bd61c1c86d88790496082412f8075042624344b588a512ce257c2a184111caa0b6c3bd881b02b204340a642538006160416a842f0bf60dc41ad808f830224e44b1808f10ee318a11ac0570066007401680030b02001c2c281e504a6026411a82650bd60c6416a842f086610ac1b8835b00ea0f141604235800e00740f2823485830b3c0198181058224e46ed81a71ddd0b3e76e8edf1ba20dec4b142c1806606046a689391ca6069c6de42818b0a17ac21980fc84cb15342f7425380660074486808512d507160c081ef208a40fc201896a80af07140f2805704a509860fb818104c1098e0f2826304ca259c1ec83e11e21098e7928d4d054508861bd8379026107160e2803312b1071602b801d0302001c106822304c6082c173813702b7140418c41279cbe03247374057824e174400e802d000e161434d85ef0bce088c25b815b063214c42a3813702de0a2c16082e7053e0aa45c1807d012604340e28057111a019c110415b8b0a179c2f78181000e0b3c34490db14ad049e00e802d0a9a1c1c38090c10632049c59b8520824f00b42a68319030216142f587a9085e10cc3488a5681ab08c42f540bb92b6232c070896c8117022c05d80d50622049a06ac6ed0176022c2c286c916521b2a05dc0bb02b6007438090c1166e00b40ad8701017643042a6801d00fe035209ec13d1e9218844d440d58b0a0c6417f82de811702ec0ad801d0502022c38090c101d9022e00e80bb050203540ad802d003a02ec045828105160be426880ed18d60c3217cc0070b0a0c6416785ef0583060416042cf859e024a140c08b0176056c00e802d0302001c2c284d3050a0a0459e8093051642dc2f482c185ce4372145c58502de0b0414542818176056c00e802d0a9a1c1c38083010631022e016808b0502134c2c286cb003a02ec17c80ed1ad60c4437642f9805a1344635815a850304dc05d815b003a060418c828106220c7418d82f908d20722045c01d026e02ec0ad802d0e0e1c046b5808b0603161417c82ff8bfa214217ccd6b166e0b7e0c08889039102ee12380ba859b1c5438b8a2e850f015c110c91f13f20a1c58740bb844202ea02bc057059a05643bd877d0fee225c37e8a07196e289202bc9211252147c65b83b500ae1fca166c17105fe0b8c16d8a07146228944e08417104609ec26488e6817700b405d84cf02b600cc00e8181000e161418c842916d610bc2f588790dda099e2e58966827b189c7a440bb803a00b409e8267063a0b3437680ba85bb15342f342cd84ce0c8c18a813d02b600742b782c385923c8a133c15b005a099c26982c306220c6c0b7831902160b26001803b05aa02d440742c385860aa40ad87070b0a0b0414042c3827a099c0ad802d09a60dc400e80030b02001c2c2869b062606ac0828b0105860c6425982c908fe1bb4226835b0d9e0fac40b829e8593000c2c0835d0b7619f436042c38b0216ec1b885d1030216142a684a30bde11ec1ef82091282242c4a9895700fa0b7432785448517007401680070a8e0a2a160c2e70bdd099e09e826682df05bc15f8136824f0b2c093413d82b6161409e870705da17ba09ec02d0f86000c2c080e9007a0b04266847f08f60d6c2518319085a10ac09e42c1800600b4074803d02b60dc42c087c30b760934240818106ba0b0449f89531192252c62f80e10c4a3b3c7b08f8114be3dea160c02d01d20dc40c0868f07be09bc63e8c650296049c18d86f68557267c2ec897a8517299409b42818b0a32b2139c0070b0a0f12133c01d01d909960c081f703e2394a131c1810446071c189820a84c307bc7f3415b803a16140ad86f906221bb48dd4253803a001c11ac0990db908ce1b880a2845707c478b4073830201cc773422182de47dc09b415b800e007404c80330dba25620abc02f01d905162678431063104de01685850a8e36aa087c1f712b102ee0b7808b863201fe26980ec80d30f140514033803a00b4003858503ba00cc115806500d2133c21883190a8e15340b786d1025e0b2414f919b05ce0264062803101d901a600e8069000601fc01e808b01aa1c0a034c1dd00660194034807f0172022c08780ad005a16142698d070632)))) (q (q (ReplayFast.packedGroup 6 0x3eb47b48ca921091c1e11d89988e0b091c00e82490c6205cc4cc43178da2091c00e82490e0a0a5c1538fb50c1a08ec97189ad103e0c5a382c247000e27244e6899908060d8c56d89c5012600c407746fd9a123e4237bc6d1003a09247c88d371fe11bd6368801d049234dc79f46f38b0a17bc05146ed918612646ce46e3a20e3dd2368c01d0d9f3ee4366c0c91ee91b261bf879308091b161ec81870f124c043a2912720911b063348cbf0cdd1af60e9915926251aee42f84ff08a51a7e175870c878317041e04695802201e2349c39906ad1a46251816914e11a3e00e8ad28d132a44079467d9bb607bc709467b801e33ba063c22f085a018c01280c68c633eac14b907c893f11cc2274495a6de125424f440f8022103a300c5690ace151c31886008cef06040e54675a4b2349c9c14655871a1634183465199e60502112d1e7008a447c0498225273d0e6e1cd835a8beb1c8425485f48c971fac3e793468c83315c89244778fd611da31dc57b081a4eca2d7c7331bd616bc0da903481a303441b88373099e17042cb83c08c7303247b545b18b622ee2316c3e10b6d18961f0862081a303448f48acf06e601245e44621971e0cfa30cc70b041217ba301c4ff06310c261848b828af341bc1d8c2971f510c261a4870b0bd60c5474740d1990e2b841b8837306ea0c241d8857901a2180c3d087cd067e0f8473480cd1cb5034630c845f06ea321c31086030f36450c06846219cf63e5c1f081390bfd18661ba83410f9643cc301c01d07c6133c2e081d303ca17ac21786008af32b841a385791fb90ec61b8801d0612170457083e306e6133c1d883930c010ec61b8801d066a0c243c785c10b1232c457081dd07c60dcc2678c871f920ec45d3842f1fba0f040a485eb0bce24bc35d8b530c063a9c7de8f7702721cb45464605803a348a184c5c115c20dcc1848fbb06e2133c70286008c0703347d4460186320fd42a383c086130dc41b984cf0b820c249b78b830e0a0c622ffcc9d067d17860658f428613164418445cb84763fca2e3c0cb019a3cfa2dbd17503a516be0d38dea8b3737540f78e0c8b2f0dc41b984ad065515e61b88345174e0dc22b0d16324cd074605681d08ab7094c63a8d768aa71e843cd87450f9a450c028833f0036061a2a2c66915da4b8a2a1c47b06b914f60238aa3223e02640b485168a731224601452b8312149697393408a3b06d41bf8acb2681065e28481968a2b1834971450983ca447a280c45724110236000803d006e0234112923c89fb44041e9926c89f3114422a83370b1648dc69883010cfe11c42f08b2d074616d227ac40d25923572279c40321cd13b60248ad489d74dec04f848109cb138c65a44e183e2358a264c01d2321130e1bd92d0897707940e944b399e2061a246c00d081d11de3e78ef088db134c823446989a2116e2169046887324f449d800a81ff131c07f4061919229e40309216884714ec1b184b90919107602280988837009c21880c688271844419441187c228e40c3440f866a48521f8c57d24b10b762c7858d0b022e042b782dc87df11c424b844e87c7170c61d404d809a1b9a1dcc3e9063d021e22d808687530a145d243a5874a424c27b907e874b13cc27a9088873f427411d8f6e8717183c30a90a487130c4c0e7434d8812213219ec1f918090c9e0ee83f30be639fc5cc430f8b76360c2da43079b0216d2115c30704563baa183c1ef03ee40da181c3d322020cfc22b83751fc10c0633f8d310cda0bc437941ad86fe06b4410881485ff135459642f9a4ba1462171c25d01e50b7e33f858b07b616ec21783a8831306d40c442dd86623b4a167c2b1060d0b0e2c58d4e83bf185c0ef42c185c6151214fc4c308710a2e8ab9176850f15a454d413d88ae04f2140c2b70a4909fe20e8dfe84d3012c6a64267866a35ea132c4d7243501de26b807684a7162c53f4239857e320a11ac4d5065508a63088866842b19fc2c5863d058a29fa109c66d0a9a19aa103c1dd04523b8a100c1ef0806064c8ca83b882ef184c57f416f8f121e840c3818b03aa074c135821504720b4c3dc415987a6445c88084e50f961f3c879882722c607540e985cf030e062c169821505621b8413590aa829b0d6c5b485db0cfe15a46be8a368287134418c408b885a460a02bc42d07e20fb4031835c80670bcc17680ec805b06048de87351c010076016801d0066015c045856709a2160426686430c7a1b4c37184cf0ade134c2c281430b6a16ec6d382311afa0aa438385ef172601fa0a1c237000616045e08143156e09fc38141438302072c1b8893912c625b48de82691c0104de86d824080af00cc00e814300ae04dc2198081921a25ac04088a4826f015c0a1807d003a00b42c28319026e01d4132820101f901d60c0815880af050c03e823500ae00cc00e802d0302161434d80750632153416e820d127624444c2898f01fa15c44ca88d308362c3c44a885521b217e44c085930b2e02bc4c8803103561e643328b3a80eb050c03e8057011600cc00e802d000616040c080070b0a1a6c2b482070502294c2f390db10f21c1c104880f04be0534214807502de08f41c983a305122f3493086750f020a7c321844d0e3505be2b48207028601f42c285e70e0e0604529801d0502436c0bb414d830215a41038a53028601f400e828121b6) (q (ReplayFast.packedGroup 6 0x74124800500ee001c2c285490a2e0f1422884d701ef2af4033c1dd12c1017600e8249000a27344bf80f900ee1604003858513a601742a48b050bc6145c1e28373139227442288235138a16d41b1859520e9017600e8249000a273403b86d10cd20a6c7db83650f3a1e8487187cd030240b47fd89cd000e16141e2837313920f2c83d836303264f044e2833f034e42648368e2f068a0e52002c0f900ee001c2c2806700ba0f140b8854b01ee001433490bc800b001c03b8585078a05c42b486d1003a06040d5816b044e09f40b480050dca1bac921867f0622097c098416986e60074124824f02d109f62d68608849f007431882650d42093c50d4265943a0d8c4f4416b81f2001c03b8585078a05c42a585e70df20bb40794131835603e43688bcb04ca3fa413782a681ef007403380f70da10176368801d00ce017407bc9950d42264c3638958816f1604187405d803a03e400380770b0a0f1455a83710c620f2c36885470a2e1604001844d00ba0ec4240855d01f2151c03b873300ce1b4400e85170b02000c226805d0762001c2c283c5156a02dc18c84d1079603dc2da85bb0be206845bc40b7803a0dc431880070b0a0f140c0856f07ce10ac216816b03ba179c1bc837b12e62294106849100fa04c2033c0f900ee1b4400e80030b02001c2c285490a2e09f4226805d07620f1455a83710c62019c1a486bb092e19840b58f2906f203da033c6d101f200742a485170b02000c13e844d00ba0ec400380770b0a0f1455a83710c6226041bd8d9511d6262414b82911d9603f421680b708d2019c236899111e2212446742859306262419d898084fb03e42a48077000e16141e28171803a03e428b845106e618c403b823502e22af40b581dd227905c600e845106e618c423882470e6a36920b5cabd070504464c2898b06c6260207cc0770b0a001c1e440e39f5a037e0648f6880ef1b4400e824901c601dc28d80df0e5a34dc7d782192581037e00e851b04923eb408883a5139d01de07186d1003a092403b86f708a6037c07c817102d627244e784f7076a3eac4e39039046a0dc20b5c45508a6133400e863102d640e4885837082e31b4400e8249030234dc7cf416b88aa114c26684570da200740c0863101ee40e41b881a906320dd41c9939b03961abc4a740f9a1da41c206fc07701c61154240845308ae037c07c86b902231b4414b8fac81f31b44357857b254e1f5c1b683b5023e3eb206fc07708a6115c071801d049227244e780f901be14d4368882f21de4a9c9cd887d21e6105c1da851f06ee1acc6a28fad0f7e45e457a8cae81f3007412489cf08a6115c22a84810da2000c00386a90d46275c4ea8d950db215345da891b135e105416d920906ee03e47d6811118ca23d207cc1710a6a100c27484f719b248aa06fc6d10302408c27b8f9e80ef10dc07180df0da2007412484e30a3215242a585470ad2159c81c904b08ae01dc7d69071052e27244e68363273627143068611074e4214698908680ef115c29880e30da200741248077143a27344fe89270e261aac16b86310d4205c420183f7143605443178a19254e4e6c1e884c5245103de36882971f6101de36884570a6215a407180df003a0924001800701ee191c33481ab01f201dc8058169049e1c540b5891b138a05c41b184b9091620245e39116849f007412489d513ce0d8c31840f98da2038c00e82491a6205440b4824f13aa28cc31886ab01f1093e00e82490da205a4071816b13ae1a7407c86d520f105ae368801d0c621a9407c41699392281c3508a0482a3007437240f788ae1b4400e824901ee05444e48a070d42195c3268a05136a280c13e826482a31b4430880e301f234f46a0913b27360f341e8842281f30d8c9cd40f7830205ac81640e381be1b4400e8249030216141d88fa920c6407c4e48d370a3614642a485470ad2159c81c89cd20c210041b19069138a179c1d385ad053619a40b540df803a0c5c06f8ff10e0e14642b3874e81bf0c5c38e86d1003a092438b851b0e5a1bdc4e789ff01be28541b9863108060d8c4f080e307320e7418c80f7125205a469b8eca81ef054434440e38302072c5c8894e81c3000c2c0835d06be133c19540df8da21cb438d86f501be269407080e31202052c163897081c70074124818101ba237c0738c4102220a147cf81a7129d03864d285811416190c32280e101c6167463288c081bf007412489cf0da2000c2c080f706ba0d7c50584cf08520c642a68a250d42288c6328bcb12023b3406f88de81ef185c00e8475188618d437488df1442288c07c80f70d42289436c854d13720c64168936f24d6191c33c8737049d1c5e18b86d1003a000c2c0805d08de11cc123874f0dee1c5c37a474f803a14642a585470d111cd639986d10e1f0a5c38782a68e6700746b8471d8da200741248df31c4a34dc14b851b0a32151c9bd8c5f14810c5e37e83170e0e1bd437e83170e0e032438e80cb1f5d1c6e36882470e362694396c4f109ee3eba38ec6d1003a027c37a82470e2f1c5c38d89a50d4e1b944d5471b8dea1b4400e8249047634dc7da47178da2007412489cf133213dc387c23b1f691c1e368801d04923eb414b89cf074a027c7b482470e0e421218bc6fd0da2007412480030b02146c28c85490a96151c02e903926f6115c1238705062e) (ReplayFast.packedGroup 6 0x50c22840bb80aa443c001858109b613441b8835d1b4a42a2055c617048e0154052826f0356001400385850f860dcc077815d0fba049433183c900661bca052c1ab09ae029418c91e108f5029600284d70632140c23d405582a202ec03f858101d6078c12a80550c7a11440b8813d1a8e3dc202ac01d01760544177800502c203ac0f186690e1a09543238319096a057403f82cd000e161422b84d5014a091c3c08a2d01f240ec30b8ab908e217ac0998513078a0f2c055801500aa1c0c2c980e10756237446c88d511ca037446040e1859a280c4828a1913ca28bc06ec53b0a5e2312055c2370302076411683ad0df602ac07040a582a2078c12a8647000a02ec0b08319096a03ac1b9815d05de01fc0018581030218fc05280dd10f2092c5c9819900721bec08e8c5f049d03760a880bb01d60dcc03f85810c7e029400e82ef000a05840f186690e1a0c6425a815d000616142f580dd007a097c1d682710d1a040462f8763133e25ec454873104fd03760a880bb01d60dcc03f85810c7e02940f182550c8e00140b08319096a0574177810d000606040ec84830462295c00a80390b26030c0258147049e05cc1369139020203743b59168849f36944cf89a9133609d420c89c283c7001405d816106320544075815d00fe007400185810b0a24d40f187dd00660c8c11382770bde18fc12784d50b7600f412f86070ae202ba0a8c0bb00fe001400e80070b0a05840ae80f10632133424e849b126a00cc0a8812507921bca0a8c5810c7a091c09e826f1ee10196163806524bd02ee002801d000e02ec0978135057a054205dc07f003a1604003858501de151c57e83190c7a091c09e8f7104de126428983c51486091c05d425f848e0dcc49f914b02e508d62a383048183001406091830839054615082e501d9042600280071b3d038670390f71c6902de26980e50cd901fe00e833b074a0014003807f248604ca03fc33b01c200140ae8317058a0c7400e85850d8e0cec03f80b70e1a00140a883190e1603840928647096a16040c08209093a17ac33680e50dca472430b864305fe16ec0ec8015105a08d2070c3a5000a001c096801d248502de2a88549070501fe0a8800500fe0424335825f04f2153c070831909a60574019828320da0544084866b0b0a09e403f854f0632134c002815d006617bc141909f02a204243358279090201fc2a7825f0632133c1b8800509a605742c280330bde007424c884705060b3c2b880b703e20a1205bc58504f201fc2a7831909a600140a884cf02ba00cc2f780b71c350b3e0c090411df22d9482b42838b0a17bc36e836284f3097c228810900fe0544002801d0b0205840788319029620d432182cb0dcd097e084807f000a0e9c0b082828253032c7b9410980fe0cec0a880050006097c13c827b025205840ae80330632135401e81090df60b3a1d3c54f1769097e0c0825f01d619a2094c01d0b020c6c13b86430dcd01fe19d83a502a2001400e85810302001c09682cb0dce0ec418c83a7176a190c03f8277025101fe03f83a687630cec1c181510a8e0e9e334813701e50e9600e8da08707001400e8007025e04d416582a086cb0b9487d4363932a2644327897c8677007418886ea865700140b0801d0302001c150825f200604d218bc01d0dd5054600e81510dd50c4e00280070b0a365a185c13101d90afe002800702ca024a0a8c151000a060400382cb057e04b4099854b1d6900b62c285e907020dec85c802d27510b462c285e90b0216e44a285d5015d09960ee8858827b04f413289a083b309e40ec42cf8b0216ec71481810157166c05542ab815e3924857882b217104262b78323021230ba14dc5810b6a000c0c0811d0076406c82890b12176392c0d3882a84fb0c5418e82a082e305c41204273803a096e15c82a0849f093c12d8265827a3d243118a0e84b719a42c086432146096c1ff898a84b7060481581ef1e11093e4d18999134225ec12d89ad135604f41698527059d00664c088cf0032229a11ac68710ba25d2113c01d06260c6c150419383c603c408487f082e30b14185416b855626b20b4c53b06c61084405849282971364766413783024d4a098c00701320bb437c4129893a097a07cc18110f204da07bc2650bb20442019c1810b0a0834019911080ef03bc36c80ec80df06042c2820d10f2436c5c985e680cf15c407e8de0800b0074003858500ee03e400281e500ce1b741e285eb0bde10ac2a483190dda145a033c06701f2007400281e500de145c22880770b0a28f41248007078a02540b88235085a27144e489cd06320d8c238870480df001c6194067800a079407c801d000e151c28b806700de025424c845a80df01dc07c8067000a00742a38517089a07942c286dd0bd617bc215846d0d761c2c1888313048200140a5826f03023d540f78ec280cf09cc03b405d8b0216d40018181007204a2002c005003a092407c805d000e01dc2c283c50a8e03dc07c805d003a151c24c851680bb007412480050262275c07c805d06e601dc0038585078a27240b484db0852180c033900b0b5a27442f385d300dd019e1f4806682d3001400e82491392001c03b8585078a273407c805d06e61b444e283631f560d943d087cd02d21144066907282d30f2c22b84d7019a0d0c839906107ca180a098c0f900ba))) (q (ReplayFast.packedGroup 6 0x2c2c6a9807503ba001c2c283c506e63c7c131811080eb0774087406f8cde00dc0c085850982179c106857100de0a2425e909e80df00dc05e800303862c5a02dc0370ad2001400e8003030216141be870d09ce132c2f5887904121f4c11182c9085201568ee86eb04c900de002803700ea016c02a80f3020e1e5202ac05500fe01bc03a837300b600dc083831906261bca03fc03704f6016c0028007020e039418c8549026a04bc01e832080b7016c03a80370ee601fc08540a584c6256203fc075015611441b9803700fe160426f84dd014902ae03a805b0ee6310401b405b80ea00dc002805b09b202aa02dc075006e001402d84dd01570c640b0868880b701d42288373006e01fc2c0805b062a0c74191832b0632137c052c14b1b6616ec31e80a480b7000c2c0835d00aa00dc0c083fd018a02ac2ce805a815701d402a858500f242f407985ef05e204da03cc005003a06042c2816102be186202dc5810b7601d41b98055006e00740c0820d0c0e016c14d893501ca12f203ac03709a60c6418980550a8e153c00e8005000e04d40de85850a9a17bc119803709a60c642a3854f003a00140038135037a00f402a8075111e03f203ac03709a60c642a3854f000a001c09a82270216015401b84d3063212b42c2854d0a8e153c00e8005000e04d40de85ef062601cc2518075044e04bc15e824100fe160403c847b08f218fc1d0828880f3001401b84d30632153c0038547026a089c09782bd048216142a6801d037a17bc02a807f0b0219148f98adb027a05ac79a4075806e134c5b34055806e001400e800700aa134c18c854f0a8e1074038c1bd0269015601b800500aa137418c8165057e00c43444055806e01fc002800700f2015426f83190212059415f8135083a152485e806500fa191c33781310ba201d44b7896b00e224744f489c50d420b0202ac079006e001400380550cda19a413d91f502ba447c2e48549025a2b6418c8147020e030202ac005000e02ac02a81630131015605582ed00a902ae01b805504f61f7409b407980f202ac05d407980f200dc002801d000e02640b28319018602dc49a40c3844e0014334830d252902ee01e82e701ea1be2055c079007a089c1b9803700fe001400e8581252a057488f90bd0b9228b40de86690fe218fc2a485e30b720c6446184d9020e02961ef825e80f3089c03e8037000a007426f831902ca107417386f90542174415d8055061a191c4b7896b00e2258a03aca0513ce286c038c4b902d1015694a8004806f001402a80dd006e12dc03881330632134463f407180aa06ac06e803d000a001c03884d101c20c642a7812f064243ea038c03700aa06040d580dd007a07242d9807101ba0ba4077407181ba00f4001818100aa06ac01b81c70072030c2c28005003a160400382a1155a0af403c80ef02560f241f68057014a058455c403d803a09f201bc0dd0156015403f803700e20c6426884d701de000c01e8005003a048c0958b8b01fd01c606e80550356040406e8055000a00740698071083a03ac0de407181a6000c01b803d01ba01c403a83ad0df603f46ea407180aa06ac06980bb0626159c0018037007a037403f801d0b02001c2dc87090d3203e41508273063a0af415d8645018a01c492e82fc81f3000c01b803d01ba0c5417280c501f612ba01bc0dd0156015400e818109b60c6401b80f90b5a04cc092867f01a61c241068143057a0a8418a82eb018a15c407e8f34828701540d580dd048602ac7b880a504dd04ce002801d0b0a059420e82e7037a2bac37c412580aa136c18c80dd0356040618690fa81f3136c18c81ab0d2e1a0c1d7403780aa136c18c80dd035601fc001803701f21a5c34c8683201604041b2801d0b02001c1508273063a0af415d8645247a0d1434a410180aa136c18c80f901a60374002801d0302161420e80b305ce06f41058549170503e602a84db06320374002801d030216142d683a101f2059420e80b305ce06f4575820a81f3015426d83190626037400e80f906ca0a8207cc003000e0c7415e82bb15e248f206ec0f9000a001c06e813500aa06ac00181610632136c26880390e0600f4342819281f3001c06e8585079201540d580f90a0a12dc8e28371044608bc2f58095014503e6002800701ba04d43ca80dd00aa134426d837109ae159c0028007026a06ac00e858523ea03c45ca87dd00de1a0434285ef048e097c2ab816b015d03760558055035601fc00280e101f204942a5831909b6135c06e88350fba1a0434282470e0619dc07fc5810302191413780ff04be3d840d38f5281ff1604322826f1bdd03e602a80eb81de03862a3814280e73b9c0398ee11dbe10044c240ab80aa02ac30b80a481a7058400240bb96be0012055c0ab00aa037405d8f6b0c2e091c03f89ab1e8e268422e86d5048e06ac00e80030b0206047be8f6306ba136c38f8699127e0e540d38df08177015406e80ab00fe02ec30b801d01ba3dac1c580030b023dd47b2835d06be136c1e5831906261b6c7b440bb8c2e00747b5838b000e161422e89fb11b628447ba86d7105e4a9c9cd87fb07960f1405d8f6909e2282a05dc71504da05d47b584e301fe4eac3b38a728157185c02a8247014a02ac46d80d3134102ae02a8617014a037412380ab08ce11842e580550176037600284530a06) (q (ReplayFast.packedGroup 6 0xdc00280030b0206040168017085e10cc215837106b600e42e480190bf6072c37d8031003a00cc0038945114625240418dd906f2375a003c033006e005c219802d000610bc01c80050b92001c2c2842b078a060400c85fb03961bec018801d0cfa16041ad83710b5e318c1e989d8806700c400e8037002e10cc016842f0302000c01c80190bf6072c37d80050b92063c70b40318032001401b80170866172401685e30065007601b8017086600b42178181000600e400c85fb03961bec003858508560f142c0835b119e24ec4c189811c1e0f4c3a94019800a00dc00b84330b92001c2c2842b078a10bc0384017805a00dc2b78415000a161c00185810302001c2c2803b0062005c218842d06e20d6c1e2801900aa447c2b8801d00ca077405c81cb015e0aac168808100c223b44a389511292255c08e84c702ea14b438c854105c206ac34b864723ad007601d803100aa15c400b8019006e060400e80b9039600f202ac017007600b40c0820d0c360c2a00ec037002e00b401d80310032007411e803d815e24e200ec037002e00ec0188019085a00740c0822f03920c6c01e4019800e161401b842d078a10c42c081810b7216d40d0822f0356071c05a80b9041a15c4151801904d23c9200cc72500fd005e01d8031005a00dc0028181000e16142e4820d0ae2005c00c805508520e4403440558006160401c821d0b7100660c0820d0006001c00c8039039602bc37d88a3129210e40418de0803306041068003000e00640e580af0dba10e200cc007006e10a400182070479005e01d8181000a172410680310ae200b401b801d0006005c00c80550cee00e421491dd0546206c921885880ab000c02a80391c55015601b80070b0a0dd4214839107320e8c1e28e3b1c6e37842d38e40806300dc2b4801d0e1a0bdc0184019830200ec00285c9041a15c4783803b030200142e4820d0ae2005c00a81cb034200b401b856f003201542cb805b07ce071202dc181041a0a8c04e88a480ab09840c0820d006e0014001843523ba0e641518411045500660c0820d006e00140018019114e10a404e91dd0545005e0168017005a00dc11e803b030200142e4820d00aa057c018806680ab060410680370ad2007438685711c5500ee01b8005003a000c0c085850bce17ac17a80310076057426588790fa6015201ec6eb10b1005e46588a5002e24e201dc01d006e15a42c285e7005a10a4216803b01e22e5402e403b806e10b401684290b0a17ac2f3801d0ad20d24330805c806300b400e8076805b00dc001858500b600b40828031085210ac216803b007a179c2f582f50a4100f601e800700b600dc018842d012615bc2cb842b085215a40c0820d01fa01cc55e81dd12d624344ac896312e646cc115837900dd01ce01b8031085a016c0038093030208342b78597014500f601b80310852000c016842d0076001c02d80930ade165c2158569000a00742c0858506ba0f941f581dd102e144c2268e4501e6091c0cc85eb01fa01cc56d895a806300b401b80030b020e6c02d802d020a01d40038585078a00dc0c0807916d600c41c9803d000a00740018181000e16142f385eb10f20bd415087d3025a47749304079800e16141e28037086a02d401780790bce17ac17a82c880f316042dc8181010208ac03c8a0113b625242cc8891027d01e604085810b720dc403c808f128a242c1bc808500dd023e0c0820d06e2023c48e81db010a3bd40d48072811f0de42cc806f010a24b2040c181041a16042dc8371130a263c4c0893b0b3201e63d38079218e100c85c4079881a10248594075800e16141e28037000a000c2c08181085e0b54219835b14ae024c2fd820d040e03f48ee80a4805b016c01b856f0ad2001400e80070b0a01d4016842b078a01e42548513016d01e60038585006e10ac21980930b02000c217835b0ad200740c080790bf617f485b86190a6602041b8808e80f3001c2c283c5012601c61b88181007b0834051402d80b600dc0028007017600b41f283eb0156205a016c071030201e4106805b006e02ec21680fd0ade165c2148569000a001c016813501562af40ee895912c622944b980a700de0884115402d8302083401b8569003a160401e869f07fa15c42dc82d11bc200b478b40bb80b600dc2b78005000e16141e280ab016f04d4113810a815701c40c08079041a00dc2b4801d0a2647a4051407980b600dc002911f0b921be405d80b106220e5a038c07500b600dc2b48005003a001c2c285e70bd60bd438584a900f2172421683c50a2601c203cc5850bd600dc2b790db021501d602d80370ade1a22037c21b1e39016e01b856f00b605b402d80e701ca2d64002815f02ba0604104805b07fa039c1b980e5006e007449a807900de01d477c8ef51df63bb43788571140e10bc07b4075800a057407280e700b606041fe815f0412007449a807900de01d403f406f80de01d405581ef132a34144be40ab9c9e2eb480e407586e600dc00385850ae21eec0fb842f085626544c2898b02220f142048657216901be1b98037000e1614783857108560f14379405b81ce00140af80e502ba00dc0c0810500b619bc037820900f20aa403a84bd0512139c1d1857100fe3c1c1b9907703de044203fc181205101d601b80030302001c84f8571085e0b54219842b14ae) (ReplayFast.packedGroup 6 0x3a5c1a38457166a084c254907a842733d4830860b0e75082610491e9042303446e54209841241cc5f38a6b1dfd082e1a883c0841341d406891e92199081e200913283c74b8c8a1931283b70f641dd41d9836a46fa0e7c37b18621ce43e840c188e603020e5c2db0efd070e1bd80dc835708647d741838752073a03fd1e91bc901de33f8076801701fc005806f1bc90546198814302a101fe0d58c9703863eb403f8faf030602040e541838b1e11cc0a1810f26f6027c24084a309321afc18c8c0d1a4a19141cc823704820d5c18e8f8f0b7206847c881831f6631443c141d78a4a4c4a03fc07f1f5502060408fb6839701ec7db41c987a6192a0ddc1fd0375071e1b885ed0b624c220e1cc97038501be254806e8387070c7d741c590661cac942884503ee357467484091d81070e0058fad1f223ea40dec559259906ae7c8800b1f6e3ee42b084128333100c6184193a24e4b320c7c6b7077905ae200857b22661f5c32e40dd86d2481c3ea84570fce468c229400b80163e7a038c58f01f1002e06e807100163cec7a080f30f3d03962588c18801703747d680e500e2002c0b58f411e7608643cf416b82863ec40c7816a80174e5c005416b9f323e547cd85f303e210042ee92b521d2212c221913081bb3ebc03880e5001605ac06e8721095211bc22a80f10a3103760b5800b00e2039406e8f90831f2fdc7d940dd9f620cc439084a908de115436086c301f22aa4581824d25161e348a180dc830336c40bbc331001e00120b5c00b15060392078c5490d81006600c845080e3325c03840b7880203c43f283bc80e303940058faf1f2202dc08e81771f6a05ac79f823b0e4212a4038417788e603141cc937b046a114a05bc58d06623eb42648177030202dc2c68331099212a422a84e31f563ecc20081f114dd02de7e780b71f8506060f088991bee298c7e741778b1a0cc42648f971f36226405b8f9482eb10ec1b5417196f6061a0b6cfb502d718347dc407188ae01c422a416988820d02072cc9701c9059622e80f68007000c33d41638006103a0b0c0030449057e00183e282a3000c57d414b800620020a1c0031a5904fe0018c14827b000c1334137800615ca090c003024104ce00187268263000c882412b80061e3a092c00325a5048e0018cee823b000c9aa41158006494a088c00323cd043e0018c3a8213000c8ed4105800649ca080c003246d03fe00191ee81fb000c8e040fb80061e8a07cc0030b1103de88080f58f9a05ba079c60f1f6903c60f88401010903be2008c5c81cb03947d740eb89622afc2d489f081cf0f4c0b787cd224e440419f88190776118c23284190a6a378a072c00b1f52187c7d640e187a6156c22b84fd21ee1b4c11b8bee81a712a4032c06508a902de0f8840103a61e74042c8451ac1002e7cf8fb7192e002a03cc3cb1aa5002e7c8800b00f2021406980b71066458c06ecfb11f6a313479f40d39f5e002c0578078810b3eec06980dd0742021206ecfb91a1e20bc418841322c61634042839508ae3ed479f823b277a18a40d08d8681a73ebc2398395018a0dd46f98d0f034e4a144308faa818b0d4c58c937a810b3ee46f981a71f6a104c8b180848187100487340afa6f62c6404f400b9f6e3eb466a800a810b4ef479f400b9f5a021400180c31f2201e41988fad015e003c0698db1001502be00180af1a5a03146fc8df51bf617cc20081f110dd03160018c3b0b1e069c062847308a6114435f8d24815f02bc069cfcd03520312061cfb700f23e4464b8fad018603746fb81e11aa63f0c1e580d3000634b451d8fce81bb069c06280d3910a3f42062c0031a5a3bdc7e740c39f5a01ec04080030b1a0cc48c88473072a37cc5318fb28183114c22884e309024482057c49526f501e67d48079015e10dc6138fad1f7213c496040af815e3eda05ec1f1080202f406086ab0d5e177c93783bc818310040f88f4503ae1aa408a40bd83e243d489986ad042102ee1e98d2e815f01e405740b98fea43d205bc60b0c223f6a057cfad015e343c7bf40af984e3f54055c3d325822c9435391fe814f0f54789408f87a60564220843e80ff47a47d740799f6e01e47cf807f1f523eb40478f911f623eac051c1a906f20d3a047cfa91f5a028c047808481470cdc7d7408f80061e3c7d584fb1f6501e603c85e100ff3ea47d681771e7d01e603f8079011e3e7c7d68fb11f5e06a496c8476811f47a47cb40799f5a01e4051808f1f823f64052c45d0c1e2aaa051c0790d363eb40478cfb19fa3e747e08fd31fb215640b7408f80f23eb4042c07b0103182c7da407980060ccc34d8fad0c2e1e3c03c8cd51fae33ec67e8f9d1f4a3f040ac83d326d6454c21e917c80f33eb40f0807880ff47a47de407980060ccc3c7807923d23f3a03ccfa91f3e3e447d78df3034e4e8c8b6847680ef19ac1098b05108501d6007838f06de4dbc2558bc080e70e3455f406f80060cdc12e855f08aa19bc037858880e31514037c5490d861462034c7c715a1019e0d08b0880cb000c19b84f9246e01863618d3080bb14746a5852a80b70854120825280ab248c9548404807b4d8c2008c228077066c9a683da807309746c5403783f22be2019c4710d7500c61bc85a6805b000c246401d89024dea00cc70113e2135c3604017880207c43644007889a2ff2002c00b0007))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc1048b4303ca033417ad11f001505a63e4816925090bc605680ea85df01140bb42ed99aa3dca175c40105c10ba665081df08be423a15fd33d211902b60568073057e0b7e287833705bb01140ae8111027e052c02f80928583068416f4267866e143c098814a815b02b41338073057e01140bb858d0662389c0d38ef709924232133c073057e01140bb829b034e032c77b819584d23dba0b0c15d02c102b616080ad20ca0afc039820904ce389c0d3837b1ed61ce43e8878d26460654168c481049a4a52133ce2720fe099c83942c18582121a163c12b20d10b0616083d305b90a6e0658de8815b0afc14d82c705a201cc1748e9b00130494056800885d301140658e6102ba02b404942e1a50a44cc87c844506d90b46170804b041241947b583d5083e1e2c846908f05a204aa170c48707aa0b7698d84410892445a163c2c703c241ca163c0cb03c23d9a160c20905050afe163858d0412002c03982bf0d1e0b0406f80c91ede03ec73083d914750b0616382091f760b02163c2c7041208c400542c7857e0b1c104800b05ba032417482eb01920cdc7b7812b07a60b82175c0dd06f637a2174c0c9066e01cc0988e6107aa107c7b7812b05c10b96089805285c303247b885f5110a3dca16ec20901c50b6e8f2908485ab330c3eb8c3085a30fcc0ee8968858f0b1c8f482bf857e0b3e10482cd8c72002a164cd1725c90b1e10482c184e2002a09dc13b14910afe10482bb819a002a0a6c58b0742003c0a642a39c4a04c474c427588e631f207bc337024901ce104807301ee3c0478281a904ea002c5fb8f07030e1e243c291430f9a449c87992e303a607941328f0b044e22147818f0918fa3bc42398efc84cb16fc125c7010bdd03de5358073041209d4005908101ee422c63e845703de092c15587cd2202419c2398d008397129c83a40f780e603ae0658f6c811f30ac0c5407380e616fc151820904ea002c34d80eb0396327c651808f1e060cdc63e812b023a115c78480f71df9023e6518c9f0d3604740478efc83971a6c20181ca81d701cc2df82a3041209d4005869b01d6327c6518eff066604ac78488851e1615dc08e8f0302ca3bf2075c0730546082413a800b01d60994199812b268607843d0879b22864dc47138e2d1f7e3eec2528559110a41b2132c5bf20e64d0c3d0811d0ab24182075c0730b7e0a8c1328333268633543cd914326e2078471780eb099109969a1811d0f4241843e69127269101ce151820904ea01cc1b08b9f04c90a1654e8f0284cb099478381f1165e2d041e583d31baa354c77e42658d36072e0f7828526862cbc3ce8d6314de0f5c3a481cb01110986742907280e701cc7838eff03e2074c3cd914326e207846ea40738546082413a800b00e609847dd93430f361cac8a1937103c2389c23b8e2084c307bc0c6820d173e261c5288261024a3a5a039c20905760afc03982c103c2038413242c1a6864d2c3d0860f0892449c595909c857f07bc5cf9077194e112453742bb99aa04a2052c2b5213d023e052808e856b14e43098bd48557456c0e942a3841209d4005829b1f7e1204780833723d241c49a1934b0f3a2a1487c824d06da2eac347812b210a182c550908685370824144c28320fd0a160f7934b03a6111c964428381963da213fc4811fc62bca06ec40101b909f62c6868e84eb032413a8ec284f70dec2f2406d80da43fa13cc6ff07a6120488e42778c1641aa13ac20904ea037c08dc403023509d610d91e904e109ce1ea8b0684e303247b3426f86620b74264426da0aa1f5208fc6130c1e428a08dc1ef023e1d240448119023645c208fc79d0fca047c8bc42698b7e0472036c1f9080643e48718845180601b48a64085881a07e4042426799e24dc208fc11f0779089e3098f0a8413099c1138ad5009208247c8426784123422127c00f0241089e104824f1fe50826643822717ce08241278fae844f089c1c2824f0412089c781826704d20f1c1f4906484d3170c5478fbc84cf07bc34d8faf078e0f2c0e987a10f361f348a1883b06860cfc0c585cf01b612fc15a86271491089e643824f0412099c7d7850b08a63ea41138fdc84cf321c1338209049e3ebc285845509523b2c28584550902114c22b8a351f62142c229845708aa120419a8e71045a1cec7d9812b0101099e6438209049e3ebc6078faa84cb3bf41088e2084c70cd41e3851100d509867118a6320ed01ae088806b027d097e7d580d11f650956288804702ba205a127cc87192e10dc6248209841203341c28638849707bc3d081d2841308245f3821a848b079404a42438a16027a104c21d041229ac120c0c91ed908f6206833c84670324730423181923d92113c3e5044d08b620692c922a5089e285809f166a089c5da422b881a07e45a842278a9a3022112c0c91bd1088e59a83470902115c56f4221946a3db2104c0cd04121d5431c4209841208760648ec2841308240c6833503de086c28580c9166a120410e8f711ee6182c9a5421d819204340958149041a3dbc27a8113023e2aea10dc0cd0c7108260668208843307c48a74213a11629ac7814209841218e2108c1a70e49082619a85c30426082431c91e917ce08445fb8f1a842329ac83a4209841208448394209866a170c10482138202142c302811d166a084c0688601048a19d2109c593070a) (q (ReplayFast.packedGroup 6 0xe6c18383a11bfa3e4476d8fdf06f60bec57a4307870a1434183439b84ae0e6c1d08dfd1cea3e4476d8fdf013a2bd420681f7010d0e867fe82091fbd0e6e12b83878092143456a8307864a0c1a12bc25705730cdc0238013000908e611c82b886fb143437e4239874e0e1411c83079ffa3b6c5458ffa85731bf40098120847308e412bc6fd00d70cdc286806a8473004c6b7420fa3aa2af20e2c0171fd903b619b850d029501ae03591ca805309744218b0901da2334014825702ba083a076c25d161200a407641b9870e06e20d6c3cb18d104e60ae8e772529018e19a811102ba012464388eb0b92080c03180b100be472c1e2812d0a0e15f4150823906320ae431f84d70c8902de30581ac80db10b42e440179fee04e41be81391fe235e400b80031db613ac7fc806d1f7e3ff418e81c480db120425493631ff61f5c661401782720df41cd8d791bfa0e847ef80171fea163403680b709c60c92036cfdf1af203047fc8ffb060e01b476d430781823fe407d830687430e847fd83a784ba12a45ae43a181823fe4200839d8c1643f2183c60b08021fa4183439b82723fc20c7c297031d0c1e198814a827304e47fb41498b1e15bc1ce868b060d042e085815d152a0a1c53480ec82730e840b1813880ef097403b4139829216347a381dd07363fe46c781391ff90e6e1cd86051ff90e6e306883301921cac8ff80cb1f224da41468ff31db614348fa41499e8e0ea40a483e900222b5c1cd41499e8e3fd42f981dd074e3d1c1d4813987361a6c73a8f47072e09243fa8f91029204e455843a99fea3fe42f983a5074f3ff41cd8b3509022f9c6398eda874b145436a8c3487430e947a383a1072e0e6a1d2cff71fbe082418e936a874303247c8439b81963fca1cbc50d013d05362c6800f0742354c0a6830f0d0a150a1c8c40d186d0c36271809e806f00dc7f8931706190e3e0238004861b3fcc152c5c1066a03e42aa86fc806717040218ae9079200cc301421386f2084c6224037a62e00da122c2a50af507e61e58bec80ab460c2e440379fe21bf47ef8ff31fde3fd47fb80371db614340fc8fed06f20cdc0f880551bfa04c43168e7480ab061402a41f9841204dc04f8dfd063a0dfc2b640379fea07e47f68379006d08f62868453009220941e141f99fea08240fc840d0be608f495a801d0639026e04d8244853f184475482139fca4e6a0d6c1ad250906268fa91230a25060e12e8b09119a060c59f402180420a7c0c441ff8be24c1a05fc1ff017d07a62b092cd07c21f3c42087450b9e014c1a1845f050101d601a91e9051100d61c7800b03d2003c0f0803523d20ccc002804504260c3430a807500e63c34535909a80eb184c19c8ffb193201d2186d1e9006a07a40f0838f00160ccc0078005008a084c0f080eb25c6032c8a192a11e8d084e1098ff283e70f5498d41e9806a0e3c00581f303d20c341ea91d3016702cc193c0cb1ee90c3624381e883e70e940f4d1e920ca3fcc1cb81e1211500d6818839b006a07a4669933a83d30e3c0058035066604941cd933b03c2231c5dd81e919ee3fdc1938ff483d307844638bbb20ce0c9c834403586660e3c0058125073600d480f8d211a3e3ba47ef8e8309660f5467687890f42062c0e981d504d607a40f982ad25ee1eb48e98298806b0e4401a830d074b0ccc0928eac872300d41d2430d861a184c1c843a5a3d23fb41c6930c873747a4812906523d233dc7f94397835212ca01acabf1612097401a8b3e872b4b3489382d8872717cc67c439199ee3fea1c7d1e90435047e08f8d16871b30f483243898a320e0e0ae8a7086fb3424005436f89ee0a5c5f54365a1ea079404c436387aa2cba1afd02b1eaa47947ef435d89c639b21adcdfd1bd24ef4716434f8c163c221a2c61121110d063059084867b1e1c5fd42db85b63da219dc8cd033a0e249a2432b8c163fe2194d09d0c1a4282191d09b0c1a425a18ecff90c1a3ff218bc1f70d790c5618a905b0c22417218ac60d0c16417a189d06d06231844837430d87aa36da13bc27720d90c2e185860d0c16429a185d0a30c224292174c33905d10b761ec8328859f33fc2ba41cb804619c206fc4f7052e21ea015c333022212c455f8c7f0056137454a40b380e64c5a056c0b30121028e74a81311c4101ce167833700e6082416e81cb015a0824051830b00e608cc07d82308147028c06f430b80e608245a181e5223e002c06481a90d8a3da216ec00b0a1e0b72056c2cf015a01cc1048f6d05be0bf2178c50f02950b3e0e582f1015a01cc84581a906163a6c07d906506f20b3c0048e271ed61ce43c68ae3223d0b3e17882ce86170bc4104907f015a422c0d480731686079417fd11f06150bf6064800a83970bfc8f481ca85eb03247b741cb85fa072c17f8337015a01cc104907520ee0c3474b830501f62d147b390610e721e3420280c903ca0bd2186c0ad20ea06a410492a125ca1e148b190f303a60794132907b0c1641e423b9061013e143c185c6c500150bfe0e582fd05e202b48459073211a06a49cb837121220dd4339908f02860d3c832416196d605820e5c0ad04120bfc005830b1f7e2fdc0e5430b85e202b45fb908a85ff2fdc17f43059d2e04c471142ff815a090217ec2f10412037c005907f1d9241c217bce9d026238a211fc23f197a32e48d542f185e2) (ReplayFast.packedGroup 6 0x1dc98481a119aa04b461280fc825b4c240d082050cb6099417f8ea280ef16fc125807681fb3354836818722c6072203bccd51ff5017e97d917a8077018c011869b007635e403b80fd20f2335483d82bb1a7a3504086805f02ca418207ec0c705d64cf203bc0630576185c6bc802300c600ec34d807720ee350469e8cd520f603f402f906107a64b340ac9127087a0eea07ec05f20c20f4c070931f20e901de6bc802300c600ec063807681e7064c40c40c7a67a030e2238449224101de01d807705d641a403d85ab213e038484a40ad969241b203bc03b05de032c17182ec80773fc401d90850c1e019e419916323ca3da201dd17b1fe241c403b8613210e017c8318091007642041bc8067248900ee01d82e28123117c7b440778c2e3fc48418d491a8a20cc8b1872b019647fc972818b03a60ab413581f503d60fe2009c1bb008a05749878013164e01dc14e82a90222492409682cb0b061b2a009c1bb008a05749878b27053a0aa40968147002501de0ae809123e9018e0318d7920e635bc063908d066a030c84585f300ee04dc0989065015a3a6a061c0230b86363c0dd80c3023e2a4c12c81bf0552419484782471ed611f40ef823b0f162d8c80083cb03ba0dec0e88e268187423c419916323ca3daa056c3790c49018e74280cd1af2018c01180ad005a35bc06382631be63ecc7d48f3f06f6117c60d939b1f62363c07940ad84aa171a048cb210539018e2e3865b04aa008a017c39b202500a60638d6e804f419474d85610f9e2d52011c023272e009c017814e804f008c02280fd038e00a401383b300460114423815d03120a341b24027805e009c83f403980c6422a017c5c70046071c02280fd0052032c011802f038e3dbc7b98f691eea13c40bf8188805f171c013c02306e204cc2e4802706e20dcc1c1830e8047008c8398e850047008c01c802f059900e601182bb005f00e409782051662008c01740398072008c0228091108e04bc0bb907f015a030c27182070269030e0ae8045018502b6022907f02ba02b4423930f1b160c842718207211900e601c8091808a0574171825d1612055c0494039807201140118847025e05dc065813501223dca056c1fd015904be0ae804500460e84061d1f504b604bc0a382a08073030c01c82e28187008c0658f731ede02467ba80c31ed100be1028c6d26122d1c0cd88c7008a05741908091038a00bc63f419ba61208140228c61045e4cda011c023033a41ca011cd6f018e005c0ce8023033641948458379211a018c01680a1997602820cdcd6f018e04dc8468077a116018c1bf8e268047008c0cd819d00ed04fe0f392cc80ef35bc09f80c700ee042a101c6152141067601185c68337008c2e3814f908e04fe87790f31f5e30e48494139867a4792011cd6f018e008a09ad08d1ede41a484a845f154900a601482e28047008c15f40c7808e0814063831e80bf0bbc1714023866a008c09882e300bd018e60d8e2680bf008c32d83351ade04fc271815d0262011c2e4806300be04b41468261108e04d4832909310f6391c7c3806921a504d6423882f0ff6066c24481288217424c306908e816b0fd41e240a1a11641946488e9a807707045f083a3007500961bf8c1a80470e6c0118025026e011c2e48d9b07890096023815d026a141c171813904a2042a011c04702ba04d428384e30ba235bc2be8b21223e172410181fd0836042c09b80b5004a008c6ba83190b7200a40ce8c7f029e13342688847250a15ec126848116de218c3fe819b20ca424c0508eb714c243420cdc44b01963282085c0550ade042a063c095018e066a09ac135025e0af4150ca9705410c8609a8321025d0ea61d485168117011c04c809301160f0a1d4c0470ad246b21d0c1c50a26159c54a425b82ba011440991f4829f053c12d812c873717441c742e382ba09741718b2115dd0e3e00b83879af247a47f74383a6de0dcc24d916e861f0cd4022815d070e2dac11a405580aa447a179c4d70cd10bc619b838e85af0cdc09884a907061c82122c37b048908e62448b64820f041c24e8c7e838b151c289405b837e016a076c50d0649005e00b8ff680d701ac07640bd8952097458492bd074d00f62388ae4802f02f476d80171af208e40e28fed0dfa07dc34d8401086e04347df848109ea44843209363007a0b5c1e887d50efe1d2a0e2c239017a35e400b8fed080207141cd8720838b0bc420081c5061e0c920e2c4011ffa3b6c0fb81c4837312a44218b0905c60bcc0dc42f1866e3b6c37e8ffd024a39d47fd87df24de2a220e2cdfd1ff64a7c61840dd86f603720c7c013022102f66bc8337038a04c405e82f10df902f66bc823908020ecc05e800b031e3ff42cf8fde831f0ecc005840100de3ff40c78ffa817b08e41d08ffd017a3f7a1d0cd79066e04440e2813104721004014814b09c60ef48938ffd0b7a3fea0e2c1c5047235e420081c31bf90e6e22b8b70870f044409f8012861f138c1de87e521f230c46fe4307866e0c1c088418f8de2184427b818e860f04fc0a542fb861e0f0a0aac155068508e611c8ff082970cdc0a542f1866e0bc211cc2391af20e1c37e42e78952210c1928aa705c508e611c802d1af203b437e423984723fc212bc4810a0104fe0ae803f23ea04fc15e805f05420b9c0484239838a35e400b823904ae))) (q (ReplayFast.packedGroup 6 0x4da483440e9802230a206fc1f70725023656a8b3501d2023206ec68f0a16082c1a340d58676067a05ed0812106418c71285f3036a3942056c1350ac2115c3f5835d08a501ee966930107b2449c0b886a70775019e011803b800602f4178806f017a048a009c047002500a622a825708a5004e28683ef23aa2af41e140038026008c8f4907b1fde00a401d860b20f2000c8f481bd20c1000e014802323d2004c00183b30cb63a5c239809f18fa138c7b38cc7001500ee014802323d2004c03d907a8027008c19b8013026202b400180290766035410293090b7e2cc40d080670016037401d814f0d8a3a5201dc1430d8a00ea06ecffb1cea3fd43058ff903023fb41e9847706f21cac89685ff022e075206ac023066e004c09880ad000600a41d9801704ce002c06a8e7f01ba3a7c83484770e8e44247b740dd802a0634200912523322cbc3f18293051e07940f5914310762cc40c3818b16ae461c1358d510f79035619b8131030200ec06f80ef0c16427a01dcea30c163a82009c0ad000600a41d980230026081498485bf25f6002c06a803b26120684102814f046100ee00193090b7e0814134803a81ab16fc19b8ffb0c163fe4095803b81aa3182009c0170076004a025cb4506d1004e011802900060ecc096804b002638ac8348f6f03920bf2009c023066e00a400980dd05ee169471040dd880203743cb9066802700a42008003076603cc7b2801305f904b673f812d1d3e36f406e8e94825b0ecc0778e2b20d2154c1bd81c90bfe0754089800a81df10041ca403b802e00a405680030766008c077860b007620dc00540ef8cb603bc06fc3d90326037a077ce9f01823a8206fd12507760c3484e40ad8052000c06f81c5015901ee03d8002815b00a400180ef00f602b484f40ef8052000c32d807b0af6427c0968ea281bf01ec7fd403b85be008a001c02323d2000c01d907d0c2241ea01dc0031a3200a418583b300460cdc01d80df026206040778d0d2612019c0d0800b037e1b1475240ef82fe184484c906d01de3a8a0bfd09b1d4a41bc077c3d501dd037e68c80290766008c0538d0d2612019c0d0817e814f0c2c05386111c5e0374060906c814f0304053403b80063464014830b0766037c98481a1007605fe00581bf0d99037e011800303120c2a053ce3101ba41ba001c029004647a419b817f033a3fbc83e907b20ea06ec711830525ca0684001930920ed000e8f480df1f56000c05390608377008c8f481e31fdd06760dd819d038b4c240d092e4837705fc7fe801700ce1fd48ff417f8052008c8f481bb1fde05fc98481a126024bec318417fa3d241dc419872b23d241ec83e80df02fe3eaa0ddc19d040a4c2459881a125ca06ea0dfc297260106ee01483b31ffa37f45ba8fed0cb64bec73a800b0fea13dc5f5419d80520ecc0ce805f001613dc10382f4833b008c01483b32142100489984e3060e1b34005419b866e0402033d309040a008c02281230336057496e403b80520ecc01183370b1603e497d85c4805300ec014861700ce4c240d090871fe20d049724067804600ec014861723d20674843834100cd00a60118be70c2e0c2c01191e9005200bc419916321de43cc8f281bb1e7e30e47ba403b807642140118be70616429487790f3187201ac7da419d802e401a01dc03b033a06fc0e29063004647a4838833703b242041bc81df21064c240e881a11c4a2dcc0988d1a83bf17cc60d86250545076601183370b16074471281311662070474c81e507c218b40ff8cf883a347a483880e303930dec0e3cfbf04ae31f20e2c02308e63da463e82fc837f00ec7f8819d97ce008a01dc03b005201fc986803b00523fc203fc345210d00ee03f819d0076008c8f49071210e42041bc83450c9106ee0358022833b008c0c4c3370b1603e42e2803b804600ec0358189106e3eda0c4d30d1a221844366407f807601fc831802301fb0cdc2c785c501f101fe011807f01fa060e8368311261903f619b858f01f2022e2c78473013e4dec1df8d2506ae1bac16284cf06361a5c5b7407f804601fc836802300fe41bc209872b187201ac7d4407f866e162c07c804708e605248af805900c60f0c045849f0a9e312a031c3bf0d26180a01dc02323d200be00b8062804700ec9cb802f01fa01fc01d802317e2055e83f8cf720c900be01780fd807603f403f81570046059666a8cf720d9055e011803b17e2059407ec02300762fc40e380fd19aa0e6c80e407f807601fc7dd818302ae00ec0e390310cb642347138e9b03b2422a0c1c07f004600ec0e3815717e243148188e3d1f76430c98c8c1a82af01fc017c03b038e00ba03fc02300762fc403f8075030600ec9b7807f02ae071c92086550cca4c0a03fc65b0076055c8188fbb004600ec0e38bf102ca01fc66a909e80ff00ec0118bf102ca01fc3098ea31c5e076484c407f807643bc06690f300fe05fe25d911e82cb421c0acc6132619055e01d81c7071d03f61cd900e80c70e6c806403b80c600ec07e815720fe3fcc98481a1004616fc1028159029e41920acd3090342050c1644157984a03f20a7c3d310522de20a3c84116ad04d62b08272825f2d5c1db9124825b0f6419740fd807635e4031908d20e641fc20083951d36196c079906480ef100416c405fa23e0794874403b80c6008c01d805f040a) (q (ReplayFast.packedGroup 6 0x614579404d809a1b545b64041852e1ad2013c021004e3b2c6f9800b0082379400d8fb30b82066c00f8fb080830084013800b1be601047d485c71f5e088c0b6865e8083009c7da8021001637cc765806f00823ee46448f3e80df009c6f2404181ba006c7d94027843a009c010821b017e04d4037817302ca032419b801f008205bc7b44041a0c6058c0c98040832b41a40b7908282cb03242068087090211446008f6480df38c40b2912700de16f4717413582e6032419b8de900361a6c00f813482e703242758f6882cb38940208e30826b058c0b790830256420205fc21b05ce0084013821b019204d409f82250036007c05f837b02ae17040cd909b053e42620abcd0d0cbd02fe83480bf20cd04fe6c78b35068e120422b82211ec904d62c7813d1bd2006c7b740bf8b82066a013c21d004e008405f821b027e05942018173026a055c07282d500de100c95190a6826b42940378041026a428a0b9c173110a05bc037906c82df100c0b74173880641ac0b7c37b22550596831806f210e0d0432f413f9c4a38b4201806f073a38ba08cd08520fe130c83140bf804e008410d80c91bd202fc0378f711ed23dd47b98729008102fe064869b0036007c0ca8165210222140379098813b1e843c4931303a6330c8f281e5032a42641329094804f009c10e408783ee103427a836d0232465a013c21b0192009c1c28172804f086c0b78021044a006c00f80870192077409f80e5004e2e248ff4027813a02fc3f0937d004d02fe12490690af202fc525413f868e115c09f8f64810f425c04381898b224254347909a82ff1d14172416f8042086c11280c90036007c0b7858d0c0a05ce7ba80e5054e47fa0b7d09702de021e61c860d21d5007e0da93130d7a007c3c1401ba6d21fbc043879b00364aaa0b7d09501ba426a0b2d097213a09f48524087881a07dc043936882c741bc163906682af41bc020806f224e330c8364135a24e16f208bc60b1ee50396173830a815b170407c4041880643c2010c0211fde04b4010c117004241f477f80e51ece03247d580ad17e604541d3906120f6184409a8041037a41c2020c0410a1a301a056c0211dfe3a5c0568e2302ae41c499587452599055e010811720fa3bfc0728f671d2e02b41d381570192053c7d54157a0f6184409acca720ed02b60108f6701923eac072811720fa04d40569071029f14340248c06826b3bfc09a9076815b053c0569060829f060483c81730e4504d60dc907b0c22329a072c02104c1037e2c7847322bd03562868a44804f0f840284021a3d20a148f48021004e3eec03d8189004e00847dd807b019633dc7b4407ba3d200e62439064804f00848f4811701a2009c8468cff108e329a013c11701a20c9c30a80cb194e3dba010d1e9022e053c013803900ea01ec845907f1c4e06d406a906507024e5c84888470ce636dc2bd8833173a0f4439e9163004103568f48115059901ee0a78027007201ec06680eb036a0e040658f69272e3dcc2098c1d239e474c39f881d07f6101c1e885a2819b01d414d407b829e009c01c80cd090d00e68f480d102c601ec8459065211a00b47138381007101ee068807b005a0354126829b01d618540658f6f272e3dcc5ce843b045101ee0b18486804f053c8f4811700f60ce406f8075026a422c83f80270702389a06fc117029e01ec8f480d101ca422c74d80df2119039609a814e80f747a40728075026a422c83f8e9b1c4e06d403d41358c2a4c32072d1e901a204d48459065211a07dc65388470d7a0394713413581a2185409a8ca720d104d6068815701aa04d412e817e82af093c2e340cd819a0454005414f822e47a41939092822f045c1c3412da3d235e208bc117025a41840ab814f20e2067408b812d20c2055c0a790711a7a350434d83d319aa41ec070907908ba033407a8342829f05946c790791a7a350434d845d029e03340b7414f8f9a053c1a14157822e04b4830815720e23a140cec1bd20e5055e08b812d20c2055c0b2d073068e0e1422b8e9702bf0f8465d834282af170c19a907520c21a6c5f185910c2e055c0168e97019a07a20abd0611c4630b40a7c56b08b104b608b8eff029e04b483880591c4616340ab90730d1e41dc5d581f714de0aac271809f02e5055e838833109922eac0668f4f1f564e3c74b414f822e053c839812d20e241d477f834d20ee050c3479079110a157c83d414f822e04b483890751dfe0d3466a907702a241ea096c117025a41cc276814784e23eaa096c5c30c5641e4307883322c647947b34117822e04b40a78efd19ee3c040688d8f1e0e3c142f985a11baa00b472a856107c2051a0a7d1e91e06057c7808cd526060974785412d822e47a4096814f1b1e05940ab418999ee41fa0b2c28319fe05920a7c12d23d2053c845906519ee41fc068908d03ee17cc35e8cf91c4e0f840168e9a829f04b40a7939702c9053e9cb814f00ea0344016818902b242620c4d1e9261a184c1c6909f1d46037e1f080de829f053c0bf80d12102421c0da861325c905fe0bf9099212a184c653417f836a1af497281f71a85053e7128e2f01a2184c09acca71c5504b67dd8117028647a4818812d1c4e423418b908a825b40c408b814301aa057c096825d19aa427c1a69098825b420c71281f70d7a3eec8404117859e47a408f930c81df) (ReplayFast.packedGroup 6 0x37541b08b9f009a016c0e18efc80b7009c026804b00363c1c010805b018234a40b5405b9f7e143c240809f26c63c243eb8cc3074e3c2a026c01b1e06012c00d8f0700420ecc1b08b9f0149012e00d8f01004e008400d8dd5003e14340258e5d1dfa01bc3e490f91c661152025c4ed072e3c246948c8b1d85007e142801b8042009c026801f0036012c02d85d102de024404e83a720da0c4431b409d866e1a6c04e4091804e0134010801f0096016c0b7810d01220e9c835906f0c1a1b5469c8d35086e100c83680bd07ae0f3c89992e32622138c277881f090212142b2844f019e115c5fc4091a0d622141d3906c80b738841e98d2f0fc6449c889910108ae31f471885bd0229012e025816f20ca0ad4048404b9c42389c01883d3056a38a46978e2f0fc6444c41d910106061174716401b8766012c02d801b1c4238ac01883d3169238a488e84811f7e115418080a680b7012c02d83b30037006c0ca405b9c4238b471583d31692447430684811f7e38c2025c4030186100c1d9816f032a0294832401f809a008401383610096016c05f814f1c4a418c1bd80f5003e42042c580ff030a115c23882c1248903fe03f864881eb0cdc095801f210102fe05f907f02b203565cd9086817f016c025804d0042009c64380bf01aa170419a80f5003e040484540f597360dec685812881ab389c71881bf183a43bc8a18ca4817f04d4986409d9c42007c0b1405b80960134013802100b602740a7908520c602fc6a48d45021a1a6c63e845701ea2bca05ed06f20d61b54592409d8042009c026804b00b6027405e908520c602fe84480bf1ed102f62e080390092042c122409d821a008434d8c87210a35146a480f5023102465cd906c80b738940a7917280970134010802706c2016c025809101aa027407f9063175601fc1bd8173240e20e422b80bd0b16061207fc50d08aa120407f836d06d610341bd906881ff1f443ea911321e601bc077409d81aa02742069069074e055a06ace251c5614342068455090209b41b64091833e13b407f404b80b6013401380210096024406a813502ca10340bac203211905a683f8615211105961bd8c3121f205a40ce4135a0de185483240d581220354206908d20d20dec2bd939b0fae05d206ac09d01230d847128e2b032206fc024857b0c7610343eb828b02ca38a2025c05b009a009c0108361026a067c025908320d206b41e3404b80420d8409a804b20c641fc1bd8091240d012e1b081351b1e2d1402580d50fa206d440e874c833f0d8409a8e251c56363c4268e2880b70134013802100b6067c0e281bb03910746842860d211107261b0809d081a2eac834909d21420124286806f0daa0f0c3e583cb24d107167168e251c5638c4286860d0cb22d920cfc19f02170e2c085419f8326067c2069069213a428405f8f6e833f02740c9ce2d1c6232246f4405b80b613b471280ff8392418a02dc69b021a016c0ce801b20d242746ac8d5701ea130a04ec57b21de1f5c8798c3101dd016e7108e2d1c4e389422e860f17d20f1a026c02100b60134275802100b6013404e8b9b0286100c2c788470326067c7a780ff1d35067e20182b5033d064e7138e3109e638ba04ec02100b62e6c04e40c39c4e38ac052c0c305c102768b9819d0326030c052405b809a163c0108027013a4dec2398397090231f4712805d2102016c03f930c81d703ac845409d97360274423930c837f389c30a8e30832715ec3eb80cb032610347b7419d803642320c9d181025106464238e271c5608e4717409d813a009a09acc871755040e681907e813b321c144404d8206027409a804d020618dc01040ff802239e204ec04d0206009c0108c7d08060cc40c8809d0d1e09a41aa80ff0f2e064a04ecfbf0902300c3ea87d7033a415404e419da0aa42720c8ce2d110a04561d38e2e809b040c0108027032204d4013810300420644026801f004e040c0108191009a06740df814f211235142e88114837f053c842419d832206740ddc01b06510676877883321e6458c9b4839f0315035600d9094809b009c7168e251c6203541238c2b03ba01320c8c4ed1f7e421471284811ed208ec295908104d2006c84141038322040c713802108060cc40ce80268207040c010819108060e2c15a8b9b033f2ffc8534103804206442018331004e040c713819d9e9e4e3c74d4103804206442018331004e040c0ce8151056a3d3c9c78ea2833b067430780c32139067620182e08207040c01041939e9e3a72081c10305c106460c98021033a064483f85c1003e04748454191833a064c2e88191004e00841c581bb210a3514844801f022b04540cf8e98837700842e0801f023a03aa0cfd1ff25ca2fb41d28291052a06cc0d783dd231106767138e2d0c1e30ac95d41938042064c00d82be832738b47138e2b0c1e2d94419848922c638bc58481a106b5064601380210322064c0ce908f20fe0f1c2b183cb07d2424474d8cc30e8a4ca20cec01f02b216fc198819d0b1a2f8a0ced0810ac642620c9cc871c49064601380210322064c00d9083033a42520c9c37f190e064a0cec58d0c09064e842907f2106183c31d41919c5a389c715860f194d061633f863d042a1baa0b9c37b0fae1f3413f836682cb19fc2c5836d06d212041ba830105f504d61d3830a817f0644568406f8a1a)))) (q (q (ReplayFast.packedGroup 6 0x1c84254869114e2059c386866f049a1382002c00500e63fb4039808d005d0016002800102a23fb4091800d07e60774831906f1d2a3d9473f82dd0232035c2548c7f02ba2acc0e5809282a3003c091c72109520c943488388819f05bc73a4005800a033c61490631d2a41bc1b78123001504460d393010d4a05c2067c0cf20c63a540a8906e819f0cdc39083250222146417c80cf1aa61a420b7c31d1ffa04fc7f8416b8a1a0fbc107413382663c1a0b2ce611ece3db47b783e106f217cc31041639c5e184471841618e560562079d0f901e60b44991415f824a012a0acc4030fb21fac6bf8c0280df01ac0374035a0e600d471340ed819203b40b6415781963c0a08fce311c5a38841e9811e82a3039409f414f9cc23a947508e951cfe047a0a1c40314a104be1ec812e80ab01545518ac3075104fe1ec92e321de44ec41d90f321bd04a63a3872b0243014c08981d4823f119c30692a6823b183431b4007800e0bcc23f4005807e0cdc002411981923ea202ac055063d045e09080f0822b079429e410f8002074c1ec81e516360142013c0270196171c0888ec2804f009c0888f02821b3a9430a8e9a820b1854193410382ba0ccc0b0837081eb12a407a40ff9cc2393407cc50d005103d6180845480ab01b402a40f3a1c6065a078c5c7004d03be2e080e281cb41bc306906a81c70cdc07c40c78a1a2a8a048c30b0122031c0e840cf864a033c28c40dd8342086206ace2d0c1a38c2067c5670a8e03c2063c3d50be9030e2548018817f0f547448e6c817b0f5478040bb892e0cb45ed87b506b102e60f88d6c814f3cac3068f2e814b170408e406780ce0052001c003002900d61d980348047008c00a403180623b6a050c1d322fe2192018cd7923d200c47f74087866e170407c80870d760f945d8408786a22ec2038c33700e100c600b80870b820ecc01891e9002a0282046c4a904dd021e00b803123d20cdc00a8087011a09bc13485bf0992043c240803709ca006a046c031011a3fc2043c01723d2021c13480371ff622142758ff8810f021c7f840a1823a00da043cd190c6d00c68f4802f23d23fbc00a8087006202047f880871fbe3fb40f783d3017644743f2848121c644348c94081866e13242df850b068e006c0828b10806300540188fdf03de47a419b80371ffa3fc42e080f90336155418e80b88063021c7ef84031fda00c404085a707a60c741ba8b4b0401021e8f48fef010e3f7c1048ff10b7e0cdc01881010c6e02761958ffa80633fb40188ff4810f34649a58fde81034d847f640218c1618da00ac015010e3fc40408edb004200c47fa840302de37f459881e507a62cba040c081002a3b6c01080871fe23fb400b808d1fda050c7fc888502a23fea046c4eb063a18da043c015010200841528016810300546bc401b8e020fc200ac01500362e6c68a930c80970874765401b8096005477e80810036021c0de8f00810f3bf41a3802d08ae057c72a4081802a0a1202dc2411f61016617a8fb2802b012c02c801b0042005402d92cd0e8a1f3489380bb01023a645f980e281030f8464d834301b23da202dd06308060e5474a8bf300dd005602580590042006c00a85d10b820204966930d029e17941bc80871736016a043c02d0d360d1c043818908ae3a747d88ce1027d02060408b9b03050206276806e802b10dc00a818d01024c34046809d1736343204ec02d1d3e2cd404384810a6e4252046c40d03ee21349b487ef0f3a1e6c1bb90f90e9221148a1836d01120e442ef818b030e14fc2fb865304d6123c0db872f1019021e5988d8b038200b40464081a0d203bc206879d21f20db424084550a1a01be1188fa880b7016c185819b2131016e32386110616066c84d40598096006c010930d00b2016c832907f080603ca02dc0210036012c98680590892111c65a8b9b0205016602c9065005a3a6c1f080a103822cc42b081e50f9e21042db8cf9068621941ba85f10c3a32cc2dc405980b2184c223844124120de45cd811f108e363c84c405997360e32025d30d0036012c02d8f030102016403781811e1234a4981860b0d1e3efc2878f0b0cce0fc2037c05b00de3c0a02cc0591e0a003c01083611e0e332c5cf85f300de2fcc0ee8ba28103012c00d930d00b63c0c007812100df0b9c0c0834f1e15016e5cd8226809b3ab474d404b80964c3400d8021009a093c0378bf303020204043805b01233a843068ea4810f3efc2408c030fae4b32040c34101a901be04081431736211a026c04b261a006c02c802106c2093c5cf806f17e601341ca8e9f069a3a72037c24f00b201bc063804c8097012c005930d0036021c06481811ee20b9c08b40878096086c005404ba61a012c09e858f010e03740724087827a163c040c10b02a2047a025c02100364c3404381b903020c2c0258080810f008400d80590b8e01be845908d081a213202dc40307290136840884d2105012e0648b350902021c7b740278c723eba00fcadb0315006e01380210036012c00f804d1cba3bf40e38f0d07a64bac3e590f30fce209c1dd90150b9d0136010802700363754026801f00b61744025806f013e03a496684e31caa449c0ed406f9e1a327c7848d2917da0e940f192e523fe0f3c0d981af05220a548c4405b82861a3c7df858d09022b6c2958f04809b012c1d980210036) (q (ReplayFast.packedGroup 6 0x4c286813100520dec0b14047866e01cc049800b019204c40918d1c803f003401b8073000a007c024804700ca29ac9a1879d00fe0cd4056858b010a05d2032cc131e05011e00f833901e201cc423804703a62d045a180eb0f3606fc0839143233a0b0a023c04703ca07c40ba85c1063e17ac21580b48093003401b800500ca012400f833500e6012c535821100d2016c06480ad01ea3472034c0a31be5012601b8005001a007c0328073009214341e484550b8212041928d0d045a3452032c09b006e01cc7ba86111ee600140068069003e02c415393010352069c2548f6d00ca37a2058c50d01f22a8c229837507c2059422b85db0be2336a04dc037000a003400f806b01360324051c0731a221c84069845700b60de46b9409b86720ae2034ce6100e63a943088ea3003e3934023850d0aaa03e4551837506f2361474e404584f605ea01ec65108d5007e01e801f00d2026c05180450f121e143e6912721e602fc9a18f0081473a6404e8e548137063404d80a3042202f45fa40a39baa166c712840306c5026e74c8dbd1caa100c0e7403d80e605a408683d5012e00f403fd08b0c2a426a01ec0e1108d007e03482fd007a007a034c0731ed23dd473083d50c22025c7b980e11ed9011603981872542062c0d08237008a0f5401c80db16c1011603f908117c2019412983a309422ed200fc3370672063a006c037000a01a4022801f013615ec3e6807d01460ba4953939b15e60f2c1ba831f22e600346cc80dd0265028e04d8073066a04c432f81928137026c00fd2e322864d2c00f409b80e6028c035809b014f4dac15f40a3a5c6450c87790f303aa062c38786ce80d3011401b807302160c2c0768f750c1a3dc2022c037008a01a47b48c8b210901a6002804500d20ba45554069800a011401b8069250a0cdc053800b0236012c09880a3034e0dec43040a7866e001401b92e3228615ec3eb80a70162049405140b183322b6c0bc40a7866e00dc098802f0147001401b80730672047c6f44069a5c6450c16d934b25c6450c2bd874500d200e4037406980e60ce40a74045806e01cc0e8806902da011408d8d2902160cdc18581310245011601b8073008a0012034c03700e607440858005008a01a4694809d83de02469ba815880d3042c16b830a808b02440854037831a005c03480451fe200dc19a80ac808b011404e8e74808b01140028f7f03e63fca034c01700623fe40348209063e07e47fe4069808a00140518ff91e8e032c03480c91fe637f407b8f9081473fc402280050af61f347fc8e7507aa0d0c2338f46808b011404ec6fd262e3fcc0498030808b001404e8f4701963fcc19b80310672011437e409d98160c7404e8ff30412187c7f8409b808e43bc879857b0e8a0c7c1e592a70146014404d81d28147324c6464099806602c2037d2e3228643bc879857b224e1d14972834b07aa01440298e6d03aa4dc40c581a307ee02a4089852305661c440a0405583de100c597403987aa014c06b818a800b001401880391dfa418402a833500e64d2c392934301ca06a43ce90670b1602b4042906880ab001401c8efd00624184831807326964d0c0b0813480730154002803100724d2c039907d19ba1834308907320f22a0c83d405580724d2c01c8005006201cc02a806f0216163c09e80a300f3003c08b406f806206340378071072e037c2e0805903ba0834115406f80e64d0c535879d0646163405280850651015601c8331000a00c4039805502d203c40f7807302862d040868125037d015601c8005006201cc02a847309d60d14390908680ab07bc03981d10e4a100c5a081a9165e035403c83228073001476180550072055c76180311066458c06491e51d960e5c7844039806201cc78680391a520e5c0254055800a3b0c780815700aa00c40398f0d066204fc41992e51caa458c0d3815f01d2373a02ac03100e63c3468a86151a522a0c7814039806201cc30a8611014e3cb42c7813d017200c45a18b411e4e05346ee4005800a01bc01c8099026e015406780fc8147028c07ed08d14c6389a02ac07307720152067c0f1057e032c1778a631bd1026604c80a301e2032c177802f1bd1028e0398104813341fc04780f105de00bc713408f9ed601cc84980fb1d3603241ec81ab05de0444713406f800a35e2017c1a70a12453a002c005066e023c017806f1fda01cc18990631fda026405180b7834e4b9204ccfed00e604fc837402f813e11cc2c7802f04120262017c0b7005e01cc07e40b7a6f6120461480e9016e002c6848073018a0dd4138836b0fa21f54064874121e63da40878e60816f03a413a808c81630cdc2e08aa3063e02b457484ff0611024e19b8131007e05745ef84a309320c640588092808b063c01ec04502960574281803d02b5026603885c101160524031408f800a023c13b906b1066458c7f691e51ec9023e0028099026e02dc104808e816f00bc1be8aa28133001419b809900e60c2c05b82ef0262002c119879f00b6354c1e5857b23fe1d1414b86e2816f0264039808f861620cc8b19371011d02667fd802f1ff23fbc04c82691fea02dc6fe82ef0df9026607d80ce811b0bbc022814b02ba0a1c5ef844d09320c64049806d16d615fc04c8357069215f42f34005800a023403740ad8b1602b2046c137047a011c043820900b2) (ReplayFast.packedGroup 6 0x40a201ac03d07c200ec5f68035031a012c024834319b61f2c3a190f3104e014402981d303aa219410b8427056e0b4c14c87b30f621d5c3d28855009a02a40fd85d718d101362139369010631743e2404987c2187423284670142219441f88410e8a1cac02981d5055e0122025c3e1007a2fb401d883323fe1cec59287470e56119423386df00a6074c024c14105a6470a01ac049007a00ec1f08bed086e000468f8d2101ce00d2024c03d007601240008f9e80930f845f68001205e13b4811403d87c200ec025803d00a61d1441f88650a4e1e840e981d505a60ac40be80490dc100f602583e1007610dc0268865107e21043e6872b067e07541bb82af0079013602680d90501013615b83e1009a0cfc1bb803d81b214a401e404d87c21f340be404b87c200ec1a187cb0f9a1d0c879882700a6074c0ea886505a605f415b81cd00934ddc440403b87c200ec1a187cb0e8643cc090403b80920f8401d843708ae1144240804b25be0cfa025c04b07c20ddc094884110ca01343a287a103aa0a3c0648a48809b441c09d805280970f843058cc302fe47fa024c067000200ec817804920461d54816404987aa17d4816403b886e0a5c1f081d50f3a1e843cd87490e8a1f3441d804f00a2014c8838c910fc20cfc1a18865230e1734212852906ee1b5410f846b100a200c3ff8bd710aa1f0452a85f90816054c0fb8088802b00ec00a40479c1a007c74140458c1640b201cc001205e18348154037a0462f9c817403580023f7a013d1e9004d00be7068c2d204d0036774800d023a40ba015d02b105e20c47aa901f17f63f7a010c00106bd004e22680ba80233d5406482df1f3d0036134800320563ba401080c32059002681382692051000e0068011000600048114003800600349bd80090d3611cc00980c5156a114a009c01100060f2c9bd80e90302027c27183bb0fc61d0424c904700da00047418e0d26523ba2001c47300060004239809f00121a6c00680af26f6163c1ab8547028a1724774800d204647a42759020801b002434d847300e2170404f800d002500760338f5480271c84045400d82920032004c009002311cc001c7210005002600480011b62163c23991e920863d8c3908177013e11440748e1f09c6120424c8e931fd60174829800d204613ac0608ee920b202346638fa6801b163c239806300e100260008181048611cc63e91e9001a004c004837506a6002c00a84e301d2408c275802e80130034121802b001a0054006801300220f2c2398c7d23d200740044011801a004c121847318fa47a456b937b013e004424084e300160054811802f0806446c1b3401d9a5e100c3f290f9003a0d9a015c015204500360748be708e631f48f4809f08a2002c2718481005608d41cc87210006408c01786fd001a075c7a5402f9d0e331c7ac402b8b1e36c45f3847306ae015c04f80950e42000c0f283cb09c6408c0d883ba804f000481040238c6e3ba200fc13100020cdc011933b2049004e00a8012803716fc00d80e280273ba40398030801b03246f340099eb203247d0400581923e92000c001000a034400691e9014d0006004800d0002001405b80cc801b000430a80b2800300148f4800d000241fc068936b211900060048001001a01cc00291e90156424a006c009000a47a40068f030e4a29ac0d3908b03c2389a006d1e900e6211c01580f08003000403d800480030014009800523d2000403c807480030004006800901960a6c1088ec2800301f4006800523d20ccc01385c70002040a009c01123d20424078400d800a47a41b0800d006a389c03c907e801b002400291e9034e1c9477b8f03211a03447dd907f2116023c3cf4009825a00160098009000a4dac83b400580260034419872b003e10dc00280730012074c9a581e50a7a3bfa00fc00920e6004c00688330e560014004807320fa4dac9a58c3920ee097c0638efe800b00248388009001a01cc83e80050156004e00480131fde01cc66e907280270024006807320fa184483d801320e20c94286814680270024002800d00e641f4308861f20f500367f78009800a00dc0068013003e00bc30b800921de43cc039936b03a6045415f4009801200be9a58284801300e40788009005e45ca01cd2e3228643bc879857b0e8a061c0c581d323fe06940d181ed055a0a240268039047d007e0028013001a007c02283370c920de49b5934b1e0e02b47824045800a007c009800d0c920de419b936b00d6016c0568058803f0014009801f0af6449c3e6934b1de23c0200fc337000a00dc009857b224e1f3432f801f02623bc4712401f80fa017c00580c921de43cc03991ff18722e2403790888027001401b8073003e004c022804700ca07bc0398b41005a06fa023c33500e6011c0ba81f1168204c40df4047866a01cc18f83cb02622fd40df40458026003401b8005008e0114078404780e605a40238846808b00dc0098005003e01cc0228009037d01160798acc8027007c0068037000a004c022804b005a0122025c04300e61434229845700964d0c3d087cd02a9012e2868d1502d6472a022c013008a002c064804b02363da2022c337003e0494022404787a6038402a80971e0901160098005006e01146ea809d1c49004e00f800d000a00dc023807300260cdc0988049808a08946f94013866e))) (q (ReplayFast.packedGroup 5 0x66c81580030272006c00a8017001e020481785c1107a00140cd902b00860f2479e84e30081003e0068019002a001400b85c1033640ac1c283150013002400e400d802a000c80f40099916002a001c01523d2002481180032041002600b80a50009000e00a80032056001c0068016800b00540138015000e3ba4002800f002e18dc8ff90230b8220f40408009205d00160028015203e005c0078015000640ac30680c3205d003e00a8005001e20cc8b1901f00060082007c015008a0122002c015000e3ba400e803b001e00441bc8029002609e4811850d0a1640bc3088004802700ec00a80071dd200441bc80290672005c01a82792046143407785910066049a008c00f007600540038ee9002e00d413c8e8b20460e14817860d0c2240ac0199050801f00ec00a8213204d002e003803080130a5c7cf40078002005400f80070012002c0078011205d003e00a8e730006291c815400b802a007c001902b0016005a004c015003e000c81580170012002e811803703f20c7a004c015000e007c001902b0766009400580170ba23a0c362836f205e22140048269205a06d4009800f1c19009600f8007002a009416f902e804b0054001902b148e3a0a00fc0070037005480f8019802a3a0c01a8026800f0064003801f002a0004811803b1fbe006c07d901e803700547068017066e0f4c5ba802f1a260114095902a8033000401f801715aa0264003830b07720ecc00a802b006d001e01f8015002e00641d98aa3063e021c574803309c60f2c35d8457000e1bbc000902b006e005400d8343203d006e30687cb230a1b54358401981f60092009c003002e006c0098018804b005c00f812309521c84347919313e218cc01e8aa88043005401040178002009401d801700ce40a480f800320560134016803719120072016c03b00ce00b47418025203e000c81480770fc6450c010402d807600940339029203e000c81580fb0099009601d8067000240a401a8e83004a408c1e9827908023ba4634801f1c19009601d800100ce00d47418385005a383432f8d13004a00e2016c02d1d0500f63e186852769009619284a9004a0cdc07a806102010096012803b802a009a012c0670076000401e90230096013400b9027004a04bc023403d807a00ec0258001009a0ecc01b860d21de43cc61c804f0be60e92027d035047a3e8a026cee903ee329c306902f009a2cd42409369258e299a026cee90122408a025c03d000201268158003203d00ee033803a807b00f40008067204d00f601e8379006a3a7c2d280ff1d3100f6033803d000200ec774801f1c1a009400b403d86f2019c7ae803b8002) (q (ReplayFast.packedGroup 1 0x5c09580031a26408c0038022801300548158009002a40ac022800b802a000c811861f0019000e0018015203e002c00a8017001e020481780050b82) (ReplayFast.packedGroup 0 0x2019c99d9025000200548f490210012002c00a8005066e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42619 : (runProg 6 (evenMask 217) (s42619,get4 s42619 0) p42619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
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
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h9 h21 h22 h25 h50 h51 h54 h67 h74 h75 h82 h85 h89 h103 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have good : Claims4 f s42619 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R Z7524 u82 82),(R u65 Z20 65)⟩,⟨Z1184,(R Z4634 u103 103),Z1184,Z1184⟩,⟨Z1989,Z5784,Z1989,Z1989⟩,⟨(R Z2887 u118 118),(R Z6797 u82 82),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z309,Z3873,(R (R Z7706 u25 25) u89 89),Z309⟩,⟨(R u96 Z1451 96),(R Z4956 u22 22),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨Z3081,(R Z6957 u82 82),Z3081,Z3081⟩⟩,⟨⟨(R Z590 u11 11),Z4170,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1633 32),Z5281,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2333,(R Z6349 u82 82),Z2333,Z2333⟩,⟨Z3248,(R (R Z7120 u25 25) u89 89),Z3248,Z3248⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4382,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R Z5462 u22 22),Z1834,Z1834⟩,⟨(R u113 Z2510 113),Z6588,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z7262 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3761,(R (R Z7579 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),Z4698,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R Z5835 u103 103),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R (R Z6829 u25 25) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z357,Z3984,(R (R Z7729 u25 25) u89 89),Z357⟩,⟨(R (R Z1514 u85 85) u89 89),Z5066,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2227,(R (R Z6126 u25 25) u89 89),Z2227,Z2227⟩,⟨Z3109,(R (R Z6989 u25 25) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z646,(R Z4222 u103 103),Z646,Z646⟩,⟨(R u96 Z1651 96),(R Z5322 u22 22),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2351 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7145,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4442,Z989,Z989⟩,⟨Z1860,(R (R Z5483 u22 22) u103 103),Z1860,Z1860⟩,⟨(R (R Z2651 u50 50) u51 51),Z6652,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3524,Z7414,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3817,Z7603,(R u65 Z225 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z4769 u22 22),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u9 Z2093 9),Z5922,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2995 u121 121),Z6859,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z401,Z4050,Z7796,Z401⟩,⟨(R u96 Z1556 96),Z5137,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),(R Z6193 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,(R Z7040 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z694,Z4266,Z694,Z694⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5410,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6499 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,(R Z7196 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z1025,Z4510,Z1025,Z1025⟩,⟨(R Z1918 u103 103),Z5581,(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u113 Z2719 113),Z6722,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3618,Z7451,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z285,Z3848,(R (R Z7688 u25 25) u89 89),Z285⟩,⟨Z1413,Z4865,Z1413,Z1413⟩,⟨Z2146,Z5992,Z2146,Z2146⟩,⟨Z3031,(R (R (R Z6906 u25 25) u74 74) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z475,Z4106,Z475,Z475⟩,⟨(R u32 Z1581 32),(R Z5220 u22 22),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2292,Z6312,Z2292,Z2292⟩,⟨Z3181,(R Z7087 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u75 Z763 75),(R Z4326 u22 22),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1765,(R (R Z5435 u22 22) u103 103),Z1765,Z1765⟩,⟨(R u48 Z2467 48),(R (R Z6532 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R Z7224 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4570,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1943 54),Z5734,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2815,Z6744,Z2815,Z2815⟩,⟨Z3660,(R Z7491 u82 82),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7532 u82 82),(R u65 Z30 65)⟩,⟨(R Z1195 u85 85),Z4650,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,(R Z5792 u103 103),Z1993,Z1993⟩,⟨(R Z2892 u118 118),(R Z6802 u82 82),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3877,(R (R Z7711 u25 25) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),(R Z4960 u22 22),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z6072,Z2203,Z2203⟩,⟨Z3088,Z6964,Z3088,Z3088⟩⟩,⟨⟨(R u75 Z601 75),Z4186,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1638 32),Z5303,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2337,(R (R (R Z6359 u25 25) u82 82) u89 89),Z2337,Z2337⟩,⟨Z3254,(R (R Z7125 u25 25) u89 89),Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4394,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1844,(R Z5468 u22 22),Z1844,Z1844⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6604,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3495,(R Z7279 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z181,Z3765,(R (R Z7584 u25 25) u89 89),Z181⟩,⟨(R u96 Z1238 96),Z4714,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z5853,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2970 u50 50),(R (R Z6833 u25 25) u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z378,Z3998,Z7734,Z378⟩,⟨(R (R Z1518 u85 85) u89 89),Z5070,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u75 Z2231 75),Z6136,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3117,Z6997,Z3117,Z3117⟩⟩,⟨⟨Z659,Z4234,Z659,Z659⟩,⟨(R u96 Z1655 96),Z5368,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),Z6425,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,Z7154,Z3326,Z3326⟩⟩,⟨⟨Z993,Z4458,Z993,Z993⟩,⟨Z1866,(R Z5490 u22 22),Z1866,Z1866⟩,⟨Z2668,Z6672,Z2668,Z2668⟩,⟨Z3572,(R (R Z7434 u25 25) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3823,Z7614,(R u65 Z238 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z4800 u22 22),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u9 Z2102 9),Z5946,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3000,Z6870,Z3000,Z3000⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4058,Z7806,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1560 96),Z5176,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),(R Z6205 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3152 u121 121),(R Z7068 u82 82),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4282 u103 103),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1751,Z5414,Z1751,Z1751⟩,⟨(R u112 Z2430 112),(R (R Z6503 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,(R (R Z7205 u74 74) u82 82),Z3384,Z3384⟩⟩,⟨⟨(R Z1037 u82 82),(R Z4522 u103 103),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1923 u103 103),Z5603,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6727,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,⟨Z3633,Z7460,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z289,Z3858,(R (R Z7693 u25 25) u89 89),Z289⟩,⟨(R u32 Z1420 32),Z4912,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2158,Z6008,Z2158,Z2158⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z6910 u74 74),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u75 Z548 75),Z4122,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1601 96),Z5231,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2303,Z6318,Z2303,Z2303⟩,⟨(R Z3207 u110 110),(R (R Z7096 u25 25) u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u75 Z768 75),(R Z4336 u22 22),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5439 u22 22),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6541,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3451,(R (R (R Z7240 u25 25) u74 74) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1151 21),Z4586,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R Z2835 u115 115),(R (R (R Z6753 u25 25) u74 74) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3668,(R Z7498 u82 82),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7546 u82 82),(R u65 Z68 65)⟩,⟨(R Z1200 u85 85),Z4666,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2001,Z5800,Z2001,Z2001⟩,⟨(R u49 Z2904 49),Z6809,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z347 u67 67),Z3882,(R (R Z7716 u25 25) u89 89),(R Z347 u67 67)⟩,⟨(R u21 Z1475 21),Z5057,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2213 u11 11),Z6088,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3099,Z6969,Z3099,Z3099⟩⟩,⟨⟨Z622,Z4198,Z622,Z622⟩,⟨(R u96 Z1643 96),Z5308,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2341,(R Z6372 u82 82),Z2341,Z2341⟩,⟨Z3264,Z7129,Z3264,Z3264⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4410,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1850,(R Z5472 u22 22),Z1850,Z1850⟩,⟨(R (R Z2574 u82 82) u118 118),Z6620,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3501,(R (R (R Z7400 u25 25) u82 82) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z185,Z3773,Z7588,Z185⟩,⟨(R u96 Z1245 96),Z4726,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z5865,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R (R Z6838 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z383,(R Z4018 u103 103),Z7757,Z383⟩,⟨(R u32 Z1523 32),(R Z5091 u22 22),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2235 75),Z6164,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3126 u53 53),Z7012,(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨(R Z667 u73 73),Z4242,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5372,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,Z6436,Z2401,Z2401⟩,⟨Z3335,Z7159,Z3335,Z3335⟩⟩,⟨⟨Z1002,Z4474,Z1002,Z1002⟩,⟨Z1870,(R Z5503 u22 22),Z1870,Z1870⟩,⟨Z2673,Z6704,Z2673,Z2673⟩,⟨Z3594,(R (R Z7438 u25 25) u89 89),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u22 22),Z3827,Z7621,(R (R (R Z270 u2 2) u5 5) u22 22)⟩,⟨(R u75 Z1394 75),(R (R Z4805 u22 22) u103 103),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z5963 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3009,(R Z6887 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u9 Z460 9),Z4070,Z7821,(R u9 Z460 9)⟩,⟨(R u32 Z1573 32),Z5189,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2274 112),(R Z6221 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u121 121),Z7076,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z724,Z4298,Z724,Z724⟩,⟨Z1755,(R (R Z5423 u22 22) u103 103),Z1755,Z1755⟩,⟨(R u112 Z2437 112),(R (R Z6509 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R (R Z7211 u74 74) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u22 22) u53 53),Z4538,(R (R (R u21 (R Z1064 u17 17) 21) u22 22) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u22 22) u53 53)⟩,⟨Z1929,Z5671,Z1929,Z1929⟩,⟨Z2787,(R Z6734 u82 82),Z2787,Z2787⟩,⟨Z3642,Z7471,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z294,Z3862,(R (R Z7697 u25 25) u89 89),Z294⟩,⟨(R u32 Z1430 32),(R Z4922 u22 22),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,Z6032,Z2165,Z2165⟩,⟨Z3052,(R (R Z6935 u25 25) u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4134,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),Z5242,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2312,Z6326,Z2312,Z2312⟩,⟨Z3222,Z7100,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4350 u22 22),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),(R Z5448 u22 22),(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R u112 Z2482 112),Z6557,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u21 Z1161 21),Z4602,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5750,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2840,(R Z6763 u74 74),Z2840,Z2840⟩,⟨Z3680,(R (R (R Z7514 u25 25) u82 82) u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3756,(R Z7554 u82 82),Z159⟩,⟨(R u32 Z1210 32),Z4682,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),Z5811,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2947,Z6814,Z2947,Z2947⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z3886,(R (R Z7721 u25 25) u89 89),(R (R Z352 u67 67) u103 103)⟩,⟨(R Z1489 u25 25),Z5062,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u75 Z2219 75),Z6110,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3104,(R (R Z6984 u25 25) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R u9 Z630 9),Z4210,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1647 96),(R Z5314 u22 22),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2345 u110 110),(R Z6396 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7137,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z4426,Z967,Z967⟩,⟨Z1856,(R Z5477 u22 22),Z1856,Z1856⟩,⟨Z2647,Z6640,Z2647,Z2647⟩,⟨Z3515,(R Z7405 u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3799,Z7594,(R Z189 u67 67)⟩,⟨Z1325,(R Z4736 u22 22),Z1325,Z1325⟩,⟨Z2084,Z5870,Z2084,Z2084⟩,⟨Z2990,Z6850,Z2990,Z2990⟩⟩,⟨⟨Z392,Z4034,Z7783,Z392⟩,⟨(R u96 Z1546 96),(R Z5107 u103 103),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6189 u25 25) u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3133,Z7023,Z3133,Z3133⟩⟩,⟨⟨Z676,(R Z4254 u22 22),Z676,Z676⟩,⟨Z1712,Z5388,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R (R Z6495 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,Z7172,Z3351,Z3351⟩⟩,⟨⟨Z1021,Z4494,Z1021,Z1021⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5508 u22 22),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2677 u115 115),(R Z6717 u82 82),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3614,(R (R Z7443 u25 25) u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z277,Z3831,Z7629,Z277⟩,⟨Z1404,(R Z4809 u22 22),Z1404,Z1404⟩,⟨Z2138,Z5977,Z2138,Z2138⟩,⟨(R Z3020 u51 51),Z6899,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u9 Z466 9),(R Z4090 u103 103),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1577 32),(R Z5213 u22 22),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),(R (R Z6307 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u54 Z3166 54),(R Z7082 u82 82),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z748,(R Z4314 u22 22),Z748,Z748⟩,⟨Z1760,(R Z5431 u22 22),Z1760,Z1760⟩,⟨(R u48 Z2459 48),(R (R Z6519 u25 25) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3399,(R Z7218 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4554,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u54 Z1934 54),Z5707,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2807,Z6739,Z2807,Z2807⟩,⟨Z3651,Z7486,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z298,Z3868,(R (R Z7702 u25 25) u89 89),Z298⟩,⟨(R u96 Z1444 96),(R Z4937 u22 22),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6046 u82 82),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3075,(R Z6950 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z580,Z4154,Z580,Z580⟩,⟨(R u32 Z1627 32),Z5263,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2317,Z6338,Z2317,Z2317⟩,⟨Z3233,Z7105,Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4366 u22 22),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,(R (R Z5456 u22 22) u103 103),Z1821,Z1821⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6569,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3463,(R Z7251 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z1167,Z4618,Z1167,Z1167⟩,⟨Z1980,(R Z5766 u103 103),Z1980,Z1980⟩,⟨Z2865,Z6787,Z2865,Z2865⟩,⟨Z3701,(R (R (R Z7519 u25 25) u82 82) u89 89),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R Z7525 u82 82),(R u65 Z22 65)⟩,⟨Z1191,(R Z4638 u103 103),Z1191,Z1191⟩,⟨Z1990,Z5785,Z1990,Z1990⟩,⟨(R Z2888 u118 118),(R Z6798 u82 82),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z310,Z3874,(R (R Z7708 u25 25) u89 89),Z310⟩,⟨(R u96 Z1452 96),(R Z4957 u22 22),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2192,Z6063,Z2192,Z2192⟩,⟨Z3082,(R (R Z6960 u25 25) u89 89),Z3082,Z3082⟩⟩,⟨⟨Z591,Z4174,Z591,Z591⟩,⟨(R u32 Z1634 32),(R Z5287 u103 103),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2334,(R Z6352 u82 82),Z2334,Z2334⟩,⟨Z3249,(R (R Z7121 u25 25) u89 89),Z3249,Z3249⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u22 22),Z4386,(R (R (R Z904 u2 2) u17 17) u22 22),(R (R (R Z904 u2 2) u17 17) u22 22)⟩,⟨Z1839,(R Z5463 u22 22),Z1839,Z1839⟩,⟨(R u113 Z2516 113),Z6592,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R Z7268 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z178,Z3762,(R (R Z7580 u25 25) u89 89),Z178⟩,⟨(R u96 Z1232 96),Z4702,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R Z5836 u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R (R Z6830 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z366,Z3986,(R (R Z7730 u25 25) u89 89),Z366⟩,⟨(R Z1515 u89 89),Z5067,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u75 Z2228 75),(R (R Z6127 u25 25) u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3111,(R (R Z6990 u25 25) u89 89),Z3111,Z3111⟩⟩,⟨⟨Z647,(R Z4224 u103 103),Z647,Z647⟩,⟨(R u96 Z1652 96),(R Z5323 u22 22),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩,⟨⟨Z990,Z4446,Z990,Z990⟩,⟨Z1863,(R (R Z5484 u22 22) u103 103),Z1863,Z1863⟩,⟨(R (R Z2652 u50 50) u51 51),Z6660,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3525,Z7417,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3818,Z7604,(R u65 Z227 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4780,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2095,Z5930,Z2095,Z2095⟩,⟨(R Z2996 u121 121),Z6863,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z403,Z4052,Z7797,Z403⟩,⟨(R u96 Z1557 96),Z5154,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),(R Z6196 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3145,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3145,Z3145⟩⟩,⟨⟨Z695,Z4270,Z695,Z695⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5411,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z6500 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3375,(R Z7200 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z1034,Z4512,Z1034,Z1034⟩,⟨(R Z1919 u103 103),Z5582,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u113 Z2724 113),Z6723,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3619,Z7454,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z286,Z3852,(R (R Z7689 u25 25) u89 89),Z286⟩,⟨(R u32 Z1414 32),Z4904,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2150,Z5996,Z2150,Z2150⟩,⟨Z3032,(R Z6907 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z478,Z4110,Z478,Z478⟩,⟨(R u32 Z1582 32),(R Z5221 u22 22),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,Z6313,Z2295,Z2295⟩,⟨Z3191,(R Z7088 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z764,(R Z4330 u22 22),Z764,Z764⟩,⟨Z1770,(R Z5436 u22 22),Z1770,Z1770⟩,⟨(R u48 Z2469 48),Z6533,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3436,(R Z7226 u74 74),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4574,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1946,Z5739,Z1946,Z1946⟩,⟨Z2822,Z6745,Z2822,Z2822⟩,⟨Z3661,(R Z7492 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3721,(R Z7533 u82 82),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R Z1196 u85 85),Z4654,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1994,(R Z5794 u103 103),Z1994,Z1994⟩,⟨(R u49 Z2895 49),(R Z6804 u82 82),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z328,Z3878,(R (R Z7712 u25 25) u89 89),Z328⟩,⟨Z1463,(R Z4961 u22 22),Z1463,Z1463⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨Z3092,Z6965,Z3092,Z3092⟩⟩,⟨⟨(R Z617 u74 74),Z4190,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1639 32),Z5305,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2338,(R Z6362 u82 82),Z2338,Z2338⟩,⟨Z3260,(R (R Z7126 u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50),Z4398,(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50),(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50)⟩,⟨Z1845,(R Z5469 u22 22),Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z6608,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,(R Z7280 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z182,Z3767,(R (R Z7585 u25 25) u89 89),Z182⟩,⟨(R u96 Z1241 96),Z4718,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z5859,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2971 u50 50),(R (R Z6835 u25 25) u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z379,Z4002,Z7737,Z379⟩,⟨Z1519,Z5071,Z1519,Z1519⟩,⟨Z2232,Z6148,Z2232,Z2232⟩,⟨Z3118,Z6999,Z3118,Z3118⟩⟩,⟨⟨Z660,Z4236,Z660,Z660⟩,⟨(R u96 Z1656 96),Z5369,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),Z6428,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3328,Z7155,Z3328,Z3328⟩⟩,⟨⟨Z995,Z4462,Z995,Z995⟩,⟨Z1867,(R Z5492 u22 22),Z1867,Z1867⟩,⟨Z2669,Z6692,Z2669,Z2669⟩,⟨Z3579,(R (R Z7435 u25 25) u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z247,Z3824,Z7615,Z247⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z4802 u22 22),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R Z2104 u33 33),Z5955,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3002,Z6872,Z3002,Z3002⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z4062 u22 22),Z7813,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1561 96),Z5179,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2266,(R Z6208 u74 74),Z2266,Z2266⟩,⟨(R Z3153 u121 121),(R (R Z7071 u25 25) u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4286,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1752,(R Z5418 u22 22),Z1752,Z1752⟩,⟨(R u112 Z2431 112),(R (R Z6504 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,(R (R Z7206 u74 74) u82 82),Z3385,Z3385⟩⟩,⟨⟨(R Z1038 u82 82),Z4526,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨(R u54 (R (R (R Z2756 u22 22) u50 50) u53 53) 54),Z6728,(R u54 (R (R (R Z2756 u22 22) u50 50) u53 53) 54),(R u54 (R (R (R Z2756 u22 22) u50 50) u53 53) 54)⟩,⟨Z3635,Z7464,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z291,Z3859,(R (R Z7694 u25 25) u89 89),Z291⟩,⟨(R u32 Z1424 32),(R Z4913 u103 103),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2159,Z6016,Z2159,Z2159⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6913 u74 74),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u75 Z557 75),Z4124,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1602 96),Z5232,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2304,Z6320,Z2304,Z2304⟩,⟨(R (R Z3208 u110 110) u118 118),Z7097,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u75 Z769 75),(R (R Z4338 u22 22) u103 103),(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5440 u22 22),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6544,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R u21 Z1152 21),(R Z4590 u103 103),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1963,Z5747,Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u115 115),(R Z6758 u74 74),(R (R Z2836 u103 103) u115 115),(R (R Z2836 u103 103) u115 115)⟩,⟨Z3670,(R Z7500 u82 82),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3735,(R Z7548 u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨Z2002,Z5803,Z2002,Z2002⟩,⟨(R u49 Z2907 49),Z6810,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z3883,(R (R Z7717 u25 25) u89 89),(R (R Z348 u67 67) u103 103)⟩,⟨(R u21 Z1480 21),(R Z5058 u22 22),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2214 u11 11),Z6092,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3100,Z6970,Z3100,Z3100⟩⟩,⟨⟨(R u9 Z624 9),Z4200,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1644 96),Z5309,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2342 u110 110),(R Z6380 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7130,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4414,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1851,(R (R Z5473 u22 22) u103 103),Z1851,Z1851⟩,⟨Z2628,Z6624,Z2628,Z2628⟩,⟨Z3505,(R Z7401 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z186,Z3774,Z7590,Z186⟩,⟨(R u96 Z1247 96),Z4730,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z5866,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2986,Z6841,Z2986,Z2986⟩⟩,⟨⟨Z385,Z4022,Z7770,Z385⟩,⟨(R u32 Z1531 32),(R Z5093 u22 22),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2236,Z6168,Z2236,Z2236⟩,⟨(R Z3127 u53 53),Z7018,(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R Z669 u73 73),Z4246,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5374 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),Z6448,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7161,Z3337,Z3337⟩⟩,⟨⟨Z1003,Z4478,Z1003,Z1003⟩,⟨Z1871,(R Z5504 u22 22),Z1871,Z1871⟩,⟨Z2674,Z6708,Z2674,Z2674⟩,⟨Z3595,(R (R Z7440 u25 25) u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u22 22),Z3828,Z7622,(R (R (R Z272 u2 2) u5 5) u22 22)⟩,⟨Z1395,(R Z4806 u22 22),Z1395,Z1395⟩,⟨(R (R Z2134 u73 73) u121 121),Z5970,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3011,Z6888,Z3011,Z3011⟩⟩,⟨⟨(R u9 Z462 9),Z4074,Z7830,(R u9 Z462 9)⟩,⟨(R u32 Z1574 32),(R Z5209 u22 22),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2275 112),(R Z6224 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,Z7078,Z3158,Z3158⟩⟩,⟨⟨Z739,Z4302,Z739,Z739⟩,⟨Z1756,(R Z5427 u22 22),Z1756,Z1756⟩,⟨(R u48 Z2456 48),(R (R Z6511 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,(R (R Z7212 u74 74) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),Z4542,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u54 Z1930 54),Z5679,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2795,Z6735,Z2795,Z2795⟩,⟨Z3644,Z7472,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z295,Z3863,(R (R Z7698 u25 25) u89 89),Z295⟩,⟨(R u32 Z1431 32),Z4923,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,(R Z6036 u74 74),Z2170,Z2170⟩,⟨Z3054,(R Z6946 u82 82),Z3054,Z3054⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4138,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1606 96),Z5243,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,⟨Z3223,Z7101,Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4354 u22 22),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),(R Z5453 u22 22),(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R u112 Z2483 112),Z6560,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3458,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u21 Z1162 21),Z4606,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5751,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u54 Z2841 54),(R (R Z6782 u25 25) u89 89),(R u54 Z2841 54),(R u54 Z2841 54)⟩,⟨Z3682,(R (R (R Z7515 u25 25) u82 82) u89 89),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3758,(R Z7555 u82 82),Z160⟩,⟨(R u32 Z1218 32),Z4686,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z5812,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2949,Z6815,Z2949,Z2949⟩⟩,⟨⟨Z353,Z3974,(R (R Z7722 u25 25) u89 89),Z353⟩,⟨Z1502,Z5063,Z1502,Z1502⟩,⟨(R u75 Z2224 75),(R Z6116 u82 82),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3105,(R (R Z6985 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u9 Z631 9),Z4212,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1648 96),(R Z5317 u22 22),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2346 u110 110),(R Z6398 u82 82),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7139,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4430,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1857,(R Z5478 u22 22),Z1857,Z1857⟩,⟨Z2648,Z6641,Z2648,Z2648⟩,⟨Z3517,(R Z7407 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3810,Z7598,(R Z190 u67 67)⟩,⟨Z1327,Z4751,Z1327,Z1327⟩,⟨(R u9 Z2087 9),Z5871,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2991,Z6852,Z2991,Z2991⟩⟩,⟨⟨Z395,Z4038,Z7785,Z395⟩,⟨(R u96 Z1547 96),Z5110,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3134,Z7025,Z3134,Z3134⟩⟩,⟨⟨Z679,Z4258,Z679,Z679⟩,⟨Z1723,Z5399,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R (R Z6496 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R (R Z7188 u74 74) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z1022,Z4498,Z1022,Z1022⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5562 u103 103),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2678 u115 115),Z6718,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3615,Z7444,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z281,Z3832,Z7630,Z281⟩,⟨(R u75 Z1405 75),(R Z4810 u22 22),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2141,Z5978,Z2141,Z2141⟩,⟨(R Z3021 u51 51),(R Z6902 u74 74),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 Z469 9),Z4094,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1578 32),(R Z5217 u22 22),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),(R (R Z6308 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u54 Z3167 54),(R (R (R Z7084 u25 25) u82 82) u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z749 u11 11),(R Z4318 u22 22),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1761,(R Z5432 u22 22),Z1761,Z1761⟩,⟨(R u48 Z2460 48),(R (R Z6520 u25 25) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3410,(R Z7220 u74 74),Z3410,Z3410⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z4558 u103 103),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1936 54),Z5720,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6740,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3654,Z7487,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z299,Z3869,(R (R Z7703 u25 25) u89 89),Z299⟩,⟨(R u96 Z1445 96),Z4945,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6048 u82 82),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3077,(R Z6952 u82 82),Z3077,Z3077⟩⟩,⟨⟨Z581,(R Z4158 u103 103),Z581,Z581⟩,⟨(R u32 Z1628 32),Z5264,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2318,Z6341,Z2318,Z2318⟩,⟨Z3234,Z7106,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4370,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1822,(R Z5459 u22 22),Z1822,Z1822⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6572,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3464,(R Z7254 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z1173,(R Z4622 u103 103),Z1173,Z1173⟩,⟨Z1981,Z5776,Z1981,Z1981⟩,⟨Z2872,Z6789,Z2872,Z2872⟩,⟨Z3703,(R (R (R Z7520 u25 25) u82 82) u89 89),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R Z7528 u82 82),(R u65 Z23 65)⟩,⟨Z1193,(R Z4642 u103 103),Z1193,Z1193⟩,⟨Z1991,Z5786,Z1991,Z1991⟩,⟨(R Z2890 u118 118),(R Z6799 u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z320,Z3875,(R (R Z7709 u25 25) u89 89),Z320⟩,⟨(R u96 Z1456 96),(R (R Z4958 u22 22) u103 103),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2197,Z6064,Z2197,Z2197⟩,⟨Z3086,Z6961,Z3086,Z3086⟩⟩,⟨⟨(R u75 Z599 75),Z4178,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1636 32),(R Z5288 u103 103),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2335,(R (R (R Z6357 u25 25) u82 82) u89 89),Z2335,Z2335⟩,⟨Z3251,(R (R Z7122 u25 25) u89 89),Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z905 u17 17) u22 22) u50 50),(R Z4390 u103 103),(R (R (R Z905 u17 17) u22 22) u50 50),(R (R (R Z905 u17 17) u22 22) u50 50)⟩,⟨Z1840,(R Z5464 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z6596,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7274 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z179,Z3763,(R (R Z7581 u25 25) u89 89),Z179⟩,⟨(R u96 Z1235 96),Z4706,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z5848,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R (R Z6831 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z375,(R Z3990 u22 22),(R (R Z7731 u25 25) u89 89),Z375⟩,⟨(R Z1516 u85 85),Z5068,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨Z3112,(R (R Z6991 u25 25) u89 89),Z3112,Z3112⟩⟩,⟨⟨Z648,Z4226,Z648,Z648⟩,⟨(R u96 Z1653 96),(R Z5325 u22 22),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),Z6412,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,Z7148,Z3320,Z3320⟩⟩,⟨⟨Z991,Z4450,Z991,Z991⟩,⟨Z1864,(R (R Z5486 u22 22) u103 103),Z1864,Z1864⟩,⟨Z2665,Z6664,Z2665,Z2665⟩,⟨Z3540,Z7421,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3820,Z7608,(R u65 Z231 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4782,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u9 Z2096 9),Z5938,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2997 u121 121),Z6865,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z404,Z4054,Z7799,Z404⟩,⟨(R u96 Z1558 96),Z5158,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),(R Z6197 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,(R Z7049 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z697,Z4274,Z697,Z697⟩,⟨Z1749,Z5412,Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R (R Z6501 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3378,(R (R Z7202 u74 74) u82 82),Z3378,Z3378⟩⟩,⟨⟨Z1035,Z4514,Z1035,Z1035⟩,⟨(R Z1920 u103 103),Z5585,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6724,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3620,Z7457,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z287,Z3854,(R (R Z7690 u25 25) u89 89),Z287⟩,⟨(R u32 Z1418 32),(R Z4906 u22 22),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2153,Z6000,Z2153,Z2153⟩,⟨Z3035,(R Z6908 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u75 Z544 75),Z4114,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1599 96),Z5222,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2300,Z6314,Z2300,Z2300⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7089 u82 82),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z765,(R Z4332 u22 22),Z765,Z765⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5437 u22 22),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6536,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,(R (R (R Z7238 u25 25) u74 74) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1148,Z4578,Z1148,Z1148⟩,⟨Z1951,Z5743,Z1951,Z1951⟩,⟨Z2828,(R (R Z6750 u74 74) u82 82),Z2828,Z2828⟩,⟨Z3663,(R Z7494 u82 82),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3724,(R Z7535 u82 82),(R u65 Z62 65)⟩,⟨(R Z1197 u85 85),Z4658,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1996,Z5798,Z1996,Z1996⟩,⟨(R u49 Z2898 49),(R (R Z6807 u25 25) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z329,Z3880,(R (R Z7714 u25 25) u89 89),Z329⟩,⟨Z1466,Z5001,Z1466,Z1466⟩,⟨(R Z2211 u11 11),Z6076,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3093,Z6967,Z3093,Z3093⟩⟩,⟨⟨Z618,(R Z4194 u22 22),Z618,Z618⟩,⟨(R u32 Z1640 32),Z5306,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2339,(R Z6364 u82 82),Z2339,Z2339⟩,⟨Z3261,(R (R Z7127 u25 25) u89 89),Z3261,Z3261⟩⟩,⟨⟨Z936,Z4402,Z936,Z936⟩,⟨Z1847,(R Z5470 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6613,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,(R Z7287 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z183,Z3769,(R (R Z7586 u25 25) u89 89),Z183⟩,⟨(R u96 Z1242 96),Z4720,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z5863,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2983,(R (R Z6836 u25 25) u89 89),Z2983,Z2983⟩⟩,⟨⟨Z380,Z4010,Z7750,Z380⟩,⟨(R u32 Z1520 32),Z5072,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2233 75),Z6156,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3121,Z7006,Z3121,Z3121⟩⟩,⟨⟨(R Z665 u73 73),Z4238,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1657 96),Z5370,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),Z6433,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3331,Z7156,Z3331,Z3331⟩⟩,⟨⟨Z999,Z4466,Z999,Z999⟩,⟨Z1868,(R Z5499 u22 22),Z1868,Z1868⟩,⟨Z2671,Z6696,Z2671,Z2671⟩,⟨Z3589,(R (R Z7436 u25 25) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z262,Z3825,Z7619,Z262⟩,⟨Z1360,(R Z4803 u22 22),Z1360,Z1360⟩,⟨Z2110,Z5956,Z2110,Z2110⟩,⟨Z3005,Z6878,Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z4064 u22 22),Z7819,(R u9 (R u1 Z424 1) 9)⟩,⟨Z1570,Z5183,Z1570,Z1570⟩,⟨(R u112 Z2269 112),(R Z6212 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3154 u121 121),Z7073,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4290,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1753,(R Z5421 u22 22),Z1753,Z1753⟩,⟨(R u112 Z2433 112),(R (R Z6506 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3388,(R (R Z7208 u74 74) u82 82),Z3388,Z3388⟩⟩,⟨⟨(R Z1039 u82 82),Z4530,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1925,Z5643,Z1925,Z1925⟩,⟨(R u54 (R (R (R Z2757 u22 22) u50 50) u53 53) 54),Z6729,(R u54 (R (R (R Z2757 u22 22) u50 50) u53 53) 54),(R u54 (R (R (R Z2757 u22 22) u50 50) u53 53) 54)⟩,⟨Z3639,Z7468,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z292,Z3860,(R (R Z7695 u25 25) u89 89),Z292⟩,⟨(R u32 Z1425 32),Z4915,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2162,Z6024,Z2162,Z2162⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z6914 u74 74),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4126,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1603 96),Z5233,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,Z6322,Z2306,Z2306⟩,⟨(R (R Z3210 u110 110) u118 118),Z7098,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z774,(R Z4342 u22 22),Z774,Z774⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5441 u22 22),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6548,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3454,Z3454⟩⟩,⟨⟨(R u21 Z1159 21),Z4594,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5748,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2838 u103 103) u115 115),(R Z6760 u74 74),(R (R Z2838 u103 103) u115 115),(R (R Z2838 u103 103) u115 115)⟩,⟨Z3671,(R (R (R Z7512 u25 25) u82 82) u89 89),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3739,(R Z7549 u82 82),Z141⟩,⟨(R u32 Z1206 32),Z4674,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨(R u49 Z2910 49),Z6811,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z3884,(R (R Z7719 u25 25) u89 89),(R (R Z349 u67 67) u103 103)⟩,⟨(R u21 Z1481 21),Z5059,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2217,Z6096,Z2217,Z2217⟩,⟨Z3101,(R (R Z6982 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u9 Z625 9),Z4202,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1645 96),Z5310,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2343 u110 110),(R Z6388 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7131,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4418,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1852,(R Z5475 u22 22),Z1852,Z1852⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,⟨Z3506,(R Z7402 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z187,Z3793,Z7591,Z187⟩,⟨Z1250,Z4733,Z1250,Z1250⟩,⟨(R Z2079 u103 103),Z5867,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2988,Z6842,Z2988,Z2988⟩⟩,⟨⟨Z386,Z4026,Z7774,Z386⟩,⟨(R u32 Z1532 32),(R Z5098 u22 22),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,(R Z6174 u74 74),Z2242,Z2242⟩,⟨(R Z3130 u53 53),Z7019,(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R Z670 u73 73),Z4248,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5377,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z6493 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7167,Z3339,Z3339⟩⟩,⟨⟨Z1005,(R Z4482 u103 103),Z1005,Z1005⟩,⟨Z1873,(R Z5505 u22 22),Z1873,Z1873⟩,⟨(R Z2675 u115 115),Z6712,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3596,(R (R Z7441 u25 25) u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z275,Z3829,Z7627,Z275⟩,⟨(R u75 Z1396 75),(R Z4807 u22 22),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z5973 u82 82),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3015,(R (R Z6890 u25 25) u89 89),Z3015,Z3015⟩⟩,⟨⟨(R u9 Z463 9),Z4082,Z7837,(R u9 Z463 9)⟩,⟨(R u32 Z1575 32),(R Z5211 u22 22),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2279 112),(R Z6294 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u54 Z3163 54),Z7080,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z746 u11 11),Z4306,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1758,(R Z5429 u22 22),Z1758,Z1758⟩,⟨(R u48 Z2457 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),Z4546,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨Z1931,Z5704,Z1931,Z1931⟩,⟨Z2796,(R (R Z6737 u25 25) u89 89),Z2796,Z2796⟩,⟨Z3645,Z7473,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z296,Z3864,(R (R Z7699 u25 25) u89 89),Z296⟩,⟨(R u32 Z1432 32),Z4933,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2176,Z6042,Z2176,Z2176⟩,⟨Z3066,(R (R (R Z6948 u25 25) u82 82) u89 89),Z3066,Z3066⟩⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,⟨(R u96 Z1607 96),Z5256,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2314,Z6334,Z2314,Z2314⟩,⟨Z3225,Z7103,Z3225,Z3225⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4358 u22 22),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R Z5454 u22 22),Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6564,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u21 Z1163 21),Z4610,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5758,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u54 Z2843 54),Z6784,(R u54 Z2843 54),(R u54 Z2843 54)⟩,⟨Z3683,(R (R (R Z7516 u25 25) u82 82) u89 89),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3759,(R Z7562 u82 82),Z161⟩,⟨(R u32 Z1219 32),Z4690,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),(R Z5832 u103 103),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2952,Z6816,Z2952,Z2952⟩⟩,⟨⟨Z354,Z3978,(R (R Z7727 u25 25) u89 89),Z354⟩,⟨Z1508,Z5064,Z1508,Z1508⟩,⟨(R u75 Z2225 75),Z6120,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3106,(R (R Z6986 u25 25) u89 89),Z3106,Z3106⟩⟩,⟨⟨Z634,Z4214,Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z5320 u22 22),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),(R Z6400 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7141,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4434,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1858,(R Z5479 u22 22),Z1858,Z1858⟩,⟨(R (R Z2649 u50 50) u51 51),Z6644,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3519,(R Z7409 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3813,Z7599,(R Z191 u67 67)⟩,⟨(R Z1328 u25 25),(R Z4753 u22 22),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2089,Z5895,Z2089,Z2089⟩,⟨(R Z2993 u121 121),Z6856,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z398,Z4042,Z7791,Z398⟩,⟨(R u96 Z1548 96),Z5116,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6191 u25 25) u74 74) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3135,Z7032,Z3135,Z3135⟩⟩,⟨⟨Z692,Z4260,Z692,Z692⟩,⟨(R (R Z1733 u33 33) u50 50),Z5408,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R (R Z6497 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,(R Z7189 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z1023,Z4502,Z1023,Z1023⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5563 u103 103),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2679 u115 115),(R (R Z6720 u25 25) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3616,Z7446,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z283,Z3842,Z7631,Z283⟩,⟨(R u75 Z1406 75),(R Z4811 u22 22),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2144,Z5980,Z2144,Z2144⟩,⟨(R Z3023 u51 51),(R (R Z6903 u74 74) u82 82),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z471,Z4098,Z471,Z471⟩,⟨(R u32 Z1579 32),(R Z5218 u22 22),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2286 112),Z6310,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u54 Z3175 54),(R Z7085 u82 82),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u75 Z761 75),(R Z4320 u22 22),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1762,(R Z5433 u22 22),Z1762,Z1762⟩,⟨(R u48 Z2462 48),(R (R Z6524 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3432,(R Z7221 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4562,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1940 54),Z5722,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6741,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3656,Z7488,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z300,Z3870,(R (R Z7704 u25 25) u89 89),Z300⟩,⟨(R u96 Z1446 96),(R Z4953 u22 22),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6050,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3078,(R Z6953 u82 82),Z3078,Z3078⟩⟩,⟨⟨(R Z587 u11 11),Z4162,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u32 Z1630 32),Z5266,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2319,Z6343,Z2319,Z2319⟩,⟨Z3235,(R (R Z7118 u25 25) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4374,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1824,(R Z5460 u22 22),Z1824,Z1824⟩,⟨(R u113 Z2507 113),Z6580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R Z7256 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z1180,(R Z4626 u103 103),Z1180,Z1180⟩,⟨Z1984,Z5779,Z1984,Z1984⟩,⟨Z2876,(R (R (R Z6795 u25 25) u82 82) u89 89),Z2876,Z2876⟩,⟨Z3704,(R (R (R Z7521 u25 25) u82 82) u89 89),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7531 u82 82),(R u65 Z29 65)⟩,⟨Z1194,(R Z4646 u103 103),Z1194,Z1194⟩,⟨Z1992,Z5787,Z1992,Z1992⟩,⟨Z2891,(R Z6800 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3876,(R (R Z7710 u25 25) u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),(R Z4959 u22 22),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2201,Z6068,Z2201,Z2201⟩,⟨Z3087,Z6962,Z3087,Z3087⟩⟩,⟨⟨(R u75 Z600 75),Z4182,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1637 32),(R Z5290 u103 103),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2336,(R (R (R Z6358 u25 25) u82 82) u89 89),Z2336,Z2336⟩,⟨Z3252,(R (R Z7124 u25 25) u89 89),Z3252,Z3252⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50),(R Z4392 u103 103),(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50),(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50)⟩,⟨Z1843,(R Z5467 u22 22),Z1843,Z1843⟩,⟨(R u113 Z2520 113),Z6600,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3493,(R Z7276 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z180,Z3764,(R (R Z7582 u25 25) u89 89),Z180⟩,⟨(R u96 Z1236 96),Z4710,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z5849,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R (R Z6832 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z377,Z3994,(R (R Z7732 u25 25) u89 89),Z377⟩,⟨(R (R Z1517 u85 85) u89 89),Z5069,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u75 Z2230 75),Z6132,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3115,Z6994,Z3115,Z3115⟩⟩,⟨⟨Z654,Z4230,Z654,Z654⟩,⟨(R u96 Z1654 96),Z5363,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z6416,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,Z7152,Z3322,Z3322⟩⟩,⟨⟨Z992,Z4454,Z992,Z992⟩,⟨Z1865,(R (R Z5487 u22 22) u103 103),Z1865,Z1865⟩,⟨Z2667,Z6668,Z2667,Z2667⟩,⟨Z3564,Z7422,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3821,Z7612,(R u65 Z233 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z4799 u22 22),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u9 Z2099 9),Z5942,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2999,Z6867,Z2999,Z2999⟩⟩,⟨⟨Z405,Z4056,Z7804,Z405⟩,⟨(R u96 Z1559 96),Z5163,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),(R Z6204 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,(R Z7050 u74 74),Z3151,Z3151⟩⟩,⟨⟨Z705,Z4278,Z705,Z705⟩,⟨Z1750,Z5413,Z1750,Z1750⟩,⟨(R u112 Z2428 112),(R (R Z6502 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3380,(R (R (R (R Z7204 u25 25) u74 74) u82 82) u89 89),Z3380,Z3380⟩⟩,⟨⟨(R Z1036 u82 82),Z4518,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1922,Z5597,Z1922,Z1922⟩,⟨(R u54 Z2748 54),Z6725,(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3632,Z7459,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z288,Z3855,(R (R Z7691 u25 25) u89 89),Z288⟩,⟨(R u32 Z1419 32),Z4911,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2156,Z6005,Z2156,Z2156⟩,⟨Z3044,(R Z6909 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u75 Z545 75),Z4118,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1600 96),Z5224,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2302,Z6315,Z2302,Z2302⟩,⟨(R Z3206 u118 118),(R Z7091 u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u75 Z767 75),(R Z4334 u22 22),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5438 u22 22),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2473 112),Z6540,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1149 21),Z4582,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1954,Z5744,Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u115 115),(R Z6751 u74 74),(R (R Z2834 u103 103) u115 115),(R (R Z2834 u103 103) u115 115)⟩,⟨Z3665,(R Z7497 u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3726,(R Z7542 u82 82),(R u65 Z65 65)⟩,⟨(R Z1198 u85 85),Z4662,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1998,Z5799,Z1998,Z1998⟩,⟨(R u49 Z2901 49),Z6808,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z334,Z3881,(R (R Z7715 u25 25) u89 89),Z334⟩,⟨(R u21 Z1474 21),Z5053,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2212 u11 11),Z6080,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3094,Z6968,Z3094,Z3094⟩⟩,⟨⟨Z621,(R Z4196 u22 22),Z621,Z621⟩,⟨(R u32 Z1642 32),Z5307,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2340,(R Z6368 u82 82),Z2340,Z2340⟩,⟨Z3262,Z7128,Z3262,Z3262⟩⟩,⟨⟨Z941,Z4406,Z941,Z941⟩,⟨Z1848,(R Z5471 u22 22),Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6616,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,(R Z7398 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z184,Z3771,(R (R Z7587 u25 25) u89 89),Z184⟩,⟨(R u96 Z1244 96),Z4722,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z5864,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R (R Z6837 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z382,Z4014,Z7755,Z382⟩,⟨(R u32 Z1522 32),(R Z5089 u22 22),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2234 75),Z6160,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3124,Z7007,Z3124,Z3124⟩⟩,⟨⟨(R Z666 u73 73),Z4240,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1658 96),Z5371,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),Z6435,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3333,Z7157,Z3333,Z3333⟩⟩,⟨⟨Z1001,Z4470,Z1001,Z1001⟩,⟨Z1869,(R Z5501 u22 22),Z1869,Z1869⟩,⟨Z2672,Z6700,Z2672,Z2672⟩,⟨Z3591,(R (R Z7437 u25 25) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u22 22),Z3826,Z7620,(R (R (R Z268 u2 2) u5 5) u22 22)⟩,⟨(R (R Z1383 u11 11) u25 25),(R Z4804 u22 22),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R Z2130 u121 121),Z5960,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3006,Z6879,Z3006,Z3006⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z4066,Z7820,(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨Z1572,Z5187,Z1572,Z1572⟩,⟨(R u112 Z2273 112),(R Z6220 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u121 121),Z7074,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4294,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1754,(R Z5422 u22 22),Z1754,Z1754⟩,⟨(R u112 Z2434 112),(R (R Z6508 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,(R (R Z7209 u74 74) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z1041 u82 82),Z4534,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u54 Z1927 54),Z5649,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 (R (R (R Z2759 u22 22) u50 50) u53 53) 54),(R Z6731 u74 74),(R u54 (R (R (R Z2759 u22 22) u50 50) u53 53) 54),(R u54 (R (R (R Z2759 u22 22) u50 50) u53 53) 54)⟩,⟨Z3641,Z7470,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z293,Z3861,(R (R Z7696 u25 25) u89 89),Z293⟩,⟨(R u32 Z1426 32),Z4916,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,Z6028,Z2164,Z2164⟩,⟨(R (R Z3051 u115 115) u121 121),Z6933,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z4130 u22 22),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1604 96),Z5236,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2309,Z6324,Z2309,Z2309⟩,⟨Z3211,Z7099,Z3211,Z3211⟩⟩,⟨⟨Z777,(R Z4346 u22 22),Z777,Z777⟩,⟨(R (R Z1812 u103 103) u115 115),(R Z5442 u22 22),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u112 Z2481 112),Z6556,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,(R (R (R Z7244 u25 25) u74 74) u89 89),Z3455,Z3455⟩⟩,⟨⟨(R u21 Z1160 21),Z4598,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1972 u110 110),Z5749,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2839 u103 103) u115 115),(R Z6761 u74 74),(R (R Z2839 u103 103) u115 115),(R (R Z2839 u103 103) u115 115)⟩,⟨Z3679,(R (R (R Z7513 u25 25) u82 82) u89 89),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3741,(R Z7553 u82 82),Z158⟩,⟨(R u32 Z1209 32),Z4678,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z5809,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z3885,(R (R Z7720 u25 25) u89 89),(R (R Z351 u67 67) u103 103)⟩,⟨(R u21 Z1486 21),Z5060,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2218,Z6100,Z2218,Z2218⟩,⟨Z3103,(R (R Z6983 u25 25) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z628,Z4206,Z628,Z628⟩,⟨(R u96 Z1646 96),Z5312,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2344 u110 110),(R Z6392 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7133,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4422,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1854,(R Z5476 u22 22),Z1854,Z1854⟩,⟨Z2646,Z6632,Z2646,Z2646⟩,⟨Z3510,(R Z7404 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3794,Z7593,(R Z188 u67 67)⟩,⟨Z1307,Z4734,Z1307,Z1307⟩,⟨Z2083,Z5869,Z2083,Z2083⟩,⟨Z2989,Z6844,Z2989,Z2989⟩⟩,⟨⟨Z389,Z4030,Z7780,Z389⟩,⟨(R u32 Z1535 32),(R Z5100 u22 22),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),(R Z6175 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3131 u53 53),Z7020,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z671,Z4250,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5386,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z6494 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,Z7168,Z3341,Z3341⟩⟩,⟨⟨Z1014,Z4490,Z1014,Z1014⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5506 u22 22),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2676 u115 115),(R Z6714 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3613,(R (R Z7442 u25 25) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z276,Z3830,Z7628,Z276⟩,⟨(R u75 Z1403 75),(R Z4808 u22 22),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2136,(R Z5976 u82 82),Z2136,Z2136⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z465 9),Z4086,Z7838,(R u9 Z465 9)⟩,⟨(R u32 Z1576 32),(R Z5212 u22 22),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),(R (R Z6306 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3164,Z7081,Z3164,Z3164⟩⟩,⟨⟨(R Z747 u11 11),Z4310,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1759,(R Z5430 u22 22),Z1759,Z1759⟩,⟨(R u48 Z2458 48),(R (R Z6517 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R Z7217 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4550,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u54 Z1932 54),Z5706,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2797,Z6738,Z2797,Z2797⟩,⟨Z3649,Z7484,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z297,Z3866,(R (R Z7701 u25 25) u89 89),Z297⟩,⟨(R u96 Z1440 96),Z4935,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u110 110),Z6044,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3073,(R Z6949 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z579,Z4150,Z579,Z579⟩,⟨(R u96 Z1608 96),Z5257,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2315,Z6336,Z2315,Z2315⟩,⟨Z3232,Z7104,Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4362 u22 22),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,(R Z5455 u22 22),Z1820,Z1820⟩,⟨(R u112 Z2485 112),Z6568,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3462,(R Z7250 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u21 Z1164 21),Z4614,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1978,(R Z5764 u103 103),Z1978,Z1978⟩,⟨(R u54 Z2844 54),Z6786,(R u54 Z2844 54),(R u54 Z2844 54)⟩,⟨Z3684,(R (R (R Z7518 u25 25) u82 82) u89 89),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3760,(R (R Z7578 u25 25) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),Z4694,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),(R Z5833 u103 103),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2953,Z6817,Z2953,Z2953⟩⟩,⟨⟨Z356,Z3982,(R (R Z7728 u25 25) u89 89),Z356⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5065 u103 103),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2226,(R (R Z6125 u25 25) u89 89),Z2226,Z2226⟩,⟨Z3108,(R (R Z6988 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u9 Z637 9),Z4218,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1650 96),(R Z5321 u22 22),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2350 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7143,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z4438 u103 103),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1859,(R Z5480 u22 22),Z1859,Z1859⟩,⟨(R (R Z2650 u50 50) u51 51),Z6648,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3521,(R (R Z7412 u25 25) u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3816,Z7601,(R u65 Z221 65)⟩,⟨(R Z1330 u25 25),Z4761,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u9 Z2090 9),Z5914,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2994 u121 121),Z6857,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z400,Z4046,Z7792,Z400⟩,⟨(R u96 Z1549 96),Z5122,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3139,(R (R Z7039 u74 74) u82 82),Z3139,Z3139⟩⟩,⟨⟨Z693,Z4262,Z693,Z693⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5409,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R Z6498 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3359,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z1024,Z4506,Z1024,Z1024⟩,⟨Z1905,(R Z5564 u103 103),Z1905,Z1905⟩,⟨(R u113 Z2718 113),Z6721,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3617,Z7449,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z284,Z3847,Z7632,Z284⟩,⟨(R Z1408 u89 89),Z4848,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2145,(R (R Z5986 u25 25) u89 89),Z2145,Z2145⟩,⟨(R Z3025 u51 51),(R Z6904 u74 74),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z472,Z4102,Z472,Z472⟩,⟨(R u32 Z1580 32),(R Z5219 u22 22),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),Z6311,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u54 Z3176 54),(R Z7086 u82 82),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u75 Z762 75),(R Z4322 u22 22),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1763,(R Z5434 u22 22),Z1763,Z1763⟩,⟨(R u48 Z2463 48),(R (R Z6528 u25 25) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3433,(R Z7223 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4566,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1941 54),Z5723,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6742,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3658,(R (R (R Z7490 u25 25) u82 82) u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z308,Z3871,(R (R Z7705 u25 25) u89 89),Z308⟩,⟨(R u96 Z1450 96),(R Z4955 u22 22),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z6058 u25 25) u89 89),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3080,(R Z6956 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R Z588 u11 11),Z4166,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1631 32),Z5267,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2332,Z6346,Z2332,Z2332⟩,⟨Z3236,(R (R Z7119 u25 25) u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4378,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1828,(R Z5461 u22 22),Z1828,Z1828⟩,⟨(R u113 Z2509 113),Z6586,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R Z7261 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z1181,(R Z4630 u103 103),Z1181,Z1181⟩,⟨Z1988,Z5783,Z1988,Z1988⟩,⟨Z2885,(R Z6796 u82 82),Z2885,Z2885⟩,⟨Z3708,(R Z7522 u82 82),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42619 ok42619)
