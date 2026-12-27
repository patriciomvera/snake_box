import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35290 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3277083) (lf 286731) (lf 286731)) (node (lf 1324087980348203042) (lf 6420223621556246741008) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7047028807) (lf 1157533965012746248) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 6125057700878335901710) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112710479093893) (lf 3277139) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142328850567594819598) (lf 8043537106642709839900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436416017) (lf 1044923634303172630) (lf 5436416017) (lf 5436416017)) (node (lf 132507192074449) (lf 1108000964973576212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447049751) (lf 3277179) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639127) (lf 9150422816960100646942) (lf 12416639127) (lf 12416639127)) (node (lf 8191327264458147414166) (lf 17248993398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 137450094542886) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 121506572230797) (lf 963862685005709347) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341815) (lf 8043618185729653817398) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 7748380183268449107976) (lf 16980353229) (lf 16980353229)) (lf 1056889))) (node (node (node (lf 84122371432581) (lf 3227943) (lf 84122371432581) (lf 84122371432581)) (node (lf 89464347826477860678582308) (lf 7379400274593406222360) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8560262142083443769480) (lf 88520215658510) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255283307) (lf 134149948997646) (lf 8255283307) (lf 8255283307))) (node (node (lf 43432789794827) (lf 3162467) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719401) (lf 7379535384781250838556) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 1044923634571608090) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 10067214358) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 13745439023113) (lf 756683904920084496) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 7379481348182792060968) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 1044950573076250706) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 15570141288) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664234464075638292494) (lf 900818886352863267) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325175) (lf 9298140900131284402234) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 5534662810227242549260) (lf 14967038159) (lf 14967038159)) (lf 3326211))) (node (node (node (lf 1006739467) (lf 3391797) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 7379535382582227583000) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315496973) (lf 88520216379406) (lf 7315496973) (lf 7315496973)) (node (lf 13429734148749316948012) (lf 1098956382189486094) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837191354318991) (lf 3244399) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879653521) (lf 8043744272225569259548) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 1157559255659610148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8781388854094412939290) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397643) (lf 819738698689306648) (lf 32437539397643) (lf 32437539397643)) (node (lf 67624059232283) (lf 9372080988917983051816) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765696389844770185242) (lf 1126035157578367094) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 114852675792889672658288700) (lf 8781695129655400267858) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 1117004865827602467) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 9372026965513663807564) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 115458116829196) (lf 1827037) (lf 1827037)) (lf 3293453))) (node (node (node (lf 42333143965709) (lf 3293509) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532865974057410572) (lf 6420178592157042720796) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16040714439) (lf 141301337702420) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 945846087204503572) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674566190327676371080) (lf 3211639) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622757) (lf 8043564129339985739806) (lf 12416622757) (lf 12416622757)) (node (lf 103367511432038939215052822) (lf 17248600134) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139654554370230) (lf 127554355527716) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 120407194820747) (lf 963856087935901724) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 675614712372822024) (lf 6241869901) (lf 6241869901)) (lf 115457138711704186634747966)) (node (node (lf 99517145063557) (lf 1135039055815114787) (lf 99517145063557) (lf 99517145063557)) (node (lf 21743960140) (lf 88520216551438) (lf 21743960140) (lf 21743960140)) (node (lf 23757406242) (lf 1044913185855012878) (lf 23757406242) (lf 23757406242)) (lf 3293461)))) (node (node (node (node (lf 9463472261) (lf 3473693) (lf 9463472261) (lf 9463472261)) (node (lf 12215189671) (lf 7527172381168909221904) (lf 12215189671) (lf 12215189671)) (node (lf 99135754527527676485877768) (lf 141296371859464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 9002749776382260445198) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7526974222789667537028) (lf 3359063) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 9371720694350722990108) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 1071945232067444758) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731804336) (lf 1108016358136594452) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1252047979033067543) (lf 3506557) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292311) (lf 8043699237328807100446) (lf 12819292311) (lf 12819292311)) (node (lf 9076798001593970114710) (lf 945864784204152902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979483) (lf 127556637229126) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117414157133615939724) (lf 1144006672784883747) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309039) (lf 9371900852629469298742) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 115457848393736) (lf 6376087631) (lf 6376087631)) (lf 2105593))) (node (node (node (lf 110511187370117) (lf 3375401) (lf 110511187370117) (lf 110511187370117)) (node (lf 89464347826477860678565896) (lf 6862900447727854010392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893214347) (lf 738678859104550926) (lf 13893214347) (lf 13893214347)) (node (lf 2056427) (lf 8560181040999756775438) (lf 2056427) (lf 2056427))) (node (node (lf 9961593097067841052682) (lf 3309923) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288702993) (lf 7896044218846057807900) (lf 3288702993) (lf 3288702993)) (node (lf 14631469267) (lf 1157562553523453978) (lf 14631469267) (lf 14631469267)) (node (lf 136905641205941) (lf 137449020801046) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107210760) (lf 927820693310300176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 8043618178033072422952) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 1157562557281550418) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663447770) (lf 137454523727976) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 105014032031887) (lf 1144013269854748707) (lf 105014032031887) (lf 105014032031887)) (node (lf 516157) (lf 9371864833728054919240) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 9076437672385918910476) (lf 14966972575) (lf 14966972575)) (lf 3482023))) (node (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 6789194545579406164104) (lf 8043681219631762702360) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120960239378572) (lf 1098966829294845966) (lf 120960239378572) (lf 120960239378572)) (node (lf 69826572574799) (lf 9224443971639603740686) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398537) (lf 3408241) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550856885) (lf 9371927859933582409756) (lf 12550856885) (lf 12550856885)) (node (lf 120960776315090) (lf 11141390374) (lf 120960776315090) (lf 120960776315090)) (node (lf 69826975031351) (lf 127553684439066) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859659787) (lf 954846689523687448) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107355) (lf 8043618180232095678508) (lf 12685107355) (lf 12685107355)) (node (lf 16846135515) (lf 8781280757807751200776) (lf 16846135515) (lf 16846135515)) (node (lf 1153060609606975708) (lf 1098993765584830546) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319057) (lf 1117005965339246627) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 9372081009808703979598) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 134149814779916) (lf 1826977) (lf 1826977)) (lf 3244303))) (node (node (node (lf 9887797112474236461066) (lf 3227975) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 846773498580074636) (lf 7379409283991684235292) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714383) (lf 17247862804) (lf 16040714383) (lf 16040714383)) (node (lf 140203773255855) (lf 891803990382395412) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29139004497941) (lf 3309943) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154597) (lf 7379508364282998194206) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415303) (lf 15570108449) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 135250937036836) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 981871590655615114) (lf 774706000279396382) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107741) (lf 9371846805035894243374) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1071931485487005704) (lf 8389369941) (lf 8389369941)) (lf 140204578889967)) (node (node (lf 125906229502117) (lf 5756068777307456864272) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757857351) (lf 725157614459142152) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 1107963581577723918) (lf 15638241445) (lf 15638241445)) (lf 3227927)))) (node (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 9150485859658302554128) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125705) (lf 141296639574028) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 747675610717143054) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7527046286980976582788) (lf 3318163) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 7822203199355556839452) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432081) (lf 738678859909857306) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 9224065673668950442006) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 3408255) (lf 118209782161559) (lf 118209782161559)) (node (lf 16577388695) (lf 8043744273325080887326) (lf 16577388695) (lf 16577388695)) (node (lf 5973401625) (lf 108858899480609) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 135253218738246) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696870935) (lf 963864884028997667) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 9372080996614564446262) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 134149546344456) (lf 6376054815) (lf 6376054815)) (lf 3195139))) (node (node (node (lf 110512261177481) (lf 3522857) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402149) (lf 7379454317788934766616) (lf 128104447402149) (lf 128104447402149)) (node (lf 128657491869900) (lf 9529729038) (lf 128657491869900) (lf 128657491869900)) (node (lf 68726792478765) (lf 9076689875064563744782) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387275) (lf 3260777) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703057) (lf 9297996768450533867548) (lf 7583703057) (lf 7583703057)) (node (lf 6241820755) (lf 11007172644) (lf 6241820755) (lf 6241820755)) (node (lf 139104664330421) (lf 8781596017478249103382) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972865490711134344) (lf 1134986279256350736) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16711622839) (lf 9298059825442386935848) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1126027460996972648) (lf 1794139) (lf 1794139)) (node (lf 1144052309766652090) (lf 16778215532) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 7010483411371519295630) (lf 1116992771199516707) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 499761) (lf 9150539933640156676168) (lf 499761) (lf 499761)) (node (lf 778321) (lf 6051225687487578062860) (lf 778321) (lf 778321)) (lf 3178761))) (node (node (node (lf 1171595) (lf 3473729) (lf 1171595) (lf 1171595)) (node (lf 8560118009301034123400) (lf 9371864807339775852568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322920488879407095878) (lf 1157562552718147598) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 13503584177088541573198) (lf 10066509844) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1523892) (lf 7379454321087469649950) (lf 1523892) (lf 1523892)) (node (lf 1761367) (lf 1044926383820439590) (lf 1761367) (lf 1761367)) (node (lf 1684415537855774774) (lf 135250265948186) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10404368998033204142090) (lf 1116976278524944408) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16845856923) (lf 9298113870836938735660) (lf 16845856923) (lf 16845856923)) (node (lf 16846151899) (lf 7305550239107557474312) (lf 16846151899) (lf 16846151899)) (lf 1153060609204125884)) (node (node (lf 29140078370853) (lf 1117009263874179107) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 9372081013107238862932) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 9076743917160580661260) (lf 1810593) (lf 1810593)) (lf 3440913))) (node (node (node (lf 112711552835723) (lf 3457353) (lf 112711552835723) (lf 112711552835723)) (node (lf 103365704188044) (lf 7895918118056491204636) (lf 103365704188044) (lf 103365704188044)) (node (lf 8781650092566125265038) (lf 738678859641421846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788145326) (lf 884756) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1243022086335823893) (lf 3424633) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 135804653068499) (lf 1319020) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445145505848) (lf 8781695104366632828964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 918821190502735902) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 9372026949020989390894) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 82472499068936) (lf 8389369885) (lf 8389369885)) (lf 9445881521099734106334)) (node (node (lf 1026919682631073957) (lf 6862891436130552741904) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 725164211529007112) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 8559964868217642598414) (lf 66528037642313) (lf 66528037642313)) (lf 3408153)))) (node (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 9372026932528314974224) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766045382) (lf 17248124940) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117020815994978472) (lf 115458251046926) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 25840603766799) (lf 3473761) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 6863008536317934354460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 10805788698) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 91269531746326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117659959230615) (lf 3539327) (lf 117659959230615) (lf 117659959230615)) (node (lf 3825655861) (lf 9371927861033094037534) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 1098987171535028294) (lf 5973286937) (lf 5973286937)) (node (lf 13946306040904549089338) (lf 130855977467986) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52231030431771) (lf 927837185984806947) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 8043735281518988918842) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 8560235080896750436360) (lf 14967070935) (lf 14967070935)) (lf 3260675))) (node (node (node (lf 900812294115631236) (lf 3522861) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 128105521160359) (lf 7379508360984463310872) (lf 128105521160359) (lf 128105521160359)) (node (lf 128657491869834) (lf 945844441963970574) (lf 128657491869834) (lf 128657491869834)) (node (lf 62129722466349) (lf 9002956941965119864846) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198828687) (lf 3195245) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686383) (lf 8043699236229295472668) (lf 16174686383) (lf 16174686383)) (node (lf 7852499029) (lf 1157540563961659428) (lf 7852499029) (lf 7852499029)) (node (lf 1135043461982617780) (lf 90170288537626) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1269787) (lf 756688302966595608) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 8855401018067335692328) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195859) (lf 1126030759531855982) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732019293) (lf 135256305746036) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1318945) (lf 954873077803057187) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 9298239987019668127816) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 8781388846397831544844) (lf 729169) (lf 729169)) (lf 3326217))) (node (node (node (lf 42332338626571) (lf 3178821) (lf 42332338626571) (lf 42332338626571)) (node (lf 59927477723173) (lf 9372026936926361485336) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448463) (lf 270356) (lf 14027448463) (lf 14027448463)) (node (lf 140203907735787) (lf 1107967979624251412) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316511015049) (lf 3277173) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661720085) (lf 7527046288075924013086) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003799) (lf 1157562554328760358) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 8781397866791225835556) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008792731) (lf 819740897712562204) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 9372026947921477763116) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 8781289765007005958152) (lf 138003407855771) (lf 138003407855771)) (lf 69827243663423)) (node (node (lf 1315079681447600162) (lf 1117010363385823267) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 178126521466952) (lf 9298276037806919712880) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105553) (lf 747675606019375118) (lf 2105553) (lf 2105553)) (lf 3178773))) (node (node (node (lf 95118293082253) (lf 3539277) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142112670088899641358) (lf 9297870667660967264284) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448841) (lf 10805755926) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991999184944) (lf 16778215444) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 11437260579666835849238) (lf 7822257243650597011486) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804116164759) (lf 17248927854) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 11140956198) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537051025421) (lf 1134993975837745182) (lf 33537051025421) (lf 33537051025421)) (node (lf 12684992669) (lf 9371864822732938641460) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 8560027915313891016712) (lf 14832853149) (lf 14832853149)) (lf 9445881518900173848766)) (node (node (lf 1368103) (lf 6862900443329807499280) (lf 1368103) (lf 1368103)) (node (lf 14362984647) (lf 9127075848) (lf 14362984647) (lf 14362984647)) (node (lf 1621361844068098120) (lf 9076473702282449567758) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522841))))) (node (node (node (node (node (lf 17314365450) (lf 3375389) (lf 17314365450) (lf 17314365450)) (node (lf 100617059377319) (lf 7379508356586416799760) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528713) (lf 945844441561317384) (lf 4899528713) (lf 4899528713)) (node (lf 132506789388489) (lf 90169483231246) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835717) (lf 3293523) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524477583) (lf 6862963500321660567580) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965201) (lf 1157552657650221078) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074417) (lf 1126015363751493652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1252030385236410391) (lf 3391869) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16577405111) (lf 9297996769550045495326) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061571222) (lf 16778215457) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 7748524314949199642662) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 846764701413228684) (lf 1080956277062172707) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341807) (lf 9371846809433940754486) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 747672312182259720) (lf 14832738461) (lf 14832738461)) (lf 1056881))) (node (node (node (lf 92918464454789) (lf 3260711) (lf 92918464454789) (lf 92918464454789)) (node (lf 89464347790445215167578120) (lf 8043483061248158040088) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1044953874766045320) (lf 141296773791758) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8255299691) (lf 135249460641806) (lf 8255299691) (lf 8255299691))) (node (node (lf 43433863536651) (lf 3195235) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288719377) (lf 7527109337371195686940) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 1157552657918656538) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028069) (lf 130851950936086) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759301653) (lf 774698303698001936) (lf 31337759301653) (lf 31337759301653)) (node (lf 8120639541) (lf 7379508369780556333096) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 1157552661676752978) (lf 14564384921) (lf 14564384921)) (node (lf 140204578791611) (lf 130857453863016) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 86441664369572614550798350) (lf 918833285130780707) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 9371927876426256826426) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 6051171644292049518604) (lf 17114587351) (lf 17114587351)) (lf 3350935))) (node (node (node (lf 1812045835) (lf 3424565) (lf 1812045835) (lf 1812045835)) (node (lf 128105521160357) (lf 8043618169236979400728) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802504204) (lf 78073983500302) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13429788191944845393964) (lf 1107963581578444814) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 927837191354310794) (lf 3285391) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16174686377) (lf 8855419025868775440412) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771155) (lf 1107975679092113444) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 91269800181786) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029725442059) (lf 837753097467224088) (lf 50029725442059) (lf 50029725442059)) (node (lf 67624193450011) (lf 8855220876281263800364) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853203) (lf 5239505895649074839560) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672121417788) (lf 9003056058540317540434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 1135019264605519907) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 9372062994310682837068) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 127552744914956) (lf 1827033) (lf 1827033)) (lf 3326221))) (node (node (node (lf 42334217707533) (lf 3342661) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 6641539521041959993372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893165199) (lf 127554154201108) (lf 13893165199) (lf 13893165199)) (node (lf 132507191861423) (lf 1071946878649925652) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252850316) (lf 3228023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16443187381) (lf 9297942726354516951070) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748167) (lf 14093533217) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 11006738468) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1116978477548199964) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 747672307484491784) (lf 8389369947) (lf 8389369947)) (lf 115457138711704186634616894)) (node (node (lf 125906229469349) (lf 1144046255204073507) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 10805583892) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 78072573493262) (lf 1925349) (lf 1925349)) (lf 3326229)))) (node (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 12215238823) (lf 7822320286348798918672) (lf 12215238823) (lf 12215238823)) (node (lf 128107132035271) (lf 1098966828892192776) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 9224110705267177717774) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458746023) (lf 6715398554930970476572) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 1098966829831716886) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731607728) (lf 1108019656671526932) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1252047979033116695) (lf 3539325) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16577454263) (lf 9371864810638310735902) (lf 16577454263) (lf 16577454263)) (node (lf 5973401685) (lf 1157540566243360838) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 13288439878) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990895282853224588) (lf 810742494416699427) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309023) (lf 9150666024534118629430) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 127552476479496) (lf 8523604059) (lf 8523604059)) (lf 2105585))) (node (node (node (lf 110512261111941) (lf 3424553) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121824421) (lf 7379409281792660979736) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772377293) (lf 1157515273717448718) (lf 15772377293) (lf 15772377293)) (node (lf 68727060930667) (lf 891790798793261070) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593105863934074890) (lf 3342691) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7583703085) (lf 8043618171436002656284) (lf 7583703085) (lf 7583703085)) (node (lf 14631485651) (lf 747687708901818404) (lf 14631485651) (lf 14631485651)) (node (lf 136905641074869) (lf 9076689879462610255894) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107194376) (lf 954842291477176336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 7822320299542938452008) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 141302814310504) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663447738) (lf 15972810860) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 122606218076303) (lf 918834384642424867) (lf 122606218076303) (lf 122606218076303)) (node (lf 516153) (lf 8855365006862502707272) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 9395404812) (lf 17114587295) (lf 17114587295)) (lf 3514795))) (node (node (node (lf 10403029131) (lf 3375425) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123428) (lf 8855337958876459368472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 1157559254183215118) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 9076897040647423164430) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907356971112272592904) (lf 3441009) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12483739828) (lf 9372026939125384740892) (lf 12483739828) (lf 12483739828)) (node (lf 134154915848402) (lf 11141128230) (lf 134154915848402) (lf 134154915848402)) (node (lf 1684415537923154006) (lf 10335649818) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 50031738740763) (lf 963853888912646168) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845873339) (lf 9297996777246626889772) (lf 16845873339) (lf 16845873339)) (node (lf 14832853147) (lf 639585915219591176) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609606975676) (lf 1108000964973789266) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 303139) (lf 1144027563506122787) (lf 303139) (lf 303139)) (node (lf 1515681) (lf 9298122900026426048596) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 135249326424076) (lf 1810649) (lf 1810649)) (lf 3293455))) (node (node (node (lf 9887797121270329483274) (lf 3260743) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103365905588388) (lf 7526983236581629083676) (lf 103365905588388) (lf 103365905588388)) (node (lf 131406606491847) (lf 130852689133588) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788374734) (lf 13288128532) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46731190542357) (lf 3342711) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 8043591150937750011934) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 15570575464) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295481) (lf 137449960325156) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 981886983952629915) (lf 783713199668355102) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 9298086850338686091310) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1098953083653881864) (lf 6241820701) (lf 6241820701)) (lf 140204578824415)) (node (node (lf 125905692565637) (lf 5829855753602429288464) (lf 125905692565637) (lf 125905692565637)) (node (lf 179225630408775) (lf 88519813005320) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443547813) (lf 1125977980355641358) (lf 16443547813) (lf 16443547813)) (lf 3277079)))) (node (node (node (node (lf 22541666230281) (lf 3195173) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 9298059812248247402512) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9395511308) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 9002758783581515202574) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410598) (lf 8043564128240474112028) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948553) (lf 747686059164614682) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 90170020102166) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 3441023) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 8855419026968287068190) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 108862456561734) (lf 8120901717) (lf 8120901717)) (node (lf 13946306041455445885018) (lf 137452242026566) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 52228882915351) (lf 1080958476085461027) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 8043681238323460374586) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 135249057988616) (lf 8523604047) (lf 8523604047)) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 3375405) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 7379472332187444281368) (lf 97318121824393) (lf 97318121824393)) (node (lf 119860593524874) (lf 10805690382) (lf 119860593524874) (lf 119860593524874)) (node (lf 59930564993069) (lf 9224263827654508593166) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 96217938927759) (lf 3309929) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702701) (lf 9371783744745506291740) (lf 11879702701) (lf 11879702701)) (node (lf 7852433491) (lf 11006910500) (lf 7852433491) (lf 7852433491)) (node (lf 134705544077493) (lf 9076843001849941131286) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972878685320454294) (lf 1143993478645309456) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416622761) (lf 9371846801737359360040) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978131) (lf 1157562558757945448) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 134156391448686) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 1144014369366392867) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466993) (lf 9298113886230101524552) (lf 466993) (lf 466993)) (node (lf 761945) (lf 84671790792716) (lf 761945) (lf 761945)) (lf 3211529))) (node (node (node (lf 1269899) (lf 3506497) (lf 1269899) (lf 1269899)) (node (lf 8560118009301034107016) (lf 7896161310237346398232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929432590) (lf 141297310679060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584177088541573166) (lf 891795194289242132) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 79724190736521) (lf 3539313) (lf 79724190736521) (lf 79724190736521)) (node (lf 1523894) (lf 8043537107742221467678) (lf 1523894) (lf 1523894)) (node (lf 65426915254343) (lf 1157552658723962918) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204444672215) (lf 137449289236506) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10404369013426501156891) (lf 1134990677302861848) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004373065261210) (lf 9371900847131911159852) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070875) (lf 7748272096877392019464) (lf 14967070875) (lf 14967070875)) (lf 2089087)) (node (node (lf 10773132750418941878306) (lf 1135023662652096547) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105505) (lf 9150666042126304673878) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 9076897039547911536652) (lf 1777873) (lf 1777873)) (lf 3457297))) (node (node (node (lf 86321394720901) (lf 3490121) (lf 86321394720901) (lf 86321394720901)) (node (lf 846773498580074636) (lf 8043492070646436053020) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 1157515274254319638) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712696787118) (lf 15972810772) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1243039678521868309) (lf 3449251) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 65424767508519) (lf 7379535385880762466334) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976631447) (lf 2105452) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955257345633878072) (lf 108862791794726) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15944730714125) (lf 927828389891694622) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 9372080992216517935150) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 9076473698983914684424) (lf 14832853205) (lf 14832853205)) (lf 9445881521099734106302)) (node (node (lf 1026915284316102788) (lf 7379400270195359711248) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117661570236615) (lf 738678858701897736) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642281) (lf 675618016679084046) (lf 66528037642281) (lf 66528037642281)) (lf 3424537)))) (node (node (node (node (lf 1188989885655154697) (lf 3326245) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 57727649128457) (lf 9372080975723843518480) (lf 57727649128457) (lf 57727649128457)) (node (lf 972891882211819656) (lf 1157552656979132428) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1117024664621220008) (lf 127552879132686) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43432789811215) (lf 3490145) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176664227982) (lf 7379517370382741323804) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 10335821850) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 108861718052886) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 963870386419859607) (lf 684626310546522128) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825655849) (lf 9298239963929923944478) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 1157560357452955718) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140459) (lf 134154512400466) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 34636696838159) (lf 1080959575597105187) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 8781596009781667708936) (lf 14967070927) (lf 14967070927)) (lf 3285391))) (node (node (node (lf 900812294652502148) (lf 3359023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128104447402121) (lf 7822230218754297856024) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 1157540562485264398) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 9076743918260092289038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908618) (lf 3244397) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879686313) (lf 9371864809538799108124) (lf 11879686313) (lf 11879686313)) (node (lf 6241820693) (lf 1044925284308811812) (lf 6241820693) (lf 6241820693)) (node (lf 1117027413064843444) (lf 7305649328194964455450) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 17044376608779) (lf 774702701744513048) (lf 17044376608779) (lf 17044376608779)) (node (lf 16711622825) (lf 9150548923247225389096) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 1157562559160598638) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019261) (lf 137455329034356) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270367) (lf 963880277192015907) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 9372026963314640552008) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 91268860657676) (lf 1056857) (lf 1056857)) (lf 3358987))) (node (node (node (lf 42333143932939) (lf 3195205) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 9372080980121890029592) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967751) (lf 1318932) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 1125982378402168852) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114908697059465) (lf 3309941) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 8043555122140730982430) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907527) (lf 13288128545) (lf 65427317907527) (lf 65427317907527)) (node (lf 139654621749462) (lf 9224119724561060380708) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 102814874558603) (lf 900805692213190684) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124061) (lf 9372080991117006307372) (lf 4094124061) (lf 4094124061)) (node (lf 16846119067) (lf 9002650693891923230728) (lf 16846119067) (lf 16846119067)) (lf 69826975227999)) (node (node (lf 1315079681447624741) (lf 1135024762163740707) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521466952) (lf 9372063014101892137072) (lf 178126521466952) (lf 178126521466952)) (node (lf 1712289) (lf 9529622542) (lf 1712289) (lf 1712289)) (lf 3195157))) (node (node (node (lf 112710479126669) (lf 3359055) (lf 112710479126669) (lf 112710479126669)) (node (lf 11142328850567662002214) (lf 9371657643955939688476) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7583965261) (lf 10067386390) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991998988336) (lf 1098987168514752532) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544570728486) (lf 7896044219945569435678) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 122609976533143) (lf 16375881844) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641238745) (lf 130853024677926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129237069837) (lf 1144001175226703902) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091053) (lf 9150666023434607001652) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 8781388844198808289288) (lf 14832804045) (lf 14832804045)) (lf 2105473)) (node (node (lf 10846928735012546469922) (lf 7379409277394614468624) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1646665) (lf 10805641224) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 9224047654872394416142) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162395))))) (node (node (node (node (node (lf 1138821) (lf 3391773) (lf 1138821) (lf 1138821)) (node (lf 100067236446375) (lf 9371765723749927010320) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729259986953) (lf 1044923633363648520) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 7305649321597894688782) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 3342675) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221927) (lf 8043555121041219354652) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448525) (lf 88520753250326) (lf 14027448525) (lf 14027448525)) (node (lf 132507191877809) (lf 1099005860212703252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1252047977422454807) (lf 3416479) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 101717107859607) (lf 9371783745845017919518) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 16778535034) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056315) (lf 891803992932794406) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084556) (lf 1116985074618007587) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341791) (lf 9371864823832450269238) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 9076545756577952743432) (lf 16980353181) (lf 16980353181)) (lf 2105599))) (node (node (node (lf 110510650499205) (lf 3309863) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347826474012186542088) (lf 9297861658262689251352) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14698537165) (lf 725162012908371982) (lf 14698537165) (lf 14698537165)) (node (lf 16846282987) (lf 137448483930126) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863667727) (lf 3228003) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 7600896313666168111132) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 1157555956453589018) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 134150485868566) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31337759301641) (lf 783705503086960656) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825541145) (lf 9371765736944066543656) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 1157559258746617938) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 134155988795496) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550765582) (lf 954862082686615587) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9372026955618059157562) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 78074720927756) (lf 14967038111) (lf 14967038111)) (lf 3416479))) (node (node (node (lf 1812062219) (lf 3359031) (lf 1812062219) (lf 1812062219)) (node (lf 128104447385737) (lf 7527172385566955733016) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432077) (lf 1071945231530573838) (lf 14027432077) (lf 14027432077)) (node (lf 1957999) (lf 1125977980356362254) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 9150566931048665137180) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206611) (lf 1157560355171254308) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511223) (lf 108861986488346) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738724379) (lf 900803493189935128) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414197357364871227) (lf 9297942734051098345516) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 138003542139091) (lf 6124949611188743929864) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 9076843034835289964626) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 1144026463994478627) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 9372081008709192351820) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 9396125708) (lf 1827025) (lf 1827025)) (lf 3162383))) (node (node (node (lf 42334217805837) (lf 3162439) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 6715326497336932417564) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 141302814277652) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485263) (lf 1098968476816801812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058213) (lf 9371729702649489375262) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415315) (lf 14094180434) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 130852890460196) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073868939) (lf 1144000075715076124) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094009373) (lf 7600959373956556062766) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 9126969352) (lf 6241869853) (lf 6241869853)) (lf 115457138711704186097745982)) (node (node (lf 125905424130181) (lf 1135043453861691427) (lf 125905424130181) (lf 125905424130181)) (node (lf 47834058006599) (lf 17247862817) (lf 47834058006599) (lf 47834058006599)) (node (lf 1917156) (lf 1071934784021889038) (lf 1917156) (lf 1917156)) (lf 3162391)))) (node (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 7896107262643771342864) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 1157559253780561928) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 91268994875406) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7527046286980976582794) (lf 3539287) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 6862972507520915324956) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 1157560354231730198) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464106941382832) (lf 84672461881366) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282290327) (lf 8043708244528061857822) (lf 12282290327) (lf 12282290327)) (node (lf 5973401673) (lf 1044943976006484038) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002875) (lf 130855172161606) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1302559) (lf 918828887084204067) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9372026953419035902006) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 9127690248) (lf 6376087583) (lf 6376087583)) (lf 3162371))) (node (node (node (lf 92919001391241) (lf 3457321) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 8043492068447412797464) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772377295) (lf 747686058359308302) (lf 15772377295) (lf 15772377295)) (node (lf 62129722712141) (lf 8781541969884674048014) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961593105864873598986) (lf 3178857) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288670225) (lf 8855274910680699322396) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 1157516374705487908) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 8560235088593331830806) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280507017) (lf 1080943082922598416) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639145) (lf 7896107275837910876200) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 1157559260223012968) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663316666) (lf 16375513196) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 105014031999119) (lf 954863182198259747) (lf 105014031999119) (lf 105014031999119)) (node (lf 516145) (lf 9371873840927309676616) (lf 516145) (lf 516145)) (node (lf 778333) (lf 82472767504396) (lf 778333) (lf 778333)) (lf 3547567))) (node (node (node (lf 1155211) (lf 3408193) (lf 1155211) (lf 1155211)) (node (lf 8560081976655523119240) (lf 9298059816646293913624) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 52232104501263) (lf 1107974028549603342) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856700463) (lf 9224470993237368012814) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12483739828) (lf 9372080982320913285148) (lf 12483739828) (lf 12483739828)) (node (lf 134155184283858) (lf 17248337958) (lf 134155184283858) (lf 134155184283858)) (node (lf 1684415537923153974) (lf 130852219371546) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 50031738707979) (lf 981868287690563608) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325083) (lf 9371846803936382615596) (lf 12819325083) (lf 12819325083)) (node (lf 14967070931) (lf 5534662808028219293704) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513900345000124) (lf 9076870056433054236754) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 319523) (lf 963886874261880867) (lf 319523) (lf 319523)) (node (lf 2105529) (lf 9298239993616737894484) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 137448349712396) (lf 1810641) (lf 1810641)) (lf 3375377))) (node (node (node (lf 9887797121271134789642) (lf 3293511) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 96768634421388) (lf 7600770212876601507868) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609439662223) (lf 141303619682324) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788374702) (lf 14093533204) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46732801155093) (lf 3375481) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 6863008537417445982238) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415255) (lf 17248878696) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077753) (lf 7748524313849688014884) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 981886983818403978) (lf 810734797835231262) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107373) (lf 9298113871936450363438) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1107960283042840584) (lf 8389369933) (lf 8389369933)) (lf 140204578824383)) (node (node (lf 125906229436549) (lf 7379382255796850196496) (lf 125906229436549) (lf 125906229436549)) (node (lf 179226167279687) (lf 141296371138568) (lf 179226167279687) (lf 179226167279687)) (node (lf 134155989721252) (lf 82472901722126) (lf 134155989721252) (lf 134155989721252)) (lf 3293463)))) (node (node (node (node (lf 40133852274697) (lf 3227941) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 9371864802941729341456) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 10805673996) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621449384) (lf 9224119712466432475150) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 17043571204107) (lf 3408225) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071953480082833550) (lf 6862999529118679597084) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027399313) (lf 1157516374034399258) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 7305649325995941199894) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100066162573463) (lf 3473791) (lf 100066162573463) (lf 100066162573463)) (node (lf 135801968320663) (lf 9150566932148176764958) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 141300532609094) (lf 5973385241) (lf 5973385241)) (node (lf 13946306041455445884986) (lf 127557442535506) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 34636696870927) (lf 1116987273641295907) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 8043699252721969889338) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 137448081276936) (lf 6375989279) (lf 6375989279)) (lf 3227907))) (node (node (node (lf 756688309946753156) (lf 3391789) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 128104984289447) (lf 9371720692151699734552) (lf 128104984289447) (lf 128104984289447)) (node (lf 128656686547082) (lf 17248141326) (lf 128656686547082) (lf 128656686547082)) (node (lf 68727060930637) (lf 8560235084195285319694) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124972175) (lf 3342697) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702697) (lf 7527172387765978988572) (lf 11879702697) (lf 11879702697)) (node (lf 5704933397) (lf 17248321572) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982748884) (lf 9076870023447705403414) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7969822190145161576584) (lf 702645107102547992) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 9371864816135868874792) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 141303619682412) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 135255903092846) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627843104910) (lf 1080966172666970147) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 8855401035659521736776) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 90169349013516) (lf 761937) (lf 761937)) (lf 3227913))) (node (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9150539907251877609496) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 88521021014036) (lf 14027448519) (lf 14027448519)) (node (lf 13503521126143666798638) (lf 945838390622994452) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 97316511015053) (lf 3178869) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1157559255793827878) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 91270471270436) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10404369013426366930954) (lf 1143997876691820568) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548349) (lf 9298140892434703007788) (lf 1548349) (lf 1548349)) (node (lf 16846119123) (lf 8559928836122088685576) (lf 16846119123) (lf 16846119123)) (lf 69827243729007)) (node (node (lf 1315075283132653602) (lf 1144030862041055267) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 9445588753034933305504) (lf 9372081014206750490710) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 675618010907705358) (lf 2105561) (lf 2105561)) (lf 3490065))) (node (node (node (lf 95117487743109) (lf 3539273) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 8855148809891132719132) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 1157516373765963798) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 16375513108) (lf 1974385) (lf 1974385))) (node (node (lf 1243039680132481045) (lf 3473785) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 65425170161703) (lf 7527109338470707314718) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164807) (lf 15972810785) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 115459861659686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537051025429) (lf 1080950779503992862) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 9371765743541136310324) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 84671522357256) (lf 14832853197) (lf 14832853197)) (lf 9445881521099733975230)) (node (node (lf 1026919682362613892) (lf 8043483056850111528976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13826064583) (lf 1157515273314795528) (lf 13826064583) (lf 13826064583)) (node (lf 62129453998121) (lf 8781325797102559870990) (lf 62129453998121) (lf 62129453998121)) (lf 3473689)))) (node (node (node (node (lf 1188989886728896521) (lf 3162407) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 57728185999369) (lf 5829873772398985314328) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747592) (lf 141296640294924) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 9530343438) (lf 1925227) (lf 1925227))) (node (node (lf 43433863553039) (lf 3514795) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450033) (lf 8043600157037493141532) (lf 1450033) (lf 1450033)) (node (lf 1522266157846528083) (lf 17248239642) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768820) (lf 115458787917846) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 117659959279767) (lf 702640709056036880) (lf 117659959279767) (lf 117659959279767)) (node (lf 3825655833) (lf 9372026940224896368670) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 1126008769299300422) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140411) (lf 135254024044626) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52228882882575) (lf 1116988373152940067) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 8855419042361449857082) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 9076743914961557405704) (lf 17114587355) (lf 17114587355)) (lf 3293443))) (node (node (node (lf 900812294652559497) (lf 3457327) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318121808009) (lf 7379517368183718068248) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315529805) (lf 1157552657113350158) (lf 7315529805) (lf 7315529805)) (node (lf 13429788193594314408012) (lf 9076842997451894620174) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 927828394321764490) (lf 3309933) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879686289) (lf 8043708243428550230044) (lf 11879686289) (lf 11879686289)) (node (lf 64327672045589) (lf 1157552658589745188) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041811574325428) (lf 8560027925209495666714) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 32437673631771) (lf 783709901133471768) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9298239969427482083368) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 1157560360539963508) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727329366109) (lf 137455463252086) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270365) (lf 1117002666804314147) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 9298276015816687157320) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 7305658327697637818380) (lf 729121) (lf 729121)) (lf 3178765))) (node (node (node (lf 42334217674763) (lf 3227973) (lf 42334217674763) (lf 42334217674763)) (node (lf 11068316686594672459788) (lf 6198817663272125448220) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858267791) (lf 2105364) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090799) (lf 10334978068) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114910844559497) (lf 3342709) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363464596172608667668) (lf 9371720695450234617886) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 65426780905495) (lf 13288874054) (lf 65426780905495) (lf 65426780905495)) (node (lf 139654621749430) (lf 108862657576996) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 120409073885339) (lf 918820090991108124) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107771) (lf 7379508373079091216430) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 9076437670186895654920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 69826975227967)) (node (node (lf 99517413531813) (lf 1144031961552699427) (lf 99517413531813) (lf 99517413531813)) (node (lf 21743894600) (lf 9372081028500401651824) (lf 21743894600) (lf 21743894600)) (node (lf 9445732885817342951584) (lf 891790796242714638) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227925))) (node (node (node (lf 112711552868493) (lf 3162451) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142328850567662002190) (lf 6862945485923151052828) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436448785) (lf 1157533965952270358) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 1126008766681628692) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544570728470) (lf 8043618172535514284062) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804116066455) (lf 17248977012) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 134151559610406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280076) (lf 774711497837576227) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9372026952319524274228) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 91268592222216) (lf 16980353237) (lf 16980353237)) (lf 1056895)) (node (node (lf 1324083581899038754) (lf 7526983229984559317008) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5436416071) (lf 9127862280) (lf 5436416071) (lf 5436416071)) (node (lf 1621357445551554600) (lf 84671925010446) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195163))))) (node (node (node (node (node (lf 1130628) (lf 3440925) (lf 1130628) (lf 1130628)) (node (lf 11678318759) (lf 8043618164838932889616) (lf 11678318759) (lf 11678318759)) (node (lf 7047028745) (lf 1157552656710696968) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899561) (lf 738668411462385678) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403519221903) (lf 9297933718055750565916) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448521) (lf 141297311383574) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731804368) (lf 134148204101652) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10256777044239291973655) (lf 3473789) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819292327) (lf 8043681222930297585694) (lf 12819292327) (lf 12819292327)) (node (lf 9076798002144061472918) (lf 17249026170) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979499) (lf 115462009143366) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 990895282853224602) (lf 1134999473395925027) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341883) (lf 9371873831031705026614) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 108860778528776) (lf 6376087639) (lf 6376087639)) (lf 2105597))) (node (node (node (lf 92919001325701) (lf 3326247) (lf 92919001325701) (lf 92919001325701)) (node (lf 89464347826477860678582280) (lf 9371648634557661675544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15772278989) (lf 725164211931660302) (lf 15772278989) (lf 15772278989)) (node (lf 1958123) (lf 7748524301755060109326) (lf 1958123) (lf 1958123))) (node (node (lf 9961448981879765196810) (lf 3260771) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288703017) (lf 7822257242551085383708) (lf 3288703017) (lf 3288703017)) (node (lf 14363033811) (lf 1098966830100152346) (lf 14363033811) (lf 14363033811)) (node (lf 139104933028021) (lf 135249997512726) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210772) (lf 900799095143424016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 7379535391378320605224) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 1157560358258262098) (lf 16711885013) (lf 16711885013)) (node (lf 138004481663163) (lf 135255500439656) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 87421577519247) (lf 1116991671687872547) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 9372080998813587701818) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 7748272099076415275020) (lf 17114587343) (lf 17114587343)) (lf 3449251))) (node (node (node (lf 1197971795471335435) (lf 3359035) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 128104984289417) (lf 7822320290746845429784) (lf 128104984289417) (lf 128104984289417)) (node (lf 14832738445) (lf 1157555955648282638) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574827) (lf 9003083042754686468110) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9346855575561) (lf 3375473) (lf 9346855575561) (lf 9346855575561)) (node (lf 8855234388183685070992) (lf 9298140883638609985564) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269854716114) (lf 11140382753) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440148023) (lf 115459056353306) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673615371) (lf 918817891967852568) (lf 32437673615371) (lf 32437673615371)) (node (lf 11585104751533025091610) (lf 9371765739143089799212) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733439131) (lf 76974940848136) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 1071972167417954386) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319065) (lf 1080977167783411747) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 9298239990318203011150) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 130851279847436) (lf 2105567) (lf 2105567)) (lf 3211535))) (node (node (node (lf 9887652997286160605194) (lf 3211591) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103915460010125) (lf 6862900449926877265948) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 10805411860) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485231) (lf 11140382740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252833928) (lf 3277175) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16443220149) (lf 6862999530218191224862) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748119) (lf 17248698450) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393817) (lf 134151425392676) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 837756402579759242) (lf 756691601501478942) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107757) (lf 8855337970971087274030) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 945830694041583624) (lf 6241820749) (lf 6241820749)) (lf 115457138711701987074490430)) (node (node (lf 99517413499013) (lf 1144050653250650147) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762757857351) (lf 137449759055994) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443580645) (lf 1098956382188765198) (lf 16443580645) (lf 16443580645)) (lf 3211543)))) (node (node (node (node (lf 90169349832837) (lf 3490079) (lf 90169349832837) (lf 90169349832837)) (node (lf 26940786663461) (lf 8043681215233716191248) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906183) (lf 1125988426656464904) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 7305658328797149446158) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 7379481341585722294300) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948557) (lf 1125988427595989014) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011328954544) (lf 9076491721079005593622) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 16577388711) (lf 8043735266125826129950) (lf 16577388711) (lf 16577388711)) (node (lf 8120901719) (lf 1157552660871446598) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 134153707094086) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 17044242358287) (lf 954857684640038947) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 9372062982216054931510) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 130851011411976) (lf 8523604055) (lf 8523604055)) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 3506473) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 6420223625954293252120) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698537099) (lf 1157516373229092878) (lf 14698537099) (lf 14698537099)) (node (lf 68726792478797) (lf 9002902898769591320590) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87420906365067) (lf 3211625) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703081) (lf 9150422815860589019164) (lf 7583703081) (lf 7583703081)) (node (lf 5973385299) (lf 11006148641) (lf 5973385299) (lf 5973385299)) (node (lf 139104664461493) (lf 945838392368316438) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 828750302635278472) (lf 1116971880478433296) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639129) (lf 8855337967672552390696) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 1157560359734657128) (lf 16711884953) (lf 16711884953)) (node (lf 1135045110511911098) (lf 16509747308) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 122606218043535) (lf 963870381587218467) (lf 122606218043535) (lf 122606218043535)) (node (lf 1056831) (lf 8855392028460266979400) (lf 1056831) (lf 1056831)) (node (lf 778329) (lf 7748308127873434304524) (lf 778329) (lf 778329)) (lf 3383707))) (node (node (node (lf 10403045515) (lf 3440961) (lf 10403045515) (lf 10403045515)) (node (lf 8560118005452542083208) (lf 9371846792941266337816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028197523471) (lf 1125988427059118094) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 9224480000436622770190) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1491124) (lf 6862945487022662680606) (lf 1491124) (lf 1491124)) (node (lf 134155184308437) (lf 1157540564095877158) (lf 134155184308437) (lf 134155184308437)) (node (lf 1684412239320891446) (lf 134150754304026) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10404224882845128286218) (lf 1080947480969109528) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16845889723) (lf 9371864818334892130348) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356819) (lf 78074452492296) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606779068) (lf 9076897078030818508882) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1351717) (lf 1080980466318344227) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 9372026969911710318676) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 9002956940865608237068) (lf 2105565) (lf 2105565)) (lf 3408145))) (node (node (node (lf 95117487743115) (lf 3342663) (lf 95117487743115) (lf 95117487743115)) (node (lf 103365905588364) (lf 7822131141761518780444) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532684431) (lf 141303753916436) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317913600174) (lf 15570108436) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675520925860) (lf 8043600158137004769310) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631495) (lf 884769) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 9002956954059747770404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952621706) (lf 819741997224189982) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107357) (lf 9298239972726016966702) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1125974681820758024) (lf 6241755165) (lf 6241755165)) (lf 140204310388927)) (node (node (lf 810742502202318980) (lf 5829873768000938803216) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179226167328839) (lf 725162012505718792) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908841) (lf 7748308128972945932302) (lf 1908841) (lf 1908841)) (lf 3326231)))) (node (node (node (node (lf 40134926016521) (lf 3260709) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 7896161305839299887120) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 9396297740) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992018976014504) (lf 108861181181966) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 25839664226315) (lf 3440993) (lf 25839664226315) (lf 25839664226315)) (node (lf 1071961176731410574) (lf 8043591149838238384156) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 10335035418) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 8781388851895389683734) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117658348617879) (lf 3506559) (lf 117658348617879) (lf 117658348617879)) (node (lf 9076653869361651826838) (lf 9298140884738121613342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1157555959406379078) (lf 8120901705) (lf 8120901705)) (node (lf 13946297033705294348346) (lf 14093746258) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52228882915343) (lf 1135001672419213347) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 8043708259921224646714) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 7748524298456525225992) (lf 8523603999) (lf 8523603999)) (lf 3252619))) (node (node (node (lf 900803498022609028) (lf 3457325) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 101716168335497) (lf 9371729699350954491928) (lf 101716168335497) (lf 101716168335497)) (node (lf 128657491853450) (lf 891801246435426318) (lf 128657491853450) (lf 128657491853450)) (node (lf 68727060930605) (lf 945833994321805326) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198713999) (lf 3178861) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702673) (lf 8043681221830785957916) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158293) (lf 891802896977936420) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748852) (lf 6125057707475405668378) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 972878685320454280) (lf 711652306357305368) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622837) (lf 7896161319033439420456) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 137449758998636) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084797) (lf 137454926381166) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843072142) (lf 1116994970222805027) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564861) (lf 9150548940839411433544) (lf 1564861) (lf 1564861)) (node (lf 1056861) (lf 8560027917512914272268) (lf 1056861) (lf 1056861)) (lf 3293449))) (node (node (node (lf 15944059559947) (lf 3547567) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416805) (lf 9298113859841822457880) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040730831) (lf 91270269943828) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538449985582) (lf 1071939182068416532) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 114908697059469) (lf 3195253) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 6862963501421172195358) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 1125991177113255974) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 7305658340891777351716) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10404369013426501148682) (lf 711654505380560924) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094124085) (lf 9371927868729675431980) (lf 4094124085) (lf 4094124085)) (node (lf 14698569883) (lf 639585921125171208) (lf 14698569883) (lf 14698569883)) (lf 69827243728959)) (node (node (lf 1315079681179164706) (lf 1080981565829988387) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 5704884297) (lf 9372081016405773746266) (lf 5704884297) (lf 5704884297)) (node (lf 1777825) (lf 738668406630416398) (lf 1777825) (lf 1777825)) (lf 3522833))) (node (node (node (lf 112709673787525) (lf 3391821) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 9150296715071022415900) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 10066599958) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946281) (lf 16509747220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039680132513813) (lf 3506553) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 65424633159703) (lf 7600896314765679738910) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 15973228654) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 127554489745446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237069845) (lf 1116979577059827742) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 90169080578056) (lf 16980353243) (lf 16980353243)) (lf 9445881521099197104318)) (node (node (lf 1026919682631049348) (lf 6346391609265000529936) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14362935495) (lf 1157516372826439688) (lf 14362935495) (lf 14362935495)) (node (lf 66527500509225) (lf 9002686725987477143566) (lf 66527500509225) (lf 66527500509225)) (lf 3490073)))) (node (node (node (node (lf 1188989886728962057) (lf 3211559) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 89462576903014139050622984) (lf 6862891440528599253016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1044953874296258696) (lf 1157559254048997388) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 3539297) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288719405) (lf 9371765730346996776988) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 945844442769276954) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 127553416003606) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1253401) (lf 711647908310794256) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 9372080983420424912926) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 1157562556476244038) (lf 14564384969) (lf 14564384969)) (node (lf 139105067163835) (lf 137453047332946) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 52231030431767) (lf 1144009971319816227) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819292319) (lf 9150566947541339553850) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 9224317867551502254088) (lf 14967070879) (lf 14967070879)) (lf 3318163))) (node (node (node (lf 1138699) (lf 3506479) (lf 1138699) (lf 1138699)) (node (lf 128104984289445) (lf 9371765728147973521432) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436448781) (lf 78072573599758) (lf 5436448781) (lf 5436448781)) (node (lf 13429788193594314407980) (lf 1071934784022609934) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837190414786698) (lf 3211631) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16174686381) (lf 8043735265026314502172) (lf 16174686381) (lf 16174686381)) (node (lf 7852433429) (lf 141298250907684) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040562678857908) (lf 738675008532152346) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50029859676187) (lf 810731499300347928) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 9372026945722454507560) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 1157562559563251828) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 1044950569519480914) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270361) (lf 1080976068271767587) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 9372081006510169096264) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 108861046964236) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244301))) (node (node (node (lf 24740957921293) (lf 3260741) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865974057410596) (lf 6346391615862070296604) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14966972615) (lf 108862456250388) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 11006148628) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6493974569610265067656) (lf 3162487) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93091568025198314593222676) (lf 6862972508620426952734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 13288611910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136356019486902) (lf 115459727441956) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 102815008776331) (lf 954848888546943004) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 9224011622776840503304) (lf 6241869909) (lf 6241869909)) (lf 115457138711704186634747998)) (node (node (lf 125905692598437) (lf 1117024657037197347) (lf 125905692598437) (lf 125905692598437)) (node (lf 21743960136) (lf 9372081032898448162936) (lf 21743960136) (lf 21743960136)) (node (lf 876579) (lf 945833992576466958) (lf 876579) (lf 876579)) (lf 3277077))) (node (node (node (lf 95118293049477) (lf 3195219) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 7379454319987958022172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 1157540563022135318) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 115455969345556) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447000599) (lf 3244411) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639143) (lf 8855274911780210950174) (lf 12416639143) (lf 12416639143)) (node (lf 9076798002144061571270) (lf 16510099574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 135251071254566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736230924) (lf 954855485616750627) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 9372080995515052818484) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (lf 1056893)) (node (node (lf 1324087979945549858) (lf 8043492064049366286352) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5973286983) (lf 891801246032773128) (lf 5973286983) (lf 5973286983)) (node (lf 1621361843598065704) (lf 9002704740385986658318) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p35290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40dc81985d90b9e067c22448cba02e2a7a35fc053000d067e3c2878b171a120c3c48b8f0a3606fc3c38b9100aa03443e787d10fa61e943d387a9100a20d43f98851113204a40cf8a9f010a2d1c31b836704c1067e07c87870f0a2e443bd85c707a60efc2b883690b7e05f41da819f027206cc57846798f0a1e245c7878b171a1e1c5c885d90b9e19e431b8635168e2e1481686bf0892013402a807d010a281454f81c1056215c41b488cb0f9e1e94402817d02fe40ac28d8a3f1f8640c2816c7850f122e3c2ea83d3079a0ca481b88868d7f1e143c48b8f1712144c3c38b910d261e2c5c686790c6a2e1431b8b470ef60f441e386f311e21e9c3e8902d180e1e8c6068a050bce0ac435f88cb04e6077430a502d8f0a1e245c78b890a261e1c5c886930ef61bcc47887a70fa21e2c5c686790c6a2e1431b8b470bb2173c81984491197015403e8a05038240b233cc7850f122e3c3c58b8d0f0e2e443bd8c091a56104c819867911961e9c4789037206a2e2434985130de540d63c28789171e302481b8d2b082634541fd84ad206a143c81dc3ed07be40e67bf8864a06f0c9c1948b25006628fa81acc091a56104c3c2878b171a40cc33c88cb0f4e23c43c48b8f0ef617542e786f3170f1a4426746798f0a1e2c5c6877b0bb2173c2e3867f0cf211ec23a84830c8a2e145c38a050892034c2385033855e0ac45928031140940c62ea83d3079a04da815c1390f0a1e245c7878b171a1e1c5c8877b0bb217542e783d3078e133c0c38691153e1bcc815817311e218dc31a87a7168e2e143e8844900fa2814817c2b1205b120c068502b86d215c4379874511de240e4828902a03f1e1c3c28789171e407c5c850298f4628140098887826e28fa3d1c5d907a60f4403e80e68983130444388ee87b30f64431888103b1074e65e87a303a5409640c88619122218240dd02516e91e8e40d87a307c1409e3098d2ca04b077417750238f5a1fe2810c57106d205f280fc6910d263e2c5c44c6f98de1b94632501d8be233b280dc3dd10b3178442c901991f6228280bc5cf07a60f1c0c54f6f8bd63dba80ac04f02dd404e0d3816890cf17642ea80090845207600e881d0f6323ec3d84201903e0802413c82710ce0fb2808c4f707f1403e0278006a01b0b6c0ec500b8f0a169c2ee4a87a0160d741ac8a86a0172a0c1b38ab0a013123420d4ff78b8e1e147fb5007877e171c0da415b82b6001a802c1c5030d400e2df8763121a224a800c1c506de0e541ea4fff856609ba347c78b09261a3a7fec78b0d1d3fee42683b49ff319dc32a4ff19fe20ed27fbc4710c4e19b27fac7ad113d3fce3d388f0913716fc40289051129221e48288868f571eac44d85be9fe3212c486c90f12191ff63fe87e791fa1f9a7f7c52b0e011ffe47287fe9fdb0d3c18382cc9fd70d3c18382d29fd318443814fe782fe0b7c403884391e6210a097c1c7025d06c60e181b09fcb16043a84ccd999233341ea4fad9f5a1f9a62ecc5b18ba0f527f1c57b099d04d60e3852d02693f860e381349fbf0e5c1a94fdd83860e640d84fdb90d23f6647287c89faf1da43704847921e211a7eac6250bc91d9e3be87669fa71dfc2b883b502fe21347e8c90510093f3e3c1867d076a233446788509f9b24144644fcb91ca23fa7e4c5eb0bc92226487888890f7243c43d48b791f622da3c7c78f116e18f27e3c81f03f9228e45185e08b6f210442187a50f4e213440383b50b6e05fa7e2c8230fd7230c3f54bc78f161e1c3c28bc90c962f1a61ac27718693f0e2ec85cf000e3f0600484488f3707e43c5878507a20efc3cd86250cd619b4234829090db22444364fbf8f2a1ffa5e9c78b0f122f4a3d1c7a310c53ef63d188269f77209c1f788678f4621ba3c9c79310ce0fba3e3c8fd0f8d3ee627b811c9f6f07347b847998f32000a5c5c78b0f1217d42fb8b8a97a717d42fb8bd29f6b1e2c3c2866a9f670fbc7d8c4a31f5f219c7d6c8fd10fd1e6e3c387850c521e6c3944fab80863d761f08f5b90b21e3c3c6c78d0005229e30f85e08f3715547d2879b19f122063d1881a8f37339c7ae85311eb607342f088a70f3622042508fa9896633f27aec531039a179c2f58f5b196a3d743c487870bc22284453878f0f36204444081d709423e9e16a84ad0d713e9631485e49f473dfc43e4f7980063de40ec4fa1808605cc0aa80f71f3f1fec3ecc8fb0fb13e76021817302a93e4e0e68f92910722444414f979f2e17827cdc6991f3317842508f97914e3e564618880903f178440f88fd11453e4e13b82009f2312cc69e4f8f842a07fa7c6c0ed18d93e2e2ea85cf099d3e260b980f69f0f229c2f04f8591f620423dec8fb0f791e5647287949f07012405f4f6f8f121e1c17486b696871e2c3c38f6f16853e063ca80029eff23ec42c4f7d8f121e1427a86da9edf1e2c3c386390c762dba5a2cf6f103d2d0e5a2863516851e7e2f088a90f3b1e7c3ce80029ef707342f088a90f3e1e740e680029ef3204447d878c9eef05cc0364f758092001a7b9c3ef1ee3219c7b7c7930f231e440014f6d91463dae47e88668f2f1e5c7b4c8a50bc13d9e36d83110a013d9627b84aa9ec723944524f6191fa207a7afc1cd19993d76676821519693d6e30f8cf29eb307341004f57861e1b727aac47f055e17d433e4f538bb217547a8c3f10831) (ReplayFast.packedGroup 6 0x1e143c58bdd0bb20f4c1e883c701ce09cc50d8b5b00c618e460e48358f161e1441a49c58806343a426c78b0f12186c3c28bdb14b22cfc5dd85f71083006460348358c6a18ec5ac47cf8f161e242ec85d50836184a0d0c6951f19066e0cd87850f162f043c38bc5034218dc5ba8b4e8343066c65f81a10f0a27143c48787180234d42f386b70d6a0b5425687cf041a20ce1f0902503ad1f3e0d0819b180234d42f3901e8f5b1eb43eb43e7831e30f20d0c19b16ea066c3c2878917861e1c5e2878b17820f441e68b4f0c6e34ac2f885f317522cd41298031005628545a38abb202e0134045419b8f0a1e245e18787178a1e2c5e09009001a066c59a85f303422d3c0f986370bd234aa1b3c3e703d33db42f041a18f121e145e1878b1782066c59a85f319da1e240d081e90f16066c30a41a18f121e145e1878b1782066c59a85f3201200343c38bc516f207d434a85eb0bd234b20cdd00900aa073c3c2878917861e1c5e2878b17821dec0cd8ba908fe17c40d08b4f03ba077c5bc8695204e098e3c487870d6d0686155863706ce098c33f8fcd1069066e8048055039e1e143c38bc50f162f040d08011006228540e082b1090603443e787a5106a066c5bc81dd169e18dc1b3826283371e140d0803314a200c450a878917861e1c5e2869503350686804800d0f0a1e245e18787178a173c1e983c703421a545bc81dd108217641e983d10122023c02480e4834340240068055039e1e243c28bc30f0e2f142ec85d507a60f441e6884d142a039402481a11576023c2b8836903ba2de419185ad01d22e222d6c1bd1fcd06862ec83d107a60394049900900aa073c3c28787178a1e2c5e0877b0baa173c1e683c700f22d3c155863706ce2f946048263106620dc3d787a9101a241c09b8c69030e1d145288121027216b464381a1034e2c2a426d009001a173c1e983c7018a21340ee80910116012c0c3484d8f0a17541e983cd16f22e240cdc785201200342e783d3078e066c0748abb1083061c3f8c04b000d066e3c487851786146c1918787178a0d8c3c58bc109060ac40e0900900aa073c3bd85c707a60efc16f88410f4a1f3c3f8884d019a049c1da809301f2066c0db8b0aa0130f441e3826f0f0a1e245e1878b178240242f88ba90be62cd48168a150f0e2f142e783d3078e2d3c31b8c1d00be40aa816c5d907a60f4401880e6a057062c55d501f8f121e2c30a5009a03e1e142f487890f16173c1e983c703162aec8048614a05323d437950098f0a40245bc901f0f0e2f143c58bc10bb20f4c1e881dd03c209145a780e7168e2852804c7890f0a2f0c3c38bc50d2a40247b78d34a0131e143c38bc50f162f041e883c72011407e1e383d10f0a1e2c5e08787178a34ac804c63704de2d3a450c8a10bc1143e28786f298031e243c28bc30f0e2f141e683c70d221a541778b78971f201448287f0971b1ea44664b89826e29425c3c3cd078e0bba5c1c3d1078e2e0c0f38b85801209ca5c1c3d1078e001c5ba81dd007201bc1374b7587a20f1c1354b4782e2095431b805f01223072592c78b0f1218540198612953f1e2c3c48d2d1982091430d4a3f980210046034871919e21c2502c009000d232e00580069037073c17747a38bb2173c22441d38f5a20c20cfc19f1f16206a0cfc78b0f12067c3d181d28cf3077413541d38d22206c25687850f162e343c48b8f033e2e0c2f8851713661e1c5c885d90b9e34ac31b8635168e2e14224805500fa02145028a9f0cf20c9c1918b2516ea07740e9481b8f0e1e145c88789171e2e24349878b171a067c5c185f10bb2173c1e683c707ae2e142248055170e28fc69a8637168e01f40428a05153e232c193832310362c925c3c5cf0bb21e143c38b910f162e340cf8b8307ae2e14224804d0f122e3c2f88d2b0c6e2d1c578c083000d28fe3c587890f47179c309419f8f0a1e245c7878b171a1e1c5c885d90baa067c00887a3170a18d451f8b890d2634d421185e70d6928fe0cf80110baa176420d87850f162e343c38b910f462e1431a85cf07a60f346348137099228fc0908c87110f13dc08c47a3833e00443c587890bb217542e787a3110e108c30a85e7099d221e3c2878b171a1e8c592819f00221e1c5c885d507a60f34443863720522d1a443c7870f0a2e443c48b8f17121a4c3c58b8d0f462c942f98d2b1a6a179c57847a3833e00442ec85d50f4617bc21147a38f46407c69a8d2b0c12221c578c7890f0e1ad2443c7a31a5618240cf80110f0a17542e783d3079a40246348137099228fc09085e5190e109c80847a3833e00443c2878b171a1e1c5c885d90baa173c31b902d168e1e8c50284490846015404285ef153e232c5c48887170e19e2443c19f00221e143c48b8f0baa0f4c1e6851b110d19e63c3878517220da42b8878b171a120c15881c10f122e3c3bd83d30cf1232e3c3878517220da42b8878b171a120c15881c10f122e3c3bd83d30d26144c33cc6f311de23c43d287a7100a1f4444b817d019a16fc09c81970126401c578419f8bb2175433c85ef08461e143c58b8d0f122e3c33c85f3164a1e1c5c89033006600c451f8a05037e120c0cf8b850ada18d4465805501a21f3c43bc7a510ee110a465c7850f162e343c38b910c6a307403088ca833f1e143c58b8d0f122e3c33c85f3164a00c45028033147e)) (q (ReplayFast.packedGroup 6 0x23c447987d108ea40b430a4475837a004403a87870f0a0f441e38a1b006a0ac4241824508e9098e0158269106a2c92014c02b04d220d43c3878500522c9452d402980aa09a4008802b0bde1a443c387850f122f7c03a877b037e0ca428d86f311e223cc3e88029205e286a014c78904d200ac28788350f1600c430a402784d2004401585ef106a1a443c387850f122f7c03a878b0ef60f4c2e783c70012098c0c58acd037a00a45df861b08fe145c013802314b6286c19482b10de623c447987d101a2017c5c18b5a80531e1c3c283c70b9e0f4c004818b159a06f40058011005617bc348878917be01d43bd83d10052009452d8a1b0652146c15884830de623c447987d108eb034402f827316b509a601585ef106a1a443c387850f122f7c3bd83d30bb217542e783d1079a04dc52d850f08ea03e4443841b04d2407c0c3800d04920c3435a811909ee13220c3c7850f0e296c1e985d50b9e0f1c3f88187159a03ac5e884c909ee001c51f811688eb143c2ec85d508362acc28787870f0a1e245ef869107a60f342ea813714b60ca401585ef0ef6146c37988f111e6213c44b81bf106a01d41e88269203e0034131824905f21ad43f98475109a2e441648203174e2dcc1528383076a0d6c1ac8acd00fe2d6a23ac0750f0e1e143bd83f1094a2f245eb84750b1216fc2b28561159a02045e2450f8f1200ac41a878b0c2500ae3c387850f122f7c03a83d30baa173c1e683c70056061c0c5804b0a1e04dc52d8841177e17c46038015143601cc00348418baa143c2ec84228a1f0f1c2e783d30056062c0c383e780962812015c7850f0e21045bf878917be01d41e985d90baa0f441e6802b026e108c52d8bbf166a17c450d8c0704d2039400c80491682094c0f0800680571e143c38acd037a1a443c48bdf00ea1dec1e683bf0022143c194851b07ce17c42f98bbf168200ac018826914360154158848301a21f343ea87d3121e2274467883b11ee1fd437781290d8203e40038a3f163e03f407d8bd517223d4c18b8203179207e45b9809b071e193413f43e78f0e1e143c48bdf0a1e146c1948011159a06f4348877b0de623dc44e87f7025209a400480070f0e1e1451f804b00922c7c1f38ca294f719fc22084491789143e00887870f0a2b340de86910f122f7c03a877b07a617642ea83cd14b604cc55d8419005e00cc1348a1b1682015415884830be60c9c0688a7b0faa13dc44e8bd511ee143a55dc7850f0e1e245ef8abb00e929ee3c387850baa173c2648a7b17a1219e1938329168200cc52d4841906a0b5413148358bd6179c41a8841156520d63c3878507a6173c1e388350f46062c5ad8bc5100a019456648418f0e1e143c48bdf00ea0f441e68867181200245df8a5b04a62102559cab3000d2aee80e8bbe956701341344a7b98ca12d46914a598bce179250cc4f7022d2016402819a909b1e1c3c28abb109a2f52443c1bf0652146c0938be50de5202e44e880a909b03fc64647af8f5e2b24559814b14f51ebe3d78b05027e2e8a422cca50cee328a41ac3d1078e17ac13943d983960f62416cc1b194605cc63242699ede1e8c13447af828a04f458c40758f161e142e783d3078e01d43d7818b1595201641a8c1c8fe717542e784c88f9f12942644269878e0f441348bce8f5f01d42ec85cf0892066c03a83d1078e1ebc3e78c1c8f5f01d43c5878507a20f1c03287ae8f9f09bc41a47af84de2d623d3c1bf0ae203a45d447a598de31b217cc7890f0a3d5a03ac075197d0686467882c833f06fc5a7415991e61fca03ac7850f121e2c5ed8d2b14b200340d086910652146c3bd83d100120f3442682530bde1bcc47887a7109e23b43d788450bce098c0ac8b1d16fa07e403a819f01f60e2c17c41a18f0e1e143c58bdd0f122f6c2ea85cf079a0f1c0d04159947e1e143c58007001a34ac52c878717ba1e245ed85d50b9e0f341e381a120123dbc34887850f121e2c5ed8d2b14b20ca428d87870ef617542e785c707a60f441e683bf0012213412985ef0bce1bcc35a87cf11de23c426487a50f4e2014427807505a6056444381b282b31e143c58d2b14b206fc02a878717ba04e40ac9021159501d65be87850f121e2c5ed8d2b14b20ca40df878717ba1dec1648203174a2dc41ae8383076a0a8c14f8a1900ea2d62426c0091a561e2c3c4884d10ce179c30a50099ede28fc69587890f0e0f441e686b70bce001c004886704a62132803c4c90d713f9e42783b4947f0f4c0248a3e96fb2df465f4bcf833620d46794b7d8f0a1e2c6958a590f0e2f743c48bdb0baa173c1e883cd078e00340048249109a219c30a85e70343133c1778bcf03422df27e6c1bf025603447c6c7f311e61f427b6c5e90c2534ae6048cbf809a001a643c90f108930262ea83d3079a002409b4c0187a60f342ea81329137226c0be4be591ee2f0e44e87f6978333842008cec977701440034ba986d205fa5c7c3230de52e265ba889296f31fcc47988968f531ea43e94b75921e20325a7c12b171e05fa470c8fd11c12d1e1178b3e94a317ac35b4a3f8096401a4e2ca3f080e271241ac78b0f0e1e1441a8a5117b92cfe2f581f490832d042f88840966b1e1c3c2878917be1e2c5ee85d90baa108c5df85f1002a301a585c5010db52aee3c487870f0a2f7c3638bd494a318e45ad4a158f0e) (ReplayFast.packedGroup 6 0x5f22dac48d0aea177228bc7830cf9143e24a80e2897b1e1c19b86a70dfd062e0e2818a89770af4137447586d21d0a134c111065e00ba0cfc5bf171206920cec1c100c215bc0bf418780063efc0a7407d8652146c2df8b79024d00ce0268432805f148c099402981b208f401c4027804e00bc7ba8028805f00240068032804f009c017807d0016143c67e407d977600a2017c7870f0a0f4c2ec83d1078e039c50d87a304de1e143c38bc516b6018c402402d904e07fa014c029005a01f401784130067009c3c3878507a617542e783cd078e0bbc09b850f099e2dfc52d818718d900be03e8029004e1e1c3c2878917be01d42ea85cf07a20f341e382ef033a2dfc2f98b4104a6092c019802f099e296c0c3c0ed17a101f603e8186833b009c6968cbd0f0e1e141e683c70fe5061e03a87870f0a2efc23f878917be145c01683e30be21024439889d11ee00a4013877b079a0f1c177850f171e2dfa03ec7870f0a2efc1e985d907a20044072807d143501e619382288053073c01680270f0e1e143c48bdf00ea1e2c1e985d907a200a450d80e500f22efc2f88a9f1eda067203cc0270f0e1e143c48bdf00ea104c018819d168217cc6964029805a009c3c387850f122f7c03a83d30baa173c1e38079001600a40c58acd030e104c267819d17a234b46368c1f01de17cc02f8b7f168207745ad41878f0e1e141e385cf07a601e4005802903162b3403a80c50f122f7c5df80390be2091435f882c8053004403a84830562070401683e30f0e1e143c48bdf00aa03443eb87d310ae233c44f88750fea00a45df85f10a2e1022014c011005a009c3c387850f122f7c03a877b07a617542e785c7077e104c2678bd10a26067c0ce8c4b1a5a17cc25d8b410b7e00cc52d8187065200a4094419d8f0e1e143c48bdf004e17542e784cf17a206740cfcc6d0f4a12cc7be8c6080f301e403fc00d197d01f63c2878707a60f342ea813714b6009c00a8c0d033a2fb203cc7850f0e0f4c1e685d5026e296c01385cf078e062c03e8835159900b603c87850f0e1764016878b0f12175420d807f177e3db44e2407f8bb21e1c3c285cf089228545e2407d98222fb40638c2280f31e1c3c28079159a17641e883d3005a039450d87850f0e0f4c1e685d5026e296c01385d90b9e106c2678bbf17a200540758bec80f31e1c3c2804d000e020403f85b916b500b63c387850f122f7c03a85d90baa00b42f785f108322efa017c0270f0e1e143c48bdf05f21e92016c7870f0a1e245ef802d10ce00b425e87f90b6a1e143c3802f143607040088079113a1f54068819f11a6215c41888cd119e23d43c48bdf0ef601f45a08033048a296c28d850f0de5067e02a80750f0e1e143bd85d90b9e29ea03ec0550f0e1e142ec85cf07a20f1c11481cf089209cc5e2806316b501e63c28787005e286c01687f90b6a12f4008878917be01d43bd882f11a219f4322826903f208ec5a08327044d00be01684bd0022009c3c387850f122f7c1e985d907a2038c018802f00aa2d0452d8327037e146c03e847517a216e45ad8079159a03ac0cf812b06c21fdc5bf889d170e20bc0e782288b731e143c38bc5004e01d431c8d35033a31a223ac0271f1501f63c387850f122f7c28d8055004e17542e7807d00f62d6c566836508ea067e075856b033d16d600880270f0e1e143c48bdf00ea0f4c2ec85d50b9e0f442dc85b5090611ec50d8bc501c600c4017807d00f601545a08a5b16b62b341938365033e20d607584748ff300b42ec85d508311fce63282ef05b62dfa25ec0750f0e1e1415782b1168200c450d402d804e00b46968c65033b009c3c387850baa173c25f8474805b1e143c3819d14b61e245ef8bbf0a2e01d423f80270f161dec1e683c70c3608ec122802d05de286c5bf82b1064609a4322867d119a233c287902884d317642e383d1077e09a20cec19d01f21e1c3c2878917be2efc28b80110f161dec0df832902521fdc44e88f70de612f430d82450a1f009c3c387850f122f7c2ea85cf079a0f1c17784cf16fe1a5c5e844bd8f0e1e143c48bdf0ef60ca45df85170022067407c81bf02521fdc44e88f70de21b0403a847f0ff2215c43a8409113e0f4c2ec85d50b8e0efc61e84bd0b7e143c22684db163e2f245ea81b508e213fc02985570c4e3f0c21b450f987a1e1c3c285d50b8e16442c6819717aa2f5c651855709fd12f63c38785177e00443c48bdf0a2e03e40df832902521dec3fb889d11ee1bcc01385d50b9e12e423a419d8f0e1e145df8011004e0f4c2e383bf036e2c7c6008a5b097a34b461e819d190512f63c287871802296c5df80110f161e2430d82450a1e1e1c3c280270baa173c1e683c705de2dfc25e8c6d01da11d2287c7850f0e300452d85c7077e0f4c0db8b1f177e00440138a9f18e6067461544bd8f0e1e142e383bf07a606dc58f82db18a6308c0cec19d03761e1c3c2878917be145c03a85f108fe009c3bd85d50b9e171c19480fd17aa141c36086f111e223dc479889d112e1fdc2df812b097a11d62678bd084d311c414c87870f0a2f2403a8b730c9a1e1c3c28bc90f162dcc338809d188d098e44e87d480570ac424180cc805306dc0ce8b1e804f00ac2f788350d221e1c3c2878917be1e2c3bd83d30b9e0f1c13480270a1e00a40c58acd04c6296c194851b0de6))) (q (q (ReplayFast.packedGroup 6 0x346e25484a709c6153a68bc72f0e560e843d24d158e621ca41b887509a1f18241034d0b86ee1d42652c3310dfd328e22d8c8d88160fd263ec3dd204a0752639c40107b9134e1ff84d307d931be13a8f5898d3102c207854f095612a427784c50bb92ea617b8f590da209d45d44c6585ee314e10b81fe989714c426884aa988f356c5be8d4a8a9f15142a785dc987b1cbc3a883b70ef130ae45b88a098473dfc1ee4c1f9eb60f7260ec86d07dd08e611c83050411306e244868a982321b41f64c0d8cee17f2604c235040d30060b481c5030217725f6c4b7093d1f0e3e1886297cb084c0ea48bb85ee3d62407c80f07690bd645d88e885e70bd4179885483d307a41f64bdf8a421bfa5eec53109452f6e10987d697af10041f64bd5880a0fb25e9c22f03dd2f46372869e979f22ec2f04bc99f5e127a5e3c12102121fac3cc4bc589660f82438c34b05a11026449887108112efe24880e491df23bc4818740976f0a145dac22b040d01ae063806a975b100c1f64bab89aa136474a4ba589122e925d4c7530ce52e9e25a8e64974b0b0c7fe4ba3843207525c8c4d1171f112c1fc4b89851a081a5adc27516b52b2613a86750cdd243e25a88ae920b0c3410548fd861a0b4a47dc85d113e190a479c8e10d9d23963128fc891b312cc24f48d58f56245a467c7330cea18f241ec83d0f41230e1a882d09177220c24f48af893e22b67d183e0913b0b540ec43b1837a0ec203ec1bf00f916b61b085ac8b6f06f42db4891837a3f4a42bc05315911f4e28a87d288eb1dfc23a48498f123fa2379c7810de51bc63c086f082fb06f40be417f837a05fa3b1c77d0ec51d963be87648ebf1df43af47618efa1d82065c1c101951bbe3c086ee83ab072c0ea41d78396075a068c1c101a103360e080cc8cff1e0c33f412b837e04aa093c1bf024d04a60df81288e831dfc3a047458efe1d123a1c77f0e8519ee3c1867a9073215c41c480f913a203a001c84900051fbe42487ee8fc721243f147c390921f0a3dcc8490f711fb644887ec8fc322443f047c191221f023dbc8910f6d20f6467883c906f233c41b488b91e6222a447c905111d011e48780469153230c46c4801918620023efc8c30fbd227e47288ba8f7f23943df489991fa22ba3d9c8fd0f65225e47d88d4912b23ec45645e1915217822dfc89f0b7d224e44c85be90a7225c2df4851912a16fa3ddc8930b7d0ed642983b48f4321441da40478f76011a001c7a10005068e0dd81a2819f070406741ff839a07fa0fdc1cd03f507f60e681fc834b06ec0d248c18c4623023d2c7850f492e0e3c48fee8a1f0724287402f838e00ba5bfc36d1ffd00a60058028805707040154b4780162d1a5bec1cb20192de63c38fe496e71fcc5e340e78392039a070c1c901c1037e0e480de81cb072407240e38392038a0c2c1c50309060e0e28182831307140c441b7838606da0d9c1c303651a363c5868c8d171e2c34546898f161a22343c78b0d0d2dc63c18f54826f071c09b4131838e04c2099c1c702651d463c387508e071e2438147798f0a1de2380c7890e011bfe3c486fe8dfb1e2437e41b5838606d23bbc7850eed1dd63c287748ee71e143b947718f0a1dc23a7c7870e9d1d363c3874c8e971e1c3a547498f0e1d2220fc1c9083d09a60e3826896cb0fec2fc484f876a213c415c8f310552d6e33a844b0cdd21561da85bf1fea2152425c84b07692d661da885710a92d560d380bc969f11bc1fc4b4b834e40525a0c1cd1f1d230630f8f30906b013c41a429b8bc23d8c4604295852a0eec14d4b3d84ee113c3ca48418c46210259dc27d118e20ee487883a966b3dac409402d839a00b2585c6dd062a2c2a58cc7890f0a17542e38b18840307343118b3504020fba59ac623039a07a23cbc6230eaa1e5a100c7f304012cb639a8d2c959b345c68d8d0f1a3e2b343aa807494631e243c286dd0db60bc42688a308f9722443e5481183962042592c6b3099d2c7e26e83ee963b0f441e681e304952c667b386dc960b192c67c4795808a1e52566cd170cee3452565c6e50d9d2b262ab843895771e1c3c285550e512ace1f78a9f8d9e21ac473c8c311cd07660e581d89203230c4804a7b947e340252dc55b0e5128fe67384d519c120b63c4882d147d221e39a8026905b1e244438bd3105928fe4438bb70be62cb2408c1d90bc240644084833839620ca453c61f1f0d21a650d8868914b188c39a88a70e2e3f2c4524a319f763d623e4c78b0f0a1f2250dc8e5118123fe7b0885a91e30fec106861a8f2f1c643cb88fe83b708540ed48cd839a0802455c8ab11e2346a455c8cd11552856407889d107d23c668584d918f9233626a84dd18fd221e3c58886917f0c3408e480d8f161e243c3880c9157349c26b8c8c910f2ce45e98bb490eb04845184873834e0472433cf970945213640f81fe90831d5432b4835834e030a418c8fd117d20b62f88b3a904f22ac2f0480d97b22cf42fb8bb8900b1c4438780268ff31c245a547f796921c2c5aa47f38c9e193403a47d7839a3f1a3eac09b013a2b823e4cb65175a192c5d54795831e02b400187950f911f4e0de80eb064a04aa3e6c6ad0bc91e962ce87788ef7168c27f467d82de12ac2d281b68b730c2416983990229107e24b82c501c9107620e85d3083d0ec60d1880d121e1f3440180cd0762) (ReplayFast.packedGroup 6 0x1cac3cd83d3067e10a428081b305f241ec64a8c750f4630bc23187c980a2030a3d1c18f008a055c3fe810a8f270734376c81f1f2510a63c4878506221b721e9c5e30f0e1e1452d40d389b2219a03dc07b19e502167c281d880f702140c688870c8a178c55d83c7077e2c743e480d30bc617642ea85cf0b8e014c2ab867d02d20f4c25584630a0e0be4224907b00f602ea042c7c901a6178c3c585d90baa173c2e383d1079a0efc3c98429010a21140db81b3016a02e423185570cfa403c25487a30012003420d84cf0bce094c4e286ed165d21162f18abb0f161e1c58d88450aae2c4c3848d06908b1e2c3c38b1b078e0efc1a98ca90e162bfa042c793193a10a4443864b0cee21143e480d30bc61e1c2ec85d50b9e171c02985570cfa05a41e984ab08c6141c17c844920f60214571863715a9211606985d50b9e171c1df81b30aae12a426785e719d910a63c988870c8a1f2406987850bb217542e785c7077e01d401386350c6e066c2128429108a06dc0d98463201e12a43d180830012133c20d85e7138a2d32422c075004e18d40cd86370f0a0f441e38add04d609bc04285e902d221123c9c5e315760efc1e3813906a6221c3228792963b0d4c3c947cb8f9602b21e9c5e307a619f2443c7c9164a10bc2f188870cfa034c55d85d50b8e0f341e383bf06a633e42308b1d05a2141c25380070d6607b41774b258bc61f2406985d50b8e12ac67c8461163a141a33ec0530aae10da1e9c5d90b9e1f2421284490852034c1e985c7077e06dc33e81690102056a443c5e3110e2c763c5878505f241ec3368cf8910f221c06985c70f9210942ea850709552b3657d8aed01fe28a2443c5e320e233e23f9cf7f07c11f262f18abb078e0efc42b83530bc63ed455d87938f121e141e883cd078e0efc67c8d0705a60bc43a18f7d0db60be467084d1040233323a1ccf319f231f408880750bce19dc67641e380ee039a088cd0718fa221c67e40d38bc62aec1df80d310ae0f1c1a981e3009a10d408882d3061a001c83d80771f05078e2f180d30bb2173c224843500a20442069c0d303c6129c35984ab0aae178c55d83c7077e0d4c16841e39f16129a069c7c905aa13dc27c84d10896178c55d878b0f0a17641e383bf03c6179c35985eb095210bc2ab800706a60b4c186811320f62c743368ff7159a32d405d80d3183207643c9881281a71e2c2ec8ff70baa10643c2800901a627143a147c98bc62aec1e383bf05a20b3c1a9811300a6155c83a8169000e020421b41e38baa173c5c381ed099e001c21784a88223178c55d83d1079a0f1c1df8fb510ae404414b835305a20b4c592811103c61f242f382ee8f930f441df85e31f6a0a5c2f18fb50f91078e2f18fb50bb217542f481e303da106401d87f2964b17542e78b25094d424e39f8854a12313441f4508f895a0f7a1b3c6c306cd30666798cb504b63062846c00b045e00ea841c00b2105226e0de836500ca226a845c4d1094542263aa86caa10f30ac3215085842a07f2841c22f03e52ec616d81d6975f1e2c3c48bb1165617cc5d7508184061b7283fc2f105aa0b3a63ecc7d19f141f65e483eea0f71e2c3c283d1077e0a4c14884690cd541e611789c4a0ef1b9436550758b9e0f1c2ab818b02d141ce26784a6a0e31e2c3c2906f88c219aa836c86d07d541ae21d83dca0d30be4667506790320752832c4b3179d418e4808718a0c309dc0fe505f808a1e72696c88310c212cc82e8d2d07bd4176259849ca0b721641ef505983ce0b4282bc90310a141563098ceca0a73ef47ac50518c922dba827c8e71f0d34a60e68f689a3f12cc673406b808201aa656cd270eaa34a261ac3d1079a0f1c1df8c35199931f668387551a01191e32385e09847204c7b081fe980f2d140ff4bf7845e081a5b4cd1f080234ca3e4ccf90baa176420c87c896cf100463e47c997821f223f9c9c519f21f263c587850f921fcc5b3864916d12fd62008b04966740e41f54b0587d6308c43247598802406a3a1cb2116662c1459746ed840e32d4376874281a7034c103874317ea32b410b8cbc8e871d0c603821517ed1d0e109821919a51bb600480388cff0ac424183690ae206f448488d10e861d1433d867f0dda1d641da504d8cd21de2825c3310e010ece0e0889310a61ea40ac80cf076604aa824c00501c60384160803a831315fc1b78188a08f0de4137504585721a2a821c295052e0ad410450418a4a14741f9503f8cee40f66158640a06f156425450358dca17ea819c3fb0c2d40c606180bd056e039a817c883094540b626a83ee99070fec1fb4c81990632041ea41a983520a24061502b822a148c09b50298e82240c7fd502789b2127a810c4ad0a6212a280fc2f1041140762f48245082639940f983f5057e306a80cc2f703fd405e2689015895a129a806c55909553eee26e8fbaa0130dcc15983d49a171cc439585771a153fd637285fe9fe312cc3504fef8dca1a727f4c48f1ff93f9617288709fa714a40994fc7857e1a2a411c8e710453f0e17881fe9f7f1cfc2b188549f770bdc3684f9789aa0fb27c7c48907e93db611882069ecf3fc43b24f6385d20b3a7abc2bf03e50bae1758b3e9ea711bc7a94f55801a3dd27a9c3f50d1e19ba732c5e9048a104c30b4d35893e34b61fd8d2b89a20fda048c4d107dd023604880050119)) (q (ReplayFast.packedGroup 6 0x1d603d85e4804f341c08880270e6a1c2403a881f0cee18dc03d878b0f121e1c67e8ced0d6a1adc30984ad05aa0fec1ec8f6f1969009e68386450f121e141e883cd078e0efc0138c7d0db61b7426882f103362dcc17c8ccd186a118c1008ce0833719140138c7d00f61e2c3c4878707a20efc433829303362dbc22586770ff24152433c645004e0be463e47f98f0a1e2436d864507a20f341e383bf052633340cd8a3107e233820cdcb730ff1044603d85e50c8a1e141e883c710ce044463e8f6f00ea009c0cd826b0c6e28fa433cd070c421e243c283d1079a0f1c1df86db0dba0be426882f11ebe3334683820119c23df44338ce6947f10ac5ab49d78c4e33e24c8c3df204a075a478c22f041122e6298908a9157165c1c99002910f1fac08147f18fe20f8242cc8a311323032426cab9161204f45ca484594be2b6c0a28ad6905b21841f0480d8f522022402c1cb0f3d066e40f819a8fe3072c42c479b839a21323a1c21703f91bb631d87168bb3013c5aa45d5974204f456345cf861a04522e3c23b052514067c281d688533fcc429429b853621021e9c3fb07bd0a6625983de83d7413c844407b8f3610a414c807b0bc617542e783d1078e09ac2f585e903be131c0f5874307a6140467c878b0f0a17642ea85c7077e41c4335866d08d2106427f907b036a33b441688bf115507ae3cd83c707a209ac2e7807b03d609bc2e387050fe21bb23a1c5d90baa34ec69f8d3320e212cc20c8b69175d1bb63cd83d1078e09bc02685e30872112c3c287870e52173c13585d500f617ac26385e908520a643c585d919f233cc67e8fa919da341c838866d0e6a18846708419178241ec37689d30e851e6e03d85e30f161e1c3c285d50b8e2014838866b0cda3384225907b19e61e6c27f8a7b07de3dac40685310e52341c31088a313b6264431b89d6901b178c402907119c21e143c5866b089601ec336907b0f3629ec7d98428900b0a6467c45018bc61e1c3c285010e511fce2fa81d48f371e243c285d50b8e2c2a3a1c0270f121e1c3c28bbd17660d9c2f98f9121022cc2376c5ef0f161e1c2ec85d508322ee483c880c885301ec673429980f6339c2148cf30c3e178c3c58787053219dc3f989e11ed2227c31e843b0dda1d0c2f5879a8e8733cc3f982990cee01ec3a1479b9832013421b85310f351d0e3c3878b0baa173c2638fa917991bb637687050c8a1d0a3fec5310e2d1fce3768cf305321c1432287430cee01d4384861f0f371e243c286db09a20be47af886685331bb42148cf30f121e1467685e7053218dc39a863b00ea1d5469e86db09a2201214cc6ed004e1d542e78ced0bce175403d84c70bd210a4679861f0f161e1c14c8d3d198a12cc0e58bcd114218e43f9429980f62c64679861f0f0a1e2436e82f119da17a42f382991982072c17c882711e21e6c82942998bc60be43cd829920f61fe6013878b0f0e41445b542998f36173c2f385d500f6131c322878707a20efc23182991a3e2db23cdcb7308c630d2214c6ed19e610a440f87fd0dda01ec679842900ea19dc01387350ff2207c3c287890f361b6c26885e7100b243c63647f99a46179c692442980f633cc37688050f3610a4382861f0bc6173c2e388451a4619dc320863f08761cd43fc8d250aba17ac0298cb9086a072c2258f691142286c7c2865503aa09d41068215040e333a422c07b19e6201430f85e70bd2349465c81cb11423e145be8c60885301ec45c8f610fce1e243c286dd05e21b6c268906908522c647c98c7f1876042c02884631eb2063413a80c2900b1e6c3768cf30c3e211440287090c86227c7b482f91ebd20163c487850db6134430f82f91ebe221c402903c938b227c32048878f121e1436d84d10c3e221c32086430cee1cd4478ccd30bce3352402c1cd1009221e81788bc908b178c21d86ed00f61fe41e883c7108a09ac13781eb0b9e1c142e387f18fe21572422c5e30876173c376870500f6171c3fc855d00a610d43cd8cf305f22c6483d8463186a2d0a402d02f0c8d1fe6382878707a20f1c1df843700a601341a9826f0fee20143fc479b8dda33cc03d87050f36207c65687550c3e1e1c2ea85cf07a20f1c4228d3d0e6a221c2f484c7096609ac5a848878c3e1e2c3c38d2f0cee18fc4f08c2a908b1e243c385d50b9e17ac662881105aa401a40fc0750c6a009a3cdc61f0f161e243cd8755004e1cd43fe85e70bd233040e588a11f0a3dfc0ea88f107b91ff603a86770c3e1e243c387fd0bd632f40e588a11f0a3dfc0ec8fa707c11e6e693881f1a7a17ac66281cb0f35207e30f87350c8622f44308bc48ffb01d4013867716591e6e30f88a1207e22dc69786430bce1cd469e46ed8f0a1e1c2f186ed0e52341a376c6ed07a6341a376c6ed0a6233cc03d85e30f0e1e142e785c70aba1cac673861f1a021ff42f385eb19da32d433b81cb00ea228c7c388991f2a128c268879b147d1ff630f87fd0c3e1e2c3c4878719fa33b433b86e500ea277c5ec88a31f0e3e6c44c8f9516f640d42fc84a305921b245c547fd8bd233f465a84b303963e623cdc3f70d862d92376c07b0b9e171c280855d00a601ec3c487850dba0bc4679861f05f22c6466c81cd0f361bb4628479b8bc6118c21a83f508760fec80d45018f121e1436e82f10db61344298807b0bc61e1c2ea85c7077e) (q (ReplayFast.packedGroup 6 0x31e40e38a3d17821e343d88f8515a208345918bf3041232ac10b82f719762a6c6614b2397821e347c281c9038a307c0ec843b04aa0232568c01f03ae2fca523c1c7038a28840e18117022a1f3c52380ef059228e254dc3cb078a0b3c1778a8f8bce1bd430c4a7f800a3054006800914fe004c5fd4a7f95a20f2c0e181c5079e071c81f8a6914fe09245478203022a2a6c574c0fb18f12a3e0e281c314d2072405d8a8f01322fa409085cf18492b461e581c9038607141e781c717e604840098c71022a2b445348a7f0492080c05d8b27151d2b460e381c317e60484638811500260f2c0e483cf01d22b445918ae90492080c05d8b5d164f02646144ad1838e070c08a83cb038a0f3c2e782c90492059c5938ad1027a3242826cf7f1f0a0f7c07681d6a07f03ac07489908f9f175c2e887ce80b71c8c3bb40598392071402c805b13e540f6203840117fd02de24580b69a4f0ccc6935035897e40be20386e507be3e2c2ff50298a7e128a80dc34907a940262bc818a84e3104c1fa426d84da0f0c138500784de07ba7c6c2b10906145a284c3290a3604a47c680ce8a0b14242e18504a007147c27f500181320e3c0d24ff7865a0ad410182509fbb0ca43774fb5914623843684fa99f6a0b4c7ee8399036a13cc7d44fb5873e30ac0da8fa98b3e12aa7d3c53f09413e8e1058209059e0b4c1cb82b506660b9c1ea4f9b8a4a14741fb426789de0fe2132c26504ce0f527c8c49f1f1f3e8c1ef4f8b90c222ca7c1c05108c610d27bec3f90cde19c43128b089edf1a3c7c78ffc9ebf0ae41034d3f8c4e11a421a4d3d8f62007269dc4d7093d34ce25f83df01ea34be3f188629a4f0cac1044d25891e4112189c31304151a1e24486869a4708bc00585e91eda07d484188c584120e7419580268f971f2c4624d1f8e961d442e085770ef21cc2676c42307ed30ee6438828938f15dc3a7499987421dda496c1e1040d24a62018b04924b24b461d89829243031c48d89270032248248fc92512e633b448f4925933224940528928933302646768998933708c41988208816f0adc05b80e28c9f12cc5ca464d8c9a347c4cd864f138d347e32586491331272e39a86e513c9267e2ce87250ee919364e589e30c9a267a68dc3a518fd341e2d383a10ee934063358cfd8ce633e615c8ffc99e70fd41fc85b58b3216d2676c09d013625aa673c36b07a9268682b87408b07160c0c5495b93422514074895a99c3004c00a897d07be017c43187e301ed33662bf818a80f701ec5e847c58f7a1f1266ac00b048207d2669c40707b924c628e85069247248c49886371259333e1fa83f90a3e108a662c43b19253306005822f197132f6146820a997307cc1b981f4996b13f408c49c3841a08124dfc2310411263665689bf131a18dc4e14bd380162f4a656ccad0c7218d44cb4cad932618ec4f04ca98dba1b8464ec5210e0532562d3877693571ee4431497192e226ac07d89469927100c1ee4c7f8b4e41324d8c9b113b21b244f343398672045263ec6e50242254263ac121003d2dbe3728b6f0bfd31b6308825298d310041ef4c618aaa12aa62bc84f043d314611d82068b6b147c2da4c3b8026253a61ac36f02ba4012617c32d183130ae1cf81130b4a06da60cc2bb06da0f52600c4bf07bd2f36118861897830f2c0e481c3038a0f141e783bd038e072c5e08bcd0b9e31746588c79175e2fec090891b126a24dc6008c99009e012c61980c7182930060b9818f182a01246194bd9831e05cc4ab4bcd839a33225e0c1cb19622f0460a800d000d2f060e281c3178205a41e781cd077a0f2c1e28ccd039632c45d78bfb18ba07240e385cf18f2048448d8935018e01846198947178b109405e4baf8392071c5d74bc1839632c41e283cb077a0f3c62e81cd199a07140e38c9902e6173c49a8c790242001c0058bfa977b324c0b98c56975f002c5d74bb982422ece063891a8b9f070c0e385ce975f08bc01a4b95972a0f825d2c43b07c12e567d184a0971708345c3c3fb00792dee244866305721a325b9c4010bfa0fac5b7c86d11652db6249868696d7042c1f78b698fde21ba5b2c51d16c716842ee4b618cda19cc5d2820696af3dac3d98f6107da007c0ff84d1023e0bc408c4b558aaa10da5a8c3990b3e058c0d94b4d9ec23dac1f686c703fd2d0e044837986f24012598c0510c5210da597c6d719492c6631b8b18965b14843804b258c4a29622dec5b30b7616f4385838720512c7627c84a690930cec4244b1b821a04ca191c3230d2a1bba58cc2ab0cf52c262d18b089617030405f85a502260e7c02781b296130e8436c877495c714bc19e813695bb0b140734adb8a5e04ca304c6090bc9180e30185e50cbb197434546038c063ff256bcffd0d162b563a78625157729643a84ab989fa0fe253dc52f0e05296e2f481f0947f0ddc2f286250e9d28c62aa84a893af15d42bd84a890cf023c04482bd01c9207e313804d088e10d2013c02720111fe60138c688f17009c6004789804e346a2a7c0270a9d16d601385b48f0f009c80045dd804e17721eac02707a91e1626a83e880eb3d6c1ef4027804e18a403a43d98a62112c21c43d188760f362258434878f175458b43bf827e2ac217cc0410f39009e0138cf284032d845b1870916bd066e43088da82231a84250807b9106236a013c02713ae) (ReplayFast.packedGroup 6 0x70c0dc81c5038e2bf45038ba11556290c5cf877f0ae20ca428d86f111ea23dc5c68f8d173a197c5cb859508ee1eaa065c5d1078a1c143a781c9038606e40e285db079e071c3d7877d078e3e3c57e8a0717422aac52185970ae240fc1b382a905620ab415187f7173a2ca41008fc71ffa18343078663173e2e4c5cb851b002a120404d889307661ea40b980ca86cf071455585d1078a1c143a78ba10ae20da40e18afd0b2e0e4c0e38a430392281c3be81b90bb60f3c28583b516b2246447c87670d8241445ce8ffd0bde0d9c5cf860b1726120428c885486cf071455585d1078a1c143a78ba10ae21c1c0e18afd0b2e071c52181c9140e1df45e081b90d86146c5cd87ab0de6120423b873517260d9c5cb83f11a2541460dc8b5911a6071c52181c9140e175c1e584831f1a21542f7851b0e022e7a285c1c315fa165c1c981c714860724503877d0bae0f2c0dc8325063a0ca41908b2917022e7c5bb904f173a120c828870116ba1b0436b8b990ece2e6c28588d4a0a317bc30885171726234428c87aaa09f176c1e7860d1ff940fe2e883c50e0a1d3c0e181c50f5e0f1c7c78aab17420da457e859707260724503877d0bb60f3c322868b173a192c15884830402071c52181c9140e070c57e81b9079e0ef414982970126203c5c082031652004c1929013819e3ebe3d487a0901f03ec18e880f03490f1e0e181c50e221c2c1e34f8f8386071438483bf877e2c0a7bac30f059e0c3c31287690dba0cdc1048f750d5217927bac30f0ed21b747eb85210e06189430385e499f70b4c16883a106560c5a676c4d517d93346591886f07d5330e7cd85dc99570fd41fc83fb09a23e425d3c4b3174d32460c78e0298e315e41bc4c5b86920b42617cad119d9309e3ff815083d310040f44bf3866a14a409b4bef8a261a4c3774bc58eea2c943bc4b65822616940d94b5d866e1aac3814b27808a000a591c1cd00052b461fb848707f12ad60e58b7d05b61784318c6310d412a6e21b8485087129fe1e183bb02c60d4a409c8991025293e0029012949b12d41ef885f1f2a28ca2d5c5ab0ee9292e17486bc9493155c2554a4585a20cac1694a418c52345251ec39503ee30bc59f4a39890a275c2558b65095128ce25a84a09457187c4504a198c4e10e2509c34f06160b4a501c0091ee927ee7b48a1b1ff1201e0468a1904d505f612d81d480af015c29888071406284c01f8469089607240e183cf077a02ec14985cf02f9015e50983e3140610942eb81c9038a176c01f89fb0112002402b4a2187de3ebc24e417d9f66135c63c4057883605f402b4a198392071400680889427284c4fd803f101a3372509ca03084a00fc0e281c90112003404683c5079e09aa501c03f00b2280a508c7690cd5283e1748b3e941b00f401b800b0495280e01f8a0d086a10ec5018807000214c46198045193233c4675855b1a0a18844508f871efe3e541ee84a3080213441fc8cdc83470fd40d14a0d839207141e283cf007e10ac02c89fb011a0224006826a80af015c03a4a0b89663e3c82e4a0394b2280a4fdc9fb1829280e01f84350876280a504c68b0c35280e40385310c9e33ea4fdc041186527ce1fd820d0c3127b62ed85d1089101660e481c30179015e0e481c500b2282402b8ab4901b07240e1880988c602f2403c80718660f141e7803f19ca155c64c8043182a202413581c9038607145e2808c901300fc2ab8c99008630540e481c5038600345e28088900f011464c855719c9200e02a85d70bb6106c0d180748f9f100c03a447d8386071c50c43b18dea1ada1a3c735210d068e66e817d88062fea09dc4b5187101d62eb81c9038607142e881c7000a3054006800900ea27cc4f689fb18b603ac0748a0b1406133c35586b10d661a445088a130652146c1b4857102761f3c0b48a0f027e05f45f88c91100e40fc7f982190de504ee0e481c313f6071c4f681c513e60f2c1e283cf077a045c50680fd18e22fbc81f820d04321864640409582b23f9a03ac07518b5020e1b4874080eb30540068cb1182a00245fd81c7038629fc51581c51442305403a813b012a00141a3816902ce20342b580ef14720b2451e838b01060d94154817d100620245ba87a9034616c40664083838e070c53f8a2b1472305400682c9147a0e2c0e28a2100ea04ec04a83bd146607640418813148a1ecc23e801f0762083410c82130b2e293c104899f15363342406c3df10b6218c3d987e3003e03d4156836103a228cc0418a450ade11f40be880d01990d1e0e381c314fe28ac0e28a21182a01d409d8095001a0f141e7834714820f7c42d88630f661f8c00f80f503a209ac5194a41839200140e181c714fe28ac0e28a21182a01d409d8095184e02ec05e83c5077a12b42b580ef096a28e464f84a9059228f41c58a4102fa0da4526872106a529060e381c314560ef4401880916ea1ea40d1802b0b2e292c52786630e4a32521a3c1c7038628ac0e28a2114820e141ad8a49095a15ac25a817d193e200c2538b75108e0b4c0d183470b2e1c145848a4e94930f7c43187e301ea291e16a82d080eb071c0e18a2b038a28840068005148e059c520813d00e9291e002800d0012071c0e18a2b038a28845238169149204fc03acc91178201d45914a47838e07145108bc1148e2b4403ac0ef00e92b460e38a390592))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c58b84750e821a5431b8aeb0cf22112263c5db079e183c7fe43db802a12041c2c12b05fb05cc06842df83861e0c3c08b13209e2c520bfc1c3019604f41e285db0ba20f3c0bf87830efe2c4c56b8b1682ff032c0e1813d17820ecc0e489ff0282000c431801501d20d6c0dc81c5076a202c0ce884d07b6176c2e8856b02fe09f602a844881970ecc1e581c9038606e40e283c50ba20f3c53989f5070a032c56387510d2209f435386a5152e2afc1ab832101da14545f180951502413c56182b11fce0564421812b05be004400a81cf18da2ada04ac013055a0254095427d8ba20f140e280cb158e1d3c3a88691038629cc1c281c913ea0ecc2ed83cf158a0ca428d82fd1ffa2b0c1588483098e1c6c13e835906ae2a1454b85691502004c2f986f311ea0ba43d4827300aa03422b4c3c5079e19e213ec1c5039227d424182b10a360ca43c08691038629cc2e481b9077a2d6442583b511f220ec13186f31fba17c42f986c1156e2a043bc859104fa026404d8a9318fe2af213ec6450386071453981b9101e09f454e8569152516460e281c913ea070c53985d70bb616542c88197157a2b0406783f1002210822b4c3cb079e080c26fcfc90495131e0e283cf0bb6032c56383b3158a0ca428d82fd1ffa2b0c2e883c50e9e1cc431283af99ee33ac33b8cf085fb071456287810ba20f143a787510d22070c5398385039227d40dc85db079e17bc59285e70de61a2c47c8ac305622d641ac8357150a2a5c33c861482531c6c52c40cb83860714539838507660d740658ac50652146c0948733055318a439741298efe07140e489f5038629cc06485c90372176c1e783bd1a6e04a43ba87af0b2e0aa42f78ffd15860ac433b8f668553070c0e28a730b2e1dfc0e489f503720aa456182b109062d6442a88f90e7a1bca154c1c3038a29cc2cb877f039227d40dc85db079e1a2c32287651226245c48c8ff316b21bcc151873d15261eac3318477157904a63bf81c5039227d406481c30372176c36081290bde1bc447688f9121a2d6415482a305622a145498ac31f8e198432287610f5d04a636080c91a6e1dfc0e281c913ea175c0e181b90bb617441e78ffd1a622b0c33b82b116b2246447c87610dde2fbc3d78691157e131c16986d90955032e1ae877f0e66070c0e28a73070a07244fa83b30192175c1e581b90bb60f3c065872d0f5e34dc0948ffd0e021c0c6988ac30d821a4433b82b10ec2244448c890316b21d041908569152e1aac55f4129819234dc0e281c913ea070c0948ac30c6a18dc4268a850402303c00a8013156e184454042018392176c2e881c7040218447e08034840307241e283cf038e00f401b8245170904a60e281c913ea071c827860b1502040601e8013181d032e39985c9077a032c3bc87750c4a1cba065c1c3038a29cc1d981c70daa1b4c54e811b15d103262e481c3038a0ef40e3870501961dd410086d50da6046c064812907660bf409e8ac1153a040463c42fd8386071c08d8aef162203fc63c41298386071c08d85d1078a1c143a781c9037207142ed83cf15fa281c5d08aab14862e6c5c0877f0ae20da408085110b220c741c58c850e6a322c37a8ffd173a0ac4241885481931c142e483bd0eea1b043bb85d1078a1d3c0e181b9038e14dc29f853d05fa0d041df877f019204fc1d78acd15f61444429888b09bd03263bf81c3038e046c0e481b9038a299c4f88a99155203ec18e838b0a22137c642888d11121cec811884b0f76032409442fd838607143834201819617441e287050e9e070c0e2820105fa1c1e0a581450e1e29e217ec7050b920ef43ba86c10eee07240e2850b05fa1c1c1d7813f13e2120c23b8aad0cbe2a92383c3410a360ca42e883c50e0a1d3c1df877f0a7a14dc0e481b9038a176c1e783670f5617bc47b8ffd0dde1cdc42a8429027e27c41588aac885307240e189f905622bfa17ec5d1078a1c143a783bf068217241de87770c8a1dd4360842905f9142e0e181c5160204fc55743bf838607141df4429839207141d7813f071e27c454684830cc22ab21d7c1c9038627e4241847715fe197c57b4341838607140e38a1f027e28a217ec3ad07560ebc29e8537038606e40e285db079e146c1b387ab0bde23dc4688ffd0dde1cd433d8aff027e2ab2100c7050b920ef406587770c8a1dd436085d1078a1d3c0e481c30372176c1e781c704023ff4285834115fa281c5d08a43173e2e743bf83690652146c158848305fa1eb48118b59032a06441a1c02b02e6049a1a0c1c9038606e41a08343076604f458a8b1713fe10a4589450b839206e40e281c715562b1c56289f514462b0c1a0834308531dfc194851b0562120c5ac82fd91f2234c37787350cf5080638285c9077a032c3ba86c10eee17441e2874f038607142f7820106820d0c21482fd158a04f458a42fd87661b040e481b9038a1e04194851b0de223b447a88f9190e2e345ac850b06ce1c1c09e85950b22064c4fa8abd15820bf415186690db22a2a383c6450392070c4ff8f8d05462c4c3308ae08a1719140e481c30a1604f44ff8f8d08ee2c4c32f8b0c8a1719140e481c513ea3e3423b8ac30cbe2af2214c5d1078a1c143a781c3038a0f1c563873919e10f1e09e8571162d0ece0e181c5038e28b409e8a2286cf1e04194851b08521bc2100c6450392) (ReplayFast.packedGroup 6 0x2ac40bd874e819701f409f81c5012a17241de80ca8137025403e813f0b9207141de809b01971de43bb86c10196142c0bc8563156205ee38d817482f301f41a0851b065207240e2813f13e2120c1588783012a16340dc83c50ba20f3c1b388550f5617cc47b8a7d0dde1a443a883bf150e0d8c33c8a94819717241de87790392071409f89f109060ac43c1858d06820f2c0e181b9078a17441e781c70cc20bf454c811b155203ec18e8c850a22322433b8c810dea1d446458fbf077d026e0e481c5027e27c424187830b1a0d040dc86450cce19a4552809b02ea032c285866105fa2a6455480fb0a22067a065c51b019505d60e283c50ba2158c2af8ab1154e033e3e68750819707240e289f109060ac43c185d70372176c3d587bb0b7e234443d87ad0a2e114c06785ef0be20f8c0088421154102560e481c500fa04fc4f88149068203245e081c3075a0e4c0ca8191071e0e2c3d78a8d153215a43308aad0a16120c28480130f3a29f441284df040607ec3078cd70cce1da4383407d8386071404a8afd00fa2e740658393071e1ebc2b48b5e8197071404a8aab03862bf42ed83cf00fa2e743458ffd024e17541b485710c8a071c52180cb173e146c194817f0392281c06481b902ea1ebc2cb8765122e24643d58b5908ee0a8c5cb866316bd05d62ed83cf0d16072450381c315fa06e42b4865f16be2e5c151859508ee2152094c8ef0de5049e1e285d115a901f60e380951486032c5cf851b065205fc0e28aab0392281c0e18afd03720f142e883cf0562120c03e85d50e9e1d44094812706c20d940ba817916ee2d247e680130cf22ca2094c1c71486072450381c315fa07141c9819503220e3c1c587af0a122d7c5c081290022004c7fb8b28824f064c24182b110aa0ed40bb817b04c62f0c015818f024d064e158819280fb0ac428d832906d201f40c9c199032e064c1da826317860d0a03ec3690ae2120c158851b065221542df819503221eb4015817300f9032e0bf8095038e290c0e28aab0392281c0e18afd0192175c1e581b9078a17441d580cb064a0c741908b2917022ddc8278661173a1ebc241859704521d4437f88490baa1b045c985710a3222aa114c1c71486071455581c315fa06e434886ab0d4e2e642ea856b0a2a26820bfc09503862bf406481c5078a176c2e883cf0f061df43bf8be7173a1ebc2ea813d8e362aec7fe40cb812a0ecc1d580cb038e290c0e28aab0392281c0e18afd0192175c1e581b9078a17441e783b51ff63f9c1318bc302fe240c4158b9306b62ca400987d3173204f43a887030baa17bc305857108ea08a45ce81cf090618dc0688b4900aa09ca1adc09507660eac06581c9140e0324827835b09062e721d9c1c315fa07141c9838b0f5e19845c043ab838a025455581c315fa0f142e8836106d22ddc36a85d486b7071c52181c51556072450381c315fa175c0dc83b51ff62f0c481817f1726212409e8b990ad6145407588550326049a0bfcbc304c614641ed413d8d221a942ea85710e81032e0e48a07055a0ac4594904f1739025606481c9038606e40e283b3019604f41ad89ff012a16bc2dd85b30a2a144428c851b161e2c445838b1502fe0bf43d783ab078e2d6415682b115a6131c58943c78bae070c192832115a62bac35588488757175c1e581c31232242c3b186c10dfe1a44352859085fb175c2e483cb077a1b4c16fc701178a1bfa0bfc1c3038a0e041c38aef0cc21eba04ac1c3019604f40e489ff06b60ecc06483cb037207141e2817f15a6004c156832505be1ebc1d58b130f06120c04a838115de198458a85f305fa3f3406880e90fa22bac7f9882b0de601e4348881a85fb0c941568013038607141e283cf00aa017c0b98845025609cc3fa81cf034201e204ac325055a004c1da809504c60bf21d5c1c9038627fc0dc85db079e1a2c32f8569161a030457084770faa0e0c5f0901285bf0ecc19281c9038604f44ff82ad00260d6c0dc85db079e1df41c3809516b20ed40b9891904c603442d884830eca2c4c322868a82ff070c065813d039227fc1d980c9037207141e285d105be05fc1d5831d06520c845778b1515d6413c58984830cc21ebc25e86c10dae2c442c78763122e1eac1e386d58d4e1d4225ec1c3038a04f433087af039227fc241835b0bae0f2c0dc84bd0e0232941e38b170e5a17bc3488d410e82241c4848b8d0f561d6c7c646618bae17241e583bd0daa1c045e28ca482ff032c09e81c3019207140bf838307020e1c5708aef0f5e080c26f860f0cce1984383c5c9077a1cbc3ba46618ed23412307c3cf077a0a4a26fc20307960f142e883cf0e9e1d4438d812909bd15a62ed83cf0cc21a2a0bfc0cb027a0b7c0e481c313fe03240dc81c5078a176c2e883cf02fe0a8c1588ae11626197434584c70c8a198c3308b07161a1ebc39884810b261d3c3b283c711a905fe065813d05be07240e189ff06b60ecc06485d703722d647f383b51216056413183db160e05fc5758569162a212434886a7078e16463a08b168ad3032c09e81c302fe2bac1d981c913fe06e416f835b1fce05641da826307b62c1c2638b1310162d64485814117820f142e885690ea21ac40ce8b0e82ff06e4065813d05be0d6c7f38159076603a40bf812a833b03ac0ce8c1e8ad3032c1ad813d0192070c0e283c5079e)) (q (ReplayFast.packedGroup 6 0xf3c3458ffd024e29e41ae85630efe07244f781c7143a03242eb83cb03721eac484882f0e821a4403c8a69002a033453b904f0dfe00f460787690e59033634881c3038a175c2e88693099e29ba03cc691038607142ed83cf0d163ff40938a790bde07244f781c7143a0f2c1e28101098e29dc52e869500260ab403c881b14c5026e0e181c7038a287428c851b14d2040453b40958106070c03e814b028a07142ed83cf0d163ff40938a7906ba1dfc32281c913de071c50e80c9037216c423b848114da29a409f866302021ebc5308a77070e0a8c1948f66810701f406481c9038606e40e283c50bb617441e78341012a299c4fc813d0106142c194809b0b62120c23b8aff15ee1a2c09f866315ae19143d78adf077e0e4415183691ecd026e03e83410106142c28d8329027a070c0e2809514ce15940e489f9019206e42ed83cf01361ebc2c587ab0b7e245c3d69023019a1a2c3228765075a0f6c0ba8af30026131c56740cd80fa0d04041850b0a3606e40e181c5012a299c2b2813d01361ebc2c587ab11a2242448b8143039227e40648bc1078a174457f879d02520334322811b0eca1d7c3a783a90dca1d041df41298c8e3e32066c1c3039202544fc807d0682071453380830a16146c09e85650372026c3d7858b15fe1eac0a180c917820f142e880cd0e9e1cc430e879e819b070c0e287af077e1cb433f86771a71026e03e83410106142c28d8329027a070c0e2809514ce050c2b280c9178217240dc83c50bb617441e783bd02521eac47b890901361a2c3bc8aff0d821bbc3488751077e11d4315879e813704f403e83410106142c28d81c3038a02545338565037204a42df87ad039227e40bf8af7013615a456f82a3013a0524066409b838602540bf8af70c8a04f403e83410106142c28d81c514ce15940dc81290b7e408c3d687bb10f60ca40e489f90bae176c214809b07b605d4579801108420f8c228417f827a01f41a080830a16146c0e181c5012a299c2b281b9025216fc81187ad065207244fc85d70bb604fc214809b07b62bcc0ba817b8022108a0bad0230f5a0e12094c07d0106142c0e181c5012a299c2b2834101920f142e883cf0b0e14ec2c48afb15ee04fc57f812902ea199423081790e9e34dc69883bf0c6e17cc42285e5159e077c13541798ed2175c2e483c50ba213fc39780cf095105d628d81c3038a299c2e483c50ba20ef43bc87770d8218a439785e50ea21abc34886ad15ce3f7457c80e9098104a604a81c300fa162457b813f0b920f142e883bd01361ddc3148a590ea21cba04dc5ef012a10a40e18aff00fa0d04041850b0a360ca40e28a670aca07244fc80c90c8a049c7c683bf11a223241b48263120604a423a86910d2a18d431b8ae715ea026c422413f8bb60f3c32f868a810704f40e1809500fa071409f81750106161c2c58afb05fa1eba09ec1c3012a03240e283c50bb617441e787830efa1dfc5f38aff0f5e04f45814175838602540e28a6700fa0d042eb83cb0a2a144428c8af915f62bcc17e87af020210a40a481750e021c0c5ae86d70d4a2b9c57683bf06c603a4190838d112105d6080842903862bfc09f81c913f20f3c1de85ef0c222b3c009832501a21f44131882b11a2089c28b81f90c8a192c1498ade8293070c0e489f9038a299c2ed85d100aa01842248af48203176c1e78100827f070c0e489f90bb60f3c241848115fe2bcc080c60b1ff9020e03e81c3038a02545338565039227e41a081b90bb60f3c3d588510b7e24247e887ad2046020c57f8ffd209e182c5678af3055a0c941ed408380fa070c0e2809514ce050c2b281c913f20d0406483c50bb6174415880830d221d441df84750c6a18dc57a884501362b9c13e87a68137070c0e489f907960f144f6805501a2004c17781dd159d020e0e181c913f207145338bc1078a17440418b030ea21a943538af915ce0c841b083db033902561e285d1013602543a780cb8c521cc204ac1010392071403e813f13e2032c55684830562070c04d87af0efa02542c68341019206e41df872d0ac634dc69c86370c6a19dc5418aa31a62052428583290a3621543d5873f11ee1bca0a4c1c9038a27c41008c0f002a004c550861114f904060e481c500fa04fc4f880cb155a120c15881c301361ebc3be80950b1a0d0406485d7079606e41e285d10c8a1d9448a8917171a145c2f7811b0e9e0efc2b187ab0a36142c08087028237189439841018d2224444818917037207142b187410f560d8c28a8a950d562a9a065c1c3038a026c3d7877d012a072403e813f13e216341a080c90bb60f3c0e3868b1ffa19142f781270eca0efc3968913122e24642b18d371fe6032c285904f0c16040453e40cb839207144f881b90652146c37987ab0e7e11dc5ac8aa50546198c546409b812a07240e2807d027e27c42c680c90bae0f2c0e181b90bb60f3c04d8aad0d163ff42b4865f0cb2049c5468aa5018205d41df82a3013211dc6208c4f0efe1da45928c4d0dfe312428586e70dd2424a04dc095038a01f409f83410192175c2e483cb03860ef40e3809b01960524285866105fa2a6408d80fb191e1da416f41498c8a07240e2813f13e22a3404c848305621e0c0a4858d06822f040dc851b02f21eac3dd883f11a22dd413f8517200217cc07d8c0682f307141e285d10ac6) (q (ReplayFast.packedGroup 6 0xf84431885f10c216346f4458b8b2a14421ecc5e3009a162c26a859108760f8442d885f1ed63e541f783d909391646026811b086a14c42258a208b17390c2c5859110c20f84263859585b637a22c8c81911b62ad46f4458b809a162a2c6c88111522ad22c5c1cb0755162620082008ae3155418e856f947210e21c0c5e310da21841c0447588ea384a2b5cbb11bb915a66ed84bf1c41159620983f6899b084c6ab44cb899a172c265455f91fe0f7a28cc511098e14561f0886310be2204454863103b1131e319862f03b2131c350451183963e1c41387f111522204350863b03b1142e39a864289bf18cc31781d91fe2131e4548816898320cc1098d4e897b08542008990890712fc6eb4475897e3762228c40304262642214c4470bb90e1626b8384875f0ebc2288e0c87b70d4c1ed842888a716d421c445188a212b4168845308e9120625f8dde88eb0cfc1e381cd1f0e24047128e211c32387425487350ff9114616782d10616380c22884538ed238641dfc04d077d11462f183db023610a41a985571c3110a61e1836d06de05121edc43b078e1fc20a2c04d0bc610d40a2808c877f155418e844714810ebe1df83ae878f38943108e1c877f05341c6804d070a135c6f643ab8bc60eaa1c2c5e307090ebe1c683af1c2d0ece21a8439087614c45ca4369886a0da421c43af88c232aa1d6c8851f4d0eae7cc87f1075314c41c7c43b086d0e3625984b51bcd0e2e2598385893e21fc43e8f6b1efe0e061f083d107dd0da6298843b0c9d0d9e30f89fa83d7188c0f54365872a406a1b1c2b90c050d8630f885886bb15bc44d435b80961e2a0ccc57b03310d5e2f58a3c868f072c453434383961e72127c5eb1495093612783c904990d063128a10867b01444044329865e2c6a191c2b30cb90c763148b5485fb17a45e641438736050a176c39f16c90b7e2938b5c8563014440642a9874e16aa152cbaf1a450a8e19e8a7a84ff14845974273892e2b72131c33d15b5092e1cd899e84532d342ff4201896607ee7cb84d51791077e3aa82d1059e0cfc178879718963ed20cfc40707bd067624580e2833313242e98448832f0dec0cac57d0e9d064e2f582ed03e105fe186817f0323349c167417f861a05ee16782d302f30dac1774175850a082a0acc4dd07d9053618882ce829715dc3a64149854a145a0a2c48b01ca281407141438e4a04fe2ce8776827b13f41fb412b90ee2142094cf890fb21e32093c8970d41046e0268436820313d425540d188d22862067c7550da1033620d8074819709140f940c98bce1bd4309409b8bce1bd430a40959062194a041c21516cd01f6310834680f3070c0e2816b1932175c1e581c9038606e40e283c50ba2071c064807d0106052c0a28a1d13de01e453a87830562120c04a80cb0c8a026c3d7811b070e1d3c3b28a7912222454486856306ba240c5c687bb0e82145c28d86910bde1c0c53b409b8196191404a81c500fa020c0a581c9038605144f7807914ea120c3c181b9078a1744066809b1f1a23443d585630abe29e4537874f0ea21c6c3e6409b80fa020c0a58145019a032c04a81c50392070c4f7807914ea120c1588783038e28740a680c90bae0f2c0dc83c50ba20f3c2f7809b0d821da43a78d3714f2158c1ae863710a2214c3d5884512063fcc3a086910e0629dc19485f306460ed452e8a6307020774532830f0495026e2f781c50386071c50e85d70b920f2c1e285d1077a1dd4380862514ee0ca42f88a690202026c2b1855f14f2033c537409b819a19140e281c9038627bc24182b10f06071c50e8bc103720f142e88853112605643d48b8d0256034433d8f810f7e049c53c875101361f3453180ed14dd049e58c863500d904062eb85db02f5032e04a81c500fa020c0a581c9038605144f7807914ea120c1588783038e287406483c50ba2032c3a88a790ac60d7408087af0e5a0e1c69b8d390c6a192433b8a6b14da34c409385190a3629a453b8605084e1792093c1c3038e071450e85d703721eec42a890d063a0ca43b18a6514ee1b0465241018ba20f143a885c9077a0aa43bb40cd838a070c0e38a1d0a22146c53882fd14ed032e04a81c500fa020c0a581c9038605144f7807914ea120c1588783038e287406481b90d22032c53c856306ba1d0448487ab0a2a144428d8a6f14e229dc35582fd14c61ebc19085bc81971a4404a81c500fa020c0a581c9038605144f7807914ea120c3c181c7143a06e406586a70d6229dc53783290a36157c4298ff30de617bc1d740cb8ba20f143a78095038a01f4041814b0386051403c8a75019607140e18a630ba20f143a781c913de120c0e38a1d0b9206e41de87790e361b042f287cd0d4629bc53b855f01da319c1b3867718d5025603e8083029607140e181450b920f142e883bd0b0e162c53887af012a1de43bb86d90c52179439787510d5e0b3204ac1c500fa020c0a2814b03860f142e8809506ba0d5c53c8a630ea2026e3578a3e812b020c03e814b028a070c0e2858b0f5e1624536866914c20e0c3328645038e28742c38a7105fa29dc19481c913de01e453a84830562053406481b91f9e17c453483f102f22c2468e820b07d23edc66b407980fa020c0a2814b038607142ed83cf0d1601e42c585890f5e197c536407980fa020c0a58145013602540e181c50bb6) (ReplayFast.packedGroup 6 0x380c02682d502fe146471b83851be502162b480848cf30d4c16946698e6a1c5a2c8c89f102902160428e168b1b146470e45158802416a042c08502220b5470185151c42044416a8451009a14642c64515809a178c6168e131c2215c431a8e148a233dfc44b83e10d4210ec39a831d1c1502161c6808489bf2cd41f544818a22137c28a408582220b540268e03010a384c7178451090102160888e1905aa380c70b8e0d009a11442c680850b2116365028d56810b02141f0886310be21842c641118ad20442222c86f07d910a6222842884cf117c1334663847608221bcc3790115181e6a584bf1ab510461ca866287b710441fb433986de4012095c4e31f36129a088c339022204ac2f6860b0cf201342f182d1059e18ac00382f1060e002470181cb07b6181c254856f0cd119e627b862a8cd301342ddc43915362d8a19cc1110b7604aa182c30506720822331c397041519862e085c3099d19762e685d3099d19663b487288c8f0cbc09946358c4214422ddc2d102fe0b3c0ef85bb072a380c1edc5550aae0f6a317cb0906960f52302c3f10c0a0fc430d84890cc61a2a315c4a7095615cc26746078ba2176c303460b89c6103c1fb460789a213bc27184cf0bba12a46128be91842015c5e346058572186a301c681091a186a2f8c5770e9116ee25584a90a3a133c2e085068757100c6aa41118256044470c8e211c0617b40bf81cb0bc601341d5886310be21844408f95115217842dd8ab5093e37cc0ef84d91c8516ee6108de30b6217c21d5c04d0396178c1f085bb08760b6c21a8de308c20eac2f8c61f1bc916ee02685e307c20f7c21d83fb023610d4298846108aa34b440c88db03ae1a7c10686e3040e411430d41119c32044470b45b3887616ea088c04d02560e140bf8dec810b178c21d811b0a621284088887d0c7602122c5c49f1f5a042219dc3150ed23f5c10486dd09da181c19d870288eb0c3416743bf8c0a1b7a0efc30f059d04ae09585b3090611d41c681df077e162c25f8e470c3e39022c5cde50c3e378a1dfc1cb095a162c7238f8711ce129c26884f509ee392c6fb82f70da2033c3a983bf1c99162e0e584ad097e37947c388e7094e134427a84f71bd2375417b86d1019e1d4c1df8dea83bf182c0ef858b097e391c3118e4c8b1737943118dea83bf072c25681df0bc221b42538e2f009a13441f68403090328146ad41df895a129c0e584bf1bca1784436860b009a178c0ef84d10896168423883ef153638ac298862e83bf12fc02684810bc610e421a85430a9a11142ee84e51bd6077c2c54483890638222d9c5b30256380c2f88e1f0c3e188c02685e3188215c472245f18c06072c02685e30bc21fc4430843b07be046c21a83fb0a86153422a85f1189218d22f8c6030c8e01342f187f10876046c298831d039617b43158c411c8a17c40ef8e428c57072c28882db0c5637aa323c1cb009a178c62285e10fe2218421d83df023610d41fd85430a9a115431ac5dd09c60fda301c6030c1618c6318861f0c463912318ce490c4238fa305c04d0bc60efc2aa84391536169c2384603839601342f186030bc21fc4430843b07be046c21a867d0a86153423885d30916182c71784030c62356a305c04d0bc61fc421d811b0a86072c2f0886107be19f43058e2b0806355c318c0091686022a305c04d0bc61fc421d811b0a62072c2f0831d10da182c317ce330c572294307c33f05a1182e02685e3086a112c1f784d10bc6046c2a190728c07072c0268e2d0bc221841ef8403140a35622f8c4f5009a178c08d8435063a150c2a684550bba1bdc36d89990dbd175620183de8b7f13545e745bd881e13ac1fb45b59032075a2d9ce0d1c06386402681cd02560eac2d5ce1f0c3e38722b7c5730af610da1d7c4a70ae6330a095c12b0bc601341d784db08c210e421a8cf30903312425f8c20871b12041c68e38890312cc24044db9c5e12fc6ee43af8256380c1d784db09a2385c2b5c46107f1136e2d9804d0bc616d42d584db1c5e118421c84351c82155421d8e4d0c421fc226dc499009a178c2b5856f08c2404421c843508760f8442d8f6111c216f46f9862109b516f62f18ba88adf30dc02685e30b7a15bc21b45bd8aaa0f1a2b5c5e3009a072c41387f1110210ec21a8461140a3544109856a8b57178c22b804d189a392c7188461103e10e4721854d0aaa17742d58e4e8b6b01342f185b51c4e30e42d845b5809a178c2de85b51c5d16f60268e170bc6118421c83f50a620fec50545bb8a62046a2dac461087210d4298843b115a12722d9c5e3009a30b470785b188c216be21c8cf3086916ae3a484e320821cd45e5412b9c060ebc2b4812a88af013422b8445086916563d8886507d9162e72584bf1bd115b61f784d388962f7421c41fb880207ea1ecc40107032ccc1ef412b9c420f642c5812b070238dc26984d118c20f1a269c04d140a355c263c40320750e061c084d10ada21841f084d305b6131a2b6c6211032236c55a8ddf18c237aa1c0c621009a178c1c0881911b62ad4269885b1ed60fbc22584391bbe15546f544db9bde15546fd44d3809a0f7c2018590825701340e58f870bc21fc4454886d10c20e0426983df09b6100c1fe85950a221a846218c3f0ada04aa2cac04d05b616465028d4a8b1701347218e3b0b161884727831d0876)))) (q (q (ReplayFast.packedGroup 6 0x10e421d853111592b365a28f92958f18a47e44ac5896a39ca456c8ad14652b0e090810895833c043118efa8f5f1ebc78f4889896628b2288c4b30a21138644484e0957f0e5c6734abd89663e6255dc6231d512ae6430819e956f118c55c4ab58ef21ca22c8c59103a92ac62d18776955f18e41ee4aad8dea2a7435b8aab8afa132245cc8b908652a96022818f154a1e62274c045031e13a43cc4aa98dea032430c82c318352a9e37186ba954b1fac0854aa39f0e239c0674aa18c5210e2545cbaf15152a7e3108f36953b1bd435d4a998c4e179254bc4a30a6210ca4d5c407042e067c4d58c74952b1bd436d4a939dea339446241978dea07dc35d81970d6d2a362688108951733045fb822f210608240fa82b3073a349c1ea465b84e2196c73248c59eda08c40fa88c503e52a1e1cd8778950b16042244a3d8c5228f2429c1cd10a516c631385b095071ccc540c2d50d7929f67c58c0c94f712d439b4a65839608545324a7989fa1b7a3b0c44104b61d8253bc6050bd929d62038c1e94e70fec8474a718bd2178c5db828d1ea529be25f8f8894db12fc72e4a67824203d2532cb4520c111b6236845d0bb9298e0e5885294c338342378efa94bb156c21b429b8c460a6a525c25b14951d9e23487669497010c220817300da0f82521c82503fd28fe22080411eb91f2e30f87ca947b023c2a8854909b51f2e3e58ff88c0b18142b24a398396397a129c045183d00c65a7846f051a32f45c4803104a62c2a018cb4f08de0a3465e8b89161600c41fa44e99002055a17ac2f51595023e21c808f086d0f6e27483da88a70ac42294a2d910a218c2884a29896a15d2510c4d9179d287e1f083a90941284677b85e71df9282678785e71e11281e2128cf2881f103c27483f688a73e0c23183f508a60fe23adc3410eb61a1434749ff837a06fc07849fb880213324fccee30bd63cb24facf210bce3cb24f8cf710999271677085e71dcd268625984bf1cd9267e2f485eb1e4926660b984bf12bd224e0c7889293232a7c0ac49199dbe17ac78d406d8f8601b248bc5a903652456225809092270fec01d4911897e04a243dc87b1b5524363df844104b601b2485c7690e6124262598d3a8253010c0e582db0251240e2208faa91f3010c00148f784b62df2477c0350a1e00ea476c4b509663a1a41fc4b5107d235625a8e6e91a7133440f88650a623dfc835843691a30afc7fe4227896e34ea0e9cb71044e074c46948c9896631a2455c0430f39229677c825b1b75226e3e380a8912713740854891904a3d62446c61f0f3d222e25f851985b6146243dc4bf0a3118d625f82db0c6921de2ad843890b3308c0eb4853808a1e7a426ced30c423b2a1e6c43b079a0faa424c40110de218c1f583d118e5094e1608252908b3c8430f8f2290870c3c478483f89663a12419c2750ed219b2417c2d503ad20ae43788850ad9207e26b8fb10999094e103820b065a094a3b0c5e11ed22284430889f1f0a1d841ee45918b22190218ac315041116d61a185b48d472e8c35183dc9037100c60048178806205625a83de901f100c25986e6901b100c25a86e69017100c1f54809897e3d223fec121080634ca3fbc7d11aed1fd616d84bf01ea34bc1f047f3828a00d23eac9c510b91f4e30f8f168fa3100c1c047af8c42188c7a347ad8dbe1b6c1858c948f530adc1ea47a78ece3c2a3c5c4b51cd51d9e30f8f0c8ecb12d410c87638242101c0cf89ab003d1d863f986408ebf0c3c36f475b8bc61da467e83408e93101410c8c748e83135c1f7473d896612d473d473b896612d473a473988960e0239bcf5b033d1c6e39987288e1f0e8c0d947079a3e345a377c4b50ddb1004373c3df2072133236ac4011f0a3dfc44a81d518e61a8e31c85fc899b135c1f644c1896a376a0a2c12f026614b401c41118a3a1322042c111010a130426686a306e60dd41e283c3025618ac277842902891ab621d87f08c0b09c411d8207041209fc302457590c2220c288cd3507bd13362f68d270bc601341c682ef076e0f0c1e285b10aea0a5c68783f68983021408884cd098212b425384e309de12a42f1854309b60f141e582ee89b7013421485dd08aa10d2260c4cd05aa013426d81cb140a144436a8461098210ec18e863111423e1435681d68dab178c21c84350aaa10ec41986ad8426355c6ad86351abd144670985191c21136e02685e31c0238246148e07039a15c42888e0b0c422282266c38d09b61a9470182d50982320c0e583df1322218c43088810bc2076431984cd1c19136e70186a5009a17b416a85e30aea1304177843b07920ccc19b84db08691a960268a04898313047064607883e0394205861a8aeb13441e1837506e6051421d83e110be3e5424f8e1889b711541f884611411120e21c84350b3215d42ae408f88be10a2043c087177e023a0a0c37304d50216088814101090e1619b870282830e140a084db095a129c2548483039613442aa8cbf078e00242f0860710da2eb2351cd2705dd19fe0e281c9010d0eae20083aa8b1b0dac16941419c060e140e5804d05aa178c2c68c491c82379c2b88e4d0c421fc44508f870f3e10ec3ec8f85120219f408d80f703b237fc29881410dd9163616a858c8cf714742674385871a0e122b4c30f0409120610681d6870b388416a83851c0a389c2408e2a870b) (ReplayFast.packedGroup 6 0x3c6c07681cb1dbe073477a82a510863c5478e86e50412274417f86fc8d2f3a7473681cb1dbe073477a8d8902422524131813113a214b417e89b90bee3c520ccc0ed05aa072c76f81cd1dea2d1c23a8d891d3a39b40908697001a0b3c6e082ff025e252478b81990882251a2c2c1cb1dbe073477a820d0462161234bc1cb1dbe073477a82d5168e362423a8e9d1cda2f040768b3f118a08342c2c7631e290df65e08b9c82b716141be875081db39b425f8e6d148e03b407784ad05aa072c76f81cd1dea3c6c127847506e21a5c2c29005031600340ad4697895a072c16a893504c6258c34b89190d763c6a512c51f1ea1223e16080e6819717a40654851873a0e5c16941b3823206ca2a0c851111e15024ffc5e70c2d1ea61ce87a893d30e5418b48398b0a062a071c49701c5057e7cf8150820f041c671815f096a31622bcc2f914850af61748b5882bf057c63b830d198e0af462c81cd15f21f7c003803f0f310af60048c5918262be43ef885f07c2110467742ab857a00d20afc10719c60bc462c8af50fca1f640aec4b515f1041e0ae82d518b206fc0de81bb05e227fc3ed87e702be0aac25384a909a209a42a381070af231dc0898a1c8557057c2ab82aa8af30dd4221c3e703150aae0af8c5902ba0b544ff87db0fce0b240df81bb05e212ac268810718ee0f9c089816b03730dd466c415f98b2057416a89ff0fba1ffc0df81bd0376325c0b281510a6212ac25482ed04d228741ba8bbe82bb06f40dd82d1067e057464b8165029e1fec3ec815f067215e441c4165808601146098a031861057e62c815d02ca0bb40af416598b206fc0de81bb143a09a40afc4a7095a2be20aec2d11186340c0ae815f02ca058c221800682bf06fc0de81b9038206ec25584a9161209a428e89e9143a0aac61585a50afa036c2ee415d98b20b4462d815f18ee06fc0dd82f102ba12ac25484d1095a041c3f28a238fb22be20afc3e702be159c22188798316402441cc57f095118e626284a88acf069c08989970955110e0df81bd038206ec50e802113dd057e0df81bd0376001c0ad815f02ca287413484aa855706fc0de8a23144a1c245134261842a10045fa8b730c720fac1c088650ace3e140eb835f19a2017423d82ab088621e441c82608c732fd431c8b72972712ac2628b92976b0a0c5da4c2985160c4a612c5e9074e1792611c30d0411303e10b9034980f0b3c16881f503ee0c041848c1881bb037412384150079265e0b18fa892f7063c4b789770d8a25ea2ddc4ab0cf612a2279c4ab09e613c418b456f8ade16ea4c5c98b132a1a544cb4bef85c22f9e18182ce97c70ba42f581f093670c4437049b189f20c4408e46c393621b0c36389b297c30c3c3704bdd92f625cc3248974979b1a6434989a697971414281851f07e92f261618206978b059c5e1c39f05a5245e05d8917017d1a3624b868c977f15fc8024baf861a08125d4c1cb039a315a5d0c3c32009038e16280e2973f06cc0604b9d859e2d661ab82d08db31ec4109904d003d1b2e1ce82b907a9196e2f4823105d207d40f8800d1eda13ae5bf82d0864708c42f481f106463db21d3c65b16b10aa62f485a305521b642f283a71f4a189c3bb43a787360b4a154c5a30ea613442f48eff093e21fc47082a9074e1de436583b907420e6c3718b1719f613ac5cdc13702290aa6154865f8bd23f52154c5a30bd21264154877516121dc41dc8b9b0a06045409b82710cbe39925cdc51f0a42184c32f83f48a2b072c28a45bb8a3a16ea32cc6250cb12e662b9851d0b3217725cbca9b201610e2195c32b06621ada5cac3ed1de52e4e2cd85dc971b12642654b859dfa12fc7334b818a7e13a25bbc25b03b12b360e6804115992dd62f485e496e335dc1388ee096cf00fc1d94b6588d20eca285c4410a152d8e0208db496bf02042c14b5d80a63ae226dc403042600b2042c0550109012e02584da95ef003457b4a7b839a29ea047c04d011d2cf60e68b3c86c7124c1b145718c5215c25acc00b20390ec62f383b095d3179c5744a5d80a6297243bc05310ed115e313845696ab014c76144db89b6154c0474b4f808238825a6c4b51ac9136e047854b09b52d262b28d8e968b011470d4b43809a36ea1c7c03f071d2cd602685b09667314c47f819e965f11242194b2988c20fd258dc0451c2d2c660228e0c962f09142098618962b124c7e34b139dce203c6bb4b118926147c20d4b0f961e179c30248c58bd22312587c2710aca104c11d85a10c3214842814b0d8c522962585c245001607d250fc88510c6287a583c46307f12b4e23183f488a7014422946558caa2b4a581c4d5160622b21e6c86d079921a67fc886907d52c0e225907c95a73dac7b083eb15a607f2580ce730c3e39c257fc88510c612cc50f4a5d8c52297243bc62910ed120616a848095fb12d473b48d38802234a57dc6cf07f61b8c30c4af9837a06fc0794af783ea07dc116826495eb06ec0df810295df123c5774af38c322bbe161868a95db135424f4aeb88d222b2574c6f50d6919a6310866895cf18847854ae18c4e1a2a56fcf130c463c3256ec82520c12b6e3aa8712905f3e144174ad78b461dc22c5c4b50242162a56ac1cd1d312b4e1069032874f0e9c3bc4a81895a2a02551c6231545195633a8654915b12d44568434959f12d42318f83115b)) (q (ReplayFast.packedGroup 6 0x16b410681e50bca10b406f42dd8bf60b3c1688bc103220e541ea836d010e2f4c16f837114a216b40f78007041a10bc06fc4ab095212b428e865d099e3ff44eb898d1b1a3c84797902f1e59021e2fd82d117820644167839507aa0db45e982df06e229447f283550f0e11d42d683650332021c25584a905da2c2428e80df05ba03942e2849507ea141a06fc0c10186012432e80e6810f0b441258b5114a21f2416e80df001a013404342dd8396247c6f68e1b1a9e388c7128e210dca262c4a889e7133a258c49789a7064204843ab829f00be16dc16e462f824234ca2fdcbc103220b941ea830708d516b60c88bc1061e077c36e82d305ca0e6c1ea42df892e077c16f82e9193a129a018c0ed032200c424b830f03be0aec235454f872e081224bc701165a123e29384a685770c3c095403183222f04018830f03be1b74169836b07360f62092c44f0cad00c607681cb1dc206440cc8bc11dd200c416a8ee3024a050415d820d08d60c1c1ea837506ee0b9c51c8ee70dca25444ca896313ca18dc07585fb17a222a445842bb839605047718ee103222f042358207060e0f541bb82e71dce1b944ca89e50c6e18ec4ef89c1091e33e213dc30d08d504960e580ed1dc600c4770829d0776072c7748cb3195e06440cc8bc102560c341648e93024a081c142802705720adc7728af50cee26d44f189df1326260c492875d0dd60d645d44125853a072c6598caf039a0ad416182bb046635dc09286eb1472048449d894f127a09ec4a14125839a25444db899d13be2654092827b870619dc1ac883d04f511ae0c88bc105a62afc105445d97820f661ea812b84120ad4105404b84660a0c1034031839606445e082d1059e11d41ca8e9307b23b74018844b07ea0fe402588c310e23ae417683d502560a1410382c31ef904ae0e58ee515ea2db43268bdd05063242025c1cb07b23b74018844b07f20fd41678ee91dc23bac584804b1dca04ac3aa89e70dca27e433b8b6d13c5012e16781cb07b23b74018844b07f22c247748ee1009619cc33582851edd116e37289768097072c77582d10bc63b8c02583710885012e0e586b713963b9a018c1cb05a23ba477080310bc6012c313812a88871d2c4e386390e9d04ae0e58eeb08ea3a4c16782d1072a3ba40cc8ee515ea1d544f389a912aa1b9477386bb0d6e13141b88a3906a604840748d7708862592025c5e303963b8438f86250d6e3b8c7728ee70cee1b944e4868713bd00c60e583d91dba0b3c168839508ea3ba4770819117821794095804b118621c41ea845b00620a0c7728af5040e0b0c326846d08ba15143c4857d0e51116e0e58eb902563a4c5e080011c0606c40c7897312ee1b9477389f908b63b943e5867704ea2f244ba445b88b611ac2a786390bb9012e0e583d91dba11d47748ee10332072c775812b1d260b3c17882d1072a2f042298e0300963ae40d88353031e25cc4bb849708aa1b942688ee71726129a24bc1cb1d26125c3f4810a809704ac5e088570cfa012c22a853793ae112224bc7ff1fb2072c7018e93067e000462d836d1d7206c40c787a3126e25b44bb89690152053c29b83210dca017c07485ac87b3072c23a8e93059e0bc416883951dd23b8426e849715660f6437285e31dce10045828381087612b433e8a310d720dc41a94497839611d47498ee909ba0b3c17882d1067e06645e085df0896125c2f18b3f0c5e3b94028857108723bac2988755019e1c647e588e28c5f0b3c168839503222f041468b890ce619bc12582c30c5e12aa59fc44b03963a4c16782f105a20e5419f80011c06215c75c81b1031e224c49b896d0fd21ffc0a7868981d228e224bc1cb0bca125c701844f0c4e3b9224bc44b059e0b441ca847503222f04344828d17123f5424b867104962c242554497872a0b0c1b28ffd0b8a125c5cf468983963ba47708ee515ea3b8c7d286771dd61d544f1868905863d7a1ecc2cf05e2072c55986e51dce1aec25683d895eb1de43d285a30955064617f81908333066417f8313866a0b3a0ccca93026e2a4c099830d05a611d41b58313178208cc0cc83d49527148c29484a6862708241868fd304d2129a076c1cb039a3bd476f80ed05c20b94189822f001616144788bc1060e0c341ea81450ec70adc1034585801608bc17282e1178200d447887a9040d0c4e0e58edf01da39b417282e905c2073477a8bc11b120c4c74e812f02421614115823107aa1d8c1838a47944e290e1d2820a944f1b745f086978a420e122c2cd8903963b7c0768e6d06263a7409082e1025e0b9417481cd1dea2f042c28307061e0f543b185e9040e2ed454987a91c32003448d80c71b8116160e682091de90c4e0e68ef5061a08240e68ef5061a072c76f80ed05ca0b845e0822b07aa16e416981370732148c08e40ed83963b7c0e68ef5062608b4117847501d90c4e0e68ef506260bfc104431383963b7c0e68ef50626308c00580ed9d3a39b40768d89025e048449f431383963b7c07681cd1dea2cfc0fa8f1b0bd20b3c78a830f1e3a1bf437289a683330e5c18940ed81da072c76f81cd1dea39b434b822f1b1206642c28e9c8ec73c5478d8f1d0dfa1b944a8419983963b7c0e68ef50d2e08bc6c482311e2a083473681991e360b540a690351e391a5e0cc80ed039a3bd4265897f0ec6308c34b47638332) (q (ReplayFast.packedGroup 6 0xb942f780f9005e021c0c88ccd09ea3bcc27884e51cce0ba477e82d50dc61b4c0bb81b716a212a4256869f11ae236c7b587e107da299c1fd80291af905de01881cd03963b5477f8bef059e0b94666829d1cce17bc0cc8d7d024224e44aa893712820c6c110839302ed066601881cd03963b5407682cf05ca33345e0800b01ba032c2ee826513ae3be46dd844112e106460e680310396399c1bf834d07320e5c76180ef031e24dc4b7896b12ce048409182a1044605de61d82fa81df07340188ec303963b541678e6705ca383407781211afa280c6dd818302e6256407d895681df072c0e68939127a2504150831b044209e441d8828810f073401881cb1daa0b3c73382e517de17bc5e0823f048a07741ea8d7d06fe0e6c1a68399072e048436e8ec3127624f44aa89370c22183414f818f128a253c13c847f0c9620ec4638516806303b45e081910062021c11a80ef07aa0c1c23582ce81df072c043823102ee3b7411a827b1d2608ec6bb81910332163477484dd0362097416882cf0f0e28e4090894b126a24fc28e80ef129109760e5837705ce28e477381211296254c290851d12a21a4c4a441b18396021c11881771dba08d413d8e930b1a3ba426e823b1aee066451c81211296141c2cc85a3129a25540d881cb05a221c41b88eeb0e12254a0bbc087046a08c40c88bc104ba0f540bb8a3884bb0c1c20882d282ef072c0438231046a09ec749823b1aee0484305819103320d542c681b105a20b3c62d893f0f0e0dc41b682031d7224d44a9893b127a05cc0bb829f04ba20dc483825f0d22179c35b87450c1a18dc4a7425f83963b9c37f869512a106c60e5858d1dd20d546598caf032206641b5837706e60b9c235894312a624ec77386ff0406254449e86e9053e0e0c3d0884b106e211c12f87350689021e2f7819103322f040e58359010e32bc659848507aa0d5413d8e930b1a3ba429b860b040e06c4701828d1dca2bd42098a39024225543aa8eeb10e20dcc17386ff054d104e2f781cb1aee2dc42098a03016e00f2153c1cb039a24e449d895112aa0c9c153875d109e08820d8c5370412182c5e08359032212141ea858d0396021c13d8e930332024c0d882d505ce28e477386ff0c0a181c6bb81211272246c00b8d328363024c0e58e9317820f541688c5b0f0e3ae40d8818f126e25b434489568a6f021c0e58edd0a6e167410345378396021c5e08359032212141ea858d04f63a4c5c485ad0a6d1636187858d03bd09ee13d84748a6f072c7758e031dc603e43138a591dce1cd429b85f10aae3ae40d8818f12f114de3138bc1095612a416e8bdf0ade10c402686030a6d16b6438834b0c4a0ddc2aa872e8b3b09d45e08359032212141ea808703963b9410482f1061a0c3c7498ee915ea13742ce8eeb10e20d2c1bb85550e5916762ef8755019e277447488e310da286c1f6865307f619d430d86170bce2f7a242c12b010e072c10382831c060a1477282b705720acc1e18359032206645e082f1061a0c3c7498ee915ea12142f383211dc6263465689d70b5a3b742ce844f1aee2e1c58245ad8bce182c37f861b091a099c2ee448583963ba45e084850c2e185476e852b08261bfc6bb87f91dd61d544aa8989002624ca2cec4dd0396100c5d6886510d63dfc3f583df112612b475c854f8aae12a2242c4dd0c2e18541fd86e313210d6618383258a9e0b4a043c5e903222f041038209118a0e74187800d010e0f5417282d116fe07c2043c5e905720acc30b861517c614ac652403181da021c01840df8b3a12aa043c0870456037c159820681bf021c115876301bd0b7625584a90a3a168428340df810e08ac06f81f3176e00340f8908317c6064416f8bb505760b5416e8f271e7239dc6c984071a660484753830d02550b7616a829d077606643608af5040e0ae416e83fb20860c341648545090a25444ca89df130a26dc0f689e7037e0c943c18359070e2ea22a2cea51b9238846c88bb91ce912163728e6f1b1618bc74f42dd85ba12143728d8b1c3624846e1448593be26f44c281ed0bea362a217c9d9135e1b144ee40df810e08ac7af80de85bb372471089211b2107b64a8892f0026261206fc0870456081c06f8087078608ac5f1832105ba07b40c882df03320a1414182b7090a174c2a2898d1e423cb47388f2b1c3a10bc25f851d0a4a0fdc8468f0b1b1a101422783808a8b32fc224448581be021c1e1822b17c60c840c882df03322f0431584cf095216642ee842f131a248c246908d090a15144ef89e1124a1a4c6c845458a8a18dc4ca897d0d2617cc4cf454592a627944c385f30026362a242c98f139e18dc4e9442f9e423cb473884bf085b27444bf85f3139d037e04383c304562f8c19089d7040e0ae44c682dd03da021c1158be303220b7c0cc812b040e0c3418782b7006a037a190c74b0ea2151419042dd8bc6021c1158be30786064416f819917820b440ef847517a607bc002800d040e037c16e82b9131a1d2c3a88721064315f4254408783220b7c0cc8bc10b5a17ec16882cf08ea0e541ea837106da29445e98087040607c40f785e3000a003406f82dd131a2dec21a42dd93ae11242e285d3090a16bc0f2c5070c55037e6c68f211e5e3a847968c7d1ce1021e10382dd0bf60b3c1688bc103220e541ea836d010e2f4c16f837114a2) (ReplayFast.packedGroup 6 0x7340e580311daa3f941b883491e023b0c0c78ef90e6a25e200bc0ed002e01bc184810c80df03b400b8a93021e0eec1bf81cd006200a477b81cb1daa0b3c16982e9070a0d3c1cd83971dfa043409b8f0101f226c400580071dfe00ac372899d13ce165c3aa806f0126069450a828080df07347068099014a24bc4e4804d0339005e0188017005f16e456a4017876e07340e580311daa04cc07782d3069a399c00b802f1afa280c0058dbb00de02d2077c133076e073401880291dee072c76a80ed072a0c2c1688eff092e0ba47338efd002e00bc3728d7d140625440058dbb201e01be037818301dd04ce08781cd039600c476a8133072a0c2c168802b05d23bf2099c10f076e073401882d3069a399c00b802f1afa280c6dd818300de255a087c399178503be0e6803100523bdc0e58ed5178203ec07e895912c20c2c15e8b2d1dfe3bf43728962805f0eec1db81cd006200a477b81cb1daa03b4706802f01de0d3416882d305d20e74185839f1dfa3bfc24b802b0dca267404c80a5125e06744e440ef839a00c46dd8e0d01da3b0c7d4818317b100be01881cd03963b5400b8d7d001632fa015c1cd006200a477b80ed1dfe125c22d401787760edc0e6803100523bdc0e58ed501da00440908251127200bc48d8017128a00ac70680c71b7600345078ef906421a3c77e8953124a1cd433b8f011df60d3c3b682d10c4a342a015c939005e246c00b8945039a00c40148ef7043608741dd83b706fe331c0e58ed5199603b404980b500aa00345078ef906421a3c77e8953124a1cfc7d7802a816b0edc01880ed039a36ec0378879126901be01881cd02e205cc761834d009e2f12017c1cd006200a477b80110776072c76a806f1eaa039c139802e80df107c072802f929e12542fa8944805307340e580311daa03b401482d105c200bc05a800701de0914065810d03ba00d401d806f00a2143a086ca93026503be01881cd01de3bcc0178ad503963b5401482d105d23bf473382d50ffa35f2077c031005e2b540e681cb1daa00a416882e91dfa399c16982f105aa17a42f283a71afa048425f8d3314ce0fec3ed83f70fce2a3205acad5039a072c76a82e91dfa399c17082d50bd2002c00681e11afa04bc09089391a66005c1fd891b04e6185a017c031039a072c76a80ed00520b441748efd1cce02d40058d7d005e134427b81571de502d605a81cd039600c476a80ed00520b4417082e505a60c24666823f06220ba42f481f3057e03bc5ef861481df045c549862a816b07340e580311daa03b401482d105c20b941698309199a08fc73382d50bd22f04000818d021a044c0ee84ab094e35f429884ad005e001c0f9816104ca3b0c6dd8f8902e6057a017c0ed094e12b40e681cb00623b5401482d105c20b941698309199a08fc1748efd1cce0b5400681e71b7618ac2de85270a4a3bcc30d8403058a34cc6708926805307340e580311daa03b40148ad5016a134427b8ef301de0b3c17082e905ca3bf4733802f0732043c66681dd02ae35f2017c1cd0062072c76a80ed01de0b3c73382e1016a00bc1748bdf1dfa0b540148ad509ee3bcc26885e902ee091408a84bf023e03d43ed8f6b07da0fec30c4177839a00c40e58ed501da03bc16782e100522b5405a84e71735055e5d69039103503be01881cd00522b5407680b509ee3bcc268802f1dfe072c76a85e905e20b245858d7d08062eb4733886510d63dfc47383df10361b3c2568aa71df902d6018802915aa07340e58ed50bd203b404382cf161602d408b8a93060204da05ac1cd0062072c76a8bc100522b5407685e9010e301c733800d1b762c2c6be82cf094e12b425585730a620cfc000818d021a159c4cb8ec30672055c0b987fb126a3dfc1ef80150806247477980b507f1021e07684a7095a12ac298833f039a00c416a82c91cce04742cf899702c63b0c7d08dbb14060e645f981b2805f00c40148ad5039a072c76a85e901da2fbc0a689b109f21794172839909561c9c53f8ccc805307340e580311daa17a4076802909a212ac01785e501de021c36d40ef805e1bd437b80ed00521344315402f81da00a426884a7095607340e580311daa3bfc125817705c20ba416480ef0d8500a60e681cb00623b5407680290d8205dc17082e9059200bc25584a7049610bc077c5270dfd00be0e6803103963b540bb8e6705920b9417482e10d8203e42f485ef01da2f045ef802f033206c40908d7d03e209141ea837f069a0e641cb8ec312f603ba0f8c1cd03963b540eec00b019608fc15541b192822544362895483330e6c57a85a31faa1dd20bbc6c101f207340e580311daa17a41678395062e0f241e0832d03ea07c40a5c00d04dd00a60e681cb00623b542f480ed1dfe00a417882c9161635f40a584f51de606641f6886b0fd605dc0844199839a072c76a85e91616100c6be4191824225220a5c031039a072c76a85e900520b245858d7d1dfe2fbc07c814b0db61bdc7f0894b02ef0484733414b81da12ac01881cd03963b542f485e5010f189c0a14029839a072c0188ed50bd203b42f282cf05d20b9477e802909561c9c0a58f0113b61cd477c4029839a072c0188ed501da0b3c17285e91dfe17945f780f90bde00bc27880870322333401486dd0c2a1c8c3418776805300c40e680ed03963b5477f8bef059e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c7938f391e2212dc091812f1b260484265894882470fe4018802b01f6005c24c822f17ee132c5bd842c81df03bc01582f1002e048c24f887f10fa1f9c7bf8109023e0f4c846412381da12d400b40ef80620c3c17880ed002e03bc2c58d9081df03b400b84b7093e21fc3f381090242364c0b08d8a806300ac07d830d060e0bfc076801709322f0415282310bd20bf40978615092603bc57b8a5b04e6132c7e38f6d1ffe0a341bd8545096e00c44e8402b861e0c3417880ed002e12640e58ee91d2613640158ee102463b9c25b849f10fe1f9c08481211aee181428284cb1399048e0e5830f1dd2005c1868e9309b203b4348812310fe04ca091c1cb00563b841878ee9002e0c3474984d905e203b424c81cd0fce238408486cf0246146c09086f31aee23d4587823b03421414112898080570c3c0e58ee9002e0c3474984d905e203b40b0802b13f212d4457849f088221f46da8f7f009a067c5028d768057072c178830f1dd2005c1868e9309b2058477380ed005612d407680170396127c43f87e7021204846bb80091b6a22bc0bbc4411dc505860768017096e0bd2015c02b03960c34749830f1dd2005c26c84ad093e21f47bf84990dda0f7c76e83fb1f360fdc1fa85a10a0500ae18781cb1dd2005c1868e9309b203ec18382ff01da2f0435d82e707aa12d44e6849f04d221f44a48f7f02420f7c01589131aed03ee187830d05e203b400b81cb0dc603ec7748e9309b21b3c4748883026712d424f40fb861e0c1c17f8bc102660ba42f580fb046208ac38083d50a4e1af40afc37105a103ee5e08307026617ac1748af7141e2f8c07d905882670c3c17f86fd0dfe08c42f485d30a56185c07783230bc903be18382ff17820b9407740ed802e2f040e68a391cce03b417082e905ca04cc0af8307061a0c3c13f83d51ca2098c73b86ff045613642c2852b130226ec4a580191ac9057e0af81cd1cce058451c80ed05d2291c118832482c304cc51c80ed05d20b840e68e67137e1bf2099c1cd1cce04cc20880ed02660b240afca39039a399c5e080ed05ca0b841ec4133826639bc1698a3901da0ba473a82e505c20734733801717820c1c186830f07aa394473b822b09b21b944ec8269040e161415b81ed1ac904ce51c80ed05ca0b840e68e67178208c42f4861505a60c1c077c6cb07aa24b47ab40ed81de03b400b849902be39d4265873b026627420afc2cf01de39dc00b81cd1cce0c3472884d9060e03b451c8bc10bd6026457b84ad1b5622bc0a5c4411ce104ce0778e77039a399c0768a390dca39bc11885e905fa18541b1820681df07340ef8e6681db39dc37180ed039a399c51c80ef026608c411587010dfa149c168824f059e0e541b88c5c826728e400681cd1cce005c1048c2305e2394426c86cf11d2220c24f873b05a22f8c07dcb7f040d03be07681cd1cce28e41be86fd046217a40fa40ed839a399c51c808785fe01be11682088063274c34a89a48057072c11982351aee067c77040298256082c1d183d4802f07340188e67039a072c0188ed5002e0b84168802b1dfa0b3c1988bef1dfe00a477b86e500de279477c87351e020d445e689d1065e25444d380e912c615fc19c406f802e07340e580311daa0b841678331065e2fbc77f80291dee00ac77e86e512a2269c0ad896301d2399a015c1cd0062072c76a801705c20b3c19683c107920bac0a58be2802f073401880291dee072c76a80ed005601bc25680171dfa0ba41be84c305a20b3c0a6800b209635f45288407033e216c42e8f6b1f96021c2558f6509a22e52043c733067e07342ef85310e421c5c780401781de0b540e6803103963b54733806f095a00a477b802b010e3bfc5e888db0fc203d408f8861002e0b9466683df033e0fec099408781da0c4427c808705a503be348806f0056073401880291dee072c76a80ed059e05341788eff092e1b9407784ab01f615cc00584cf1afa149420389bc81f700ac0a680ed05a212ac12581cd006200a477b80fb07f610041fb8ef281f700c40e681cb1daa2f040158c071df2178c168806f095a005c0148ef707be216c44c85ff0bf2083433a867703de3bec1328b7f0cd903be0e6803100523bdc07684d109ee2b2c77988e908023042037c02b039a00c40148ef703963b5407684a7163a134427b84971de610041f688651efe0f7c04c8b848057005c0e681cb00623b540768ad500de0b3c16982d505d20b9477e8ccd1cce043425f815f0952129c4d6894916a203bc07d802a82bf00c40e68efd1cce12fc0148ef701da057c1fd852507be18ac42f80ef11522f4477f415f80622b540e680291dee072c76a8157026735f4005815e80df00c400b80ed062e01bc25584a9095a03ba037c1cd0062005c18b8e6703963b54076806f0dae129407784bf1dfa026617485eb0d7501be07684a7039a00c400b80991cce2b540148ef703963b545e08133057a18ac292806f05ca33340ab8d7d02bf08f401d41578242101c4a2406f80622b5404c81cd1cce04cc1688b5100dd04ce0e6803101da129c0148ef703963b540058d7d0242101c4a2841d0a4a30ba037c0ed039a00c40e58ed517820af477e855705a20734018813300de2eec706413381da0b4400b8c6106a503be0e6803100523bdc07684d109ea3bcc05ac4012075026608680ec80df) (ReplayFast.packedGroup 6 0x10ec076c001183d038605d8469052502be0e481c7006d00a603c85d70b92070c1e285db077a00a2038c0010f3901be0008f5c806301c4578402fa07a30142018d0c80530d6c1a940178a620cfc03c4013833e066c5e84001839a005c076802900020bc40098301065e0c0c1988ad500623bfc05784d90b1635f2009c02f01de00040e681cb00523b540768017093212d403780fb099604442f28013074e32942de80e0802700bc0768017093203ec265811100de073401484b501de3bfc0e58ed513a2042417280af000207340e580291daa35f40708309199a08fc4bf85bd0c2a04dc1628949002624aa088c0ed002e073401484b51dfe0004779803109aa09a44e6410981da005c24c80fb099600a40e68efd00de12d401780ef0002072c76a82d1161626941ca81110d2a00344e98dbb02b60dc40848999026e3b0c2e588c30e9903ee0378017039a00a401780ef0002072c76a849905d20b4458583951afa0c5c0918a51013203ec2be8403099216f47794123839a00a40e58ed505d200045e0801705a20d5c0068dbb161603b425a849915c61bec09184c90af615fc09784411df104be0768947134603a44ae4123839a072c0148ed505d200045e08357001a093c0848371107101be00b81cd005203b425a802f0002072c76a8bc11dee01bc17482d106ae002c6be840701f6412c5c18527137103ee0e681cb00523b5417480011782005c1688357001a03b424c8a51013215f41b884c9031614a4292895a80df07340148ef700de3bfa077c029039a3bfc0e58ed50bd617a477b806f8dfa01ba017c001039a072c0148ed501da005c24c831115aa00bc25a82d101f63bcc09185eb0bd2132c07083db0c8e1c0c08489d101de1e1a091c029039a00041888ad5005e03ec779801705a203b425a830b03963b5424c8111001635f409780e109963e6c55684c91dee17342118156822307340e580291daa2f040fb8c1903e903ee0768017096a07340e580291daa20343768d7d1dee03d62f48b0a805f00bc01481cd00020c2c0e58ed505ca333414e801701da0ba477e84b706222b543608499099627440708011047a25fc193821f034203bc47a8ef30dce1bb41ff86f081df07340e580291daa08f44bf800b00020c4461283db1dee191c2f98035058a273a070c02915aa03b40e68d7d025e0642017c01701da00a40e681cb1daa0ba477e84b705aa00041888ad50dc61a7c46d88611106089c2888ef2800303b400b84b5039a072c0148ed51ec6038400086e3005203b400b8499099626b44e682cf05aa00bc46d87e101ea047c07f811915a9038600086e3002e134424f887d112e0b3c017c1cd039600a476a82d505d21a7c77e4001839a072c0148ed501da005c24c8001005e3bf425b80e10dbe1b74268849f10fa3dfc169839b09960aa41ef89d1059e3bdc20385f705c20b946be897f047a3332070c029039a3bcc00b80ed005207340178efd096e00040e58ed50dbe134424f887f10fa3dac7bf83ed07f6232440d8ef71afa17a41228618805f07340e580291ec63b52015c39b06a500060e681cb00523b547b1800101da005c0e68029096a3bfc0e58ed50932132c03789ad13a23bdc36286c713aa273429182a90ef500060e680291dfe000401880af1afa00ac01740af839a00a40e58ed5001602bc0378ef70bd22c5a057c1cd039600a476a82e906f901be0768017039a00a425a849901de3bf2018c0ed002e073401484b51dfe072c76a8ef309aa127c43f8f6b175a0fb46be83fb0802002c77b8245007500060768017039a00a425a8eff03963b545e080011de6135424f887f1ed62eb41f68d7d07f610040058ef70bd22c2c12280cb05c20b9401e82650975000600b81cd005203b425a8eff03963b540008ad509b2127c43e8f7f07be0fec0158d7d001600ec120823d199a0b94167402b839a00a40768017096a3bfc26c849f10fa3dfc1ef83fb03963b540ab81211dee00c44a54001802e073401480ed096a3bfc0e58ed50232045426884fb031a127c43f887d0f8e20c47bf83df07f600ac6be819f00023bdc018c2a9036100ae0e681cb00523b540058007006e2d540578139036900060768017096a0f7c1fd81cd039600a476a80010bbe067c00a8ef70bd2184c30c83f50cea0b0c121844b199a02a47f28a611e021d543284029978200ac7d18029005605ec69380fa805300ac0768017006201bc07080fb096a00ac47882e5005601bc5e08111005200ac81588be82232744015806f025e2524091811114861b72091c02b00de0b9422e4111805626b408886c514862752088c0ed1d4e04846c9410981da25244d280e912bd038607080fb80560b3a070c02b17820b94070823104561bf45138a4307a90386015820880632e3400b402b81da005c24c830d061e03ec0708ea7005600c47528e9f096e03be37284cb13a100ae187830d01c23a9c01580fb002e1264174809914a215f426481110a4a0bf41fb8e9f1d36100426a89ba81c300ac07d830f061a0c1c17f82f101da005c24c8bc101de0ba45a385eb01322bdc528812f095a15f4070849f10fe1f9c08481210cb6362c26481110dda14941fb8d8681c303b400b8bc109a2136426b8f111b26372c1fc8ad11f36048423680e11766388a077c30f061a0bfc0768017093200c407784d109b2)) (q (ReplayFast.packedGroup 6 0x582014c62102c1005e1a4819b1002005a000c06100be0d24000818f00520f3c1e2805504dd00060008a5d193101860008a5d193201840288c3280c3017c02180010c5207240e183cf077a071c18e84350896018461c82b102aa3424001886f07d60fec20184011806348401e85c7017501861c2834900c2135c66e4061800218a421b853100be010c1ad405f982a07240e283c5079e02340268078805300a40304017831e053c00b8382805307240e181c5005229ac02f89fc805307240e181c500ca018c4f74001800209ac09c81c9038a0f141de8c1506a60234014804d00620b4412a805719620b54113426b800207240e283c5079e32640298807182901e6018826a80030d240e181c500020d540298ce502d214c402b80790c4e10d423083a719b901e66828cf700eb188c10d4059a086082a000c07905620164225807500ae00041a483c5077a0d4c66e82d3026e0c3c18d415580a234fa000c07900023264021819d0ffe01d42988155064e2ef202cc05100b10c9e140882500f20c9c63780510392070c05d4327878a0ef4178867880f332640008349078a0ef41a98c3300f214c4091414189b20d6a030c1c90386071456c8a5f00c227da03ac3c5077a01e403a835280030cfc1938355067e01e4000804d00ae14c41a483cb078a0f3c1de805119323054619838302e63172000c33f038a0b440e483cf02820cfc0e181c502ce0f246648c99067e0c9c169830f00f20b4416a80570a620d241e583c5079e0ef462e8c1502e600041588c330707063c613819c800300042eb85c90a0e129c256838287930cfc1e482d1039207141e78141811a00c40a043c9867e070c0e2816705a60bc419f807900ae06743ff81f90392070c1e783bd07920a4c05d8c1518662b3467b43c9867e01e402b853106920f2c1e283cf077a189c21a84691932317460a8c3302e6063c0a8432780f217240e181c50ba20c9c2ae43a789ae0d6a1c2c2b1186502be0048385015d0e8e1fd80ec873f22040cc439d9fb206721aac1c3038a0d521c9c00310c50e1607d867e8063003401843678d2a295a1aac55700a605a21a4c00118f10ce6020844101d90c8e30f88688613084c40e81fe819b01542eb85db01990bd6022853f06b50a4625a8f9084fb088c43740e18426075a057c1c9038a0024044407583860714191402d896a292a000c5cf01c2000403c85d70b92070c1e285d1077a071c1848117022a0bc41648075000a00fc029804d06a618a419c8431015e0d240168a59099e2904254877908c213fa016c079077a0f141a98629086213441e7829104fa00b4619427d8bae176c1f88420805b332422582f508c200b413e81ff104a21b41f78cdc85eb0f3c1e582490392071c17a8bfb04fa2c845008015145d0d261e583c5079e2dd41289006815f000403c83bd078a01d402983530c520ce421881c3038e001408b85d70392176c057803507e2182420c402d805a2ffa19cc075009a27b203ac00100f2070c0e3811706120ef42e785d70b9207141e28169000e0d4c314843708720ce423084ff00ea12a213ec213042e32ea03ac5d70bb617442678b25144a0d24017827d00e90ce60008079077a0f140e181c502d20d4c3148437087610e400381c7022e134418480e10b92176c2e884710ef211f41f88449148201540048a5900ea339419c88ae81c307240e183cf077a014405d80bd08d2173c14940018392070c1e783bd0b9e03846198367070a0d5423e85550aae0ef41e2835305a60bc466e8057000200b60e481c3038e01c41928137104a3d640ff80a5013a2fec00c89ea80030e141aa836708fa15542ab83bd078a0d4c16982f119ba015c0168009182a07240e3800117160c921c2c5cf19910d560e181c706a90e0e7c487d903410dfe038882486cf071c0e1836685eb0bd467b437d8a620d6a1b3c11709a20d9a1b9cf9503210d9e02b853106b633921b1c07111210d867b5815a86af175c2ed83e306ad00c60e481c50cfe00c4044435b865e128a1accf9d0ffe06721abc41b0f9d038602880e101790d56268811686930f2c0e483cf038e28321a2c21303f90ce625a8beb080e318a197c00311090c9e0298166805b07240e38035006e08341fd802c864b000c22243098386071c1844323809e05a218dc4dd19fd0c26188811486032b2c17dc8e703210be61f5800310dd0bd61e583c5079e0ef413b8ccc85d701c440c42ab897e01ba000c0010af10aa600082f8854f00042df42a18002419214ec00111f10a6e0008aa285030004455427b800229d213cc001144109ce0008abc81a70004069426980022a92131c0011119097e000890284bb000451f42538002094a121c0010ec109060008758844f00047bc42258002417a111c001164d088600089f0843f000439b41e9800207a203ec00100f908760009086843700043cf41f180023e620f6c001145507ae000836683cf000445341dd80020d820e6c001179d072e000829a836b00040f541b380021e5a0d8c001178d06960008790834300043c6419d80023e020cdc0010f3106660008826832300047c34187800222820bdc0011ed1058600085e082b7000445140038002000a0abc0010f2904de0008f72826700040c3412f889e0fba091c00109d1044620180ec821300045c040fb879e0f14018826e81df) (q (ReplayFast.packedGroup 6 0x22fc00d8cc70f6e0c242c58cae8b0707040dd85828b2f06f40e081bb0c4e33d4677844f088216ba193c18502ba338c0e081bb0aae014c25584d1064e189c67a844f0b2d167621d80690f860f820c2c15d19c606142018bf90a9e041c0ae8ce3192e12a41698531067e16720c2c5a5012601540ae8ce3037a06ec2cd84a91f52150c0c28a688b5f01a43e280a88b5b147c25345a58b4a0fec0df81c117f2006c3d9885b0a8a33ba2d2c10702ba338c25482d30b3614c419f8c970b3b0d6462c459b82ba153c671436f944606820c5c42f16960dbc0c5459781523f6c1f74595837e070420185950035057662c84b502ba1f7c42f83e1033600fc21d815d0fb221f43f184b50332128430e8531086d164e3d887e48b1720941788c5319d217a441282f11f2633d467781610c423f5468143a585162d841d0820a870710041ec432388020c762278322857710047cb4251862e08ac075424b87760c1c1284027810e0e941c180270cce0a14075842106960db415d830f0496080c3ba81ef0b82170c002831c8577021c1c18027050a10841674027874a021c013877715621dcc2e1830f0ebe26fc7b18702804f0e0c0a18027074a162c391871d056a0aec1048d1b0a6e10e400281ee8b0b10041924383874a0e0c16882e505d20b4c18787730b0a3e921c1c3a5010e0a1407582e505a10b360208382804f0e9404382b301d60dec0d18b7f004e4164166830f04061e943b98cb90bc61cba2c5c34b01d6021c14945858bc61c1a2c1c89b0349016e1fc86e10b4e0e6c332805a8af3188c0b04265809a0992295c52b0dfd15c637a8a9d0afa1ada0fac04d039103ee1ca81f703ea0cb407d432f865e127a294c28304090c4e08685290c8e0c4a2b7c6210322240433445678952129c2a184e501d915762d28a4882df05bc0b4836f0b0515162208c928a6f0b2468b409d813a07f21a0c7690c4a0d0468086851fd1137e20284df17450e660b4839902d9146e2688517a02a0f7a27dc18d02d113de21d8a5c89d321b443083eb07a20f7223fc55708fe12aa264c4f7019912ee44b818688ff178c2ab805308fd027604e801c819b03342554485895611fe19384a888fb010c443819a88e71da4312866c88db169c2388051086d11ae1a7873107420b4a1dbc3b707860a5a22ec3a50ee900060008f6288b7164c23987aa888b080c30b4399873206da125c30f049510be527900e885b15ec24680ec88573b74785825b1b7d10a67848f0b0cee3c32212c2771c49108e105812b1a4e0b4c210c36b072e03aa20fc30d020910661b08f968827418c0c843f18a56121c07643d986c20faa1ebc4030db10f561118e2287a72e9c77784bf1cc10f3e4d0873b1e350f2e1e588ed10110f2e4768e7e87930ef475c43c582e639e21decdb304b63b2a1c1c1730705045e0d38116875f167c2d284aa874f3d647e2810a8747188c3c940958cee02540ad4237846608dc07543858c4a242a1b2c62908a50d5e2438493068109ce10b902e812309cc76e8ee30bc6024421d84411b6a013421a844b138a0d5c76f84b3140a1fda1abc2731dba3b8c2f18091087611046da804d086a112c29889c50aaa3bac31087350052061c0c8886d112e2404334833f05a20b5435084ad07ae424425342739dc6178c048843b088236d4026843508a611847018ee50c3e09cc76f85571d720af6022821a84e7024477185e3087611046da804d086a1184772861f0a6209cc4e2400180020af21aac0010f510d2600086ca864f00042b7431d80022e5a18dc00117310ac60008af684f70004503426f800216ba135c00108d909960008a3c811f000404741c9800215c20e3c001085107160008b34838700042d841a38002099209dc00106c904160008fa281f7000460c40278002009a076c0010bb903ae00083d4812302440768eea8123271477187350a6203ec76f80911dba03447748ee30c42178c0c38191116e240431e87130cea1d4c3aa906f1dc9024607d8edf1dc61884075816110da21841f084ad012103ee4e28ee30c4209ca076c531138a15543278ede81d7112c77189c50bc6188439a8187032222dc480863d0e2619d43a986490cd63b92048c091094d034627a84ab09ea033600083f90b362b441d740af86220b4a032c05101a1018e02781ab2061015e1f080319efe061a017cd1b0e5100561b087408003005402980010876070c0e2816900ae109401780af01da0fec0d1402f93da000200bc3a307e9005603180010876176c2e88449009a02bc03784ad002a31545f882ab096a09ec6538c9f038e328200ac001005e0ac4031843b01da0fec0d287e7033a3f640378349002e00c4610818f07ea01942258015015100c61fd8349024201940c7803080cb0fec1a48d2b020900c625682b1000204ec254842507e9005e000843b00c6176c2e88449009a02bc01782b100de12b40d287e706922fac5f484b5031e005c60180eb020a1344253402f80c6000407d843b0bb617442248055009a02bc33f8031019a00bc032835700de2fac25684b5097e300c0e38c0a80cb000421d8c5f17fe32dc032806f095a12d468481c7895210ac52c40cb8016032a03cc40101d9018e64c8045186600fc03180af000203ec33f82b110050196000843b069204841ab87f51a31018e0218c1480c310ec037405f8c3e) (ReplayFast.packedGroup 6 0x3734142862116c2061c34986d51b7d02560df80950212012c18386651b9a0d640df82f1061e080c04a82d1067e04245c482859b9636b46e3829b050a06ca084c095037e0b4419f830f05e20d6408488c31b9636b46d28db3024609a4142c53109a213641914109867e0c3c17f82f106b20a1409d8db31b5a36946e6812304d2042429884d1064712ac6e0428584ea0a146e38dcb1b4a37340e5829b0896113c26883f91b7d025613a8dc5028a06fc18783070bc60b241918a770bce0b8c35782851a2e370c6e58dc71b9a1d5404a4323837e0c1c13a8dc50d86179c17182850506370c6df8da50646371a362c40108311b0e16a81451b9236d443d8dc48d3f168405e44eb896609e20a2c1bf05fe0d644658bf7045e002c34f84eb05ca0d540a244eb89d62f4a2c7c58f168116560c381991f0a3ef42ca42a386220a8a35cc4b309b20cba354c86d10c2146c1f6450f9eb2112c287469f97ee08bc01a450f84ea20d2151ccb5054629e226fc26109bd02c610a82f710b100ee1718664806b001401d803501620adc287432186420ddc438436f800a0d444618a5d0ab60dbc0b6469789a221ca34ac4d502c2220c8144529846614a2349cb091a0e0fe20dcc4a905a206e40b6468f88fe2a62346c4d5096e0cba344c05303911a1e26a882a8d0b135c085467f8efe1e0434d42eb85d62f9233ec5e30cf312d450f46499f7a22042ca4605a0fe07fa24bc4a7059e1ae419886d7092d0e9e0a683110c090d8e012849501cd0cce392802a865b0cb419982ce84930cb412440a5895a2e92051c3bb0c91028611b8206813f027c1d3810b16d61fac051819a813f027c43783ef014a02841b1409f9f7a2c8c04f8f588cd3178c68a42fb8dca0bec36646058ed23f5c7ea86050db9199e2278b1e8ccb21c416782ff01d5195e20082f88ca7119c076464f848e03aa326c045068519261608916812b187c04a46398a62019231bc61915de184a317caf30c2518462a180ec85571b8c30d413f8dea2a5436f83a1027d094e77a8a711e2e386459481c50386014c1fd8dc11d8e110412940978d6e1af4293904a803b3b7c2f185e91e2a114c70c8611055600fc0208dc1140a362410b840707ba216c3d98f61003a025c3a146119e2e1104306c07f1b810aae48c82ab1cd9092615a8203049103ee16880fb059d026e37a85e701361864304c4930835181e10c81d68c0b1aa434b46038bce2ab2128c32d04a1116e3be845a80c7171403145ff861e289a2fdc5e7155117de3118ada84970ee412542df810e0b7a2fac99f1389078e24681e28ae3179c2b845f380162a2a237c46f07e90dd61b88374885b1494216415d82ba338a00dc01b19b517c637a85e70d6a0ddc54e45e18dbe168c36e446b88d62ad201bcbbb000e00dc02690488bbf096c5f2437386e6128a2eec25b1c39176e2d085a30cd5122624486728baf1da465445d184b63caa2e7c51f092a03b21e1c4b5054d0b16162868c85270f0c14944e189c21eea2e4c5a3150d171e22786230b7f0d841f740c995d2233c06445bd89ea0fca2dccc1102c1050e18880af09f2050c370442383be0c3c211405b862202bc02d85e485c70b8c17380ea88bf18a42aa843087e313d422f83f107ed16de02881c28b63218444185108b5f187c0f686770f1d169619a8fd2879b100412083cd02c1167607581a3047a07ba2cdc2e317cd074e2fa81d287b310141ec44658b8a189c232459790c6220442d8f610b2b07fc2c7d07f03ad162e2008c0c8b07206c8128bb08ae70c3421145178aae014c219845f08aa12a425583990a3a15fc07644bb817a1c3c05f44a59ca6396426a8e5485170a2c339446588ca340223ec36102b110463be83910b1e21521cec213042a362a0f1c02503c50dd639089c686df0dd45af4359861a06fa193c62908610c6e2008c00862710041484309842a2162161c6f50bc6032430c82c3049107ae13b81ea838310c418d83f8837f108c16741bd80a615342e285c1165d06ee2a685c50b8212ac2d08b2e83133d8c8258098830b1b7c36e839b156105461b58411025605420b2c44104b623ec1f0416380a207220a9c4bb17a1022e021835881130224638808a82a3349c075410780be113c60e40a98dbe1aa416740a78802146c5eb40698cee194200dc15d19c601a45fc8327037e0704201801b0f66216c28b4069814e112c034803f02ba338c0b28c97061210cc21d84a9095a0f8443187e315f23162053c10702ba338c0df81bd0376316416782d305aa0cfc07887db0fba3dac3ff83ef09a2129c25585310ae630d40a98c9702c604741898a1c80d301a460981bf038206ec0a88cf50c4e029c5fc840300361ed47ec8185089611a40548c30830b06fc0e0840300361ecc42d804d198a10d20a8c1bf0382029c5fc840300361edc02f8cee814f01a43528c1280d306f40e081bb014e30c40c484d1030a325c0cd81a1026e20043de844b02a201a4298843b00a210ca193c4d10b2906160c2859a861305742ab8ce28313057467184a7030b12b41b78c58814f029c2c1844b0b2e0614256815d19c606f40e084a50b3a10c2053c1c10376024c0c28327192e160c225839d014e09d42278cf500aa057467181bd18c23ea418482cf05a60dac01581890ce2038c4f74309837e07040dd82f1020e11f45fc8c770806)))) (q (q (ReplayFast.packedGroup 6 0x10223c3d00300791e0e30f82428eff2c6c784877d842a181603885b5104a18123bdcf0d08d222b473547799406361c1098f0b1e1219c620381dc86670ccc338477784b619dc30f85908edf0114532464d808a09aa2bdc04500dd15ae0218dbe88c3011413143438ad60d0c2308f0706ca15ec0268a051c323624326821315b915ee3148a59027215ea3b1c61f17b515ee78d8dc1134215ea230c62908c20d0a047ca3118c21554314808e868715ac3b18f0706ca386402282770ede01345028777210a0d0c4124777808a36643bac2130ee70dfc830476f84ee3c548428825055237023b1c6450ec61db663084ef0aaa0404518862908d61f341904763839200fc0b18e1714ca3c222b5c56b0ebf3c1c0368f188ad718a43af846194b215546308a310ec601b4047c08f020215ac2be872f08c21ca23b1c1631c2e07d451884ad1e1609746df475f8ebe01b478c836500da15542648c610202134470f8f351d461d8617b82688ebf1d7c78381f51b7e1d8414088188ec308540be8f0a8ebf3c240368f22890311d42408bae8ebb19d4155475b84ee21023acc4d70b8d1d5e37f8ca5066e0b3a3a9c28318111d3619f889d05a11d2e201847c8e8b23cc0ad4741861a198a39fc4d10e6f0bc414d46738aea05820fecf611ed61da431281ff03fa0bc413a8fd7122a19ca38ec03f043513f630e821a877f0614169413d842a1c7202dc31109fa04f41df805a8e6302bc18881848e5b04fc255468185e21a02054c4fd062202a402d472785aa053232ac8310ca90d6e26a835a8e470b3c169836b06a60ee4177471f8e3e025a307c2d50c1d1c863998a808497092c1fb471d8b2e31ca38bc2f70f351c3e10a879a8e133b2c767888b1cb91c1e109879a8e07101420c45db8bb6033a01dcfeb00751c0616882cf012e1bf619f87330e291bce103820904ea0bc40e58b9105351bc626a8bac8ddb0b8c16846eb96de3e5a374c03f1645177e26a840516de2f521cfc39f0bbd1b9e0058000881f103c30146db8882015a36cc40304011b56109815b030e3d847c286d383fe1b4683f80e08d9700c440d46c789ba05645b48ac28d873f0c16746af8462185458882fc8d273fd440981d68d0305840ad886d1ec20fb44f981fe8cdf1054340861a86c30d845d6466b9fca03aa135c37f1f25092e13583f482bf0ba42f58f63012e092c186815f04a10c7613b831c8ca7130c2b340b5895a02d2327c43715362a122afc1ff0802157a04fc2f7013d18b65738f128b5b3acc2028eaa84d7138c135440d881a03b2098ca930261159e2b3854d09510a4e1cb829306a502260268088832b0dc40ca445988b2194a1d0c3a11f4a325228bc0530aae10cc7b28516858314942d640e78582124403b802301cd184616985b71fbd0fc61f887ac8bf301440e280ed0b87275c219408f8b8217142e185990b42023c1e5451788c6145a216c42d07e9173e02884bb0b9e0fd22c9cac30b2631d22edc8e90fda2b0a2b5cd150b9230f22a5c8970d35118600b8460890701b4783446189ea1722218c5990b4210c203dc4d905b612dc03d8bec824f049c0c3437d80be113c836432380a6152c21c425388820f720e1c8ad1ccd03be6a780411a8d01b60e1846100da005c2b586270932120c1fa83fb007e094c07784308387014c0e1425389a20df200ece1904463b1a00bc323002e189c2f281cf003a094a191c06d0386014c00b856b08c20fd41fd804d0c4e176c33a866b06462c243b782d30b6e0d4a2edc49d1dbe3c5c6e0854908bb110422e45b785a60dac167454984b6370224ecf170c423c7a22ec7d507b90d5e3a18ac909190cb647f8cd2864701b423086270cde19ac191845c802f005c23083f907ea138c19681c4802f11843138a19086200fc21d8016865b171403684610c4e124c337866b07f213d422e41c58a9a18420e0c2f71176208c368406d88c216dc0e283f5038615ac1fd803f03820cb41ab806d1bb60ce46d5406d8c4e3f241fd8877093a12d476f8dc11d8e110412d817300d912763138fc909a20fec43b83df10be3e5424e4357865a11841fa856b09a20fec73882911e2d0cb60e2846114620cb422f41c18c4e118443b81c50ad60d5c0e08a3107ea147c65183cb0a9210c421d85db1f4917b601883dc8bb70fd426883fb0bd20f7442f8f95079e127624f857b1b810f2e07684490b3210c21abc46107ea15ac28f835714623f8c22f435788c20fd47d285db0eb6073c2b584d10c4e0d5c1fa83fb093a0f2c1e788ae80db01b41ee449d9e3a0f7442f8f95121e236474543cb87ba216c48c8f1511c2226437290770bf21d4c33a866a86af11841fa856b0a3e13441fd81c50c4e10ec21885310aa21524076849306ae19ac3a983cb1b8637142f68dcf093a37422f6c5ed1416374a2f6c49d1b910f2e22083ca893b41dc37288df11ce22540c8862d0bf10f2e1e583df10b6217c4708f95093a3d2479f90771e95176e2f68fa48af73c5c76f8ec7149639b2246c2170bf90cc66d285dd1c050cb61fa848d06590706230862719460704196c57b08910c8e23086270bb60fe2115c22b045a03aa119c27f066214ac1fb4109842a1652050c32d0c9d025604a8207046606fc18380a118a2051418783590bda0b8c1688871067e04246e1428589ba07a2084c207041a0bc46e285e31b6a) (ReplayFast.packedGroup 6 0xb42f786291b6a0a742f28aff0be9039601b836501c900de0168e0302ee07f40168629008a013401b86a51aed05de0168e03008a00b476e806d1dca098c77140799b6a3b840bb807883fb00b476f81fd1c0508a61fd82aa83fb36d472f84b504ba3b8a0e3c02d1dbd03960168edc80df280c6c44009809a001c0048d88806f100c08883d119a100b601b806f005a01341a186a503ea3622044c86717420392037c037005a01bc04481fd009a18a425a80c51406071c40686ef1b15071e501804d04520d0c6c583d51ae102260378037005a071c044880d140618a452c8d9111163632044c04d0111071e03781fd006e01340168629018a280c0268629045229640268343038e35c2114c3431b2507f60378037009a00b4044ca0306863592037c037009a00b43148229011207f426b84b50dde2d1409b83d100dd07f631484d7009a0d3c4154089845218a4016803708be0b1c0268629096a0e9c044846d0c52011419b81a509a207f47eb821506223a7a044c08908db37b470d83d58e4e12f2044c04d07c618a409c8045044615ec431843b07be046c21a84010aa211c4245808900121d9a1d3c3d5143d0b1e1148629005a00dc22f846d0a760e9c72842298c5200b401b82c709ae08a42f28a59009a12d40428337808a15ec1e88136845318a401b85e514b2128411442c7806e00b416386290bca296401b83371d4a12860268aff0446021219bc62914b200dc0e3c629029a02bc188834b05de0cdc2f086dd0dbe1c9427681c702350b1e163862908be0f5402686290cf10b1e314804d069e0b1a236c04d068628146b6445f809a1a1c062834f8446376a1a0c61f1b8d02b60aa8469068100de01b80ad069e01440e48dc0869f02b401686291b5612d41a78dc3073b085425e907f0abd0d3e25a8a591b9214646e240c5896a2c0a056c03702c602b406243438c520c9e109840309d2206441286d2818b010c0ce87bf1cda3c5c02184410a923dda056c037064e031402180ac818b0c9c0218b2310c603143be8e6e864f0c9c02880431646010c314860515fe084c52c8d90864f010c5918863064e03160b9804303361f7c0ce87bf0c0a12d410683df1f1203cc1fd81d100cf047c03380c500790c9e0288629058f2bfc114ca591ce907ae22781ea8157168c5204037806e02ac2b580ad873a1812055c56b006e00b405580ac844f369c2208e368253318451884d1095a131a056c0b7164601c40d2886f104a1ecc70c8d89013b084c4058403013902ae01b802d04da18a452c856b00e2206430282130156311c2ee8d42815718a405685e514b215ac59188850c0a084c1068d910966236448484d101561da44d98d70815715ac0fc82951aca02ac0948d48815b18a42b58b23110a18141098a59015a35b46b584b315d902b625a8aed1b2500de05680370ad600b411380b71c323c5410a856b034a1dbc0fe8f18844f00b405b8f1d1e2a08542008b23034a22d411440ad806e00b43148a590ad602dc6e08f1b1e2e1104056806e816f155425484ad0956134409b80b700dd038e6308a3109a212b409b857b016f112c21d845e815b12b425f8a311cd900e6256825e806f00dc2b58605042a1de201bc02d0ad6181410a820d00e2209459183e30c5202b401b80390662089c16a82cf10e20bc4185830301d63d6470f8683106500e67d2862914b2218c44282c70ed20d0c57f84b3053200142bd84a107f600e421d853101c60c9c05b866c868727d46e4873b04b90b1e43188850ad601c446d86291e662bfc2598299000a15ec25083fb087614c401c8343064e1b8c245869b08da1c6a01bc0ad005a15ac302820d1646218c4378629058e2c941a78005006e1d5c1a183fb1f2e0a6479c4343868600e21a7caff0d0e3ce2163cb2310de18a479a84d51f2e40b41ad882b07f6112c2988005064e00e424884490b82160423540ad84da00b42b58605041a2c8c44281f90c52191414a80ad14b23e9405583311c42089c48482d5029a37b2055c1a50f8e2c8c437844f0c9a09dc1f782f10156134416985b70dbe03141a786010df20b1c07540ad8ad601c4056852f80be3872056c1a50f8e2c8c4378b3d089e193413b83ef205a02b417884d1031a04747534037882e174c0028037007214bc1a1c0e30c350bae0228772805b0d0c01685650d4a0e741b2806d05d6387c70d8d4f080e077470e42eb808a17443b380031b1e218c1758cd31e5618cc10d4343868600b42b283650c521a9452c804d00da19fc02280851f4919fe0018aff0ee91746022876f0ecd15961a1802d06ca15ac2b2819b1f2a000c03686290ef61dd452c8767073a174433f47759b2238843ba8f328ef7218c2884565868600b42b283650ad61df22b2c5650ef3370c79088d504bd15962b2862914b20d942b5819b1f2a134439d849e8ecf362c70d87751e45174610a876f00e2371c2e890668cff15ac0388819066207522b5c043008a369229dce6f1ce61dbc6ed453584be3c8221fc61f033100b621f83430a6a00b431480510ef21dea016c3431b7e3c2c0168e6a8a6b1dfc21fc343087e01343148a590bde3e9429a8a031e1e3c2c6c383690ece1b5229ac04d163628240018afe887f0d0c21585ef1f4a28242b582eb1b7e12cc14e888510c6237446c84a107c20a6433f853b0a6a10fc220850d1a22)) (q (ReplayFast.packedGroup 6 0x1d5417b81210e6a3f2c3f38103028e1c52135c08f029e1a942b580751c49053e0228017029e02962f480a4829f053c022808f00ea3aa20a7c271029e09ac32682f705d63c9c10b8d9284d7023c2ea414f84e2023c00b86a5001600040a78623027209ac17882cf0b6e0b4c16a82e106a604341dd88ef041a10b477b8eff1dfa1464733426b8746188c77b8eff0a763bf20a7c045033a1ffc0a7833f05a60bc41358f00829f063c022814f078a3732138c06d002e1db406681bf01a201fc2b584d105e205141388309091a37ea184c06d036109c603680cd01a21db40df82f109a20fc424541c1808236ca047c1c100da126404741c18c523f2400b4101810e1542052c4fd0bc9005e00b80a501a2388a052c0171c06005c08080a5084e01b470f86230daa37f46a786a50ad6086a052c0170149040600b80a500da387c70680cd0e7e06fa052c06d0eda389200bc017038202942ab81011dd1029600b80a503823ba4080802d0a863ba475c84f5069e088c2c541c187c601b407e8017014a070413884c91d2509c601686c101be07f4058c6230161070600b80a5005a3baa07ecfa9021e15742ab8f65036d02c617b80f903f209dc3aa8f93038220842688fcb0956129c2988719067e0b442d28295146e03f457240a5802e17442638edb00da3b642bc886101623adc2ab8517014a12a2058c017098e174476d806d0b463b6200bc0b1084e005c20584c906120dfc753806d1d523a8c311827703961b5422582711ae10dfe036837f1da23cd42308f2e86ff0bdc03683e308aa169c1b780450ec20dfc268821316911156769864d1e6d0c26058842709920c2474c840b0992005c06684d11d4e06fc178806d09110c2600b845508fe0c22205c01709ea04042538543069e16f4820840a88ff108c1f88ed088ab005c03684551582298c7614455802e11fa18bc455191902c605883170a8e155c0298101090a18742bf454780da034479a8f270ede3b4218bc0b10ba2131c184855702023bfa184ceff1d8613d408082230a86218c1a785468163131c2e880b10612155c28b8053095210ec24284ad0c3a1fc2184c4c70ba20c5c184806d1f5217847918e9f07460bc47dc45e180da08542ca862309923a8a18bc4c91d310c262648ea881bf2b5c06f8770816303e4360806d016217542d382f71e460c2410a83168bbb155c02984848bab01b4560819904463b0c2ab8517095210ec256805681631b0407c8f291e020854058831785aa0b3c1688395062e0f041a9855700a6121430e85948ba3131c21183590ba217541f88ea68bab109c76845d1837e0bc406684d106b201b4244842708ff0fc40df82f1019a13441f1847f05360dba23fc4271da510b613b86230fad109e23f85170aae03342f284a909de109c216440b881607122e4c623100914ae29586148b4f0bdc1d145a38c460af20b5c2d3185605aa195cf6305d217ac1688395062e0f04221832a8b1f00c41ef458b90c6151a2c0c6d51a9d15fe0848f268aef0bdc135456d957205822b2c27703951226754829b1d4506c624485650362357c14d8d588acb37ac14d8de48abf363c14d8d9486ef0bfc18382a301d60ddc29b4551976e19aa2a3c4a714e60fca29dc75505f5146625f815289db003400043f1819a06fc26882f104d10e6615286ae82bf08c40af434f80da0fc215ac5c107310abe020834e81470ad405141d3855e074a263c06d0ed90a8e7f58664802f126400b40a981520a8a250c1cf0059065e2f48196891b0a6c6fc448b9d523a8c14d8ea68733151c1cc84a8891335740d88de8873315fc1cc446d9b8a280c6c64357904a22cc1ab442f9b86280c6c5418b885e15fc0c5445f8e52172439743d5853a06621e9c00314590e766b88a031b5905de0bb886d07390f462018003064a218c26890150ba90e761ce901717ad0dfe1bf9018870b21b45ea43698c4a1da42448472838f1da431283850e5615dc3a84177842a2064412858e81c7113c13b8654806f342c168402d806e07d401b816301c600dc0168b5d0391038e0bb802d038e00dc0718e02802f18a400b8a59011d00de01680371dbd0c462028310869f031c2028217016f34f40d0402d816e0da405b8163005a00dc76340b7816e07d401b802d06663b1a05bc333005a00dc1a78ec71b6637f402080b6869f00b401b8ec706de3b14322876c868711c42d38a40866f403c040842e806f0ccc01b4311842e077201bc0371d7200dc1888343066e00dc188834f068701341a183a78d4a35d21b7cec500da3b321a7cec500da37f476682770d4a35d43b18eca86230c441b480371d720c441a7836986de403a1a7c34f006e0da472e8ec9096a0e721b4c0370c522964384434f86220cde02880370c523b1423188ad1cb90cce029836f000d0c4601b833300a60c42199c037000e0dbc188ce5d096a3b2c6fe825d1b650b1e0208002806f126401b42ab87a20be20fecedd00da3b920e3c043008a368a072c88310da13542b64037806e071a03cc40309d100de0728037005a04e40fe8079140601443148ee11aee100410b84e9104a22cc3a18c53091a09d4178867505a616dc1558ee508d20ccc03242ab8b163b8a03cc1fd01ca00b46da804300f107f6072803700a200b40fe8a030bde18a46bb84030bca29642fa83d30e720da20fec03700a2) (q (ReplayFast.packedGroup 6 0x11140df43f58846061c7bf83c3102e35ca1f9c8c1067a2eec211800f18a2198c025828905fe04ec376839b82c2220c1cd43ad8a56185a1cdc3cf054e34ec753433d861a198c1a6432380a211a414680a902a90bb620181588597179c165424b8646112421a403d8ba6105406d86470079078e5d88e6c83572aec0b040e78c463b4a054c0bf01ce081a031c063002e191426440638c8a018c0168ed50c8a1324031836501523b7c0df82f106b2108c7498e0304d2136477440a98c8a018c1998eb8814b088c1d640639dbe06ac03183f10992397c7758e031daa09dc25a83a30b1e0bc41fd80a5039a3ba426886e107e60b4c1cd8c94814b12d405281cc80b7016c05441ab89c61322031c06300e6108c1f88e5f1dd23a4c047c4b504f101ce186890510a2410a031c4c9004b00942118bbb160e118c02883f5037e147c18682ed0a06023c19e859903c610ca012c423009e403c583846307ea092c0df851f004a0c3428185530356018c039816889f30b1c6da44f5805a3b52277c0171db9138e23183f907ea13441fd8e5f05223b7a264c0c91db9122e201861f06590e0e25986da8657000c34340fd89ba03f2098c045052d03260648ee4825b100419640c9825a03240b18c610392380c268803f052d03261f88eeb06563a4c09680c91c0604c4774844f07063b842e3815b09a212ac211809101c63b52098c4dd0b8d032609683f106563bac1f1848b1dd2108c0988ee302f6227c2448d77140636d472f832d08821b6c25f83fb095a0324773448b9d26137424580fd1da9122e39b81be8913100c196432b9dd604b40a18ee90656380c22783590aca3b52195c12d07e20caa19bc02101750cae0c08eb9065635dc2018337091506065dd81810911131e2548931095512361f083ef0876112c21941bd8aae12a4255851d0a0e16840de42eb88060baa244c5570317062c254437f89a212b481d4337a02e16e20c0c557149e0cdc0c08a490066139c22c412d9dca3b7c096848d1d26135c1f184891daa090401685ef07e23bac1508ee70bea131c1bf8ee8898f135c07e448989ae108c3528ee91b6a397c37784b51dc234ec197866310fe010c17888e11d72033c1998eea86ff1bd434083be835b108c1868051177614a408e81ad093d04b676f83e3025a108c76a8241005a02ba096c48d0d4a36d41bf8ed5005a0fc472f84b5025a12221bfcee909aa12343528db5061a198c770837f1d72010c2c2437f86660fc41bf449f85c60b3a14bc44f026d04b635f80530d4a0f8c77484d5093e21fc7b588e108ba380c0d3811d098e0bc414b8eea823b045408e812d00421a7c27f44c780a629742ad816e891b3b946bb8edf0806397c25a848b9dc6187c2c743d390ee2974225843b12510ede1788696869b0c340d38873060a40aa165c6fb0c5d0a5e26a80ce84730b3c1e983be830b08e4186841f030a082c09583b7052e0bbc1a682ca830b08e418681a7205621ca0bcc6f5030902be398814d015e1be437a817889130f5475c447f889e1d6a230ceeb1d720a04014445d889e40b2082c2f10209103610b85de84833b54206824088ab187425a838107be112c43186e9115910b6020868c884f010c0cd440d805a102e77586211dc50fc677586231dc90906098824103f90f4e16a86e30d3907f632281fc8483090409843cd80a22baa068c2f101a10f16313804d08ae121432981c484833b8476a83c51c06055421d8240878b189c4298b5d07990cae352832a85f3113c02282f8826304c47708edd06ff397c2008309896a163a098c1311dbe0c2476e434f8866112c2df43099dc2155c05ac4ab09a202d425441319dba3b7c76a83091de23b0420081310d4a0c5c6dc41319de21004126841d1af6085c0988e9716ae056a098cd7b01f2398c098887486130c2475e832d080635e435283d51b6d0cb62dc90170b1d0cae1ea8db486130c24352832b1d7e10046d8867707921172195c4011b6a0c5e0218270861335dc10b840503ba3b8a175c4e902c10b36202832484e306841928f7f0a35050e27c8143095509ae3f18a6684cf12d4339424b809e005c2ec83f9017a06ac5e541b189660f4a0c7cee309423cc200bc4c9002d053e0218173121a0672058c00b1775005e0588016828f179c26282e70d7904ce25686ac819b04ec376408f8506028c1034017811e005c1338463019a109c66785cd0b9d03f617b829a811f005c047805108c6150c2e140df84b63b52068c32d18a502c6305801708c62c1c18b84ef0bf102962688b8f0395023e06684ef09c6005c206824a802f132400b80a507c6109c1b74017814a109c6fe8017084e0294746808f01a2029403680fd1da6037c76180b11da1005e05280d1011e005c06681bf084e01fc26882f1028a04cc748829b1d1d04ce7698ed11aea176c72e40a58992034403681471c3e03440a3806d1d46005c02280a500da03440a3814f0266011403888251df63cd47918c651b1d04ce068814700da3a8c036808f01a2051c0a780170d4a3cdc0058001184a088c475818f008a3bec6e38f351e463ccc739817305ee1b9416681330e221b320a7c0d1028e023c0368017019a06fc03f84d105e205142b5814f036237d20a7c2691d45051e0a78ded002e023c138814f04d6389419586231c1a388c6a78ddb1c3a086c7108d2902b6) (ReplayFast.packedGroup 6 0x9a472e427d84fa1172236cd8f1b2a1d646b8446b9ce2188473c44679d52188475043d99e4e364c79a844f07b111160208dca886b3cbc30f8f34869b1c741a6442189aa104e2668268836b06d43718636812b3e943528094836f167c0db42bd857a3b1211bc769046e12a2053c86310de029a1fac7350b5d0fce6e286211b9905be02986a502dd0e6e1a483ac87271a946d5437f8d4a371a1bccecf161a3b221bbcdb31da63b3c1b2c44100f90d860228ec6869739d452c8e6e867b1a9419e43418ad637f219ec56b03810cd61318f2e865706bc6a743058dea1ad42f88442858b296478a42a39e7a188479742839b9a188c6e342378cb215f4334421989a2041a102ca3106fe31820d7c61d091106b61c98298823b088c431408981120de443340d986fa3b2a06ace9f161a3aa2069c4e50135031e31080b68173010440240b3808202ca05bc219080e05840cc818710c2220444a86a28167031c05b40a38082370203dc20d07f619d44ff406f918210d2025c181037900ee0188cd2805f1fbc5614025804a0d9409d802f1e2e00940258f071e3218a41a0806f1e2900be09d802f067a009478684231e223c2c0f688b71f0a187c314805106823c24214803b1d36034c2988b31154210ec233863d0e6611aa01dcfeb11fa11d41a582d50076181c6c3402f827600ba01dc30d084614a411b80eb040a0cd41828119035e02cc3c3402f88460cf40128629068200bc79a8f2f1e4e19dc01d8f3900be2184464403b884618a41a08f27066601447f5803b050601ec2828ea70146245c26b80d9058a364c10c8b3880f7014421181ad0902364c03c8818805f18a41a08333005e0a1406a80b90546010c08e861f1e463a8c799807b1ce504767968f21023a11b2151c051065502e6017862900a223f423a80e5103212041418421060a2c0405c88ac81ab0ccc017828509aa18a41a080511fd600ec14182a3122e036406a8361008603946e3805f1b890d861b0861f1e420b346c643619e460b346c742a380a20d84240402f89aa18a41a080510666108c7f5834d02c2061c43688831f0a0e6c01d82a306ee0b542db81d7041a0814251853116622a845bc802e87370a0c2408e9f122e2f5406c8d7086c3039440c434188461d4c1bb81be867b3b7409d80c886470db41a4406f880201ba189c7d31e310aae1a08dc48223100c15581108513363430f8d8e850b3b3430f8eca84f33c5417882298cc636220eecf1103663c3209dc323177504ae30e882a823b101410c86ea809703247764025804a012a082c2db14cd02a610c867080c7018c7724081880a16e2025c423009602047838bbb06463c345dd832315be3c4c7628f110eaa14fc20980d3067e23f474d408197760c8c0408f1917760c8c04080c901523c542008f1700df1e0c0ee8dc1043201ba040cbbb064602a40408f3509aa3c8c1898e7281032eec19180c90152041404086231e79041626a813b09aa012c08286950255041626a8ec9019f0c4c72e40819cee020479340a981523c1c5dd832306b23c347888adf020a3a6a054cbbb06460d640548a03023a1ebc0678eb11b361d2c7a640cf9d3a2eec19187af02b63c7450184cd09ba23843f38289019e3a0a08ec3590152280c5dd8323094a23041fa40a997760c8c3a9800f0476198c01e80a90f5e03243458e9d001e198c178823b067a08a42f384c91d0102a65dd800f17760c8c2528bbb06461d4c331823b007a1a2c46080a90cc60bc411d84d504520a6c1e18e5a815302a4753404b823a012c74d8f0708463c445dd832303532b7c3c58278820b056c47084d904f212d473e873d020a033a09dc623025739e41898f28810312d428a404b82762eec191811d0846012c3d780811e823d341428eb081032eec19187af0192108c04086a502563c540f484dd1e961e0c6e8412b9d5e36bc3c18eac81033a745dd832308461ebc06480511cda06440b081990fd621b43db888109a613741448b1f05e2112c0d4812b0412127c1068bb117ae3d0a025cbbb064604742118051009610d422280810d4a0e6a040c423088a0204007404b82762eec08e805100960d821cdc4d7032200543f58f950896128c0df853105e210cc1f9816e80972304211839b0096138e0df830705fe03321b0c8c10846003c1b0808189ae064400a87eb1f2a112c25181bf0a620bc42198685010213ea1b0c8c106c2058443083c31ae616b440a44d39e8a1d246ce428989ba0a221f9c18d0d090d3626b8191002a3e54269411d884601445dd830d034e04741a6433d82c221b40c888e7001e3a7411d866305e23c74176c4dd15f6056209dc423067a2eec19183f30f5e0bb47a68eb109ba04ec2dc8a030806366a176c13b1776108c19e83230f5e280c74e815b09c63dac74082ed1acd138e5dd83230f5e108c0cc87ef1e3a280c26e8289099b0bc40df428995860a6c6cf413b97760c8c06487af067a108c0078c510476198c0258289007a0bc417f813b208a1bb474e84c904523a02264c2291e96222c7a7422982b63dac26e815904521d121f9c423067a2eec19183f3094b10d405484459d6a0f0c72b4435953e3caa1f9c423067a23041f98a0307eb0fd405483619ac212941b043f587ea02a626b8bbb064601440ad8161002a3dac441844b099a128c1fd8531087210cc2f180a91a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x88c766408d89ba3b4c0988f36805f171c795401d802a00bc00a801d011a005c7898f0b0d1e005c76280450c422012046c6c100d318941ac80170aaa28c40fa8c61098e0b7428e85c10b8a0f2a00ec01500d2007407c808d002a005c066855700a63c4425584a90a3a0ad40ef830f077e1aac26740cd802e3c4476281df0b1a0c3c02282d505a616d41a9820d072e15a200ec08d002a005c56f86c101f200742ab805309520b7425686ad0865023600a808d0846005c2aa8a310c52318422f8e9b018f15f423a86b10cf50236211807381f2018600b8555039228c43148c61098e00fc2568061086101a600b845c805f005c2118f10803b005c56f82bc802b005470c8015018e00540178483003a3a741868c2902ea082424f820d1e3601a478a86631b12160c736406988021a4c16d8e6c803b0054017848309ba01a400e847d03d2100c1148f14803b00540178483003a1272034c4dd003a189c17882691d8e014c24e816105d607a43a2886d1b123c543718b1f0d4a08ec337844b0495007619983591d8e007474e886f09ba2f5c5d6827904d100be00a8e19005e00540398e9c805f005401780c700d23c64333886d011901a61998f19003a21bc333402f802a00bc03480c788463c72034c0691e323c1c3d78f1f03321bcc440820d03c501a63608f1900d218742f18f1f1e0e3c6c37987550322061c0cc820d12023e1400e81bf03ae0c1c17f82d5019a08d438040699e3201a41b080c680d33c1c029826f0f5e3c7c78d844b0eaa056c52c88311e2a01a478b40c780e202362bc8f1e805f005419983611e32098c78b4015802a00bc04680c70846388a063c0c7019e080436c84011bda0c3470d86631a9d033e6f6830d185205d424f8e20818f189c26b81410c4e04dc01f88d31c362964710408d805e023400a80c7019e06140b8810500a606a40b7830d08460824106827b1e4e198c6c985831ced09ee313840109d200a479741a988463cf20b8c4b3008a06b40528401080605c20c2c4d504021b64200817105ea06140298e8d1aea1d0476441858c4e0e2a0b8cd951e521d0475440cf819e0d640b7c4231d4d04162118ed0819f05bc31384d505ea033c0298105008203141c98170820b189c0b784d505ea033c029812a819f033c08241718c4e39d452c835908ce35c43818e9e82df0d6475440c7805e005431384d7018e0506484888502de000a063c02f011a00540638137007e189c469834d0c4227d454c41378006221469d84b510de27ec313834a820b3b2452c8ece818f189c082803f11a6031a082c627000621bc4fd80c79e762964794402f802a01b470b808d002a01b40178e9b061a30a40ba8209093e08340368f0f09663c4c31380a51d8a014c57f8881176239aa017c42300da3c440368627066a3c4c7628053005e01046df86a51b0e031c78784b315fe1f8c0828e6a818f296478580c71e11023600a86271eea3f541ac808d026e05020b7c03f071505061998dfd1c4637b404a8e1b161a3884042856b0d7104de7ba80d58c4e0d64199870502ba04dc7468ea70446135443788850576236406a8ea4826f0ccc38284d702de3b4464d8137007e234c1c58378826f135c1978141064a04dc25884af07fa11342a0416f84461084437888513f624247938b0d1e7102360368e1700da0ccc7ba83591e223b1474d8045005f13643c5832e802b02340178015084618c471184c1054d0056211808d005e00540b78f351d9a1354029812b00820dfc6c78403052239ca095c4d5000604ac10d416f844601140b7888506b628cc74440d98806364a00ac02f011a00540b88045008203640d484d51b963cf475386a50c4606141ec41a9820e171c79840d981b23b420b8c02f011a0a5c26a84a4802b03e400a817100823cd41bf846d080601bc23e4171800622145628d3a82df14fc79b401589ae113c14b803f008a05c400a84d701f20f8c30e8fb30a6210e421b8a9b087611c449485a902de11b20b8c44f01ce0052046c423005e02340b8817f86b237b20b8c6290b560d3204ac40111a600fc110408d811a0254081c3591d45025619983590129036626a8297020e011476540959d4e09f4746408d8666023479a84211d99023626b8297008a0cf46ba840301b100be211802f1c46023404a80731bd9025670f84d9037e1cdc712408f85423882046ce2306b218a470f8ded09b202347108a591c3616ac70e80b70f0602546a7408d8b560a82017c02f011e0234081841f1d35040e017808f011a05fc74d408f805e023404780731d4d023e017808d037e0bc4186806f1d523a8c75087550af21bcc14d81ed10c20834268817b1f0a07541fc83f71436112c1fd8aaf0ca102360478f1103523b4402984c9088a1a946c98e77096a1d940908a2d1e4e1f8c3f78a6701e60b5416d81711e72138c167823505e2081c08182b705660634046827b02d1132679a84a58b923cf20d4c22315fa28b2047c1a909b21294020808f037e0bc41bf855f1ce612d456187ef1459023e26c81bf05e20a6c73c806f011d1296037821a866b1364209402f805e0ccc2528045066912961ac8e8c88bb0d6474d433586b23a8c1318ea0805f18a41998335007e011419e8ed11aea179426c81bf05e23974017867c866b117419a8f3488bb066c7ca833309b2409c25a81bf05e2) (ReplayFast.packedGroup 6 0x16ec26889d7069d022e1728c5a80eb1cd4310812680cf09a4213401980fe005c00c800b00ce3b1403a80f51d9101d600c806700fe002c2f48bbb1532035476680f101ce086a033c07f00321b9c005801700ce2eec165406780fe006437380751cea3724045804300ce1004792407580fe01d40788193033602d4737407580fe0064005807501f603cc0cdc4bf00c614d207dcdc301eb2eec20080d504e101d603f8019001617a407a804300ce39e454c80751ce503d65dd8a9901aa0a0c7bd40f380c639ba033c0f5048a032c16a806681e318a45ba406784aa05cc213808b033a1f7c1fd87bf00ce03c200cc01701e600647628e5d1aea03ec0cd8ece81f7206c42d8f6b175a1344630401981e6005c07d8d870032066c78740fb81e601fc07d820108060be4045819b1ce9022e021842701160c9217cc19b1b9108066c8819b8522000207dc0f300fe03ec0c28317032702d46e1408b8fbe134404540fb81e601fc2f4865f01f6100c18b8dc705f2058c6d240fb9a8e3594021831105aa03ea05ac555016903ee14880fa811705cc25384ab095a14c407b860f011503ce00b80f31d8a35d4201884d065903ce03f8017040236fc6c3804300e2209400c8f0f1ec60ba40c94019802e01fc6df80431cd6066c3ef8071104a2c8c4318173097e300453780f305aa0064361419385e20b440ff839506a608341b68192840301fc10043118006066c43187df14de206c6a34201862208041f980431099080610084890086351a188c07104e2100c6ca80291b190bd67358f0f1b0e3c246078f1085d7361c74d89ab1e110b76570861685b712a433080ce83cb005c0f242cb9cd636fc7878f0b1c2e12fc12e42bd87be100403442b7826e3c1a15ac4b50db50ace6df83d51d890abe5dd80d48543100422a42999e1e3cb479983111e4904fe5a78dc8824737340218ed281371bd404d85cb0ba6048c28f8449027e1eb4219409b8c06078404d42979e263c2c7848ae7088200ea148c00503910a2e0288ace84fb3c3455b8e1e84f71354062803f065d00c6018854484f33dac7b0850f101509be201845484d31f7c7c4424b94b23b22077c61d143e0ecc591844b0fa203ba11bc3cf0b1d06162008184845300c41144235879e08d42c7840302ff05fc6c642359cda36243658f1a8453151436d8b4d1b1108662ab8064840300fc6ba81fd835e0baa0f4c4930c29078e79086211e5107063138b64835736543108d8c83533cec3108f2c834b06a40d2814710c6370c1638e1a835337246c88e21055e3c920d2c299119206162018d8a82ff351c1c18d9082eb3734712825d1e6105c67658ecf070636ca0b7c06d062501a62f48e1b1e42370c034899e82bf37b40228e8c82af068c0f9414789661004464838110c6112c5b38b22828311cc1b488d0826f3c3c70b8f0b00d236fa099cdbf0552385a098c615162a1862097c7551f7504ae16789e905a1048e2e982ca820b17a41cc4103845e057a06ac08d0681033e00b84c6818f1d1c0a3408d808a070200ac1cf00290096012801c80c70a74053403380663b74036806280e7188436d403380660f8c00e8241019201863138a58806700cc016806080d312cc12e406180c201a476f840b02c2064444188a91dce3bac77189090e6a3a4c3938ff080d3018476f8ee9081613541508ee680c3005c76e801d09ea102c00e8017048217bc0648ee30912189c6bb85e5012212a435284ad0db636d2019c01d1da900be7ea86250aaa28c411b87cd0cb100ae0b084dd0709007600a8e03003a005476f802b002a13ba015c015006600540648423005e018431380691dd23ae40228223034a21bc3f3802a80c31a3c064402b963e224c22582f105a616dc015828b06a500be00a8edf003b108c00a8e03002a3ba424c802f002a0184039808d018e007402983e716c604aa063cd771d261bc4201830d185205d4432849f1efe0a64773408d80e61354030802f0c4e0054046801d00a60f9c27c882a803b135400a801c811b01cc030802f0c4e005404680531626234c52c8ee0811b135400e4073802a07f40174061802a00bc06a806d06b22eac1998ebb08263a52019c3591d2500be00a8062803b3ae417a8eea802b108c00a801d0066005c2ee8359037a1a94195802e806700740bf801d0066005401783c7100a0d0424486a51a9d00ce07c8061002900be00b8e16803b108c00a802f0d1e00741ac80731d1a0114233821a803b01cc017801d002a2a6401984d109ba129c2558ed11e7a12b429882230246089446e833f05a20b543598f390d421c340b04033805e00540398627003a00cc42681e909123b247658d7514b21a941de8376806701140194073802a01a4017c015003a00bc03986890aae12ac1ac8ea309a204bc43681aa80e7108c00a8fa9005e023426888bf1d4600bc00a8fa9011a134445f80731d1a168c754408d802a0074017810300e604bc432886d1f0a06ac1868611090101ce2aa8a310c52318422f80c700c100ce13482f1059e0b4c2db82d506a616d41cb89c2805f108c017801d002a00cc2ab84ab1e6a08647974033805e007400a8f351da2113c022815707a2195c13a8d9318a23c9a017c01d09ba00540398033005e3cc2019c0f9002e02342ee8557037a187425482dd026600ca046c4dd011a18840838199019b)) (q (ReplayFast.packedGroup 6 0x13e02780be8237009476a411380323b742508f1281eb11a43e440f389aa3ec415d40ab8aaa005c2558a310a3a141c2e080aa81cf3bec6be848b1df1024604880e70c4e03d4030810911aa03ca07ac49901e9039e04884a101ce044c7838f13078a3c3c73586351e15044e313804d02260f1416282150c922122089c1131e363c5c4458e6c82272a6422b84a100321a3c2b384ad0226015c429843b02aa0212089cecf1cba3b2c31a8ed281cf039c783868f0565039e0488a990c4e039c3488061023605dc08989f51b86053c1a5411b858a370478b84410279044e313868f02ee092a073c0e702c20a0407dcdc91b8a222c6d540e781ce3c6c6e08f1713421b6a073c4a10d1e3b4c7678db31d961cd4220825b0439024600c81f9048217bc0198a9901220192069c3fb04a50316259805103810226109840316ad01ce069872c80d3218443680530aae12ac25484d1095a1232033c2130806165c1ef84ad094e134426d8bad05e2219441782ce80873dac13c83b7175900de4168824803301cc56380730c52006401b804300d20f3c5ba8067160239dc73a8e711cde09cc1c183931ac9019e0398629018a2dd400c83cf09960ccc03481f9006e03cc142884505163f9414a85ab008a29ec14486a503060224155827700cd031600c83cf00d2010c01b80c5160239dc1538e6a818b00641e7807300d2010c01b8629018a002c07387a704f610d2073c62903e214c45dd8113009a046c5508a9b088e0d0a062c0f30f4e09bc1444069806e00641898f17079e1b6c306406782e62a42021c03700e618a400c8b7500ce002c03480431ce639c47378e6b03d62eec6ed4069879e18a419983db08a6099406a806903620312034cf171d8e097c6e040438032019c00580730c522dd401b833300d232fc1e782af00060224021843f03320a8479040c59e5a3b3c12f8dc881133cac766825f1b8d01a600c8067001601cc3148b75006e3c5478b8f191e0e100418e8bbb1c31019e039862916ea00dc00c83cf00ce2c046b2856d1cdd019e0398333003200dc3148b75079e03140338fa508a601a402682650b96174c073800d08760222073c0f3050a15ec2d5406981aa01a41448a7b108901a60bf8a7b00d1019e03983330c5200dc5ba8019079e031407384cb083a049c0a682d5023a00340f0804301f605fc0c281711656019c10b8dc2823b01cc314803716ea00641e780c50666039c65f811c824f0bac07d80f2823b0f3c062804301ea03ee1448845028e0a6207ac3cf01e5039e7918ecd1e66363c53d89ab008a3a8c0a3827c818b3c5478b8d891e32085c2038a7d033d010e7858ec51b7e010c131403780e618a419980190c8a01b432f8037079e039c0058bbb01e203d407d80c51cee07ec73740fb8d4a0ada062c455024e100402680c51e4d03d603983330032191432f806d006e039c0058bbb01e20f3c352811281e31d7c78a8e6d1e363b1c70c811d0635039e07883cf01f603d407340fb9e3a3c5478d82731b1100de039865f00da0ccc00c8a99015a01fc01b83cf01aa04dc0d08f7f057900de039865f1fca03ec3148769006e284c167830302660bc400c83cf027d055e0068156828317a411f81f3057e0eb209fcf1516663622099c0eb0016167411e81ef16fe050207dc2e101f5039e0738d6481f7071c16485d681cf39d47358e77081a39ba068c2e905a23d8c2f58097032a1d3c2e5818881370e34113805680e7039c373807f027e01bc07382e90032026c0398f6305a20bc419f80d10266103c0b58e791ce603ec73b829b093606ca0b5c06f04cd04ce6df8e6b056a3c2a068c0e700e63d8c178809b027e01bc06881991f7a19cc0ff84b51cde085c6b240d19b7e0a5c6c340738136039c09f806f05d2006478f8f191e2e370406880731e3a12b40bd82d10eaa093c7e586fc81a30ba400c8d891e2e3c1c6e0840f08823c540688f628137039c09f806f00320f8c099816b013605d46d582291ce105d625a82a701b2163a0b5c18502c2163c43084b507ba052c6d5409b85d2026a099c13f00de00646c481331e2d026e04d8196827f039c2f58a98826700c46e040e780fe039a077c2a91bb5039e077806f01ce002c10d803f000d039e00c80e701de01bc11a83cf0266373436d8f30826700641e7813f02663c2a09fc1cd09a20584583821b0b6204fa099c0731b7d039e03f80e681df01fc077412788aa10047928dc31e4e10b470d411382c2073409984d5022503be07380ef00162eec313806d00320f3c09b817501e618840d4814716ea3c82089cdcb0552388a077c019079e03bc07dce791b5601cc73840f585ea061422a40f383e2015c10d8531071d03c617a8185046d03be0738019079e189c03680f1000a22b4234813701de08d2078c0e70c4e01b45dd8137034a17a454c40e780323c7c6e083cf00e63c5a05ac0570b6607c204dc00b000a026a045c2e119a9006603f8019011602d41a890370ab240340dc8cd901cd02d600c807f002e02d42ee85570c3a12a42568dbf0db63c2a073c04f02d502d600c808b00fe005c05a855700a612ac25481bb088633640b480f1037a039c25484ad1e7637240398f2c81e3155c25484ab0bba189c02980170302044c7b185bb0cba275c238843281cf3d8c17486d714a102d600c86910bba155c029861d0956) (q (ReplayFast.packedGroup 6 0x38646ed8059023a388202cc01d05d223947e48fed023e049c1878058824f0ba42f582d10e3e3d8a08fc5eb05d23fb415882311eda296c7f28ffe823b000c25b8161039a218426883f707f6300208cce311bd20c6c71e4113800617b2088c00302b503c62018418818b3e14056c003030d029e1d8857118b6230c3a7409580061c72042c00302c101be00187f1075207c2014c029018a3882014ce1d00de108c00180950bde3834056801905a20b3c019833f05e2029c39a8029030e05ec0ad879b116e3f2c7b0820f03a21c547ac807d0c7e0e4423d864b16760522037ce1d00de029c0628e21012a03c40808e0d00323694198836480df01bc70f80f1012a04047068019018a021454c406f9c3a0254078810100de3832080c2a5003901be001806f018a056c7b08e2103f200640568033059e0bc43cd8f590202222c6f541018006031471080ad05a20cfc0bd8fcb030e22dc014873503a21c54325863e81e304040788e0c8203025400b801d010e031411885e901ff0eb407982fd05821822079cbdf091e1bfa078c00300321604019409581e2383400e80c51c42025407988f10756000c244858f097e352a079ce1b000603c470680c5061e056c7b58095030e3dfc7108401063603cc0ac8de881e703c4706830d1ba9025600180f11c1a0314710806f002e38cc71480f305e20c3c71881870602225c2688095095614c42b78e2a81e70314710801d002e0b3c47882d51aa2377425f8013084638c2078c01701e2385a062c0171c2e000c03780d51c1a006401980c51009035600e865b0bd60ba416f82d114a2065435d40c580de031470680f10bce2a6470f80d500d214ba06ac06f018a383400c803300ce353c35280d481e3006401981771c35031600e84ed01aa3d8c1748c5b0cb60c3c06840b3861a3d8a056c2d50052029e0378e24814b000c40840299c1a000c03a84ad094e12a4298856f0e6a05ec7e58713070e061c44b869d0a261e042688f85005221b400b8019006612e40ec81d704b2095c108801b1c2e0ed41f6845b07dd0256001833f05a20b4c16a82f11fde1c2c17d407980062c6410d406f8006086c01f81c880a7000c09640458032128401940398006086a017c13b0039007e0898ef2800700bc036804500060294779400380720114001802f0c3a100c029815500a210ec03c83dd104a216c7b587b307da007c0168b2502c63bf40628ef4803f13440228039026e0064205821303fe007c178811f01fe0464233405380720114001861d14b2014c09b81a90032102c109858308d5014e01c8403008a000c01782050072100c0168b2507a63bf47618ef5163206b2022c003005e187409d8052805f000c30e806f008a00bc031c16300a72dd400e404580a601ba017cb750049000e01c861d0006011442287a7002e05bc017802508a63f242d5840700fe0aac020833903623cb2017c045000600bc029c02d02390116001802f005a00e430e806d1e163bcc09d801d1f9201140368f0f005a3bcc09d8e171e12191420381ad0ebe07d419c8dbe808b01b40168ef30276385c02283331d8900be037806d0c59000e00181e3005e04dc00c840b02ee00bc09b8019081600e426f844b080a01bc30e849d00a601e41ab402f80de04ec00e802f093a18742ee884d00fe018c1f9402f80721014037813b003a01fc1f983c70082088423382cd0166135410683150545000e0168095005e211477b8f210276009470d800300fe370a001c0390082000c4318544805f00bc1ac802d1df2187c77d80951dea00e420283d31d86029c03280ad0a6203cc77f40a7807218747068b1906722d0c0884095825200e2017c02d00720044053809502c60a4401980010156108c01780e6812b029c30e8333005a00e408d8fc91fca04040438feb01d62ed41e780f1012a057c10f8e9e81e31f4c0784095805a029c08d8fa5007218744078095133d040601c8e991dea203c77e40a7866600b401c80a71df23bdc74c8ec30c3e101477d812702023bd4110881f0c722c62080c02f0aaa033a053c1cf002a058c012409f89ba027a016c019005900e601c8019005a18740538101007206ac09985dd109904ce30e8a590352006420586a507e6244423540a78072006420581e3020200e40998017014a085430e8401014e1aa44408fbd1166075484285fd16b60982099c13f002e2b7c00c817707e1040624e8039003204041f88033027a397a080c1ab00a601bc30e846b0d4a12d409e83f3143e0b1c1e340a595ce044a029c05300a2013442683c707e611ac25a80a514963cc201cc133007201bc09d801d029e06ac01cc101028e36346c485550d1207d42548d750072351a0a3c49902d601b40808d870c3a04cc0a3801d1f920f3c0b88d3b15da35c46c9833b1f4905c630e8133028e00747e48499079e040443e88851efe353c11183e109ee35d2080c61d0266051c00e816b054a0e94080416b8266051c144801d029f232c0268144828f04cc09d828902c602c4012413f9e46188c794413d8c3a0f32099c11d1afa04f477a806d1de604cc706813f0d4a36ea09fcef90c423c0419c825d080212cc77b8b251df904f677c86211e021a2451881f51d8612b412f8dba8267019423481331dea155409bcf010c423be2099c0510c3a070a093c76b08c9047677d861f1df1) (ReplayFast.packedGroup 6 0x1c147888f0d02b23f2c78581ed1f0a1d5416982cf067e0b540ee813d0a6212a425681d90c76015a050c0171de6006400f87050076050c0e48e9b0156179c52c86f50e5a0c1473583bf09a213c428e84c505e20c2c07680b7151e0b0c050824702561bb205bc01700323b741fd84151b0e084c2c940ab802e3bcc00c8edd003e1c147868f0b1e1e079c39a80ad022205d44548f851ec2361c11c82f11f26385c5018dbf11ee39aa01dc141002e3c2401d80ab1de600640018032815700ec0a080171e123c34785801d016e36fc22080ab1e2603541fa8f0e816f005c2118f111e1a3c2c0ab84ed1e263c3c73581ed0e6a1b9425f854a8077050400b8f091e1600ec6df8a031b0e3d5405b8edc8077050400b8f091e1610a402a844100763bcc00c8edd085608540b7403b802e0504785844100aa3c34784878300763b740a28d868283005c02981fd1e46050477b80190192064c14a8e1b04ee068c3528d8a835f01a404241a3803200441098403083a0934590419383fa014c0f181411dee0064064804d085e06bc193414180a63c8c0fe814103c6068c00e8193085d068e7aa8e1b0d4a06141be4157810e13b4211800d1fd60c847f281a30456055c0f785e30a6e06fa0fec05303c6370a055c42306b202aa00ac0151c1907ee200808510c230020f1c13f0283014c790413f8282155c09f81cd14da05fa0a0c44103c612a209fc13f095a05fa09fc44102261104201840103fe1ccc0a08f251b2207ec09f825504b6032c773414183fe1ccc20083fb088207ec09f825b0bea110439981fb028219d425481cd03fa0dd430986a705a107fe0e681ff0a9e3b3a0ffc401039a12a40fe82010aae07fa100c5e70d7a0b54322812911022ddc12780c883ff3b240308ecc83fb155c76441fb913e0522055c163052202ac000801c831f00640c741f987720f041a98a4483ef371c1408ecc83bb005c0ee8f1283e70ebc5a880ce83e3001419b41eb894e078e2568056812b365450181231645001e04a800683c300cc03280c8834306846b8412b87820dac1b883b10255077e541816683af0f5c05641cd850202120e4c3030df20efa0e3c0ad1f0a096c220817f03b21a640b341c38b8a174c0f241ad89261a2a078c1ad0bd208c41d68b1501e23f1a0d6c5e9035a266c58a82fc818b03145be41c189861aec29084a6835b08b40d641658e6a05920decdbd08823c1208fc5e9023d05762f182dc826b04d47f04045808a1092031c62900c5004e01480128203280c080401b8036005c0ae4135826a148c1fb41b98a0202b20dbc0251de9061e26b853f030d06c626b815a835b266c30a41099dea3bf4259805681ef12d407b4003800604220d5c003078506a600186c4816b000c05a41a58006099a018c003006100ee001803a8343000c0fe4125800604920cfc00307050676001834c816f000c05b419b800615b20ccc00308f9065e001832c81c7000c0714193800612220c8c0030e1d0626001858e830f000c1b9418380061c5a0bfc0030db505ee001870682ef000c1cf417580061b520b9c0030b29054e001815282e3000c34a41658006059202bc00300ad05be001859082db000c429416b8006090a0b3c0030439058600187f082bf000c0f8415b800607320acc0031a51053e00181908293000c0bd4147800619020a0c0030c7904fe0018642827b000c38a41378006194205cc003017104ce00b8ef2825b000c184412980060662093c2d5014d04760b681b702cd04660018f7a81f3000c2dc409b80061e6a04cc0030fad024600188cc811f000c402405980060242015c5f30049009e0018672802700740098e1700b2026401381df011e026c2f4802a8137007401381df010e026c118865b14b60eb44df8f6d06460b4204dc099004e077c0478059002600ac70b408f8026385c02c84d701320074047865b0006058443683ab07d9023e26b8003011d009e04c805901f2004c70b801d010e0ba41728e21004e0c1c187825101d6026c2f48141075a0ae449640f18ba61bfc17e4027803a0ba4710809900b2004c70b89bf004e026e04d802b9aa638d40158e3a804f26fc17485ff004e082a015c0030055026602c80f9003a021c005822f01020b943f9809911e1026e00181911f2a242204cc08706aa081a040c22f010e08245e98145060e068a02cc0131c2e007402c800b020208bc4218a0f1c4201f46f78df10b1237e203ec22f18450166211800300b2004c70b801d00fa26fc0598e210102354c3658dde8103000c0c881611f2a218408c800309aa33b46a580811bc101f600180131c2e00746f78d4d1bf2082411887031be101660098e17061e0c346f78d4d1bf2000c0784013802600742f580031c4200740c8816100fe3e5443085110135004e00e8423010e17cc04c8e2100b20b54172811f00fa15cc6f78d4d1bf212cc0098df080fb388403e8e3b1aba37a41c6811c823f08c44df839b1ed901f6710807d1c6a20fc6aa8de1023b09ac444407d800638841c6815280b3000c08e8255003a0264710842300b2021c0df8307061a068c03e811f1b420e0c6f9411f8006047c2d88da91c8622f4285407d9c4238dc113807c823f000c275411d803a07dc0068003003a02641c6867301350266211808705d2196c08e80990d6e3e6c555411d965a2e0c1fb40599c4a)))) (q (q (ReplayFast.packedGroup 6 0xd41208051140600dc78e8023005200d41208a0300a200dc7888401025a39da01bc003001e3bd401b8dbd02d63c1201bc085110621844368c730802135421d83e908962a5a01ac0b1001e00646bf8d8503523602014c00f004a2eec005800f1b0e364c6b281ab1b11008e0078f271cde3c240d58f14802f39b4007c017001e1a3c01e4017802e00dc007868f0089005e0118029002e003c347816d1d9100a601a802302522204014819120fe076a022c029002e008c01a80c502da3b3a014c029002e008c01a81cf02ea05b41d383c8807b008c00b816d1cb900ee3528d6480531a3c0074017802e00a201bc061001d008e0078037006a008c77c803d0c4e07d452c8f011dfa18d473340378076008c0298ef6806b005c019800f0032008c01a868f1d8500d600c8017004601e200bc035008a006402580171b6a058c0248460802f003c01a804900ca150c0aa8037008a013c02584a1002e07e402c80f302ea000c224813f02e60304217820d0cdd00de0228035001e01940aa805108d201842a1843b0892124405f8275051e0a1c17186ed093e0dd417884971eb212b401b404f802e00d46df804b009e071c787404f802e00d46df804b001e01840b58f08809700d46e281cd1d96012610c800e807b008c01e4045804600d401ec133004600f201dc023026500d6007806508ae071402481550876155c2a68469197e01dc25d84e703d500be0ba8d648047003c347800f005e003c011813b0051008e03f808d0071003e00782d3059e054402b803500be00ec6c78023010a00a4034816d1d9900ee01a802d008a017c01d8057001e0b4c0bc804f0052012c031818f027e1a946e6406380ae113c13b81cb1e5e04fc3528dca809700b40258d94809f00d4016804500be00ec00782d302f2013c011804b8096363202fc01900ae05d4064404b8032006c02b80c9005a003c16782d505a60cfc01d8bfd1b26017c0a781b9032e02943aa81b300d22404106820f07fa0ffc05b8259027a158c6ba853d05e5008e028803b001e0b4c01a802d008a05e42db801714062eec02581bb05260d4c1dd810f01761f240f883630046036c60d81150c36033c37d81c4809f015c00c80c9031e04fc0338dcd14063652022c057006a0064064802d002e018c027818f00e63cf40ba843f1b2a0114501804b0129011602b81111062063c21f8fbd005201140838f930d920492039c02d003201d2027c02d0032003c2db82cf007601cc0278057005a018c00c80c9001e0b4c19f8f3902ea044407e81b31b2220c4752853108fe1a94014818b0e45013e02b802d00c60064007804f022220c403a8f2f01fa11fc750802903021c8a03ac00f0b6e0b3c01d807383920bba031cf2b1e6e3ccc027c00f059e0b54169833f00ea40842b74035809e1a94031400f80ae00d4064800f0076028425080bd06060c2c0a1808b00e602ac2f38067060a131426180c1021a03b406e86ed025603aa055c03500e6015c06480fb00ae07340d780aa8183363409f8d4680e7015c01a80c90142019c02b8035019202f405084a105e200ec00b80c11406363404d820d00e636444458d6481830284178802900ae0244042812904ee01a406640bd806a028402b80c909420bc401d8085022204a40ba809b1ec2083405e8069032e02dc50180291f26033205bc3fb022220c40a788e71b2a364c05b8d8e817b028401a805705e2026c10681111062053c47380c9010a128401d8069032e02ac1fd81cd03ee37346e580b785361d541f286cd0eba04da055c0571d9604fc6d940a180ae003c01e8063140600a4042812900d2088c761408b8a9a13ca027c03d00ad00d600c800f00ae00d4276803d9df204fc6dd4035807600f412280350bd2022c079804e807b003c00c8062806b00ec2f48019001e0c2c0a18fa5007a00d4027824500c7039c02b404f807617a400b86190c2a04c416084930196106a01ec2e9014e0b440958352806b09fc37b862a803b0a9417e80c10835003e01d801706b2108c18382ff00c600743a980eb01420b440f9803d0bce296401a80c703822eec0288459001e02f43e480d70406106c0ae403d80760d6421180a105a207cc17f8063003a03cc027803d047609240e180b70896014402b8085034221b458f80d907d500f601d801d0ea6108c1ac85e30076014424281c3007a0712050c30705fe00ec2118063003a1d4c075805701920d6416a82e701e60b6c0e1868b03720834055861b082e07942cc862a809f108c17f80f30076018c00e8753060e0d64050823b009d030611885e903d20bf201ec68b0582186a01ac03b04763144080830705fe1d4c07583590bce0b8c063810d007a070401a81bb01d902ae01d80170d1602ac30d40b78182030c024888e809f03cc01d80a10492013c0e1862e809f005c160841b090e12542e2804f173d02861d681ad0c31018e01d80170bd20a94118865b01fd015e02b8423037e0bc402b803b00c6005c02b803b06b20c1c17f80a1054a196c07982fd038602ae160841a8143005c7888f131e1a3c2c02b803b1dba00741a387530536240426884ab0a6207742fb833f0e6a1bb47874057802e3c2c786801f1de61c1400c8edd01423c440f68f8502ea361c02b82f105360e8c2688e170956280c298842b0e9a077202bc0a1002e3bcc00c8edd003e) (ReplayFast.packedGroup 6 0x6477a84231e3a08c401080231b123a747368403203e1b1a001c00f0006073c0128015001200440188d471a9e010408c4011800600446c6802d000602b445b8f7f1f0a00246a3816b033e110412d825302fa051c6c5807b1b2100460078011003e000c0e78025002a00b42018111005203e402184d7005d00460168011000600240188d470172353a008c14f1f2a01442318ad307f6044c21d88b9160d000e01c800f002212b40e78025002a006c01680091b561cec0568f85000639bc2f38e710882096c0ef8b768023003c0e78025002a006c01f8011005a00242508161031201bc0af843b07f6189c298802b15a6000c219801d1cde17ec6d58e791ce2059473a402b810a0024015401b801e00b425a803f039e009400a80090942006c0148161031201bc0af812902b604e421d856108f2178c31385311f7a1434136843300660b5416c82d718b60b3c16882f10742026c7ac820f03a210445a984cb032a336435b81691512149c19480e9146900ce01684b5001206240ad850d02521f8c0af858702c211e405280f700ba305c1ae402f801e00240e78025002a35c475081771b5900b6007802d1e2a3c5c00781cf004a005410a80091b82152422080830eee1d7a016c00f005a00246e0812911020a747638f17038e2ddc0938f1a805b003c0e78025002a00b40048dc11e3a0bdc0178e1902f600cc00e402f801e3c7401681cf004a005400480a30aee027c3af402d801e00b470c80091b8200bc00f8033801e02b47bf8ad301a63c5a017c00f039e009400a8e9d005a38641f18111005e022400e402f801e3a740948881001237040a682d516ee3c5a016c00f0012028c01c4009801e00cc0178009005a1b0402a81cf004a005400d84b5006a31ec096811102ea05840af815b016a14341ce84790ac2161c2f186271bda1384751800301c63a7a01ac00f001200cc25a802d039e009400a84a100b60534352801f00b20b540578451097a362a017c00f005e073c012801502ea00ea017c009096a06c4013801e8013003c0188008805b003c0e78025002a00bc09488810d4a00b46c4402f805e39dc00781cf004a00543528d93034a075c00f402f805e00ce01d8031801e073c0128175002900be04284b5035615d400f402b81de36aa014c029005636cc72e84b502fe3b2a015c4a1010a00a4015814f1f2a04a414e853f146636aa015c12300e100a60948881010a12840158225005238945018d95005b1b440bd402b80aa04447b581291f7a22043dc801b19361a946ba8be502f60d14070829f06be0e2418c884b0056011c047402b84260274830836e80531a940a78f950a7e28cc01740159df2003c77a80151dfe00a400f81ab1ccd00a60078ef5034a399a00ac0291d32005402d801e802b003c00a8dbb0d4a35f477a8403025a399a014c0291dfa222c7334029801e3bd473384b5005206c400f4029801e3bd400a8dbb00523b0c73384b50b36073c03686a51df635f40548ef714b2029c16182d507f6299c69788148053003c0148f010b3600546dd8ef5039e14fc0c3801f00da1a9477d8d7d01523bdc52c8e6705860fec5264029801e3bd400a8dbb0c5200a40ce801e8053073c5868028802b073c06f802b005a007c2208085029204a405281130f82227c44083fb028e075418f81d300d600542378efa805b1104018814902520294089889f1102051c0ea831f03a500ae02a800f08822294084800f1dea067c2208783014a05fc0b38a110e4100a6007806d004a00b40268a051df23bec77b80a91af9007e0078029004a007c7794029803200a40008ef2805301fc0144023861a26fa000c2e905a200040028f6309da17ac21181030cb62f8c04b836d06ea0344314864e803f007c6c3801902ea3b7200fc01f004600647848edd010a00ac70b8a031b7e05ac785402b8d4a0aa46df40239de6003c01286a5004617ac014c00f1e0e36fc785819f1e1d008e007802a803f007c0108ef2803f008c00c8033004217bc008801f1cd6003c783814f1f2a337c00d84b5025a28cc0b0815b0a6614e4785843d0a1a1022011c00f140600d47834021801e00da00ec01d0042364c5018e771b9612d40bf8f2e8043003c78e401d80460084014803d003a06ac00780251ccd0076014801d1776003400580451a8a12d40bf8d82808b002c6b1401d8bd21354049875302762eec15289bf1eaa0bc400e8d691f4a0a6c6b7401d846217a426a84b515da21fc7b588e105da1b3c37182fd020a00741fd83630a5a14943c28a17166e294c23b82ad0a1100f60078d89001e2eec00581b68053003c0148f031b2e00de15280248053361c0078a031776002c0128ed71cd212d40de8160804300840148d87140600d66df8e6b096a05fc7854029801e3c1a010c00f005a008c0148d891e3e280c5dd8129010a053c6e087ef1f7a21b4473829d1d8e00d40108e9d09ba0bdc09788bb02163c6413a818d01e900d60078bbb089611a41f78b1f1e32134474e81cb022e069c13a81f08053021402884d5005a21b44418f9707de0fec22580e515da128c2f18627096a14c47398e79036a10ca010c1a7106a176413a802101220bc408a4023804600a401a80371b2609046be82151b0e003c6c4808510da060c01684d501320fbc13a844b1b2a35c40b888351ae900de00780230052)) (q (ReplayFast.packedGroup 3 0x247378dc3096a05fc7904009801e000c08d800b001a00040428009025a0614514801e801302144308d651b56052c6694001801e000c76f80191dea000400780111d3a000c76f800900323bd400f80170846021c78d83cf0996005478a8c250462047c4df8d89026a0b94119812114b628ec52a837b06cd005600780031dbe006477a84231e3a3c6c1e7815303360b540408d888023003c0018edf00323bd42118f1d004601f418680b31e2a36241048f1b079e08348174009801e000c76f80191dea002478a80111d3a02cc73681fb1e35004600780091e2a10040018edf00323bd421181991e39002600780031dbe) (q (ReplayFast.packedGroup 2 0x1400180011cbe12d40af80270a62078400f4005801217a40068005001608c44df8f6d010e108c01183070cb60eb415c834905ca296c0788b7f208e0a340428013023a0234038400b803200047338dbb096a05fc77c40098002000c00480191dc2397c25a812d004e100400f4009801e0004001811b001a) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35290 : (runProg 6 (evenMask 217) (s35290,get4 s35290 0) p35290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h73 h74 h85 h89 h98 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s35290 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z962 u3 3) u51 51),Z4785,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u34 Z1821 34),Z5996,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2665,Z7082,Z2665,Z2665⟩⟩,⟨⟨Z291,Z3703,Z291,Z291⟩,⟨(R Z1174 u21 21),Z5083,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2048 48),Z6270,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2872,(R Z7276 u74 74),Z2872,Z2872⟩⟩,⟨⟨Z531,Z3870,Z531,Z531⟩,⟨(R u89 Z1389 89),Z5265,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2237,(R (R Z6488 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3103,(R (R Z7577 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z706,Z4289,Z706,Z706⟩,⟨(R u32 Z1573 32),Z5658,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),Z6811,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z178,Z3501,Z178,Z178⟩,⟨Z1011,Z4911,Z1011,Z1011⟩,⟨Z1869,(R Z6102 u74 74),Z1869,Z1869⟩,⟨(R u49 Z2686 49),(R (R Z7115 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z315,Z3765,Z315,Z315⟩,⟨(R u32 Z1206 32),Z5138,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6326,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7338 u21 21) u85 85) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z567,Z3985,Z567,Z567⟩,⟨(R u32 Z1425 32),Z5330,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z6630,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R (R (R Z7673 u21 21) u85 85) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z746,Z4429,Z746,Z746⟩,⟨(R u96 Z1605 96),Z5745,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),Z6885,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,Z5002,Z1029,Z1029⟩,⟨(R u34 Z1943 34),(R Z6150 u118 118),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2757 u50 50),(R Z7164 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z351 u67 67),Z3821,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1244 96),Z5178,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,Z6392,Z2159,Z2159⟩,⟨Z2999,Z7407,Z2999,Z2999⟩⟩,⟨⟨Z626,Z4073,Z626,Z626⟩,⟨Z1476,Z5417,Z1476,Z1476⟩,⟨(R Z2319 u37 37),Z6710,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3181,Z7819,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4609,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z5813,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3378⟩⟩,⟨⟨⟨Z262,Z3639,Z262,Z262⟩,⟨(R Z1119 u21 21),Z5059,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z2015 101),(R Z6208 u74 74),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2822,(R Z7208 u74 74),Z2822,Z2822⟩⟩,⟨⟨Z401,Z3852,Z401,Z401⟩,⟨(R u89 Z1335 89),Z5230,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2214,(R (R Z6460 u21 21) u85 85),Z2214,Z2214⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7506 u21 21) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z659,Z4165,Z659,Z659⟩,⟨(R u32 Z1531 32),Z5540,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z6748 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3233⟩,⟨⟨Z923,Z4713,Z923,Z923⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5883,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7047 u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3455,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4859,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1843,(R Z6012 u118 118),Z1843,Z1843⟩,⟨Z2670,Z7092,Z2670,Z2670⟩⟩,⟨⟨Z295,Z3716,Z295,Z295⟩,⟨Z1191,Z5101,Z1191,Z1191⟩,⟨(R u112 Z2064 112),Z6278,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2888 u118 118),(R Z7288 u74 74),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3878,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1398 89),Z5280,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2241,Z6574,Z2241,Z2241⟩,⟨Z3108,(R (R Z7654 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z721,Z4309,Z721,Z721⟩,⟨(R u32 Z1577 32),Z5692,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z182,Z3508,Z182,Z182⟩,⟨Z1015,Z4926,Z1015,Z1015⟩,⟨(R u101 Z1901 101),Z6114,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z7139,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3773,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1215 32),Z5142,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6348,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2987,(R (R Z7342 u21 21) u85 85),Z2987,Z2987⟩⟩,⟨⟨Z590,Z4017,Z590,Z590⟩,⟨(R u32 Z1432 32),Z5368,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z6652,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3152 u121 121),(R (R Z7677 u21 21) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z764,Z4465,Z764,Z764⟩,⟨(R u32 Z1627 32),Z5760,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),Z6899,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1036,Z5016,Z1036,Z1036⟩,⟨(R (R Z1976 u98 98) u118 118),Z6158,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2795,Z7169,Z2795,Z2795⟩⟩,⟨⟨Z372,Z3827,Z372,Z372⟩,⟨(R u89 Z1281 89),Z5186,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z6402 u21 21) u85 85),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3018,(R (R Z7428 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z633,Z4093,Z633,Z633⟩,⟨(R u89 Z1498 89),Z5459,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u101 Z2329 101),Z6727,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3205 u118 118),(R Z7824 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4637,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z5837,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3385⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3645,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1142 u85 85),Z5063,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2019 101),(R (R Z6216 u74 74) u118 118),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2833,(R Z7218 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z471,Z3856,Z471,Z471⟩,⟨(R u89 Z1342 89),Z5237,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2223,(R (R Z6469 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3056,(R (R Z7510 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨(R Z666 u73 73),Z4193,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1535 32),Z5550,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z6760 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3248⟩,⟨⟨Z927,Z4733,Z927,Z927⟩,⟨(R (R Z1787 u3 3) u33 33),Z5958,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2552 113),(R Z7051 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨Z141,Z3488,Z141,Z141⟩,⟨Z991,Z4865,Z991,Z991⟩,⟨Z1853,(R Z6036 u74 74),Z1853,Z1853⟩,⟨Z2674,(R Z7102 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z299,Z3756,Z299,Z299⟩,⟨(R Z1195 u85 85),Z5108,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2071 112),Z6294,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z7306,Z2946,Z2946⟩⟩,⟨⟨Z548,Z3882,Z548,Z548⟩,⟨(R u89 Z1402 89),Z5298,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2249 48),(R Z6581 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,(R (R Z7658 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z736,Z4345,Z736,Z736⟩,⟨(R u32 Z1581 32),Z5707,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3319⟩⟩,⟨⟨⟨Z186,Z3515,Z186,Z186⟩,⟨Z1019,Z4942,Z1019,Z1019⟩,⟨(R u101 (R Z1918 u97 97) 101),(R (R Z6121 u21 21) u85 85),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2743,Z7143,Z2743,Z2743⟩⟩,⟨⟨Z329,Z3797,Z329,Z329⟩,⟨(R u32 Z1221 32),Z5146,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u34 Z2141 34),(R (R Z6354 u21 21) u85 85),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2991,Z7379,Z2991,Z2991⟩⟩,⟨⟨(R Z613 u74 74),Z4041,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1446 96),Z5380,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z6670,Z2295,Z2295⟩,⟨(R Z3157 u121 121),(R (R (R Z7681 u21 21) u85 85) u118 118),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z771,Z4501,Z771,Z771⟩,⟨(R u32 Z1633 32),Z5771,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2458 48),Z6932,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3351⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3617,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1040,Z5028,Z1040,Z1040⟩,⟨(R Z1998 u37 37),Z6168,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R Z2808 u51 51),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z379,Z3831,Z379,Z379⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5198,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7432 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4109,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1511 89),Z5492,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u101 Z2335 101),Z6739,(R u101 Z2335 101),(R u101 Z2335 101)⟩,(R Z3210 u118 118)⟩,⟨⟨Z894,Z4661,Z894,Z894⟩,⟨(R u96 Z1656 96),Z5852,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z7020,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3394⟩⟩,⟨⟨⟨Z283,Z3656,Z283,Z283⟩,⟨(R (R Z1146 u85 85) u118 118),Z5067,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2028,Z6238,Z2028,Z2028⟩,⟨(R Z2838 u115 115),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3860,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨Z2227,(R (R (R Z6474 u21 21) u85 85) u118 118),Z2227,Z2227⟩,⟨Z3077,Z7553,Z3077,Z3077⟩⟩,⟨⟨Z671,Z4217,Z671,Z671⟩,⟨(R u96 Z1549 96),Z5583,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3258⟩,⟨⟨(R Z931 u81 81),Z4757,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨Z2645,Z7062,Z2645,Z2645⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z1005,Z4900,Z1005,Z1005⟩,⟨(R Z1865 u98 98),(R (R Z6056 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2678 u115 115),(R (R Z7111 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z308,Z3761,Z308,Z308⟩,⟨Z1199,Z5127,Z1199,Z1199⟩,⟨Z2083,(R (R Z6302 u21 21) u85 85),Z2083,Z2083⟩,⟨Z2965,(R (R Z7320 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3886,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1414 32),Z5306,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),Z6590,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3131 u57 57),(R (R Z7669 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z740,Z4389,Z740,Z740⟩,⟨(R u96 Z1601 96),Z5733,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),Z6863,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3323⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3534,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1024,Z4981,Z1024,Z1024⟩,⟨(R u101 (R Z1923 u97 97) 101),Z6142,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2750,Z7155,Z2750,Z2750⟩⟩,⟨⟨Z346,Z3811,Z346,Z346⟩,⟨(R u96 Z1236 96),Z5160,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u34 Z2153 34),Z6376,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2995 u121 121),(R (R Z7399 u21 21) u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z618,Z4057,Z618,Z618⟩,⟨(R u96 Z1456 96),Z5404,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2307,Z6698,Z2307,Z2307⟩,⟨Z3166,(R (R Z7685 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z777,Z4561,Z777,Z777⟩,⟨(R u96 Z1644 96),Z5784,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),Z6955,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3359⟩⟩,⟨⟨⟨Z251,Z3632,Z251,Z251⟩,⟨Z1113,Z5053,Z1113,Z1113⟩,⟨(R u101 Z2007 101),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2815,(R Z7186 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z385,Z3847,Z385,Z385⟩,⟨Z1324,Z5213,Z1324,Z1324⟩,⟨Z2205,Z6448,Z2205,Z2205⟩,⟨Z3044,Z7497,Z3044,Z3044⟩⟩,⟨⟨Z647,Z4141,Z647,Z647⟩,⟨(R u32 Z1521 32),Z5505,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,Z6744,Z2340,Z2340⟩,Z3226⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4681,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5869,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2484 112),(R Z7040 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3412⟩⟩,⟨⟨⟨Z287,Z3679,Z287,Z287⟩,⟨(R Z1169 u21 21),Z5071,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2041 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2862,(R (R (R Z7237 u21 21) u74 74) u85 85),Z2862,Z2862⟩⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨(R Z1381 u25 25),Z5261,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2231,(R (R Z6480 u21 21) u85 85),Z2231,Z2231⟩,⟨Z3087,(R (R (R Z7573 u21 21) u85 85) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z679,Z4245,Z679,Z679⟩,⟨(R u96 Z1559 96),Z5624,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),Z6800,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3262⟩,⟨⟨Z936,Z4773,Z936,Z936⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z5981 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7066,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3451,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z967,Z4828,Z967,Z967⟩,⟨(R u34 Z1822 34),Z6002,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2666,(R (R Z7083 u21 21) u85 85),Z2666,Z2666⟩⟩,⟨⟨Z292,Z3704,Z292,Z292⟩,⟨Z1180,Z5091,Z1180,Z1180⟩,⟨(R u48 Z2050 48),Z6272,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2873,(R Z7277 u74 74),Z2873,Z2873⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3874,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1390 89),Z5266,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2238,(R (R Z6489 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3104,Z7598,Z3104,Z3104⟩⟩,⟨⟨(R Z718 u74 74),Z4297,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1574 32),Z5671,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),(R Z6813 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z179,Z3503,Z179,Z179⟩,⟨Z1012,Z4916,Z1012,Z1012⟩,⟨(R Z1870 u98 98),(R Z6104 u74 74),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2692 49),(R (R Z7116 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z316,Z3767,Z316,Z316⟩,⟨(R u32 Z1209 32),Z5139,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6328,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2983,(R (R Z7339 u21 21) u85 85),Z2983,Z2983⟩⟩,⟨⟨Z568,Z3989,Z568,Z568⟩,⟨(R u32 Z1426 32),Z5342,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z6632,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3146,(R (R Z7674 u21 21) u85 85),Z3146,Z3146⟩⟩,⟨⟨Z748,Z4433,Z748,Z748⟩,⟨(R u96 Z1606 96),Z5746,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),Z6887,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3566,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1030,Z5007,Z1030,Z1030⟩,⟨(R Z1948 u37 37),(R Z6151 u118 118),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z2759 u50 50),(R Z7165 u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z352 u67 67),Z3823,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1245 96),Z5183,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2165,Z6394,Z2165,Z2165⟩,⟨Z3005,(R (R Z7411 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z627,Z4077,Z627,Z627⟩,⟨Z1482,Z5427,Z1482,Z1482⟩,⟨(R u101 Z2326 101),Z6713,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3182,Z7820,Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4613,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z5815,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3380⟩⟩,⟨⟨⟨Z263,Z3641,Z263,Z263⟩,⟨Z1121,Z5060,Z1121,Z1121⟩,⟨(R u101 Z2016 101),(R Z6210 u74 74),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2823,(R Z7211 u74 74),Z2823,Z2823⟩⟩,⟨⟨Z403,Z3853,Z403,Z403⟩,⟨(R u89 Z1337 89),Z5233,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2217,(R (R Z6465 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3052,(R (R (R Z7507 u21 21) u85 85) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z660,Z4177,Z660,Z660⟩,⟨(R u32 Z1532 32),Z5541,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z6751 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3234⟩,⟨⟨Z924,Z4717,Z924,Z924⟩,⟨Z1765,(R Z5887 u74 74),Z1765,Z1765⟩,⟨(R u113 Z2507 113),(R (R Z7048 u74 74) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4861,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1850,Z6018,Z1850,Z1850⟩,⟨Z2671,Z7094,Z2671,Z2671⟩⟩,⟨⟨Z296,Z3719,Z296,Z296⟩,⟨Z1192,Z5103,Z1192,Z1192⟩,⟨(R u112 Z2065 112),Z6282,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2890 u118 118),(R Z7290 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3879,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1399 89),Z5284,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2243 48),Z6576,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R (R (R Z7655 u21 21) u85 85) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R Z723 u74 74),Z4317,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1578 32),Z5702,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z183,Z3510,Z183,Z183⟩,⟨Z1016,Z4927,Z1016,Z1016⟩,⟨(R u101 Z1905 101),Z6116,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2736,(R Z7140 u118 118),Z2736,Z2736⟩⟩,⟨⟨(R Z323 u3 3),Z3774,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1216 32),Z5143,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6350,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2988,Z7368,Z2988,Z2988⟩⟩,⟨⟨Z591,Z4021,Z591,Z591⟩,⟨(R u96 Z1440 96),Z5375,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),(R Z6656 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3153 u121 121),(R (R (R Z7678 u21 21) u85 85) u118 118),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z765,Z4477,Z765,Z765⟩,⟨(R u32 Z1628 32),Z5764,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3614,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1037,Z5017,Z1037,Z1037⟩,⟨Z1977,Z6160,Z1977,Z1977⟩,⟨Z2796,Z7170,Z2796,Z2796⟩⟩,⟨⟨Z375,Z3828,Z375,Z375⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5189,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z6403 u21 21) u85 85),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7429 u21 21) u85 85) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z634,Z4097,Z634,Z634⟩,⟨(R u89 Z1499 89),Z5462,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u101 Z2330 101),(R Z6731 u74 74),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3206 u118 118),(R Z7825 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4645,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1653 96),Z5841,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3388⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3647,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5064,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2020,(R Z6218 u74 74),Z2020,Z2020⟩,⟨(R Z2834 u115 115),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z472,Z3857,Z472,Z472⟩,⟨Z1348,Z5242,Z1348,Z1348⟩,⟨Z2224,(R (R Z6470 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3061,(R (R Z7511 u21 21) u85 85),Z3061,Z3061⟩⟩,⟨⟨(R Z667 u73 73),Z4197,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1546 96),Z5564,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z6761 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3251⟩,⟨⟨Z928,Z4734,Z928,Z928⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5962 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2557 113),(R Z7052 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨Z158,Z3489,Z158,Z158⟩,⟨Z992,Z4866,Z992,Z992⟩,⟨Z1854,(R (R Z6053 u21 21) u85 85),Z1854,Z1854⟩,⟨(R Z2675 u115 115),Z7104,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨(R Z1196 u85 85),Z5110,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2073 112),Z6298,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,(R (R Z7308 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z557,Z3883,Z557,Z557⟩,⟨Z1403,Z5303,Z1403,Z1403⟩,⟨(R u48 Z2254 48),(R Z6582 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3126 u57 57),(R (R Z7659 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z737,Z4353,Z737,Z737⟩,⟨(R u32 Z1582 32),Z5712,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3320⟩⟩,⟨⟨⟨Z187,Z3527,Z187,Z187⟩,⟨Z1021,Z4956,Z1021,Z1021⟩,⟨(R u101 (R Z1919 u97 97) 101),(R (R Z6122 u21 21) u85 85),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2744,Z7144,Z2744,Z2744⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨(R u96 Z1229 96),Z5147,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u34 Z2144 34),(R (R Z6355 u21 21) u85 85),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2992,Z7386,Z2992,Z2992⟩⟩,⟨⟨(R Z614 u74 74),Z4045,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1450 96),Z5381,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2301,Z6672,Z2301,Z2301⟩,⟨Z3158,(R (R Z7682 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z773,Z4509,Z773,Z773⟩,⟨(R u32 Z1636 32),Z5772,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3352⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3618,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1041,Z5036,Z1041,Z1041⟩,⟨Z2002,(R Z6172 u74 74),Z2002,Z2002⟩,⟨(R Z2809 u51 51),(R Z7179 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z380,Z3832,Z380,Z380⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5203,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2197,Z6428,Z2197,Z2197⟩,⟨Z3031,(R (R Z7433 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R Z641 u9 9),Z4113,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R Z1516 u85 85),Z5493,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u101 Z2336 101),Z6741,(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3211⟩,⟨⟨(R Z904 u2 2),Z4665,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1657 96),Z5857,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z7034,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3395⟩⟩,⟨⟨⟨Z284,Z3658,Z284,Z284⟩,⟨(R Z1147 u118 118),Z5068,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2035 48),Z6240,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2839 u115 115),(R (R (R Z7234 u21 21) u74 74) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3861,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨Z2228,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2228,Z2228⟩,⟨Z3078,(R (R Z7569 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z676,Z4221,Z676,Z676⟩,⟨(R u96 Z1556 96),Z5586,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),Z6777,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3259⟩,⟨⟨(R Z932 u81 81),Z4758,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5974,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2646,(R Z7063 u118 118),Z2646,Z2646⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3496,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1008,Z4903,Z1008,Z1008⟩,⟨(R Z1866 u98 98),Z6080,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2679 u115 115),(R (R Z7112 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z309,Z3762,Z309,Z309⟩,⟨(R Z1200 u85 85),Z5128,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2084,(R (R Z6303 u21 21) u85 85),Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7334 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z3973,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1418 32),Z5308,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),Z6596,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3133,(R (R Z7670 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z741,Z4405,Z741,Z741⟩,⟨(R u96 Z1602 96),Z5738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),Z6865,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3324⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3536,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1025,Z4984,Z1025,Z1025⟩,⟨Z1924,Z6144,Z1924,Z1924⟩,⟨Z2754,Z7156,Z2754,Z2754⟩⟩,⟨⟨(R Z347 u67 67),Z3813,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1238 96),Z5164,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u34 Z2154 34),Z6378,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2996 u121 121),Z7402,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z620,Z4061,Z620,Z620⟩,⟨(R u96 Z1457 96),Z5405,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,Z6700,Z2308,Z2308⟩,⟨Z3167,(R (R Z7686 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4565,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),Z5785,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3361⟩⟩,⟨⟨⟨Z256,Z3633,Z256,Z256⟩,⟨Z1114,Z5056,Z1114,Z1114⟩,⟨Z2009,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2009,Z2009⟩,⟨Z2816,(R Z7187 u74 74),Z2816,Z2816⟩⟩,⟨⟨Z386,Z3848,Z386,Z386⟩,⟨Z1327,Z5217,Z1327,Z1327⟩,⟨Z2206,(R (R Z6457 u21 21) u85 85),Z2206,Z2206⟩,⟨(R (R Z3046 u115 115) u121 121),Z7500,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,⟨(R u32 Z1522 32),Z5508,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u101 Z2341 101),Z6745,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3228⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4685,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5870,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2485 112),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3413⟩⟩,⟨⟨⟨Z288,Z3680,Z288,Z288⟩,⟨(R Z1170 u21 21),Z5072,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u48 Z2044 48),(R (R Z6247 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2864,(R Z7262 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z518,Z3866,Z518,Z518⟩,⟨(R Z1382 u25 25),Z5262,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2233,(R (R Z6482 u21 21) u85 85),Z2233,Z2233⟩,⟨Z3092,(R (R Z7574 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z680,Z4249,Z680,Z680⟩,⟨(R u96 Z1560 96),Z5647,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),Z6802,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3264⟩,⟨⟨(R Z958 u51 51),Z4774,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1818,(R (R Z5982 u21 21) u85 85),Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),Z7067,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z4848,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨Z2668,Z7086,Z2668,Z2668⟩⟩,⟨⟨Z293,Z3706,Z293,Z293⟩,⟨Z1181,Z5097,Z1181,Z1181⟩,⟨(R u112 Z2058 112),(R Z6274 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2876,(R Z7280 u74 74),Z2876,Z2876⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3875,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1394,Z5267,Z1394,Z1394⟩,⟨Z2239,(R (R Z6490 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3105,(R Z7600 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z719 u74 74),Z4301,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1575 32),Z5679,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),Z6816,(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z180,Z3505,Z180,Z180⟩,⟨Z1013,Z4919,Z1013,Z1013⟩,⟨(R u101 Z1899 101),Z6106,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 Z2718 113),(R (R Z7117 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z320,Z3769,Z320,Z320⟩,⟨(R u32 Z1210 32),Z5140,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,Z6336,Z2110,Z2110⟩,⟨Z2984,(R (R Z7340 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z573,Z3993,Z573,Z573⟩,⟨(R u32 Z1430 32),Z5362,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z6644,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,(R (R Z7675 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z749,Z4441,Z749,Z749⟩,⟨(R u96 Z1607 96),Z5749,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3572,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1031,Z5012,Z1031,Z1031⟩,⟨(R u101 Z1954 101),Z6154,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2787,(R Z7166 u118 118),Z2787,Z2787⟩⟩,⟨⟨Z353,Z3824,Z353,Z353⟩,⟨(R u96 Z1247 96),Z5184,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2168,Z6396,Z2168,Z2168⟩,⟨Z3006,(R (R Z7425 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,⟨(R (R Z1488 u21 21) u25 25),Z5429,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2327,Z6718,Z2327,Z2327⟩,⟨Z3184,Z7821,Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4617,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z5816,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3382⟩⟩,⟨⟨⟨Z267,Z3642,Z267,Z267⟩,⟨Z1133,Z5061,Z1133,Z1133⟩,⟨(R u101 Z2017 101),(R Z6212 u74 74),(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2827,(R Z7212 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,⟨(R u89 Z1338 89),Z5234,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2218,(R (R Z6466 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3054,(R (R Z7508 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z664,Z4185,Z664,Z664⟩,⟨(R u32 Z1533 32),Z5543,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3235⟩,⟨⟨Z925,Z4721,Z925,Z925⟩,⟨Z1770,(R Z5934 u118 118),Z1770,Z1770⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R Z7049 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z4862,Z989,Z989⟩,⟨Z1851,Z6020,Z1851,Z1851⟩,⟨Z2672,(R (R Z7095 u21 21) u85 85),Z2672,Z2672⟩⟩,⟨⟨Z297,Z3724,Z297,Z297⟩,⟨Z1193,Z5104,Z1193,Z1193⟩,⟨(R u112 Z2067 112),Z6288,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2891,(R (R Z7295 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z544,Z3880,Z544,Z544⟩,⟨(R u89 Z1400 89),Z5287,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2247 48),Z6578,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3114,(R (R Z7656 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨Z724,Z4333,Z724,Z724⟩,⟨(R u32 Z1579 32),Z5704,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3317⟩⟩,⟨⟨⟨Z184,Z3512,Z184,Z184⟩,⟨Z1017,Z4932,Z1017,Z1017⟩,⟨(R u101 Z1911 101),Z6118,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2737,Z7141,Z2737,Z2737⟩⟩,⟨⟨(R Z326 u3 3),Z3793,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1218 32),Z5144,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z6352,Z2136,Z2136⟩,⟨Z2989,Z7377,Z2989,Z2989⟩⟩,⟨⟨Z600,Z4033,Z600,Z600⟩,⟨(R u96 Z1444 96),Z5376,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z6664,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3154 u121 121),(R (R (R Z7679 u21 21) u85 85) u118 118),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z767,Z4485,Z767,Z767⟩,⟨(R u32 Z1629 32),Z5767,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2456 48),(R (R Z6920 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3615,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1038,Z5019,Z1038,Z1038⟩,⟨Z1995,Z6162,Z1995,Z1995⟩,⟨Z2797,Z7171,Z2797,Z2797⟩⟩,⟨⟨Z377,Z3829,Z377,Z377⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5192,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6404 u21 21) u85 85),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7430 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z638,Z4101,Z638,Z638⟩,⟨(R u89 Z1504 89),Z5472,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u101 Z2332 101),Z6732,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3207,Z7828,Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4649,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1654 96),Z5848,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3392⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3649,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5065,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2021,(R Z6224 u74 74),Z2021,Z2021⟩,⟨(R Z2835 u115 115),(R (R (R Z7231 u21 21) u74 74) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z475,Z3858,Z475,Z475⟩,⟨Z1351,Z5247,Z1351,Z1351⟩,⟨Z2225,(R (R Z6472 u21 21) u85 85),Z2225,Z2225⟩,⟨Z3067,Z7532,Z3067,Z3067⟩⟩,⟨⟨(R Z669 u73 73),Z4201,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1547 96),Z5570,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R Z6762 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3252⟩,⟨⟨Z929,Z4741,Z929,Z929⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5964 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z7056 u21 21) u85 85),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨Z159,Z3491,Z159,Z159⟩,⟨Z993,Z4875,Z993,Z993⟩,⟨Z1863,(R (R Z6054 u21 21) u85 85),Z1863,Z1863⟩,⟨(R Z2676 u115 115),Z7106,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z302,Z3759,Z302,Z302⟩,⟨(R Z1197 u85 85),Z5116,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2074 112),Z6300,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,Z7311,Z2959,Z2959⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3884,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1406,Z5304,Z1406,Z1406⟩,⟨(R u48 Z2255 48),(R Z6584 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3127 u57 57),(R (R Z7667 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z738,Z4357,Z738,Z738⟩,⟨(R u96 Z1599 96),Z5720,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3321⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3528,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1022,Z4965,Z1022,Z1022⟩,⟨(R u101 (R Z1920 u97 97) 101),(R (R Z6124 u21 21) u85 85),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2748,Z7152,Z2748,Z2748⟩⟩,⟨⟨Z335,Z3800,Z335,Z335⟩,⟨(R u96 Z1232 96),Z5148,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u34 Z2145 34),(R (R Z6356 u21 21) u85 85),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2993 u121 121),Z7393,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z616,Z4049,Z616,Z616⟩,⟨(R u96 Z1451 96),Z5389,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,(R Z6680 u118 118),Z2302,Z2302⟩,⟨Z3163,(R (R Z7683 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z774,Z4537,Z774,Z774⟩,⟨(R u32 Z1642 32),Z5775,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3353⟩⟩,⟨⟨⟨Z247,Z3619,Z247,Z247⟩,⟨Z1095,Z5039,Z1095,Z1095⟩,⟨(R u101 Z2004 101),(R Z6174 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2810 u51 51),(R Z7181 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z382,Z3842,Z382,Z382⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨Z2203,Z6440,Z2203,Z2203⟩,⟨Z3032,(R (R Z7489 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨(R Z643 u9 9),Z4117,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1519,Z5501,Z1519,Z1519⟩,⟨(R u101 Z2338 101),Z6742,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3222⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4669,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5862,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z7037 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3397⟩⟩,⟨⟨⟨Z285,Z3660,Z285,Z285⟩,⟨Z1148,Z5069,Z1148,Z1148⟩,⟨(R u48 Z2038 48),Z6244,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3862,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1378,Z5259,Z1378,Z1378⟩,⟨Z2229,(R (R Z6477 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3080,(R (R Z7571 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z677,Z4237,Z677,Z677⟩,⟨(R u96 Z1557 96),Z5597,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3260⟩,⟨⟨(R Z933 u81 81),Z4763,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5976,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2647,Z7064,Z2647,Z2647⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3498,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1009,Z4904,Z1009,Z1009⟩,⟨(R Z1867 u98 98),(R Z6084 u118 118),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2681,(R (R (R Z7113 u21 21) u85 85) u118 118),Z2681,Z2681⟩⟩,⟨⟨Z310,Z3763,Z310,Z310⟩,⟨Z1201,Z5133,Z1201,Z1201⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6304 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7336 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3977,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1419 32),Z5309,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z6598,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3135,(R (R Z7671 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z742,Z4409,Z742,Z742⟩,⟨(R u96 Z1603 96),Z5743,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),Z6867,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3325⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3540,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1027,Z4992,Z1027,Z1027⟩,⟨(R u34 Z1936 34),Z6148,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R Z2755 u50 50),Z7161,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z348 u67 67),Z3816,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1241 96),Z5167,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2155,Z6380,Z2155,Z2155⟩,⟨(R Z2997 u121 121),Z7405,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z621,Z4065,Z621,Z621⟩,⟨(R u96 Z1458 96),Z5413,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,Z6704,Z2311,Z2311⟩,⟨Z3175,(R (R Z7687 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4577,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z5786,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),Z6962,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3372⟩⟩,⟨⟨⟨Z257,Z3635,Z257,Z257⟩,⟨(R Z1116 u21 21),Z5057,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2010,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2010,Z2010⟩,⟨Z2817,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z398,Z3849,Z398,Z398⟩,⟨(R Z1328 u25 25),Z5221,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2209,(R (R Z6458 u21 21) u85 85),Z2209,Z2209⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7503 u21 21) u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z654,Z4153,Z654,Z654⟩,⟨(R u32 Z1523 32),Z5511,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2344,Z6746,Z2344,Z2344⟩,Z3229⟩,⟨⟨Z920,Z4689,Z920,Z920⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5871,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2487 112),(R Z7044 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3415⟩⟩,⟨⟨⟨Z289,Z3697,Z289,Z289⟩,⟨(R Z1172 u21 21),Z5077,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2045 48),Z6260,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,(R Z7264 u74 74),Z2865,Z2865⟩⟩,⟨⟨Z519,Z3868,Z519,Z519⟩,⟨(R Z1383 u25 25),Z5263,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2235,(R (R Z6484 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3100,(R (R Z7575 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z695,Z4253,Z695,Z695⟩,⟨(R u96 Z1561 96),Z5649,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4775,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u34 Z1819 34),(R (R Z5983 u21 21) u85 85),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7070 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3454,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4854,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1834 34),Z6008,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2669,(R Z7090 u118 118),Z2669,Z2669⟩⟩,⟨⟨Z294,Z3708,Z294,Z294⟩,⟨Z1184,Z5100,Z1184,Z1184⟩,⟨(R u112 Z2061 112),(R Z6276 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2887 u118 118),(R (R Z7284 u74 74) u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z535 u9 9),Z3877,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u89 Z1397 89),Z5272,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2240,(R (R Z6492 u21 21) u85 85),Z2240,Z2240⟩,⟨Z3107,(R (R Z7653 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨(R Z720 u74 74),Z4305,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1576 32),Z5686,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z181,Z3506,Z181,Z181⟩,⟨Z1014,Z4920,Z1014,Z1014⟩,⟨(R u101 Z1900 101),Z6110,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R u113 (R u101 Z2719 101) 113),Z7138,(R u113 (R u101 Z2719 101) 113),(R u113 (R u101 Z2719 101) 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3771,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1212 32),Z5141,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6338,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2985,(R (R Z7341 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z588,Z4009,Z588,Z588⟩,⟨(R u32 Z1431 32),Z5363,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z6648,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3151,(R (R Z7676 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z761,Z4457,Z761,Z761⟩,⟨(R u96 Z1608 96),Z5752,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),Z6894,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3333⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3589,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨Z1034,Z5014,Z1034,Z1034⟩,⟨(R u101 Z1959 101),Z6156,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2789,Z7167,Z2789,Z2789⟩⟩,⟨⟨Z354,Z3826,Z354,Z354⟩,⟨Z1250,Z5185,Z1250,Z1250⟩,⟨(R Z2183 u98 98),(R (R Z6401 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3009,(R (R Z7427 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z632,Z4085,Z632,Z632⟩,⟨(R Z1489 u25 25),Z5453,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2328,(R (R Z6719 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3203,(R Z7823 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4633,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),Z5833,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3384⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3644,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1138,Z5062,Z1138,Z1138⟩,⟨(R u101 Z2018 101),(R (R Z6214 u74 74) u118 118),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2828,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2828,Z2828⟩⟩,⟨⟨Z405,Z3855,Z405,Z405⟩,⟨(R u89 Z1340 89),Z5236,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2219,(R (R Z6468 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3055,(R (R Z7509 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨(R Z665 u73 73),Z4189,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1534 32),Z5547,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R Z6757 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3236⟩,⟨⟨Z926,Z4725,Z926,Z926⟩,⟨(R (R Z1786 u33 33) u51 51),Z5951,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2550 113),(R Z7050 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3465,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z990,Z4863,Z990,Z990⟩,⟨Z1852,Z6026,Z1852,Z1852⟩,⟨Z2673,Z7098,Z2673,Z2673⟩⟩,⟨⟨Z298,Z3735,Z298,Z298⟩,⟨Z1194,Z5105,Z1194,Z1194⟩,⟨(R u112 Z2070 112),Z6290,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2892 u118 118),Z7305,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z545,Z3881,Z545,Z545⟩,⟨(R u89 Z1401 89),Z5293,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2248 48),Z6580,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,(R (R Z7657 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z735,Z4341,Z735,Z735⟩,⟨(R u32 Z1580 32),Z5706,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3318⟩⟩,⟨⟨⟨Z185,Z3514,Z185,Z185⟩,⟨Z1018,Z4938,Z1018,Z1018⟩,⟨(R u101 Z1912 101),Z6120,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2742,Z7142,Z2742,Z2742⟩⟩,⟨⟨Z328,Z3794,Z328,Z328⟩,⟨(R u32 Z1219 32),Z5145,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2138 34),(R (R Z6353 u21 21) u85 85),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2990,(R Z7378 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z612 u74 74),Z4037,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1445 96),Z5378,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),Z6668,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3156 u121 121),(R (R (R Z7680 u21 21) u85 85) u118 118),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z768,Z4489,Z768,Z768⟩,⟨(R u32 Z1631 32),Z5770,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2457 48),Z6925,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3616,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1039,Z5020,Z1039,Z1039⟩,⟨Z1996,Z6166,Z1996,Z1996⟩,⟨Z2807,Z7172,Z2807,Z2807⟩⟩,⟨⟨Z378,Z3830,Z378,Z378⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5197,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6424,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7431 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4105,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 Z1505 89),Z5480,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2333,(R (R Z6736 u21 21) u85 85),Z2333,Z2333⟩,⟨(R Z3208 u118 118),Z7830,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z883,Z4657,Z883,Z883⟩,⟨(R u96 Z1655 96),Z5849,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z7019,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3393⟩⟩,⟨⟨⟨Z276,Z3651,Z276,Z276⟩,⟨(R (R Z1145 u85 85) u118 118),Z5066,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2022,(R Z6228 u74 74),Z2022,Z2022⟩,⟨(R Z2836 u115 115),(R (R (R Z7232 u21 21) u74 74) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z478,Z3859,Z478,Z478⟩,⟨(R Z1359 u74 74),Z5253,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2226,(R (R (R Z6473 u21 21) u85 85) u118 118),Z2226,Z2226⟩,⟨Z3075,Z7549,Z3075,Z3075⟩⟩,⟨⟨(R Z670 u73 73),Z4205,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1548 96),Z5582,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z6763 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3255⟩,⟨⟨(R Z930 u81 81),Z4751,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5966,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2628,Z7061,Z2628,Z2628⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨Z160,Z3493,Z160,Z160⟩,⟨Z999,Z4883,Z999,Z999⟩,⟨Z1864,(R (R Z6055 u21 21) u85 85),Z1864,Z1864⟩,⟨(R Z2677 u115 115),(R (R Z7109 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z303,Z3760,Z303,Z303⟩,⟨(R Z1198 u85 85),Z5122,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2076 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,Z7316,Z2962,Z2962⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3885,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1411,Z5305,Z1411,Z1411⟩,⟨(R u48 Z2259 48),Z6588,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3130 u57 57),(R (R (R Z7668 u21 21) u85 85) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z739,Z4361,Z739,Z739⟩,⟨(R u96 Z1600 96),Z5727,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),Z6849,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3322⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3531,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1023,Z4978,Z1023,Z1023⟩,⟨(R u101 (R Z1922 u97 97) 101),Z6134,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2749,(R Z7153 u118 118),Z2749,Z2749⟩⟩,⟨⟨Z336,Z3810,Z336,Z336⟩,⟨(R u96 Z1235 96),Z5152,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2146,Z6366,Z2146,Z2146⟩,⟨(R Z2994 u121 121),Z7398,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z4053,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1452 96),Z5397,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,(R Z6686 u118 118),Z2305,Z2305⟩,⟨Z3165,(R (R Z7684 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z775,Z4541,Z775,Z775⟩,⟨(R u96 Z1643 96),Z5776,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2463 48),Z6953,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3357⟩⟩,⟨⟨⟨Z249,Z3620,Z249,Z249⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R u101 Z2006 101),(R Z6182 u74 74),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R Z2813 u51 51),(R Z7184 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z383,Z3843,Z383,Z383⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨Z2204,Z6446,Z2204,Z2204⟩,⟨Z3035,Z7492,Z3035,Z3035⟩⟩,⟨⟨(R Z644 u9 9),Z4121,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1520 32),Z5502,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u101 Z2339 101),(R Z6743 u118 118),(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3224⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4677,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u34 Z1723 34),Z5868,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2483 112),(R Z7039 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3399⟩⟩,⟨⟨⟨Z286,Z3672,Z286,Z286⟩,⟨Z1167,Z5070,Z1167,Z1167⟩,⟨(R u48 Z2039 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2841,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3863,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1380,Z5260,Z1380,Z1380⟩,⟨Z2230,(R (R Z6478 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3086,(R (R Z7572 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨Z678,Z4241,Z678,Z678⟩,⟨(R u96 Z1558 96),Z5603,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3261⟩,⟨⟨(R Z934 u81 81),Z4769,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5980,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2648,Z7065,Z2648,Z2648⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3500,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1010,Z4910,Z1010,Z1010⟩,⟨(R Z1868 u98 98),Z6092,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2682 49),(R (R Z7114 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z3764,Z314,Z314⟩,⟨(R u32 Z1203 32),Z5137,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6322,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7337 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z3981,Z565,Z565⟩,⟨(R u32 Z1424 32),Z5312,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2273 112),Z6600,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3140,(R (R Z7672 u21 21) u85 85),Z3140,Z3140⟩⟩,⟨⟨Z743,Z4417,Z743,Z743⟩,⟨(R u96 Z1604 96),Z5744,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),Z6868,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3326⟩⟩,⟨⟨⟨Z194,Z3542,Z194,Z194⟩,⟨Z1028,Z5001,Z1028,Z1028⟩,⟨(R u34 Z1937 34),(R Z6149 u118 118),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2756 u50 50),(R Z7163 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z349 u67 67),Z3820,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1242 96),Z5173,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u34 Z2156 34),(R Z6384 u118 118),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2998,(R Z7406 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z622,Z4069,Z622,Z622⟩,⟨Z1466,Z5414,Z1466,Z1466⟩,⟨Z2314,Z6708,Z2314,Z2314⟩,⟨Z3176,(R Z7818 u118 118),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4605,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z5788,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3375⟩⟩,⟨⟨⟨Z261,Z3637,Z261,Z261⟩,⟨(R Z1117 u21 21),Z5058,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z2014 101),(R Z6198 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2821,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z400,Z3850,Z400,Z400⟩,⟨Z1333,Z5224,Z1333,Z1333⟩,⟨Z2212,(R (R Z6459 u21 21) u85 85),Z2212,Z2212⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7505 u21 21) u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z658,Z4161,Z658,Z658⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),Z6747,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3232⟩,⟨⟨Z922,Z4709,Z922,Z922⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5872,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u49 Z2501 49),(R Z7046 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3417⟩⟩,⟨⟨⟨Z290,Z3699,Z290,Z290⟩,⟨Z1173,Z5078,Z1173,Z1173⟩,⟨(R u48 Z2047 48),Z6268,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,(R (R Z7273 u74 74) u118 118),Z2866,Z2866⟩⟩,⟨⟨Z522,Z3869,Z522,Z522⟩,⟨(R u89 Z1388 89),Z5264,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2236,(R (R Z6486 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3101,(R (R Z7576 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z697,Z4285,Z697,Z697⟩,⟨Z1572,Z5652,Z1572,Z1572⟩,⟨(R u112 Z2387 112),Z6809,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4779,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u34 Z1820 34),Z5994,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7079,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35290 ok35290)
