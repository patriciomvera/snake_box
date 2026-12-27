import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21191 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9371846801737359360040) (lf 548869) (lf 548869)) (node (lf 16443220149) (lf 7453223270889304653832) (lf 16443220149) (lf 16443220149)) (node (lf 16711884953) (lf 7453367395972985421850) (lf 16711884953) (lf 16711884953)) (lf 3227955)) (node (node (lf 14295474329) (lf 8855401027962940342330) (lf 14295474329) (lf 14295474329)) (node (lf 16980091061) (lf 107763145932836) (lf 16980091061) (lf 16980091061)) (node (lf 1056857) (lf 9224254840246463135794) (lf 1056857) (lf 1056857)) (lf 3178861)) (node (node (lf 52228882915351) (lf 16375881844) (lf 52228882915351) (lf 52228882915351)) (node (lf 40136939708425) (lf 7748308128972945932302) (lf 40136939708425) (lf 40136939708425)) (lf 139104664330421) (lf 6862891440528599253016)) (node (node (lf 3288703013) (lf 141300398407748) (lf 3288703013) (lf 3288703013)) (node (lf 5436448785) (lf 6567779563046216957974) (lf 5436448785) (lf 5436448785)) (lf 2105597) (lf 8043744272225569259548))) (node (node (node (lf 9740205152083120300036) (lf 7600878309163263246382) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3825655861) (lf 1125974681821167624) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855819) (lf 1125984577426096154) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 100615985504407) (lf 9372081008709192351820) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325167) (lf 16375513126) (lf 17114325167) (lf 17114325167)) (node (lf 2900034) (lf 9224434984231558283314) (lf 2900034) (lf 2900034)) (lf 3375481)) (node (node (lf 1318945) (lf 1125977980355747854) (lf 1318945) (lf 1318945)) (node (lf 1486237360290619458) (lf 738668411193950222) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 139654621479094) (lf 6715326497336932417564)) (node (node (lf 104465417232526) (lf 141300801060938) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522266157846519874) (lf 7453367393773962166294) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3482023) (lf 7600842271570151194654))) (node (node (node (lf 43433863553039) (lf 8855401021365870575662) (lf 43433863553039) (lf 43433863553039)) (node (lf 33539064487963) (lf 111060204470286) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241755165) (lf 7748434241857140441124) (lf 6241755165) (lf 6241755165)) (lf 3457357)) (node (node (lf 7969822190145161576584) (lf 725157614459142152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515681) (lf 13154238532) (lf 1515681) (lf 1515681)) (node (lf 139104396091565) (lf 7382827078) (lf 139104396091565) (lf 139104396091565)) (lf 3539325)) (node (node (lf 1315079681447600132) (lf 1157522971104264218) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 130305886871749) (lf 945833992576876558) (lf 130305886871749) (lf 130305886871749)) (lf 139654890217690) (lf 9297933718055750565916)) (node (node (lf 11879702673) (lf 1157562559026380908) (lf 11879702673) (lf 11879702673)) (node (lf 14564368581) (lf 945838392502534166) (lf 14564368581) (lf 14564368581)) (lf 3490073) (lf 8855274911780210950174))) (node (node (node (lf 936845490254913678) (lf 9298113876334496874550) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9224227824150620029082) (lf 134150485868566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604055) (lf 9224281854147646013476) (lf 8523604055) (lf 8523604055)) (lf 3318163)) (node (node (lf 120409073901723) (lf 11007172644) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953832472922519257092) (lf 129756465823826) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 62129856946281) (lf 6862891436130552741904)) (node (node (lf 57727112224777) (lf 141301337702438) (lf 57727112224777) (lf 57727112224777)) (node (lf 61029271330831) (lf 78072708399118) (lf 61029271330831) (lf 61029271330831)) (lf 9445872513899808129212) (lf 7527109337371195686940)) (node (node (lf 102266662445202) (lf 7231763262812585050120) (lf 102266662445202) (lf 102266662445202)) (node (lf 5973401673) (lf 9224110711864247484442) (lf 5973401673) (lf 5973401673)) (lf 3326245) (lf 8043744273325080887326)))) (node (node (node (node (lf 2483101701) (lf 7600842279266732589100) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 945830694041731080) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626341195859) (lf 882790196742488090) (lf 67626341195859) (lf 67626341195859)) (lf 3391797)) (node (node (lf 116558702772370) (lf 9371927876426256826426) (lf 116558702772370) (lf 116558702772370)) (node (lf 4228341791) (lf 11006705700) (lf 4228341791) (lf 4228341791)) (node (lf 1827033) (lf 97863917420594) (lf 1827033) (lf 1827033)) (lf 3285391)) (node (node (lf 86441664369572614550798358) (lf 1157509776159227918) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99135754527527676485861384) (lf 6051225688587089690638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 138554908508340) (lf 6715371531134182948888)) (node (node (lf 130304812884133) (lf 111061479538758) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448525) (lf 738672809240461334) (lf 14027448525) (lf 14027448525)) (lf 3195139) (lf 8855419025868775440412))) (node (node (node (lf 110512261243017) (lf 8855274920576303972398) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639449) (lf 8707809033486695284744) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675210) (lf 882795691481808932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162439)) (node (node (lf 819742003801809042) (lf 9298122900026426048596) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1056829) (lf 111062620389426) (lf 1056829) (lf 1056829)) (node (lf 66527500509225) (lf 1126007667170000964) (lf 66527500509225) (lf 66527500509225)) (lf 3473785)) (node (node (lf 270353) (lf 882787998994300950) (lf 270353) (lf 270353)) (node (lf 120410416439435) (lf 882783596853903374) (lf 120410416439435) (lf 120410416439435)) (lf 113643749955257345633878072) (lf 7822131141761518780444)) (node (node (lf 104465417232526) (lf 115459526344786) (lf 104465417232526) (lf 104465417232526)) (node (lf 119860996235410) (lf 882787997719232534) (lf 119860996235410) (lf 119860996235410)) (lf 3293449) (lf 6862999530218191224862))) (node (node (node (lf 87420906365067) (lf 9371927869829187059758) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228341787) (lf 9530359822) (lf 4228341787) (lf 4228341787)) (node (lf 16980353243) (lf 9224173767756588924964) (lf 16980353243) (lf 16980353243)) (lf 3227987)) (node (node (lf 50031738724379) (lf 141296371548168) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 14093533254) (lf 2105505) (lf 2105505)) (node (lf 138554573168812) (lf 9224317903835385970762) (lf 138554573168812) (lf 138554573168812)) (lf 3441023)) (node (node (lf 12080971941) (lf 1157554856941944858) (lf 12080971941) (lf 12080971941)) (node (lf 990906280989769924) (lf 1098956382189174798) (lf 990906280989769924) (lf 990906280989769924)) (lf 139654822838458) (lf 8855220867485170778140)) (node (node (lf 16174686381) (lf 82472499068936) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 1062931982814380054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293467) (lf 7896107270340352737310))) (node (node (node (lf 1269907) (lf 9298239977124063477814) (lf 1269907) (lf 1269907)) (node (lf 4094124061) (lf 97866870046746) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 90167336304676) (lf 8523603999) (lf 8523603999)) (lf 3473761)) (node (node (lf 8043492070650799079562) (lf 13154656324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 116561924391109) (lf 15838576744) (lf 116561924391109) (lf 116561924391109)) (lf 140753663295664) (lf 9297870661063897497616)) (node (node (lf 101166882300068) (lf 17247879206) (lf 101166882300068) (lf 101166882300068)) (node (lf 999913480378728590) (lf 9224434964440348983310) (lf 999913480378728590) (lf 999913480378728590)) (lf 14093889002893577273406) (lf 8855274910680699322396)) (node (node (lf 64324987412517) (lf 675614713446580232) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901717) (lf 945840589646381082) (lf 8120901717) (lf 8120901717)) (lf 3260711) (lf 8855419026968287068190)))) (node (node (node (node (lf 13745036271621) (lf 9371765739143089799212) (lf 13745036271621) (lf 13745036271621)) (node (lf 11437260579666835947542) (lf 7453286321284087955464) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 67626072629275) (lf 84669375234074) (lf 67626072629275) (lf 67626072629275)) (lf 3391803)) (node (node (lf 1237015) (lf 9372080998813587701818) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 11945787430) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 8707773027779420438578) (lf 1810649) (lf 1810649)) (lf 3441009)) (node (node (lf 105014032031887) (lf 909815644944941070) (lf 105014032031887) (lf 105014032031887)) (node (lf 972891882211803272) (lf 693632414920163342) (lf 972891882211803272) (lf 972891882211803272)) (lf 17114800311) (lf 9371765728147973521432)) (node (node (lf 1062952877965025444) (lf 17247830086) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948557) (lf 882787994900414486) (lf 16174948557) (lf 16174948557)) (lf 3260675) (lf 9372026939125384740892))) (node (node (node (lf 900812294652559497) (lf 7896107279136445759534) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639513) (lf 9224470989938833129480) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 90166933110820) (lf 6241869909) (lf 6241869909)) (lf 3342663)) (node (node (lf 963870386419851410) (lf 9372081014206750490710) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564849) (lf 11946278962) (lf 1564849) (lf 1564849)) (node (lf 68727060930637) (lf 1126007667170279492) (lf 68727060930637) (lf 68727060930637)) (lf 3219847)) (node (node (lf 1319057) (lf 141297311350806) (lf 1319057) (lf 1319057)) (node (lf 119860593516682) (lf 7748434229762512535566) (lf 119860593516682) (lf 119860593516682)) (lf 69827377979483) (lf 9150296715071022415900)) (node (node (lf 3288703017) (lf 141303082745960) (lf 3288703017) (lf 3288703017)) (node (lf 12544308438262711230546) (lf 82470351978518) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3440913) (lf 7600878300367170224158))) (node (node (node (lf 927837191354318991) (lf 8043618184630142189620) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8254873627) (lf 90170020102166) (lf 8254873627) (lf 8254873627)) (node (lf 16980353229) (lf 882795694300626980) (lf 16980353229) (lf 16980353229)) (lf 3391829)) (node (node (lf 87421711769739) (lf 9529729038) (lf 87421711769739) (lf 87421711769739)) (node (lf 614467) (lf 16778215494) (lf 614467) (lf 614467)) (node (lf 69826572574799) (lf 1098989367538335818) (lf 69826572574799) (lf 69826572574799)) (lf 837755297094647836)) (node (node (lf 161631833489447) (lf 1157562553523453978) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535523139655) (lf 8707773007988211138574) (lf 44535523139655) (lf 44535523139655)) (lf 114852675792889672658419804) (lf 8043591149838238384156)) (node (node (lf 32439284441139) (lf 97865662087176) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 7231862351899992031258) (lf 47834326425623) (lf 47834326425623)) (lf 3473693) (lf 7896134291938117009438))) (node (node (node (lf 12013723795) (lf 8043681238323460374586) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 115459056353306) (lf 4094009373) (lf 4094009373)) (node (lf 14967070879) (lf 97861232902182) (lf 14967070879) (lf 14967070879)) (lf 3162467)) (node (node (lf 8043618172539877081226) (lf 17248632906) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14228750533) (lf 15838593132) (lf 14228750533) (lf 14228750533)) (lf 68727597867061) (lf 8855220860888101011472)) (node (node (lf 828759099802157192) (lf 97867340251186) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 122059683872910) (lf 6567734527049943171094) (lf 122059683872910) (lf 122059683872910)) (lf 17114816703) (lf 7896107269240841109532)) (node (node (lf 101716973740197) (lf 9224047651573859532808) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901657) (lf 7231925402294775332890) (lf 8120901657) (lf 8120901657)) (lf 3457321) (lf 9372026940224896368670)))) (node (node (node (node (lf 40134925950981) (lf 9298140892434703007788) (lf 40134925950981) (lf 40134925950981)) (node (lf 12819292339) (lf 882780301137838088) (lf 12819292339) (lf 12819292339)) (node (lf 138003542139035) (lf 8707809043382299934746) (lf 138003542139035) (lf 138003542139035)) (lf 3440961)) (node (node (lf 47832447049751) (lf 9372081006510169096264) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325087) (lf 14093533222) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 8707809056576439468082) (lf 1777825) (lf 1777825)) (lf 3539313)) (node (node (lf 8191075032088930599054) (lf 141296774479886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 50033081294923) (lf 6567779558648170446862) (lf 50033081294923) (lf 50033081294923)) (lf 2089175) (lf 9372080980121890029592)) (node (node (lf 3154436111) (lf 945866983227408458) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 8707664925995200561174) (lf 1728595) (lf 1728595)) (lf 3326211) (lf 8043537107742221467678))) (node (node (node (lf 111061010333835) (lf 9150512897748741242926) (lf 111061010333835) (lf 111061010333835)) (node (lf 12416524441) (lf 9529769998) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 1125990074983694372) (lf 6241820749) (lf 6241820749)) (lf 3244363)) (node (node (lf 10330573028833030774792) (lf 9372081032898448162936) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548465) (lf 111063828348996) (lf 1548465) (lf 1548465)) (node (lf 1639378441600868428) (lf 1098989367538040902) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3391869)) (node (node (lf 29140078338053) (lf 141297311399958) (lf 29140078338053) (lf 29140078338053)) (node (lf 12249124504285802504266) (lf 882783596988366862) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1702429936701104186) (lf 7895963154052764991516)) (node (node (lf 7583703081) (lf 141304022384744) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785989) (lf 909809595483504662) (lf 121510330785989) (lf 121510330785989)) (lf 3293463) (lf 7600896314765679738910))) (node (node (node (lf 10035389090458612408334) (lf 9298059833138968330294) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001528610995) (lf 111060741341206) (lf 138001528610995) (lf 138001528610995)) (node (lf 6376087631) (lf 1125990074983956516) (lf 6376087631) (lf 6376087631)) (lf 3424599)) (node (node (lf 120407060603019) (lf 10805755926) (lf 120407060603019) (lf 120407060603019)) (node (lf 42336097181701) (lf 13556891722) (lf 42336097181701) (lf 42336097181701)) (lf 1648386740367253550) (lf 1080959575597277230)) (node (node (lf 31338833174565) (lf 17247551526) (lf 31338833174565) (lf 31338833174565)) (node (lf 43435743043599) (lf 8707809036785230168078) (lf 43435743043599) (lf 43435743043599)) (lf 114852675792886373586534460) (lf 8043600157037493141532)) (node (node (lf 102816619602099) (lf 9127706632) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609976631447) (lf 738675008263716890) (lf 122609976631447) (lf 122609976631447)) (lf 3440927) (lf 9371873817837565493278))) (node (node (node (lf 14161436819) (lf 9298086856935755857978) (lf 14161436819) (lf 14161436819)) (node (lf 12685107373) (lf 134150754304026) (lf 12685107373) (lf 12685107373)) (node (lf 778329) (lf 882803388197666866) (lf 778329) (lf 778329)) (lf 3309923)) (node (node (lf 990895282853224602) (lf 2105448) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1468220762355195970) (lf 6051207674188580175886) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1675407238955171892) (lf 8043618164838932889616)) (node (node (lf 19998818348) (lf 909834887673495620) (lf 19998818348) (lf 19998818348)) (node (lf 7583965263) (lf 693636813369327638) (lf 7583965263) (lf 7583965263)) (lf 1056893) (lf 8043708243428550230044)) (node (node (lf 134702322573477) (lf 693629114103578632) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711885013) (lf 801725403047018522) (lf 16711885013) (lf 16711885013)) (lf 3260715) (lf 7379517376979811090472))))) (node (node (node (node (node (lf 17314627588) (lf 9371900844932887904296) (lf 17314627588) (lf 17314627588)) (node (lf 16443154597) (lf 7748371176069194350600) (lf 16443154597) (lf 16443154597)) (node (lf 1794139) (lf 7748515301152875118618) (lf 1794139) (lf 1794139)) (lf 3277107)) (node (node (lf 14295670937) (lf 8855419042361449857082) (lf 14295670937) (lf 14295670937)) (node (lf 12684992669) (lf 11006427172) (lf 12684992669) (lf 12684992669)) (node (lf 663585) (lf 909824986230341682) (lf 663585) (lf 663585)) (lf 3244397)) (node (node (lf 34636696870927) (lf 17248977012) (lf 34636696870927) (lf 34636696870927)) (node (lf 57730333745223) (lf 675618016410648590) (lf 57730333745223) (lf 57730333745223)) (lf 138555110105300) (lf 8043483061248158040088)) (node (node (lf 4094009381) (lf 1126007667169984545) (lf 4094009381) (lf 4094009381)) (node (lf 7583965257) (lf 7231862349700968775702) (lf 7583965257) (lf 7583965257)) (lf 2105593) (lf 8855401011470265925660))) (node (node (node (lf 9740205152083657170948) (lf 9297978763947629002798) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825655849) (lf 909801898499457032) (lf 3825655849) (lf 3825655849)) (node (lf 120410684874907) (lf 9224434971037418749978) (lf 120410684874907) (lf 120410684874907)) (lf 3178821)) (node (node (lf 118208171548823) (lf 9298239990318203011150) (lf 118208171548823) (lf 118208171548823)) (node (lf 516153) (lf 16778215462) (lf 516153) (lf 516153)) (node (lf 66528037642313) (lf 909834881834991684) (lf 66528037642313) (lf 66528037642313)) (lf 3408249)) (node (node (lf 270367) (lf 1157562552718147598) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 8707601871202370748430) (lf 120410416455883) (lf 120410416455883)) (lf 2039929) (lf 6862900449926877265948)) (node (node (lf 12752126127) (lf 1157562556744679498) (lf 12752126127) (lf 12752126127)) (node (lf 120410953375891) (lf 7748515298953851863062) (lf 120410953375891) (lf 120410953375891)) (lf 3514795) (lf 7895990176750040891422))) (node (node (node (lf 43433863667727) (lf 9150548926545760272430) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124059) (lf 115458251046926) (lf 4094124059) (lf 4094124059)) (node (lf 8389369885) (lf 801730900605157412) (lf 8389369885) (lf 8389369885)) (lf 3359055)) (node (node (lf 1269787) (lf 725164211529007112) (lf 1269787) (lf 1269787)) (node (lf 2105529) (lf 134153572876356) (lf 2105529) (lf 2105529)) (node (lf 132507057627309) (lf 134148204068934) (lf 132507057627309) (lf 132507057627309)) (lf 3359103)) (node (node (lf 99517413531813) (lf 141297579507738) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960629963) (lf 78072305467406) (lf 130306960629963) (lf 130306960629963)) (lf 139654890217658) (lf 6862972507520915324956)) (node (node (lf 16174686383) (lf 137449758998638) (lf 16174686383) (lf 16174686383)) (node (lf 16443449557) (lf 9002956946363166375958) (lf 16443449557) (lf 16443449557)) (lf 3522841) (lf 9150422816960100646942))) (node (node (node (lf 7674638256168252850312) (lf 9371900852629469298742) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004373065261210) (lf 137449020801046) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376054815) (lf 945846089083928612) (lf 6376054815) (lf 6376054815)) (lf 3375457)) (node (node (lf 120409073868947) (lf 17248321572) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953868501719538221060) (lf 14093762642) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 111225898279995991998988336) (lf 8043483056850111528976)) (node (node (lf 89464347826477860678565896) (lf 17247830054) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100949364644900102929465358) (lf 1098956382189453326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9445872510601273245884) (lf 7822257242551085383708)) (node (node (lf 102266796662930) (lf 639585918575034376) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120901719) (lf 801725399423041562) (lf 8120901719) (lf 8120901719)) (lf 3162407) (lf 8855401012569777553438)))) (node (node (node (node (lf 4630585349) (lf 8855220876281263800364) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 1125974681820905480) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694859) (lf 9224254827052323602458) (lf 67626072694859) (lf 67626072694859)) (lf 3424565)) (node (node (lf 116560313385106) (lf 9298239979323086733370) (lf 116560313385106) (lf 116560313385106)) (node (lf 8523341883) (lf 129753378816036) (lf 8523341883) (lf 8523341883)) (node (lf 1827025) (lf 1125997771565350962) (lf 1827025) (lf 1827025)) (lf 3309935)) (node (node (lf 86441664369572614550765582) (lf 141296773939214) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455598217) (lf 7231817309306648477710) (lf 114912455598217) (lf 114912455598217)) (lf 1135043461982617780) (lf 7379454317788934766616)) (node (node (lf 103365905588388) (lf 141300800766022) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448521) (lf 738672809643114518) (lf 14027448521) (lf 14027448521)) (lf 3219847) (lf 9150566931048665137180))) (node (node (node (lf 92369178460297) (lf 9150422825756193669166) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639541) (lf 9224317867551502254088) (lf 8120639541) (lf 8120639541)) (node (lf 8191345281055680184474) (lf 90164651409444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211591)) (node (node (lf 963857191877664914) (lf 9372026969911710318676) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 466993) (lf 115460666966066) (lf 466993) (lf 466993)) (node (lf 1621357445551554600) (lf 7748542345840383574084) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506553)) (node (node (lf 1319071) (lf 909815645481811990) (lf 1319071) (lf 1319071)) (node (lf 119860593524939) (lf 7231925395697705566222) (lf 119860593524939) (lf 119860593524939)) (lf 16712114393) (lf 7895918118056491204636)) (node (node (lf 12752117902) (lf 141301337931858) (lf 12752117902) (lf 12752117902)) (node (lf 119861130453138) (lf 9002893895968383074326) (lf 119861130453138) (lf 119861130453138)) (lf 3244303) (lf 8043591150937750011934))) (node (node (node (lf 783713206245908618) (lf 9298239972726016966702) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3959840795) (lf 134149948997646) (lf 3959840795) (lf 3959840795)) (node (lf 14832804045) (lf 882795691616272420) (lf 14832804045) (lf 14832804045)) (lf 3277139)) (node (node (lf 50031738740763) (lf 141296371826696) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 852038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 131957301805228) (lf 111058057232458) (lf 131957301805228) (lf 131957301805228)) (lf 3473791)) (node (node (lf 12081004709) (lf 141297579835418) (lf 12081004709) (lf 12081004709)) (node (lf 1062970472298815690) (lf 1125977980356050958) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2072701) (lf 9297942725255005323292)) (node (node (lf 11879653521) (lf 84671522357256) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 9224434968838395494422) (lf 1761367) (lf 1761367)) (lf 3375389) (lf 8043681222930297585694))) (node (node (node (lf 1466515) (lf 9372026953419035902006) (lf 1466515) (lf 1466515)) (node (lf 8389107771) (lf 107762474844186) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 1125990074984235044) (lf 14967070935) (lf 14967070935)) (lf 3490145)) (node (node (lf 8043618172539944263826) (lf 1318982) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 116561924391109) (lf 901224) (lf 116561924391109) (lf 116561924391109)) (lf 1153054011597390000) (lf 6715371526736136437776)) (node (node (lf 96768365985928) (lf 141304022384678) (lf 96768365985928) (lf 96768365985928)) (node (lf 114363102478478) (lf 9224470993237368012814) (lf 114363102478478) (lf 114363102478478)) (lf 115457138711704186097745982) (lf 9150422815860589019164)) (node (node (lf 93091568025198314593337380) (lf 6567716504954852261896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385241) (lf 84669374971930) (lf 5973385241) (lf 5973385241)) (lf 3309863) (lf 9150566932148176764958)))) (node (node (node (node (lf 22541129293829) (lf 8043618180232095678508) (lf 22541129293829) (lf 22541129293829)) (node (lf 11437260579666835849238) (lf 7748434226463977652232) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 104576584825608357357961242) (lf 84669777887258) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935)) (node (node (lf 30238650343447) (lf 9298122893429356281928) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 13153894438) (lf 8523341871) (lf 8523341871)) (node (lf 2105565) (lf 909824988646293554) (lf 2105565) (lf 2105565)) (lf 3457393)) (node (node (lf 122606218076303) (lf 1157536164438687758) (lf 122606218076303) (lf 122606218076303)) (node (lf 118761216090248) (lf 9002704740385986658318) (lf 118761216090248) (lf 118761216090248)) (lf 2040023) (lf 8043618169236979400728)) (node (node (lf 1433647) (lf 17247879238) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 7231925400095752077334) (lf 14027432081) (lf 14027432081)) (lf 3285391) (lf 9372080982320913285148))) (node (node (node (lf 10403045515) (lf 7896134300734210031662) (lf 10403045515) (lf 10403045515)) (node (lf 12416639145) (lf 82472901722126) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 1062939679260983332) (lf 6241869901) (lf 6241869901)) (lf 3457353)) (node (node (lf 1253401) (lf 9372026973210245202010) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 134152364916786) (lf 1564833) (lf 1564833)) (node (lf 68727060930605) (lf 1062957271581818948) (lf 68727060930605) (lf 68727060930605)) (lf 3244411)) (node (node (lf 1351717) (lf 1062938032812687382) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 801718805977251854) (lf 1679437) (lf 1679437)) (lf 69827377979451) (lf 9297870667660967264284)) (node (node (lf 3288702993) (lf 17247879272) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262711230532) (lf 1062931982679851030) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3457297) (lf 8043600158137004769310))) (node (node (node (lf 927837191354310794) (lf 9371864822732938641460) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 94905178124558541550665754) (lf 10066640918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832738461) (lf 9224254832549881741348) (lf 14832738461) (lf 14832738461)) (lf 3424597)) (node (node (lf 102815008792731) (lf 10805690382) (lf 102815008792731) (lf 102815008792731)) (node (lf 680003) (lf 115462277578826) (lf 680003) (lf 680003)) (node (lf 69826572574767) (lf 1062964968028962898) (lf 69826572574767) (lf 69826572574767)) (lf 981870486714081308)) (node (node (lf 161631833538599) (lf 801730902282879012) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028331806791) (lf 909805197436993550) (lf 61028331806791) (lf 61028331806791)) (lf 114852675792889672658419772) (lf 6863008536317934354460)) (node (node (lf 168228903354419) (lf 107761266884616) (lf 168228903354419) (lf 168228903354419)) (node (lf 12617996333166656897046) (lf 738675005982015514) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3490077) (lf 8043708244528061857822))) (node (node (node (lf 14161207443) (lf 9371846811632964010042) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 10335617050) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 945853783786012710) (lf 14967038159) (lf 14967038159)) (lf 3195235)) (node (node (lf 10478164998020239958042) (lf 14094180434) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 47834058006599) (lf 137454792163436) (lf 47834058006599) (lf 47834058006599)) (lf 68727329169461) (lf 7379517363785671557136)) (node (node (lf 3959808045) (lf 141299190448178) (lf 3959808045) (lf 3959808045)) (node (lf 1712209) (lf 7231817313704694988822) (lf 1712209) (lf 1712209)) (lf 1153061709118423230) (lf 8043681221830785957916)) (node (node (lf 12416622771) (lf 6051225685288554807304) (lf 12416622771) (lf 12416622771)) (node (lf 14564384981) (lf 801725400765317146) (lf 14564384981) (lf 14564384981)) (lf 3522857) (lf 9372080983420424912926)))) (node (node (node (node (lf 22541666230281) (lf 9372026947921477763116) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282388631) (lf 909801896486158344) (lf 12282388631) (lf 12282388631)) (node (lf 122610245066955) (lf 945840591525789722) (lf 122610245066955) (lf 122610245066955)) (lf 3473729)) (node (node (lf 1252047977422454807) (lf 8855365009061525962828) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 17114325179) (lf 852006) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 945853785665323058) (lf 2105553) (lf 2105553)) (lf 3178869)) (node (node (lf 8191210140627843104918) (lf 1157554856136638478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12175256455500821782594) (lf 7231862345302922264590) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2089143) (lf 6198817663272125448220)) (node (node (lf 7449468967) (lf 1157540566511796298) (lf 7449468967) (lf 7449468967)) (node (lf 12470404365078758056002) (lf 801723204426416150) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 3350935) (lf 6862963501421172195358))) (node (node (node (lf 1171471) (lf 9298086850338686091310) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 97866064740366) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 7231925407792333471780) (lf 8389369941) (lf 8389369941)) (lf 3260747)) (node (node (lf 10268893321) (lf 1319041) (lf 10268893321) (lf 10268893321)) (node (lf 1548449) (lf 115461874925636) (lf 1548449) (lf 1548449)) (node (lf 1639378441600868396) (lf 1126010965704917062) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3416479)) (node (node (lf 1315079681447624741) (lf 1157559254720086038) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912724082885) (lf 882783599672721422) (lf 114912724082885) (lf 114912724082885)) (lf 1702428837122097210) (lf 8043537106642709839900)) (node (node (lf 7583703057) (lf 141303082762348) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319301) (lf 9224281846451064619030) (lf 134704470319301) (lf 134704470319301)) (lf 3408153) (lf 7822257243650597011486))) (node (node (node (lf 82209907429036952849072136) (lf 9371846809433940754486) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001260109979) (lf 115458787917846) (lf 138001260109979) (lf 138001260109979)) (node (lf 8523604059) (lf 7748542328248197529636) (lf 8523604059) (lf 8523604059)) (lf 3473751)) (node (node (lf 120409073885339) (lf 17248206870) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734143692805) (lf 134153975529546) (lf 46734143692805) (lf 46734143692805)) (lf 1648379043718479918) (lf 1144014369366499382)) (node (node (lf 22542605918217) (lf 111061479538726) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556239) (lf 945833994456023054) (lf 61028197556239) (lf 61028197556239)) (lf 139105067245805) (lf 9297978754052024352796)) (node (node (lf 837769598330101906) (lf 137448081276936) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14430134423) (lf 8707601877799440515098) (lf 14430134423) (lf 14430134423)) (lf 3490079) (lf 7896161313535881281566))) (node (node (node (lf 14295441555) (lf 9371873833230728282170) (lf 14295441555) (lf 14295441555)) (node (lf 16980091067) (lf 137449289236506) (lf 16980091067) (lf 16980091067)) (node (lf 761945) (lf 7453367409167124955186) (lf 761945) (lf 761945)) (lf 3342691)) (node (node (lf 1302559) (lf 17248911468) (lf 1302559) (lf 1302559)) (node (lf 1468220762757849154) (lf 6567716508253387145230) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 139104933028053) (lf 9372026932528314974224)) (node (node (lf 19998916652) (lf 1157540566109143108) (lf 19998916652) (lf 19998916652)) (node (lf 5436465169) (lf 9002704744784033169430) (lf 5436465169) (lf 5436465169)) (lf 1056889) (lf 9298086840443081441308)) (node (node (lf 16443154611) (lf 693629116385280008) (lf 16443154611) (lf 16443154611)) (node (lf 14564368537) (lf 801725403449671706) (lf 14564368537) (lf 14564368537)) (lf 3309867) (lf 9297978760649094119464))))) (node (node (node (node (node (lf 1204363) (lf 9372026945722454507560) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759972) (lf 8707601867903835865096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398278171) (lf 882790196339834906) (lf 51133398278171) (lf 51133398278171)) (lf 3309875)) (node (node (lf 14295670941) (lf 9150566947541339553850) (lf 14295670941) (lf 14295670941)) (node (lf 16980091053) (lf 111061680865316) (lf 16980091053) (lf 16980091053)) (node (lf 106390194915959185433296928) (lf 945853783786176562) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211631)) (node (node (lf 52228882915343) (lf 16778535034) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 8707538820807587446798) (lf 57729259986953) (lf 57729259986953)) (lf 138555110105268) (lf 6862900447727854010392)) (node (node (lf 7315234853) (lf 1126007669787672644) (lf 7315234853) (lf 7315234853)) (node (lf 5436416017) (lf 7453223278585886048278) (lf 5436416017) (lf 5436416017)) (lf 2105585) (lf 9298122869240100470812))) (node (node (node (lf 110511187435657) (lf 7600896323561772761134) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825655833) (lf 9002920909869565952008) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855771) (lf 1125984577426145306) (lf 138003407855771) (lf 138003407855771)) (lf 3293509)) (node (node (lf 118209782161559) (lf 9372026966613175435342) (lf 118209782161559) (lf 118209782161559)) (node (lf 499769) (lf 107764085456946) (lf 499769) (lf 499769)) (node (lf 66528037642281) (lf 107759119417412) (lf 66528037642281) (lf 66528037642281)) (lf 3424633)) (node (node (lf 270365) (lf 141297310810134) (lf 270365) (lf 270365)) (node (lf 113813212455051) (lf 738668411596603406) (lf 113813212455051) (lf 113813212455051)) (lf 13872528070710125068344) (lf 7379409283991684235292)) (node (node (lf 11812593806) (lf 141301337882706) (lf 11812593806) (lf 11812593806)) (node (lf 119861130461395) (lf 882787997316579350) (lf 119861130461395) (lf 119861130461395)) (lf 3547567) (lf 8855220868584682405918))) (node (node (node (lf 1216014783430656015) (lf 9371909855430677545006) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8254890043) (lf 9530310670) (lf 8254890043) (lf 8254890043)) (node (lf 14832853205) (lf 8707664933691781955620) (lf 14832853205) (lf 14832853205)) (lf 3457359)) (node (node (lf 32437673631771) (lf 801729253485199368) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450145) (lf 137452107808836) (lf 1450145) (lf 1450145)) (node (lf 139104127393965) (lf 137447141654598) (lf 139104127393965) (lf 139104127393965)) (lf 3383707)) (node (node (lf 98967590600869) (lf 1157536165243994138) (lf 98967590600869) (lf 98967590600869)) (node (lf 130306155323589) (lf 1062927584633339918) (lf 130306155323589) (lf 130306155323589)) (lf 1144052860663316666) (lf 7895990175650529263644)) (node (node (lf 11879686313) (lf 141304022384750) (lf 11879686313) (lf 11879686313)) (node (lf 14832804037) (lf 9224317875248083648534) (lf 14832804037) (lf 14832804037)) (lf 3244315) (lf 9297996769550045495326))) (node (node (node (lf 936845490254913672) (lf 9371909859828724056118) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094124085) (lf 90170288537626) (lf 4094124085) (lf 4094124085)) (node (lf 8523604047) (lf 9224317882944665042980) (lf 8523604047) (lf 8523604047)) (lf 3408225)) (node (node (lf 120409073868939) (lf 1318950) (lf 120409073868939) (lf 120409073868939)) (node (lf 11953868503918561476612) (lf 134154512400466) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 111225898279995991730552880) (lf 6862900443329807499280)) (node (node (lf 97318121808009) (lf 141303082745894) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929432590) (lf 1125977980356329486) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2089087) (lf 7896044218846057807900)) (node (node (lf 1482805) (lf 9224011622776840503304) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 882790193923670042) (lf 5973401625) (lf 5973401625)) (lf 3211559) (lf 9298122870339612098590)))) (node (node (node (node (lf 4630814725) (lf 9297942734051098345516) (lf 4630814725) (lf 4630814725)) (node (lf 34638307680295) (lf 7231925392399170682888) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 909811792090808346) (lf 50033349713947) (lf 50033349713947)) (lf 3359031)) (node (node (lf 116560313417874) (lf 9372026955618059157562) (lf 116560313417874) (lf 116560313417874)) (node (lf 4228309023) (lf 11006754852) (lf 4228309023) (lf 4228309023)) (node (lf 2105567) (lf 7748542335944778924082) (lf 2105567) (lf 2105567)) (lf 3375473)) (node (node (lf 87421577519247) (lf 88520216068110) (lf 87421577519247) (lf 87421577519247)) (node (lf 119310502109321) (lf 693632412638461966) (lf 119310502109321) (lf 119310502109321)) (lf 2089209) (lf 7600842268271616311320)) (node (node (lf 1062952877965025444) (lf 115459526115398) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948559) (lf 9224110709665224228886) (lf 16174948559) (lf 16174948559)) (lf 3227907) (lf 9298140883638609985564))) (node (node (node (lf 109961364504713) (lf 9297996778346138517550) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825541145) (lf 74774173515784) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 909817289648685092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227975)) (node (node (lf 963870386017198226) (lf 9372081013107238862932) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 96718788214909369626001440) (lf 11946229810) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1621361843598065704) (lf 9224281871739832057924) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539321)) (node (node (lf 1319069) (lf 1157536164975558678) (lf 1319069) (lf 1319069)) (node (lf 113263389532298) (lf 801718803695550478) (lf 113263389532298) (lf 113263389532298)) (lf 1153058410180837560) (lf 8043492070646436053020)) (node (node (lf 1450033) (lf 1157559258746617938) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9224254824853300346902) (lf 1744981) (lf 1744981)) (lf 3293455) (lf 6863008537417445982238))) (node (node (node (lf 927828394321764490) (lf 9372080992216517935150) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8254873651) (lf 137448483930126) (lf 8254873651) (lf 8254873651)) (node (lf 16980353237) (lf 7453367401470543560740) (lf 16980353237) (lf 16980353237)) (lf 3293523)) (node (node (lf 1270064574955225115) (lf 1157554855733985288) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 565315) (lf 15838576710) (lf 565315) (lf 565315)) (node (lf 138554371571884) (lf 1126010965705162826) (lf 138554371571884) (lf 138554371571884)) (lf 3506559)) (node (node (lf 30239724216359) (lf 1157559254988521498) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472298815684) (lf 7748542316153569624078) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 68727732084845) (lf 9371729701549977747484)) (node (node (lf 16174686377) (lf 90169080578056) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 738675003834531866) (lf 48934106587207) (lf 48934106587207)) (lf 3391773) (lf 9298059819944828796958))) (node (node (node (lf 1728659) (lf 9372062982216054931510) (lf 1728659) (lf 1728659)) (node (lf 4094074909) (lf 10335338522) (lf 4094074909) (lf 4094074909)) (node (lf 14967070927) (lf 9224434976534976888868) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 8043618172539944263818) (lf 13557309514) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13691846853) (lf 16375513192) (lf 13691846853) (lf 13691846853)) (lf 2007157) (lf 7600842263873569800208)) (node (node (lf 101166412497032) (lf 97867339972658) (lf 101166412497032) (lf 101166412497032)) (node (lf 999913480378728590) (lf 6051225692985136201750) (lf 999913480378728590) (lf 999913480378728590)) (lf 14093889002892771967038) (lf 9297996768450533867548)) (node (node (lf 11363716799950966136882) (lf 7231799291609604079624) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120901705) (lf 84669777625114) (lf 8120901705) (lf 8120901705)) (lf 3326247) (lf 9298140884738121613342)))) (node (node (node (node (lf 40133315338245) (lf 9371864818334892130348) (lf 40133315338245) (lf 40133315338245)) (node (lf 101717107957911) (lf 9224173752363426136072) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 1125984577425817626) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375425)) (node (node (lf 47830836387863) (lf 9372026963314640552008) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 573478) (lf 8523341855) (lf 8523341855)) (node (lf 1810593) (lf 9002920932959310135346) (lf 1810593) (lf 1810593)) (lf 3482023)) (node (node (lf 105014031999119) (lf 945844441963970574) (lf 105014031999119) (lf 105014031999119)) (node (lf 972891882211803272) (lf 9224065669270903930894) (lf 972891882211803272) (lf 972891882211803272)) (lf 2039991) (lf 8855274908481676066840)) (node (node (lf 3288719399) (lf 141303619682374) (lf 3288719399) (lf 3288719399)) (node (lf 16174948553) (lf 801723201742061590) (lf 16174948553) (lf 16174948553)) (lf 3293443) (lf 6862945487022662680606))) (node (node (node (lf 13624270987) (lf 8043708253324154880046) (lf 13624270987) (lf 13624270987)) (node (lf 12416622761) (lf 84671925010446) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 90167335764004) (lf 8389369947) (lf 8389369947)) (lf 3539273)) (node (node (lf 10330573028833030774806) (lf 9372063014101892137072) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105535) (lf 137450899849266) (lf 2105535) (lf 2105535)) (node (lf 62129722466349) (lf 945866977925742662) (lf 62129722466349) (lf 62129722466349)) (lf 3277179)) (node (node (lf 24741763391493) (lf 82470754328598) (lf 24741763391493) (lf 24741763391493)) (node (lf 51132458688581) (lf 8707664921597154050062) (lf 51132458688581) (lf 51132458688581)) (lf 68727731871803) (lf 9371657643955939688476)) (node (node (lf 7583703085) (lf 141303619682408) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 82470754631702) (lf 119311307530437) (lf 119311307530437)) (lf 3490065) (lf 9297978755151535980574))) (node (node (node (lf 26939175854089) (lf 9372026952319524274228) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001394393267) (lf 97866601611286) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353181) (lf 909817289648947236) (lf 16980353181) (lf 16980353181)) (lf 3539285)) (node (node (lf 102814874558611) (lf 9530515470) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 13556842570) (lf 1613893) (lf 1613893)) (node (lf 62129856700463) (lf 9224435001823744327762) (lf 62129856700463) (lf 62129856700463)) (lf 837756396606275614)) (node (node (lf 1384489) (lf 1157554857613033508) (lf 1384489) (lf 1384489)) (node (lf 52232104534087) (lf 9224281842053018107918) (lf 52232104534087) (lf 52232104534087)) (lf 114852675792889672658288700) (lf 7822239228152575868956)) (node (node (lf 168229171789875) (lf 9127378952) (lf 168229171789875) (lf 168229171789875)) (node (lf 12617996333166656798742) (lf 7453223280784909303834) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3359007) (lf 8855364983772758523934))) (node (node (node (lf 12013756563) (lf 8043699252721969889338) (lf 12013756563) (lf 12013756563)) (node (lf 8389107741) (lf 129752707727386) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 97863917256742) (lf 14967038111) (lf 14967038111)) (lf 3228003)) (node (node (lf 1279072875734892573) (lf 17248698450) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 12027664488512367419458) (lf 16375513198) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1675407239156768852) (lf 9297978747454954586128)) (node (node (lf 163831125229612) (lf 1157562555134066738) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436465229) (lf 7748326147769501958166) (lf 5436465229) (lf 5436465229)) (lf 2105473) (lf 8043699236229295472668)) (node (node (lf 103915996995749) (lf 693629111956094984) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 7453286331179692605466) (lf 14564384969) (lf 14564384969)) (lf 3195179) (lf 7600842277067709333544)))) (node (node (node (node (lf 40133852274697) (lf 9372080991117006307372) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292311) (lf 74774173237256) (lf 12819292311) (lf 12819292311)) (node (lf 138003676356811) (lf 9224317877447106904090) (lf 138003676356811) (lf 138003676356811)) (lf 3506497)) (node (node (lf 1252047979033067543) (lf 9372026965513663807564) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292319) (lf 15838576678) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 9002956961756329164850) (lf 1712289) (lf 1712289)) (lf 3277173)) (node (node (lf 8191210140627843104910) (lf 141296774529038) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1486230763086635074) (lf 7453223274187839537166) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 17114521783) (lf 6346391615862070296604)) (node (node (lf 7449468943) (lf 141300801011786) (lf 7449468943) (lf 7449468943)) (node (lf 1522263958689046594) (lf 9224173760060007530518) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3416479) (lf 8043555122140730982430))) (node (node (node (lf 25840603766799) (lf 9371873826633658515502) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 107761669537806) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 801730898323456036) (lf 6241820701) (lf 6241820701)) (lf 3293515)) (node (node (lf 12416393367) (lf 10805641224) (lf 12416393367) (lf 12416393367)) (node (lf 2105533) (lf 13154189380) (lf 2105533) (lf 2105533)) (node (lf 1639371844329504812) (lf 1062964968028782662) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3441021)) (node (node (lf 1315075283132653572) (lf 1157562553255018518) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 130306155323595) (lf 9224254820455253835790) (lf 130306155323595) (lf 130306155323595)) (lf 1702429936633724986) (lf 6862963500321660567580)) (node (node (lf 11879702701) (lf 1157559260491448428) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 945838392099880982) (lf 14295916741) (lf 14295916741)) (lf 3424537) (lf 7896044219945569435678))) (node (node (node (lf 10035389090458612408328) (lf 9371864823832450269238) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 855787295844221082) (lf 129752439291926) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6376087583) (lf 909817291662245924) (lf 6376087583) (lf 6376087583)) (lf 3391835)) (node (node (lf 102815008776331) (lf 10805788698) (lf 102815008776331) (lf 102815008776331)) (node (lf 46734412128261) (lf 137452510462026) (lf 46734412128261) (lf 46734412128261)) (lf 1648386740299874350) (lf 6715299469142098378768)) (node (node (lf 57727112241189) (lf 141300800765990) (lf 57727112241189) (lf 57727112241189)) (node (lf 61029271330887) (lf 9002956941965119864846) (lf 61029271330887) (lf 61029271330887)) (lf 139105067180253) (lf 9371765730346996776988)) (node (node (lf 102266796671155) (lf 6051171642093026263048) (lf 102266796671155) (lf 102266796671155)) (node (lf 999917878962176150) (lf 738675008666370074) (lf 999917878962176150) (lf 999917878962176150)) (lf 3522847) (lf 8043735266125826129950))) (node (node (node (lf 14295670931) (lf 8043735281518988918842) (lf 14295670931) (lf 14295670931)) (node (lf 12685058221) (lf 11006165028) (lf 12685058221) (lf 12685058221)) (node (lf 761937) (lf 7748515314347014651954) (lf 761937) (lf 761937)) (lf 3178857)) (node (node (lf 17044242358287) (lf 1319022) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 7231799294908138962958) (lf 1646665) (lf 1646665)) (lf 139104933028021) (lf 9372080975723843518480)) (node (node (lf 19998916654) (lf 141300398358596) (lf 19998916654) (lf 19998916654)) (node (lf 5436448841) (lf 9224065673668950442006) (lf 5436448841) (lf 5436448841)) (lf 1056881) (lf 7896161312436369653788)) (node (node (lf 12416622757) (lf 738665108229881864) (lf 12416622757) (lf 12416622757)) (node (lf 16711885001) (lf 9224173762259030786074) (lf 16711885001) (lf 16711885001)) (lf 3326251) (lf 9371765736944066543656))))) (node (node (node (node (node (lf 1196170) (lf 9372080988917983051816) (lf 1196170) (lf 1196170)) (node (lf 1499191) (lf 9224110701968642834440) (lf 1499191) (lf 1499191)) (node (lf 67626206978075) (lf 8707745992987516633114) (lf 67626206978075) (lf 67626206978075)) (lf 3326259)) (node (node (lf 98966516727954) (lf 9298140900131284402234) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228341815) (lf 115459727441956) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 1062947375842639922) (lf 1827037) (lf 1827037)) (lf 3244399)) (node (node (lf 52231030431771) (lf 17249026170) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259970569) (lf 9224047654872394416142) (lf 57729259970569) (lf 57729259970569)) (lf 136355885252788) (lf 8043492068447412797464)) (node (node (lf 130304007577765) (lf 1126007667640188996) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965201) (lf 7748371183765775745046) (lf 7583965201) (lf 7583965201)) (lf 3162371) (lf 9371909845535072895004))) (node (node (node (lf 110512261177481) (lf 8043618181331607306286) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639543) (lf 945830695518486536) (lf 8120639543) (lf 8120639543)) (node (lf 138003407790235) (lf 801730896981180452) (lf 138003407790235) (lf 138003407790235)) (lf 3342661)) (node (node (lf 118209782210711) (lf 9372081009808703979598) (lf 118209782210711) (lf 118209782210711)) (node (lf 499761) (lf 11945951282) (lf 499761) (lf 499761)) (node (lf 62129453998121) (lf 107759522070596) (lf 62129453998121) (lf 62129453998121)) (lf 3449251)) (node (node (lf 270361) (lf 882787994900373526) (lf 270361) (lf 270361)) (node (lf 120410282221707) (lf 9224110705267177717774) (lf 120410282221707) (lf 120410282221707)) (lf 13872528070709319761976) (lf 7526983236581629083676)) (node (node (lf 104465417232526) (lf 1157554860700041298) (lf 104465417232526) (lf 104465417232526)) (node (lf 117661972979858) (lf 8707745990788493377558) (lf 117661972979858) (lf 117661972979858)) (lf 3178761) (lf 9297942726354516951070))) (node (node (node (lf 1216014783430770703) (lf 8855419035764380090414) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 67624059232283) (lf 129751902421006) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853197) (lf 801730901007810596) (lf 14832853197) (lf 14832853197)) (lf 3195219)) (node (node (lf 50029859676187) (lf 1157532865501102088) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105521) (lf 13556596806) (lf 2105521) (lf 2105521)) (node (lf 138554573168844) (lf 8707809069770579001418) (lf 138554573168844) (lf 138554573168844)) (lf 3408255)) (node (node (lf 11544101029) (lf 141297579786266) (lf 11544101029) (lf 11544101029)) (node (lf 130306960629957) (lf 78072708120590) (lf 130306960629957) (lf 130306960629957)) (lf 138555311210682) (lf 8043564128240474112028)) (node (node (lf 11879686289) (lf 78074452492296) (lf 11879686289) (lf 11879686289)) (node (lf 16443416773) (lf 82470754910230) (lf 16443416773) (lf 16443416773)) (lf 3277083) (lf 9371783745845017919518))) (node (node (node (lf 1237139) (lf 9371927874227233570870) (lf 1237139) (lf 1237139)) (node (lf 4094124077) (lf 10335076378) (lf 4094124077) (lf 4094124077)) (node (lf 6375989279) (lf 1062939679261524004) (lf 6375989279) (lf 6375989279)) (lf 3440993)) (node (node (lf 6862900449933387776138) (lf 11946696754) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747322053) (lf 137453047332946) (lf 117111747322053) (lf 117111747322053)) (lf 111225898279994892218925104) (lf 8043492064049366286352)) (node (node (lf 101716168319113) (lf 10805428262) (lf 101716168319113) (lf 101716168319113)) (node (lf 122059751022794) (lf 1062927584767868942) (lf 122059751022794) (lf 122059751022794)) (lf 14093889002893577404478) (lf 8043618171436002656284)) (node (node (lf 64325524299827) (lf 6051207670890045292552) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973385289) (lf 84667093270554) (lf 5973385289) (lf 5973385289)) (lf 3227943) (lf 9371909846634584522782)))) (node (node (node (node (lf 1122313) (lf 9371729710346070769708) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 801715505160667144) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 945840589646643226) (lf 67626072694811) (lf 67626072694811)) (lf 3424567)) (node (node (lf 116560313417880) (lf 9372062984415078187066) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341879) (lf 137449960325156) (lf 8523341879) (lf 8523341879)) (node (lf 1826977) (lf 909824988243640370) (lf 1826977) (lf 1826977)) (lf 3408241)) (node (node (lf 105014032031895) (lf 141296774201358) (lf 105014032031895) (lf 105014032031895)) (node (lf 118761216090308) (lf 7748326143371455447054) (lf 118761216090308) (lf 118761216090308)) (lf 17114800343) (lf 7379517368183718068248)) (node (node (lf 129754989985965) (lf 141301337702470) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027432137) (lf 801723200399786006) (lf 14027432137) (lf 14027432137)) (lf 3252619) (lf 9371927859933582409756))) (node (node (node (lf 109962438312073) (lf 9371783754641110941742) (lf 109962438312073) (lf 109962438312073)) (node (lf 8120639529) (lf 1125974681821446152) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029609626) (lf 945846087204519972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293511)) (node (node (lf 963870386419859607) (lf 9372026971011221946454) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 129754318340146) (lf 1564857) (lf 1564857)) (node (lf 1941613) (lf 9224317900536851087428) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 1319065) (lf 88520753217558) (lf 1319065) (lf 1319065)) (node (lf 119860459298954) (lf 7453286324582622838798) (lf 119860459298954) (lf 119860459298954)) (lf 2056315) (lf 8855148809891132719132)) (node (node (lf 7583703087) (lf 1126015366369067090) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 945838390623387670) (lf 64327135158341) (lf 64327135158341)) (lf 3375377) (lf 7379517371482252951582))) (node (node (node (lf 927837190414786698) (lf 9371765743541136310324) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 67623924949019) (lf 84672461881366) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832803997) (lf 7748515306650433257508) (lf 14832803997) (lf 14832803997)) (lf 3342675)) (node (node (lf 1270064576834289691) (lf 1157559253780561928) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 581699) (lf 901190) (lf 581699) (lf 581699)) (node (lf 1135039063399170220) (lf 9224434997425697816650) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539327)) (node (node (lf 161631296618535) (lf 1125988427864424474) (lf 161631296618535) (lf 161631296618535)) (node (lf 1695823) (lf 909805197034340366) (lf 1695823) (lf 1695823)) (lf 68727731888189) (lf 6862999529118679597084)) (node (node (lf 1466419) (lf 9127116808) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 6567779565245240213530) (lf 52232641470535) (lf 52232641470535)) (lf 3440925) (lf 8043699237328807100446))) (node (node (node (lf 10403111059) (lf 9372080996614564446262) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 111061009776666) (lf 8389107765) (lf 8389107765)) (node (lf 17114587355) (lf 1125990074984284196) (lf 17114587355) (lf 17114587355)) (lf 3539297)) (node (node (lf 8043618171440365453450) (lf 13557047370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14228717765) (lf 16778215528) (lf 14228717765) (lf 14228717765)) (lf 68727597867093) (lf 7895990169053459496976)) (node (node (lf 101166882300040) (lf 1157536166854606898) (lf 101166882300040) (lf 101166882300040)) (node (lf 122059751022734) (lf 693636808537489430) (lf 122059751022734) (lf 122059751022734)) (lf 17114816735) (lf 9371783744745506291740)) (node (node (lf 11363716799950966136868) (lf 675614715594063880) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973286937) (lf 1125984577425555482) (lf 5973286937) (lf 5973286937)) (lf 3424553) (lf 9371927861033094037534)))) (node (node (node (node (lf 22541666164741) (lf 8855364991469339918380) (lf 22541666164741) (lf 22541666164741)) (node (lf 105015642841239) (lf 882780298453483528) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733439179) (lf 945840591123136538) (lf 121510733439179) (lf 121510733439179)) (lf 3408193)) (node (node (lf 47832447000599) (lf 9372062992111659581512) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 13556596774) (lf 12819325111) (lf 12819325111)) (node (lf 2105561) (lf 9224281861844227407922) (lf 2105561) (lf 2105561)) (lf 3506545)) (node (node (lf 7010483411371519295630) (lf 78072305164302) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1663051) (lf 738668406764765198) (lf 1663051) (lf 1663051)) (lf 16711868599) (lf 9372026936926361485336)) (node (node (lf 4228243495) (lf 141304022384710) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 7453286328980669349910) (lf 14027399313) (lf 14027399313)) (lf 3318163) (lf 7379454321087469649950))) (node (node (node (lf 13624369291) (lf 8855364992568851546158) (lf 13624369291) (lf 13624369291)) (node (lf 16711622837) (lf 90169483231246) (lf 16711622837) (lf 16711622837)) (node (lf 6241869853) (lf 1098968476816818212) (lf 6241869853) (lf 6241869853)) (lf 3195211)) (node (node (lf 84628054252200188107210760) (lf 9372081028500401651824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548473) (lf 13153910852) (lf 1548473) (lf 1548473)) (node (lf 68726792233005) (lf 111057654333510) (lf 68726792233005) (lf 68726792233005)) (lf 3375485)) (node (node (lf 29139809902597) (lf 88520753266710) (lf 29139809902597) (lf 29139809902597)) (node (lf 59928551710789) (lf 9224173755661961019406) (lf 59928551710789) (lf 59928551710789)) (lf 69827243499579) (lf 6862945485923151052828)) (node (node (lf 3288670225) (lf 137449758998632) (lf 3288670225) (lf 3288670225)) (node (lf 14564368595) (lf 8707773012386257649686) (lf 14564368595) (lf 14564368595)) (lf 3522833) (lf 7527109338470707314718))) (node (node (node (lf 44531361898505) (lf 8043618185729653817398) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015911276699) (lf 107762206408726) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 90167336026148) (lf 6376087639) (lf 6376087639)) (lf 3359063)) (node (node (lf 102814874558603) (lf 17248141326) (lf 102814874558603) (lf 102814874558603)) (node (lf 46734412161093) (lf 129755928952906) (lf 46734412161093) (lf 46734412161093)) (lf 69826438094895) (lf 981871586225709086)) (node (node (lf 26940786663461) (lf 141299189956646) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197556295) (lf 945833994053369870) (lf 61028197556295) (lf 61028197556295)) (lf 114852675792889672121417788) (lf 7896026204447548293148)) (node (node (lf 168229171806259) (lf 129751499767816) (lf 168229171806259) (lf 168229171806259)) (node (lf 119311441748119) (lf 7748371185964799000602) (lf 119311441748119) (lf 119311441748119)) (lf 3408159) (lf 9298086841542593069086))) (node (node (node (lf 14161240211) (lf 8043708259921224646714) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 10335666202) (lf 12685107381) (lf 12685107381)) (node (lf 778333) (lf 107756837699622) (lf 778333) (lf 778333)) (lf 3260771)) (node (node (lf 14832345243) (lf 1319016) (lf 14832345243) (lf 14832345243)) (node (lf 1468216364308684866) (lf 137455329034356) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1675407239156768820) (lf 9371765723749927010320)) (node (node (lf 163831125229612) (lf 141300398080068) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436465225) (lf 693636812966674454) (lf 5436465225) (lf 5436465225)) (lf 1056895) (lf 7896134290838605381660)) (node (node (lf 12148170917) (lf 6567734519353361776648) (lf 12148170917) (lf 12148170917)) (node (lf 14564368585) (lf 7748434236359582302234) (lf 14564368585) (lf 14564368585)) (lf 3244331) (lf 7895990182247599030312)))) (node (node (node (node (lf 40134926082057) (lf 6863008546213539004462) (lf 40134926082057) (lf 40134926082057)) (node (lf 855785096552530070) (lf 1098953083654291464) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 138003676356763) (lf 84669778165786) (lf 138003676356763) (lf 138003676356763)) (lf 3522881)) (node (node (lf 1252047979033116695) (lf 9372062994310682837068) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819226783) (lf 901158) (lf 12819226783) (lf 12819226783)) (node (lf 9445732885817342951584) (lf 9224317890641246437426) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 1157559254183215118) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486237360156401730) (lf 7748371179367729233934) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 1761463) (lf 6641539521041959993372)) (node (node (lf 61026049777679) (lf 111061479833674) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157712302146) (lf 882787995034877974) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3449251) (lf 6862972508620426952734))) (node (node (node (lf 43432789811215) (lf 9371900848231422787630) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 9530032142) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 7453286336677250744356) (lf 8389369933) (lf 8389369933)) (lf 3342667)) (node (node (lf 14563877015) (lf 17248092168) (lf 14563877015) (lf 14563877015)) (node (lf 1515697) (lf 129755526299716) (lf 1515697) (lf 1515697)) (node (lf 139104396091597) (lf 1126015363751493702) (lf 139104396091597) (lf 139104396091597)) (lf 3506557)) (node (node (lf 1315079681179164676) (lf 141297579245594) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 121509793849541) (lf 909805195021041678) (lf 121509793849541) (lf 121509793849541)) (lf 140204578660539) (lf 8043555121041219354652)) (node (node (lf 11879702697) (lf 1126029660020228204) (lf 11879702697) (lf 11879702697)) (node (lf 16443416787) (lf 8707809041183276679190) (lf 16443416787) (lf 16443416787)) (lf 3473689) (lf 8043618172535514284062))) (node (node (node (lf 936836693155233928) (lf 9298086854736732602422) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126004373065261234) (lf 10067230742) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6376054863) (lf 909817292064899108) (lf 6376054863) (lf 6376054863)) (lf 3539291)) (node (node (lf 120407194820747) (lf 17248239642) (lf 120407194820747) (lf 120407194820747)) (node (lf 11953868503918762827842) (lf 14093713490) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 1974385) (lf 5829873768000938803216)) (node (node (lf 57727112241161) (lf 115459526115366) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197523471) (lf 9224317870850037137422) (lf 61028197523471) (lf 61028197523471)) (lf 9445872513900345000124) (lf 7379535384781250838556)) (node (node (lf 100067639189650) (lf 6567680476157833232392) (lf 100067639189650) (lf 100067639189650)) (node (lf 5973401685) (lf 9002749782979330211866) (lf 5973401685) (lf 5973401685)) (lf 3178789) (lf 9298113863140357341214))) (node (node (node (lf 12147990681) (lf 8043744288718243676218) (lf 12147990681) (lf 12147990681)) (node (lf 12685058205) (lf 97867541135396) (lf 12685058205) (lf 12685058205)) (node (lf 729169) (lf 882803390882021426) (lf 729169) (lf 729169)) (lf 3211625)) (node (node (lf 34636696870935) (lf 2105454) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259987013) (lf 7453160223793056235534) (lf 57729259987013) (lf 57729259987013)) (lf 136905641074869) (lf 5829873772398985314328)) (node (node (lf 1417261) (lf 1157554859760517188) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 738672804811276310) (lf 7583965261) (lf 7583965261)) (lf 2105599) (lf 8043735265026314502172)) (node (node (lf 12685058213) (lf 6567779555349635563528) (lf 12685058213) (lf 12685058213)) (node (lf 14564270233) (lf 882790194058133530) (lf 14564270233) (lf 14564270233)) (lf 3195187) (lf 8043618178033072422952))))))
set_option maxRecDepth 524288 in
private def p21191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c16482c70d4a1aa42cf85a10d2217c42738163070e003c03286f69b8713bc1f4843b0a520ec46cb86a28db716142c084c7066613240bf81eb0afe160c436886f0db6218c1df83bd136a25f4278800d1b860b926e3c5bb0b3a173407a4dc38c4e17840a048659a462192312c6610c4921962bf8dc310c9371620183cb0755370e2bf858310da16040f5886f09e226d2432c865109d07ae2bf858310da161443585810936125c251885b03d6131c2818dc185ce0c3a0f5c1eb0afe160c43685810b0a21ac25287fd05861324102857f0b0621b42c0886f109e13c448141eb83d615fc2c2886b0b0621b425287fd00f2077c432c5850b02363426441eb8afe1614435858310da128c42d84a50ffa12bc2c0886f0aea0b1c1618dc11b86073c26484c71b8a0b9c43184ef087621940b881330286213c137822b03d6156430586a70d7921962c0857f10de160c436886309de161443584a310b612943fe802910ca36340454dc58afe160c436858110de125c24983c910c613bc48145c38b4a170a6e1cdc10afe1614435858310da128c42d84a50ffa12bc2c0886f0aea0b0c26484c7040a213c278826f1b860b54173886307d210ec2ac86bd0b3e194c1d94dc38afe160c436858510d6128c42d84a50ffa126c24b849307920c54014808f132a022a6e0c57f0b0a21ac2c1886d0946216c24d8497061e16142c084c70afe21ac2c1886d0946216c17385029b7f080c2824dbd819214d44a849ad85c2188e25086230d5e19c2432c06d00ce21924cac49305920af403480f890cb24ec4d6857f092e12344ca83dd07a221926ddc25b00ea078a6dcc2d1063925964dd819b12c936de4cb8357138903c601980f09a9b16142c084c68c970e84001864b0d1216422d3c6af0b4d340669e815299df16042bf8cef0a8117de2f68d4d05f1163e0bc85f70b1e19d46804db580ee36ce01980068e8305fc67440dd8532037408e427384e609ac133874084e71cf4139876c9b630e3c6c44d9b9b3603d26d7c1991525035e15a848d0239035606b80d5000d36662428d99076536a624285690d86198a304c60903dd03b609680f881d703b400280ea9b470e2c2368da91b46127c19183f705e136b6173844b069136ae034800689d716142754da9888a111c1784da78c2e0ab2674c4a119d205e26d2c4e109b5368e1c583689b27364c1564da1828605c26cfc5a50cdd36762cf86a49b3712142e686bb0cc9114e09684529b3319946cbc6bb0ca119ae2d1866b09093656096844f01f1114e22980f89b271854361c6c50d853646632840d18c1363e35d86088b8b1a7c2e248e391c623841654d8d838a09f40a1818a818304bc06084970595362e07a81ef0b9e1a9c3054205828609f41024d8985ce0c526c3c5c70bf31a242fc4d8583ee07826c1c1f7010d344618e8d1102f5030609780c0822f04ac14c81169b0318e43244d7f808e35ec3164d7d99be18da6bdc69f0b5535e603680068adb15dc2b64d778af2110c15680f50c2e35d635d85cc9ae715f42728d71855a1a4c34a861a9adf0ef41d445938002033c2e385930c760c826b6c6490d671a7c35946578d8a195a6b5c68d0c871b1432146818d5e1a026b4cd11063d359e69e814e8ce719cc2504d658b0a16042bf88a709a6228a6b1c493091a01e403a842c9ac3352417b462f8cc218ba6afcd1b064135766ab817c8b1b16340014d5b833205f26acc0350bfb01ac003459b8b3617f26abc5fb0b2f000c2cac5970b2935561908d539a2205f26a8c59b0bd9353e2f682fb1a9b166c318458b8b160b3c31582fa9a8b0b4c6a24d4b9a5e054a6a4c62f0cc217aa6a3cd2d05f5351617d83a11a5b18ac35886468c731a7c31c497b8b0215fc4bd85408b0f161c00149a785a60ebc69b45e18b3617824bdc493091a33bc21585810afe0b1c15a8543047e068c6a289ab033633742fb858f0cea25ec69689a70db22692696c5850b0234e24bdcd2d12f535162c0857f1a8a150a1cfc2d3073d351647f82d3047e33b2326c6610c99350e344864a9a83066c0bc4d3f85a6128269ec4a10bca1ac43394d3b80ce001a69cc341098d34de1cf8d358c96164c33b4d33833e054a677c5810afe108467785429a6305740a84d1f8942347c0eb4d2f8bca162c2ff81d69a5b0b342504d2b83a617fc2c585e502a119de33b84a08bbf1abc2ef4d299a4e347c2504d2783d20752685c2d11a15349667386389a47160c2c083bf0a05348625081d51a3f19dc68ec6890c05346e00186391a331a7c2c64cef99de23fa68bc3bd05e134561998d0a99df08fc677431f85a20c7a677cd1519de19d268accdb09411b6627086d89a2733cc190484b89420d5c33c8d0f064120362c2858110962032688c5fb1a1f198431e46d98b0a1b642504d0d85a20cdc685ccf3063d34262fa858b0bca053a679ccf30c71341e0f1820702a5341667d86369a071abc311484b8b0a160425a84b71095203640684b11015340616884a099ff01c4003413f827e000c2ef86af0b0d33f63398cfb8d6218aa67cc4a119d205f267bc69f0bed33d6671817c99e7163c678c675094133be2c785f719b933b666e8ceb894233a62fb8ce78d3e19d2672c19b19ba338e0a98ce18bea337e35885e499bb066c0be4cdb859e0b444c54cd9833626ca66bc9ab033625821cdc2d30735) (ReplayFast.packedGroup 6 0x13c4455808310a91b160ce89688c1b1b14306485d885a14bc2aa485b8b0a15fc24d849305920b1c15e8349064e00d401b83251166018407c80d7114a1bec3c887f1007e031c484434d895e0d322e0c66d0b81214e66c8962909f25640cd8992903b00d4003481584ea03d2408c2c705863682400c4850b6716f435386668b4316842d9465f8b4a197a2eac6c50ba91ff624b848d00da019c1ee46719b8e02e2040c081119d16461278d1e8907188c17143158b22000a040c6510936125c1878080862302ec03380ac8103063432880811a9a120c1018083005e05540f281eb095225fc4aa82cd001a04fa040c18d0b0a16044008081098e125c24d83110ce2160c2c082c705860c546df81708103020418387fc9003125c24d83110b0a160c2bf82c70586231c4bb897d060a225444b84a51002207424146718b0a16042bf889909622252254c5850b0215fc3388811116d0c5624d8497062a16142c1857f102a26c445a88950952201240ac49b092e0c542c1857f136225fc4668307102a225a40ec20302e120562528800902312d440e46718b0a15fc33847fd86022642338c4b1096e206a328c3c705e116de2d285b6831b19443388d4d03191c4611885ee8ce335342bf858111421614338889c8def33f425046db824a362a347c203029519463288d4d058e0af40c781468ca315fc32888531a9a16044508585113a050c338c1b5102919466a685830afe227c2c088a103ca13c43288505137919462bf8581114235342c2889d058e0af4259818f102918d633884a08c671284692831c8c1300cc6d544838b06160428243838b9a1aec2dd43098b421a4a0f5c2c7057a063a0c6c2c7057a06320dac4b311f5020646488c705fe232a012c5850b0616042bf857510de21ac43681eb10b60e0c1f684a30c121c440938231004a20440da84b309ce1a442cf85bd090602e2012c57f0b0a21ac2c1886d03d6216c25180250b0221bc04084830afe160c436858110de18cc278884f0c121c44118858510d607ac42d84a307da0e0c012849b09260b1c15e834d03220b54099814306121ff431a81b902c617ce2d285f28c6715fc2c1886d0c121c44118868f0b0a21ac0f5885b09460fb41c180250b0221bc2ba849b092626f429484b10d5221742d086330906266c18444838afe182438881eb10b6003c00e84830ded1826328857f0b0a21ac2c1886d03d6216c25183ed004a16044378575058e0af443186db0106213c137822b0a521a8c0c8859d0266182236dc6510afe160c43685810db621ba431c68f0ca215fc2c2886b0b0621b4012858110de204425989bd0db713c436d468f8afe1614435858310da07ac42d84a3004a1604437849b092626c4258885d0d1e0d3236dc083109d1a3e1e3865183d60bbc2c0857f10de218c2c2886b03d6216c012849b09261a3c25882d712fd08be26a89ba83d715fc43381eb001e126c24b8d890afe1614435858310da1b6c3fe84a5045e00942c0886f0aea126c249886309de0fa421d85290d46167432883b313370b541a648cf8b06160428141eb8afe07ac433c85d0afe1614435858110de12c401288fa83d715fc2c2886b0b0621b40f584a50ffa1b6e012849b09260d3417386da8ebb00dc00346db8b0215fc437858310da218c27780250b0a21ac16382bd11f6240c259850b0be22042352c05d0bdf16c42cf85bd017107ae012857f0b0a21ac2c0886f0936124c35284b110ba1b6c2f781eb06991b6e2bf858510d6160443784b3102200942c1886d058e0af4117822b0ffa213c2f8c143032117be2bf858310da218c2c0886f09de17bc28188ce8bdf15fc2c1886d10c60fa42c0886f09de15d429486a90b4217c42c2886b0d4a12cc4088025058e0af42f78191026626d40b1850b02861ff2352c025136118a668186288d1f0d3442e45ef837206ec3fe80270ded07ae012857f0b0a21ac2c0886f05ce020642e84b1136100962bf858310da16142c084970926131c012808107d20fb41f8886310b61c4417383c901061412040c0250b0a160426381eb095e15fc2c1886d10de15d424b8493091a020427684ef09e2218c42783c9010602141a087110eba049c22182750bde16742e686b901e6155c061842b10ce103c208899a8bdf15fc2c1886d046215d43518526810307ac257857f0b0621b42c2886b0b0221bc2ba849b05920b1c040875d088609d42f78559055608bc11886b90ffa1c442ce868f09ce0e0c1c3885b0dee00a403240818b0a07ac257857f0b0621b443585750db614a435186a50d5616742cf85a30d721a442e080810e22049c05c800f09061bdc432c1bb070e139a040c5810afe21bc2ba808100fe218c427843b04de156236dc23104561c4403f884e8bdf09d422185290ab21a8c23fc6bb0d7100962bf858310da21943fe822f073216040f5886f0aea370c43186db1b9211fc29484f1109e009446584830dee006c04187108907126c16482c700c900962bf858510d606e42c1886d045e07ac2578575001e058c2f785f10b3e168434885bf09ce120c1c183870172216c37b80250e2111fe2ba85810afe21bc2c1886d03d60e6443287fd045e370c36d88630b0a21ac0dc84c7095e126c24b847f07da139c42d869105ce167c2f78163001e0c426e4c57f0b0a21ac0dc858310da08bc0f584af0aea)) (q (ReplayFast.packedGroup 6 0x16042bf85831172009424d849706fe22b41f483ed0946129444c88070626009c014800f0b3e1bf438c8129070e1c4402d437f86fe0fb61f685b5000d0fb64c885810afe019c03687fd07d90dfe1b4803b0b0215fc2c188b9004a126c24b84a3094a2264403831305ce009c007859f0052228437e871906fe169609485a48b6b0da401d85810afe160c45c80250592126c24b8493057a00cc07c8793024a23e425184a51132201c1898027001e167c01486fd0e320e1c2d2c23107e217bc02d45a39a7a05422bac67b09410da624d8369092e0c4c2bf85810b0622e40128899094623e21b4c5810afe160c45c8025001e0da425184a51132201c2cf8029004e1c6437e823107e20eee1c386a486d30eec2cf80250b0215fc2ba82c909360b1c48c89910b460da4272838700c21bf21b4c5810afe1a4c34a85a50e3202ec1b445a58d5216042bf8583117215d411883f10a4d167e01285810afe06e40dd8807004e1bf21ddc5810afe0da42cf83ba8b4716042bf849b091a0d7c1b788a68b3f02cc016849b058e0b2403043698b0215fc24682b50592047c3f9849b1232264449880fd128e01a40038037133a0da41ac88a68b3b1a5c294c66d0b69139e0dd838700b10fb64d2893107a222c21ddc0bb0e310ec61e382ee8707110c13a855901e61afc1a6c66d0ba50286050878f0ede032c39a40a181421f1c06388888587252c270894681830304128824b12e9089e065895082e316942ee40c192a209344a040a39ae2139a050c0c9018a1fba03ec57f00fa1d32040c25102f501f62c0857f109a21246de882e80f703244a840558406062a012c055120601ec2bf8585004a1e444ca85810b0601f41f6850a80fb15fc2c280250f220214467407b870601562bf8585004a1e442c088b70b0622d427784f110cd00962c0857f0b0a22dc2c188b509360b2416382c3057a0ad402a809100fa019406086fb0e2e00940c688bf00362014040890309e221546c68170804b15fc2c18585116a0b1c15a82bd05860154048807d01821c5c11883f109360b2403286fb00f6160445b82750886028427788ab004a36b444a801d01450286481849b00f6124c1a584af0afe160c2c288b5058e0ad415e82c300aa024403e80c10e2e08c41f88581116e09d4221857509da0eec2ac407d8b0215fc2c288b704ea110c2c188b5001e01f4455802501421c5c1f8834c8147049411340a1804a01ec2c0857f0b0a22dc13a8443024a160c45a85750936124c16382bd10c6020c42a80f30b9e174c2cf85a30c161afc0508559026612bc0c880a2804b01ec02a80910b0a15fc249848d05920ad4061811b0fe2031c459842b004a1c5c4318d23120501f603d8055012216042bf8585116e09d42218583116a15d4249848d05920ad427783e90762030c08d87f1018e22cc217842b0a5e0e642aa86bd0b3e01f21d8c57f0b06161445a83e90b0222dc277807b04ea110c092849b092603cc2e7859f0ca60ecc16a834907070204481434d824a08c4113c0b9070603ca03dc07b00d21d7403d40a585860ad410f407b80aa02442c2857f091a0b2415a811b0fe201ec45980c711bd01ee2c0857f0b0a22dc13a8443024a15d424d849300f6009438b886301e625342e980810b461afc2ac80a5069901f632983b080f715fc2c282b5091a015404882c902361fc4012871701fa218c03d8035064e020448f407b80f6001a012c57f0b0a0ad4246805501220b2408d87f1012a024c457851f004901ee2bf8585056a123402a80910592046c3f880c5111a160445b82750886160c45a8575057a01ac130852f044e22ac03e807b10aa1c5c278822b07e215541ddc6b90b3a1a8c29242278b0215fc2c288b704ea110c0928583116a15d427785550d7e168c2e9881483df16142c0818d02e3133c25488fa814b09d422185750926123427683bb10b9028e1a584a903190286278822b03dd015602a859d0afe16142e68581116e09d42218057824a03d202ac57f0b0a04942c188b50b76015438b83f1046202d202ac57f0b0a015442a85830b02015c43180830a0624ea02bc57f0b0a126c16482c700ae1bec05d806480af15fc2c18585116a028c45783e30cca175c2c088b7088604942ba80a50546089c01280a101761fc4231848500ae042a052c6a30afe16142c188b5014622bc1f1857510c6149202bc057117d028e2bf858500aa215430b8581116e09d40928583116a15d424d82c9058e028c05287f1004a089c14682ad0176019437d81b703662014408881a80ab175c2dd85810afe161445b81250b0622d424d82c9058e13c4435871702e211e41f183e9115e22ac03d8529014602943f88025051a042c01d806100aa1bea294c93b01020fb61e386da80ab15fc2c28583116a05c41f6889507c622bc23c85bb10d61c5c11586170bae160445b8275024a15d446d80a3014a1fc4012828d055a042c0db8055100a00a445f41718afe160c2c288b50456160445b84f10aea1a8c29485bb10d605c438b46db90b6001a0b8c57f0b06161445a822b0b0222dc278827508860b1c16188db0db602ec09988bf02e20584402486b845604941f880b48ce3049c33843bb8b0616041dd85028b7b1a9c2de46198c320ab2352c1270d4916c62de86a70b61219e455808510a9218e2c0857f0b0a22dc2c188b509de) (q (ReplayFast.packedGroup 6 0xb1c15a81a3057a098c2c28581138a25ac16181a70182163c10381530bda179430986b10cf617d40bc817f09921b644e0458f8b0615fc24b848d0a42163c0f141a78b0a160c415882919ba129468440f9857a0ad413185850b0615fc16381a3137226cc4a3885312c62644128817d034e0b3c41788290bea081c26886b10a4218ac07c458f80e201e41ee44b7859e0bec1b4c0030c561ac42c4418d804a0da42c28581098e06342588964895334d41d0434b9ac6001a0dac2cf1a01069e4dc894704a233d203ec06119fd01ee03d807d12262684030849b091a0b1c15a81a312ba066c1b38227034e24b44d182bd056a097c4b780a5049a083c40f407d80f6126c246836700fa069c03082c7056a068c24d848d06ce089c2c1857f092e029429081b507b90c964b4893912e6093418ec20f1a3d0b0e4e2819b12d501f616382b503460b442c285810afe248c48e89191216243c0cd8357107a20ec41b853309c201f448d422f80de0392113c10d00a507be358868483d7353c0a941b580ee03920d3c07501c903e61e582fa81cb0184003407d8b0a160426384c9066605fc688407b80f6124c246842f057a0ad4131858101ca268c4a2825101f20d2c03e40f9858e0ad40d140e5857a0ad413185850b020b1c07284c709920ccc229817f02f217ec330863d03461d32072c0f905a2123424d836719f21c5c128894912860d5c16180e481f30b442c2858101f2270426384c9066605fc0bc85fb0cc218f46db831c81f3271424d848d06ce36dc07284e11371039616885850b02136c32988a30d0a12dc35885f502f1035e199831e80f7064c15e82b504c616142c080d705a201ec263833308a633cc3a640d79342066c4ae407b8926123421782bd056a098c24d81eb120e01ec072874906ce035a072c5850b0226ec38c8813110612cc44340d78b0215fc43b887b0a6221e203dc71704a2066c49f40618b0a16042bf82c90936123416382bd056a08bc01d81a700f6150c2a080dd01ae0ca41938061098e063c0da40d780f61b6c4bd80e512b901ee072807b006e23c203ec57f06d2212429a882e80f708bc01d85850b02126c24682270992167c1b78493057a0b2407c803b058e0ad413181a70b0a160406b832711fe067403d807d064a20943ec890681af0b2401d82c70936018415a80d7034e16142c081b583de23fc0ce8325095220dc0da883a89531344378803f0f490c9640584d11011089e117803b0b0a160416382bd044e163c19285b4844f12a415e82b504c60b24117803b01ae0b1c0d385810926167c19580f9031e0d043b7807d0f1e01ec37d883b106a089c412478f8b02271438b834a80f701f42c2807b09a2211a3b7c17f045e067438b898102f60b34675459f845e00ec01c44a98b0a1604249848d058e0af421783270b690396117803b0b0215fc16382b50ede069c25486db01ca1e4447f819d120e20f441d853110690396117803b058e12a436d82b5062e069c3b785850b0203943c784c90b3e1e443ea88ff120e1f640ce88248fb305cc299883a8fab161440b880909a623fa3c8c22f06b623fa3c7c40305a216142c082c7057a063c68a84c6895308bc3b782d10b0215fc254897b0a86150411f84030f1e0c8431e86610bf61b140be478f86b625a2254c2c700760ad40d383170926123415e8263085e12a43c7882510ee067438c478f862e124c246842f059200ec06b835b0e321efc021882689530c5c249848d085e0b2401d80d70b0215fc38b819d06b61bec41e883b106a089e2998226845f08bc254876f8936123418b83668b1f126c246836c845f08bc254c8d7006a23c21a5c8270a6220b2117c5850b0215fc24d8493062e163c26488d706961dbc2a18541047e100c117818d063e18f433085fb02fa23fc26b84d3113508be16382b5034616142c084c911fe0c5c11784a90f1e203447d478f89ae359425b88fa895316142c084c90b3d08be168858502f617ec330863d064208bc26884d7101508be2bf8025095208bc407476f857a00cc15a8263062e124c246842f0b0a15fc48388df04a2104443b88831112134447f4711902614cc40c458f82fe16142c0857f058e0af40c784c706661c442c785430a8208fc2018d6902f5163e0bf858f092600cc15e82b504c60b2407c85850b020b1c0c784c70666062c0bf80050e9a18f433085fb02f63614060474d862e124c246842f05a20c7c18e871900f701ec3a4c4d709aa009203dc58500fa134441487490a6e01ea38cc94b0822271238bc94b04a22712388c2d1123a1bf418e8357121d1bf61688cf28b1f064c2c746fb8b0a15fc3ec87d509a61e8236dc5810afe150c07285408d7b128467e82f68d7303f402380031a3216aa354c2d11aa91a8e092822d01711a4e00e81b30d49197e0e380608ca7136c18e8d0f0d15185e67081768c17085c0f18299015117de1c78447093d13962be84e48bdf06bc27145dd8a0211342af45d780f20eaa2e9c2750aad104e08484130cbe17722e6c4c505e103d6094844101e916ee092827101e916ce03683bf07510dfe11883f1090a16cc05a43698926126c1bf85bb06920da401a85810afe0af415a800700d201ac12e88910a8603022ddc2c7057a35340c781ee8b6b131c0c7459f8936124c16382bd031e0d2c0f743ed8bee05421bfc3690076) (ReplayFast.packedGroup 6 0x752332c161027b002409e4663840e36ea309c3211b0218420a0c58d0b0e33dc2ef817b028208fc30946618496197e0ea817b03ca05fc0a5465d84f2063a32dc3af0739196605d80888c8b19ac36646418a96151212dc25b00ea078231ec64d073918ae69a86108c4334146dc461f8066069a30ecdb90c370bf419982ec8a5b14b467d82f88c2b1034125832103ae17e431f461383ca0782308c40d07410d2e169834a8827048c209460f824a366a1c2c3850d250dfe093837e8c1704946bb4383824a0e0a303c3eb0d4517be2be85ee8c0701c430545d38af2174a16fc2cd05bd0b9616682e48a4f15ec29340f3824a03ca2b4c5770ad115ae2bb856a8acf15dc2b342e3859a0b8a170c2cd05c114962bd85248aa715e42a942f5859e0bd217cc2cf05f10176094805c80b304a402c40b9824e02e205ac127016902de09380b68aab15e42aa45598af215622a8c5790aa1155e2bc855686370b4418d432185a20c82271c57d09c5176e33685da8007184c00145f98c26181a2e4c6610b9116e633085b88b5319842d445ed8d2a19122f2c6950c81177635386588b8f1a9c30745ad8d7619722d5c6bb0c211666344869c8b1f1a242e345898d3e1a0a2c2c6b10cfd160e357869a8b031abc33e44a18cf21282242c66f090915fe33484848ae7199c24245638cca12122b0c66309090ab630e82ac8abf186c15640038b32000a296c58900050e76169839c87430b4c1d041098246042202dc12900b50bee16782fa8217048c08544e98b021772273c1310cbd134609484e6893715f4432449787ee36c206ec12b01b9081611a820480cb04c4032405f8262017a08fc12b023d046e095811a89271614274448d8b02158a1f6c5830a5904660958118823b04ac08e43718afe15ca1b5c5810ac10b262c0855e858f0a0c22942c383ae06ac0bd42bd855a12146cf861e856b1854156422f855a188430f422783ae05f40d5c5f90c0506962b285488343152c2a340f180de0434078418d8066089a071c4a119ce1a1a060c37109160daa052c1a5056206aa03ec0fd0f4101ee16783ec80c70b3c37b406182ba07a409d40278cc216b2012c07b00fa055401380250076018424d848d058e0af415a81a10b1e097c0c680a506de1b1406086fb00c608bc161814e818316042bf8825107a20ec41085330c7a25aa03ec0e300f6163c01286c5091a126c01d836f058e0ad40d0802700c216042bf807d045e1bec41e82c9107501f615e82b504be0094362848d093600ec1b782c70342030403e882485930b244b142c38bca1ac42fa82c3132e0d7c4e242c385861c5c128835f12850b0e362817c81cb081c11f81e281c70b1c15a80250076068403d86c5004e018424d848d06de038c37d8331058603921d1c69f01fa16ac02343258c8a1a5432d42c9804a1bec66d802719de160c2bf8991136626e44ce8531064218dc358862b0bca0bec69983cb040e1482117c423066103e634486b481c716142c187f51072129441b407d93220d7c4d940278b0215fc15e82b5004e01f42a1854104ba038c072407d804e0e8c11782bd056a009c12f80250d8a00ec16381a9091a126c1b7806109260304216882506621bea013c497091a01f4013406392b20d7c4b44027804a1b1401d82b5058e06a4246849b06de160c2c0857f05921484103821b023e009c03181530bda179430986b10cf617d4192854309a203e43a444d18b0a160c2c0857f106e20f441c883b104a14cc4cb89b909461b6a192c025047e356a07cc35f0db1018e1928958804f00ec2c285830afe0b2424d82c71066210442288430f46134401f89b30dde03e42518063004e20c237dc7150df6264a3a4cd3f131d1b160cc86c48e330b3c17d8cfb0be91c561ad835f13151bee1ac89a08de31ac431582f7859e0bda161c5830afe0b0a33ac54d094214ec359867483d70b3c0f546db859e35840a946d993560f4449c45fd8bfa18b2342c69f0d0d0e8e2c1857f092e12341d1465382a6165600185950bd518f64ba820f127917f634f868709b90f7625080030b2a19e21d1c0a507ba1482012c07b0afe16041d180248b6b0f4425b459f859e212a2c7c57f0b020e8e2a0854300c20af415a825d01c6001a1a5c53d1ada0e82192c92507a2258207cc5850b0603e203ec07d07b9009601280611b5506d6037810d0161069e0378006831b019c07240f990861fdc252884080f701842fe402581f20af415a826300c216042bf82c70346069c0c6858f040e06d4012882d105e14c41a58826804b03e40d3818d057a0ad4131858f040e06d424682c90436046c28f807b0b0a160442783250336009449284d3111622043e0853107a2025444189610e2a358c1d3808303c10c964a5893901ca358c03c8cd7081e0f4443f41b58e2e094449f8943033606d20c6c0f9034e0b1c15a81a3057a098c03085830b0215fc249848d01820634416882f0a62209c216800705870e8c03980a50a410636060884f059e063410382c30336347c4ab42c39a3e25ca0c6c84f018203e40d382bd056a098c03d85850b0616042bf8493091a1484161802509a6222c2988883085a0e8c07240258b0615fc24d8497004a223c0c684e1094625944398341061d0b0e2bf85830a420f2c1678061092612344a5832507b610b466b8331081e0e841a78d46834f)))) (q (q (ReplayFast.packedGroup 6 0x4b424e80a1105e188437c84d30c8a06cc0dd87111042220a322c12d0ece125415d852f06d6221c221827502561efc23482950aee0484322822f0d9e15b2322c12b0f7e11a414a812f0e2604c437c85770932048411282310452215c4428851105a220c1c382370a2e21f42b6887f07be1912416c49d058a13aa269c495057614bc1b5812b025a02844178621093a0b14275888309a620b44a5c2c50566068a35dc093044a1aec085482f825604b429b8533118d1886095812d0a620bd641787c485430d5c17782f105fa0ccc31082f483530a840d4469d859e0bfc34e44ef833a136a1f4c3e909de149211bc23709fe0fb247fc341065d15962b2817c8b8b171406748fb865e0e24198438d8ab6151a194c38d09250c8e26588ff09990a5e191832907ed047e14b814b023e05222fbc3890bee0eac47d83a89293233c236832e928f33c43428da48c8f0b4c69b458b8b16191a4a2c23f03a9250e098812b009925066a482f68b970bf401640f381e604242ea85ca8ff302d42de86188fb309d42aa47978fb2075a018c131025e055400d803111791c3e1d6808e8e1704ac097879701261c2a379c131025e1fe4387801b0de50e8620783a089cf00ac017839709cd24fe1ac84b6927b0d7c17f82f68b6308c41f880b70b62016a49dc03d0522042a0dfc233037e05ba1ecc2310a49045e03c893d03c6045c14c811d07b224ea49ec079053a029c08e893b88e20eaa49cc40f073d17360c48187059513a614084e88a171734285493187a20e7244dc89b0d1524b61d6808a924b019c5c743f785e20cbc17683f708da11141c5849e87eb11ac1fa46ef88161bba491c8670aa9247e205839e923b07f40b3c1670291246e1ca84929233102c487491388420eaa1fac3f50049243e1908d810741047e119890e814f0a740538475023d243e0e282790595242e096812f00d6360a484c3d11a89241e12f80e6920704c4097802a91ff0a0425f84e905e1070e1c681c3092523ee1f988f988e6127a47ac421065d23c61688d1290c7083c43148df80e60f6c1d348db84760fb2110c2870442369a46bc44308fe35d42ab825101e508ae11584f10a49233e1a0832c919b0a14262836a81bb11d406e440188020fb22fbc44708960ea2012c0250bed232e0128da2893f009424f42cb804a0b2a464c03704b9231e45687ec905f031c3b641778cf605da416c82d105e14c441340e381c6137245fc5f903a91e7623482951b511dd63ba87cf018a21d23cdc077084a03a238ec71d0f3a03243cd48b982be053a45bc25102f922d617e82f69167166c0bd48af859a15d2456c887018a1e32455c40d073d229e1688cf306350b8600682e0914b36742b948a3875e0b8a450c6771a3a074a44fc62305bd227616884a089530b4c254489b804e011a2b2c565008d1f1e29887c691330ccc37e489786b21af244ac34f0d7922461268d1e911f0d5c37e488d9aa636e2445c15d029d222631682f69103081c0f281de903f055440f466f8cde0bea43dc0371b5521e607e804690e70bfc35e486d8c5e0bda435c19b029d219e23f856290cb066c68046978336054a2b5c40b0741153e1728625059a12820d7c1af0bde1a3434b86990d8608bc335854f0ad5218e2ca81508de336e4378863690bb066c674485b80ea097a42ac5bd0171214e67b817c8c5318a417b484f81da09fc045484d888a10ba0c7c283031d212e1ad8849833a12d2423c42500ee0ea21b4c36905ed12d61688cf119ee18e434284b4908b014c02681c183820192421c3571b7105160aa8144908324c449782ca907b066c6b3483b88fe369a25ac4b502f10c7e19b82e5063e0eb420183a884ab066412a483980da35ba41bc3cb075a0e9a41ac1f70f450e961e583ad074920ce1e58831884a01dc1d5467b82fe19ea415cdb5147120a608d8052904b23d447982ca89cb0d946b584e48edf05fc3b7814689f30ebc27c474182f205fc0a38155029d095612a815505a2359a12ac2d10e82051a0fac1f504a920860e484ea903f07940a4481b8176022a40cc30505ed205e0aa8815840e0542408c30113f5203e16884a10cfe29da406c1f903bd202e0348be6901319fc403c5fb0c0a1982402c3cb05f512d66dc84b509b51ff603c81e28fef092c11347f580d631023f8c40307560f2c36247d99a3a0c523eac5490a8209ec24647a5850212323d1c07903c11e461ac861c8f1f05ec0d5c1ab03a9187630e82f68edf05546b3441388ba104a3a6c15f02a11d261ac87178c5e0bea38ac2d107b91bf637e8db88df70bf417446ef864236041cf46d98c5e0be2320c4e10955184e20686128acb009c2fd44d9866e2a4a25cc2d109c219cc2508cf103de343c67b858909b20c7c0be84b90aca100c11f8640827b056c09e46c586ae0bea17ac35705e912f66dc84d509791aee2ed82ac8d6b0d3c07d80528d63100c19046af880603c2353cd0506411a8e0cc81528d3f338c0bc42db8ce6128467d864d073a165c16d82f88d3b1bdc17c463385a20cdc319469b88060e8234ac2fd0d270eb417741dd83ca08fc0ee4689833205e2343c0bb005d1a0e18282f88cff1934687840d063e0e7c33ec333075a0bc233dc155028d19e618389f88c7b18f4250466f9a5a0e72336c5970c0a074a12ac25503c119a611f817a8ccb0614332466783ca) (ReplayFast.packedGroup 6 0x1c04096872303521c1411883f1036e10dc090822d0142116c1d98484845b06dc081870103521c141f8812b025a06443918437024208b4242823102621b941d9c6d504de0dfe00883dc84df170c05c422d820604ac0c8822b88ae14643de41a9836e04ac0c88103025a08ac11681a908ae116c3de850f014106de0958191093a0b142be81b6845b04ac0c8812d0e46040c380849905820fac1f287bb0f7a143c050882d0ed60fb411b851709f61ea43d682f504de08a4147860a845704ac09886e5093a0b140dfc387036f13ac3e041a9820604ac09681910e4610dc090866b0ac6121435f8d751b2e170c081812b025a064439184370e02134c24c82c1035213b41f641a9825604c4372812d0e461b5415d84950fb21f1424684fb09fa1eec3d4822904da12c41d94191892a0aec0d4836b032215220d4c12d0206031c41687690322134c2a281a1937e270c27089b6832304b408180c7093a0b140c884eb0ed1064608180c7025a06443a181310dc2117438082bb092a068438283f1036e10d43b6848d09da0f6428c851b0d421d943a985d5013224ea0c8c191020611740638701025a0aec24a82c503421c141f881b7086a1db424684ed07b214640d4851b0d421d9401d87530baa026408541b782061c041f88231026204b406386e1070e06ec2be819108ba048415d8495058a149c15e866b094a1aac39b852509da123417a827304de17c43a741a1856604b40638701058204ac15d82c5025e14442878753015e024c499893709c221020c8c12d0206031c0958295051a028428d87528207064424e82c5036e04bc0c88713034222141f88231045604b43b381310df204ac3df812105760b140dd838702060844136827110a2204c352801b0be21ffa081c12f0e2604c437c812b0f7e040c07f8291051a16c44138857001e006c0df87fe842306ec15685290b82134407e80b4820f06ec1f8823104ea084408381010ff1084613a8443070e06ec1f88231057a03fc1bf41a1845606440978713025a04c437c812b0f7e134c24c8211034208b411282290ffe215c428882d0a22220c050838708d2236c0978713025a1d9c09587bf024213b427f84fd10fa22b421e83eb124508ae0c8849d058a15f40dbc4eb110506860c883ef042206840978713025a1d9c09886f902561efc2698499058204841568da70b8211fc11587ff0036181c43e81b707d908ae0c883ef0422068409886f909a620b4115838711050fbe09587bf025a0a5414680a10a22215a108c12d03221d9c09587bf05761254136827510a20844456422b825e1c4c096876702561efc24c8121055a369c2e0847f11b606dc43e843d07d608ac15e42418b820fbc25841b789da13ec45684430aa9068609886f9037620b4441419189a604c40958121025a19140c880c504d21b9c0d0847909020fac1f283f10fba1f843f581b70a1e02841dd83e9045e06ec12043e9893204ac11682290f321eac27f88da87771b3c2b441b7825604b4143828b0f66144405041a18256064406281310dce19140d08799003606dc116882d07761fa20d0c12b0322031409886e70c8a134c090812d057612541f481a10546089411882290f661fac3d5882d0fd20e1c28880a10a2e1f8423085690d9a19ac383821189fa12320d0c24903220314098812b0dce127416281a1037608420d0c191018a0fa4095826909a61264090822f0d8206843d584b30fd6236c27684fd0e0e15543f644b38322031409581a10f56191409886e702420fa413486190b7a0ab4258882d0fd20d3411786550d821b5c15d84950966123427685010fba10f41d941a18242064406283e904d218642de8645034202e21d9c0b901ea0ecc00889ac8967064413480c509a604ac09682bb058a1c1c3f685d30aaa13c425987ab0be21c72258c01d01710fa6095857d048320b43f441a182560644062849d058a06842be821189d61fa20d0c1910256031432281310dce00743e5800f03ca09a424c8121025a1274156834d01ea1dd40d08d890fb90686096812f0e1d064609682bb092a04bc0d0878d091a0644102c4fd09f6023a0c8c495057604b40d0878d091a04ac39682890c8a1274162878b09d61e24102826704ca090439f875104221cec252897103f20642108c2bb058a17c2102c12d02621b8c0dd83f1046215ec2768121045e1ab41ec41a1825604b439682890c8a09ac108878b04620fc40d082048457040405a420589a626fc2bc812d02621b8c24c812b0242127424a82c509d626dc3c484e10376128c25284b1096608bc3b9873b0eea1cfc36786ad0ace14941f4822b014213b43bf8751040a0b9c1e4807903c614742eb421184d615e42a5812b025a1cb414481310dc6191426984990582048424e82c50422151405089bf09d60fb44db878909da13840dd85670d8e1b3c23f822f0aaa08a421d875109fe1dfa108c26b0af204ac096872d051204c437186450242127416285110eb2024c11284eb0f1206ec12582b50c1a084243fc52f1043123c15983708ed704c409586e503761f02382c12b025a1f0c063876a85eb04ac09682f48e0304ac096812f0e02031c38244d38a5e123c159837109a51c463c580c50fd51c1e06284430fd91916095812d025e1c1c06287028a4f15ec11883f1114a149a269c495057614bc1b581310256)) (q (ReplayFast.packedGroup 6 0x2da05cc00f02dd015e095812d007e041c02b4095836e0ad202bc057018a04b401f8767034204ac3968289025e1c0c09886e30da6048415d8495012a14bc12382c9104202842bb81ed09a608c42af85a106fe016a04ac12f025a00fc38181310dc6025436980110b2e04b401f86d3094102560968131007e1b8c062805b0b5e1b0c294876702561cb4144812f0e06068405c84d30b62024c04a81010eb21e042b4851d014102e602b812d007e1d9c095872d0512048407a80ff055a09943a8850d017103fe09681a1025615dc28680a081eb04bc096803f0e06089411487590ea2144405c4057818a04b401f8767034204ac396828902621b8c270805708ee10fc21d87750efe03d407f80a10a8a06a4108805b036e16ba108c12f025a1c0c09886e30da600740088773135a0b9c4c241a9825604b401f81078e5a04c408386e281ff04b4095803f0e5a04c437180ff020f00f44a5874681ff00fc09684e100ae10ec3bf812b034210fc3ba84770ece09ac2bc80c50e5a0a24097870302621b8c09086bb0eb2144426982310abe168402d800f003a125c3b940f5825a00fc3b382510341015e27080f50a5e123c159812b025a0684270803f00ae1d9a07ac12d007e1d9c135857902561cb4144812f0e06068404b84af0242155c35b86c10d8608bc11282310eb2134c28880a108d215a2062c12d007e1d9c09886e303420b141c3837b09e20ca43bc40578a660dc4050403f834200fc06288bb0492015a062c1310256068401f80c50dce025c247812d056606cc0dd871d09e213040d481310256068401f80c50dce06ec2788097025a06cc38e84c30f9e130438384e104d212bc11685d30d7e0d3407a40578256068401f80c504d21914090812d0576125402b847907ca0fac1f887e10fba134c28783e9014208bc1dd852f105e13ec16440578256068401f80c50c8a025c257812d00ae089411882290f66134c3d58511014202e42708707105e174c35b86c30ad2118428b87e081730aec24a84fd016b15241644057826204ac0d0803f018a1b9c134864509320484096849d0abe369c15683090b8209043e58057016a041c15e8441087a1dd405c80ff0fb9041e0d0803f012e12bc24e82c5020e138c24984f0820f00ec09581a1007e0314247849d06c20dbc3e940b5824200fc1348da700ae04c409581a1018a0aac3734057826204ac0d0803f018a1b9c1348097095e04b41c083870eea13c425f88d709c100fe0d08097026204ac090812d058a04bc3df87130df209b405a810709a615ec1f882a5071a208405082950422220c01f832910ed00fe09081a102561efc09886f9025e1c4c08384d30af60fc405a826d025a025c152838d1042028414a8211110611a402b84af06f600fc15581b31026130427084430cd61afc2ac42ab8abe168402c42a580ae2402083c49905820fb40d083ef016a015c13681310df204bc389812b0f7e025c2578121025a0e3441080a10aee13ac44181bb042208bc23d83eb0d8221f42ac84fb110d02d609780b50e25015e097871300ae02d6112823109661454269405782621be402b8813036609b409787130342048405a848108f60fc42dd84d3069a0fbc15640b582621be402b8813036604bc38981a1093204ac096849d070a21c405a847d088210f4352877510fa03fe0078d88816b04c437c812f0e26015c40981b309da09b409587bf0342126409085bb0ce2173c1a6801b0b7a1ffc05a88db01fe134c2bd82ac80af13b413681310df204bc389812b0f7e068404b849905820db427085790886041c15581bb11060fb426184d310ea0fc41c080570c1e173c08085bd0169041e1b684e1088604c437c812b0f7e025c257848f093a041c44184c310ea0e0426885a10bca016419c803b007e0a92268c1310df2025c1b684e1020e220c261887504da174407a41078af204c437c812f0e2604ac3df81a109320b04090810707da134a1b6c26d012e1304262888310ea11041b685d100ad0db609886f9070e06ec04b84af091e12742d085e50612134419c84e300760d6c152c31706da21da136c097054a0a9c138826d04ea204c42888870982220c29381310df20e1c097871309321a941f583f110fa08dc26945279026214409886f9025e1c4c16082c5001e006c6d087fe8a3715641c08866814706ec1c380a28a0312fc31042058342146c04b84ed095e04ac096812f0a1a0284102812b025a1c8c14a845d05ea188421a85010aa1146e04b84ed034212bc095812d0192032c28680a10a6e116c14584ff0e6609ac2a98501836e1ada27fc12f025a08120f6c12b025a068428680a10e5a0a2432284ed0242091c417824f09fa1d441148da71b1e07b2278c12b025a1e2406287e889d71274162849289a70684269888489c30684095812d118d134e095812d0e2112ce0d0812b025a215c3d680c70ea512c637b86c4891b06ec27143b3806a04c40958190845b08b429a85330fdd08b63e387be812f025c0d0c12b025a03ac46e41918326012a081c8550ae5025e095812d0206064406580c9105a1cbc09786ff0342146428d80af0e561c8404b89371266138449741a1825a040c0c880cb02560324416872f09a615240d041bf824236a20dbc6c30ad106a62a38370832304c4095849d058a064437281bf025604c40c886e50206) (q (ReplayFast.packedGroup 6 0xb6e605824b19010afe0358b80842308442f542a782ba0a9a102c5ff040a1812144c2ff0511018e0318294856b019c5c042ad849605ea155c3d1059e0b6a153c20f02a10a960348bf885470b3c35e429f80ce2e2a14dc0671705025e17f8629012d017626d805d11150a561e882fa85270f442c5893085130b3c44a411b853e046a13ac3d105f1081667d820480b301642554271859a09c2139c2cd090509c631180a084df153429d426d84a214ea135c21b1b7509a619b888e848f0cc447d88f8848304bc0968086847b003400142378336222a118c07903bd08b61288cdc84570f440904229888a112c1974225881a0c82110c07307ae0edc1d342118c5e081632682fb03db0d3c34d83308387108447a81bf8bee0cc20ddc81503bd06de2068d0a836700340d44101820215d20d4c2cd07b906861e8869c82db102c323416b885a006a094c3af02430b4c31e40a38252028a083c1230f390416132822082070fdc196405983760162080c2cf000503fe1a0894881eb15e41c140dd82da0afc0b540c98886174a02dc07100b5007614d801c818f0fe411b40c587fa236a05cc23d080102de03c83a6816b114446640a180160c1c171409785fe0b8202cc38700b216742464095800a02ec18880dd0151017634285e680b7086c0ef405796862d841ab8b4e807f0cec176838b0659007629f846f06e1006e095812d0342016c050803f0036032c064887f003a115c28c872a803b068400d8249025604b40d08057007e006c064812f01961bfc11883f102621b7c2bd8097095e1264090849d00ba025438e8267003a10d421984310e661c9c39484bf0e5e028c2518dc10e49007636084af0256048409684850aae00743994095825a04c409586df024202542428381070e1c9c261872e812b04ac09680b480bb015c0d0803f00360324095812f025a032c37f823102621b7c2bd80970242025438e805d016b10d42198733098a1c9a02ec1a1025a04ac01f801b0196048402b857b019204c436f812f0dfe08c404a871d07e2025c25782c1058a0174399801d0afe0c24260872f037602e415e871b04ca1c7c0a18168812b099c0d9822e80bb015c0d0803f00360324095812f025a032c37f823107e204c436f857b012e12bc090826b0aae08bc35f81bb036619ac397871d0702130c393405b80ae068401f801b019204ac097812d01961bfc11883f102621b7c2bd8097095e048429b845b0516016c399843504d6155c35f86c10cd608bc1c0838703661c9c39784c30e39016e00d828b007e116c29b805703420324095812f025a032c37f823102621b7c2bd80970242016c2198727097e1314397871d0376099c04a405b812e068401f801b0192032c00e828b08b614dc02b812b025e04b437f83f10af606fa00ec12d026204ac36f8381070e1c9c25f872e803700fc095812d0342025c00d838d003a031c41080a108b604c4372843709da015c38083f10af6048402d83810cd61aac1ec405b807e068400e80c7025604b404b801b071a2084050845b086e015c380823107e215ec3db805b016a04ac09886e502421f041c3810280b704ac36a813106fe1b9200ec03f034204b409886e10e02007400886d107b90076095812d0342025c00d838d1042028401f872308ba04c437084ed00ae1c0411883f10af612bc090801d00b61da402e82a703661cf426184c10ec2146c17a405d825a048438081310dc204ac391845d00b61da414a80ff070203d4280876080b706ec1c380fe803b068404b801b071a00fc20384050b6626ba00dc12d007e068400d80c70e02016c21984310ec600740d0803f0036031c09681310dc213ac3b483870376015c380823107e2031407e80b70b7e168402e401d825a00743b040c5826204b437083870376169200ec131025a1b8424c849d001e00746c4875e80b704c4096803f0342006c06386e109d61da41c381bb0da2117402b870104620fc42bd8121090a16dc1bf80c500b503fe06284850b6e016a07ac131025a1b84257812108fa0e043b084c3097e09cc17a822f0d82155a05ac4c30e3a09c4338401b825602d43ca8057007e068404b8701025604c4372801b04620fc4257826f0d3202e427587c08173129424d40b5893a0b1407f803f025604b4391843702621b9402b81a10e0208c42bd8097095e048405c80a101ea02d41c0838706f61edc3e087b9098612fc0e1871d05ea1e7c1388557052620ea05ac1a1007e04ac09680a101ea116c391843700ae1c041f8857b012e12bc09082bb092a19ac35f85d3016a0bd207ac2bb092a14bc1648620817300fc095812d0e4610dc02b81a10e0208c41f8857b01ea04ac09886e5093a0b1405c84930f8102e61608121058a0e1c24280b904dd03d6095822b007d015e01f81a109320b040958057018e03243e183ed007e068402b80c70192127416280f501ff124c3b540f589da015c0d0803f0192031c09587c309fe0bd413a8437012e12bc2ac86b70d8604b41c688210142188422d80f5054615a207ac4ed00ae068401f80c9018e04ac3e184ff05ea09d421b8097095e1564360812d071a208405085770256048416282b3045e0a4c0d1879e80af00fc0d08057040a0b0424c83ec80af04ac096870501961cc201fc1a1026204b401f87670dc6015c0dd84eb09e1031607e81051002) (ReplayFast.packedGroup 6 0x4b415d82b30bca097c0a1c03701cd024e247816a80a304c409785cb005500c616682d112f1004e0cc8d668023004c028801102fe00c2028c093000a04ac09780178152147c055401180222362009c48f026204ac24e82c505660d9c0d180508023174416082b3043e062c2d680930ba200140bf849902621274097824103ca050c0158011062625b44628971060a057c38586f28023083c09781310056129400881ab0be6230c01988c0802304c409780130dd600443844013826204bc00b80130db9172e1608131058a04bc0aa816f0b9601ea2f9c68919c21a8a018c48f093a0d9c4ad803112cd17c603480e88b9f0d644754093891e12741b38943058a0acc0d1817f012623f4018c5cf11a60b1415981a3026204bc0ce81790e1a1bb42fa8cfb19be2394475814f116a00c2049c48f093a0d9c4cf812b025e26244ad891106be067c38687a10d3e024c69d892a885f123c15d8495056610ba2f2c48f05761254159825f0852006a2e9c12b025a0aec15980770f36241a217c263085e006a2e8c90b03170aec162818a8b9f0d5c1ad890c8b870d6417b45c185a60b444cc45ad859e0b444c445a9840609022abc199029d113624c812d092a04bc120808904060f2220ac95f096626a21fdcd1b1b710f061e083c5093d0a760e2816e815f0fec057411984a209345e740ad853a02b408c436586ca30342ab8cb486cb0d9465f8411181d0d96206840b182907e62b185ad082907661798364831f17cc36740d181a20472066c40d019905960b2814681df07e422640a7838a063a042c1d900f2175c123808501d603bc01980a68a230b3c43941ab849606ac156444585a6165a1c6c55b071a150c23784450855008e2d486250046144417144e78176139a2dfc0871b2a022a2decb0f169a10445af45bb8b7616f4206840f195916f66578411195516ee6058c03081630022dbc5b717c22f5c2058bd48b6f3644208840f18b5091e03c83a8845308a412341f383ee016a041c8df07b6086c02d8083015d076e038821503e6076a2d8c06b03b516be05d80aa889b047c0f042858996131c142844d059106fe0df832e848f0fcc12343f587ea0bba2d2c395098d0fd617883f507511216103831088a3114410784b1006e00d41668485146915de01b8a648ad7080c0a4436d85a60db22a9c2d30c95028e2be80a286d30b3c1b441078aee041a241c03709050b9e01b82e6835f15e40d74541833212fa288c0b31259114616684d103520034166845114f9143e0a58553028d09e613c825c898b156c2a044b1847a001a1ddc4c507750a7e16684b0847b08f414f84ff80d2019c527447d970a01c461f429f88fa0a7c11e82cd0a1e13fc14f823d02020ad2270c06b14a911f611e829f00d6019c5ca429f847a06cc27082cd04960a7c676851088ef0ac412e423d847a11f41558476854b01ac15244778ad608f423b456b847a0b342ba8d510ad60a9c40544e381fa067c196423d855608f2251c06b191d08f611e84a300d631c211ec4a3059a13842ba823d1855128e0d4800d059a128c24084e300d632222d0c55b0999136e0cd814f094e136a23ec2ab08f9167667b8d1d0cbd11de166847709a6202a2c5c19b02ef162c0f281d50bfe180466f8cf702ee053a2c5c149029605540bf8617029d15fe2bb85790a7115ce1ab89088ad701a460844ff89c613fa2b3c39f075a130e68e80f903aa130c29d455f87a2102c1ab8d448a6b103416686470a6a342a2acc3570c25155e2078cba8aab1304631455383ca0554695454582fe132a29fc55b0a11146e28d85fa8a6b0b741ee4533859a002c1ee45298c9a15aa293c0fd019d146e32689388a3306740be4441841e093422045178816093435442618816269a0b5c2b3092a0aec130816a8a23019c5bf44bb8d0212ea287c06b124914060358c9289ff019c0358b9a89fb019c5dc417180d601a45fd410b8ada042c0b886ce89f7019c0348b78898b1924262864e880f01ac20344f183361d0221bc06b086d13ae0358c3e89a734f426944e383361dbc42e44e1859a1342269c20f1142207c0a8447b81fa11ea268ccf10aea131667b85f90cc1130e2a581e50a111306125820f19c912fe10786528967355c66e443180ce01b45d742bf80d610c215ac2bf00e20ad2252c20f0cd9128e16684508937083c3cb449780d6326a246c18502f10ce619c81d6890b34f43514483884e0cba240c06b187911f6034806b17e511ee44d8da488f309340eb447780d22f4a22ec24b19b9116e0f288a088a3092c18e444b8332352a220c19b1a9510fe0c282ac86f701ac1bd443780d22f3a21ac3d1059e18aa218c06900ce2dc2203c067172d1006035806917e90fe60358c7a87ef019c0368ba287e301a45f243ef83261ad21f5c3d10c210fa6036806917d10f96126817c870701b41c143d980ce01a45bb438580da0e121ebc06717090eee1d788aa876f003454243878c5e09d21c2c067170d0e0e034806716e90e061a7880486ff0dfc534807914e10dfe03b807515550dee0338b9286e309d4696893086db103c127867486c30b3c250434d80da0d320a2c14502a10d360358c7c8673033c2e48604865b35fc17b4329841e1a8a080c2cf001a0402184c2cf06be067c35c4307859e0f7217ac35f033a03f42b242e7884e0cc2170cd7b008d))))) (q (q (q (ReplayFast.packedGroup 6 0x11841ef86c70d9211fc2ee83d502161f3417987d6821710ec2a841098fe603d439a40f387be048c231828d0856042408585d5087a03cc154856084271264231849b01320a3408485d90bb6171c36680ed1006084c41f449b8eaa03d443044998e5203d43ef442b8af210ec24d427984020ac42ad850304f202dc215849889270724249430f861e0e3c2d2444783f609e2215c4470856122c1a4449b8ac611fc2a8446f8ab6150c262844708e20384215430f87fa0c3a085c77b0f261ccc3a5875b051e042a1c8c50d0a850dde3d887af0f6a117c1bb85790191080629f81fb040211bc2d0855b09920e44281849b088e14ac098449d887a10ec3c2449b8ab6140c24cc50d098911be23784778ade1312237c5a10ab613241c8841f08de150c23b8492892b1b641b0401d84360f6c00e448f86ae1a9c362401d8462175c05b80c700390a8e210832a81ff0d0446780ff05450e2e0ce83e485470bc4176838b0451046e1ac82a282270bfc320405186be06ac1a082fd00a22222027c55b05da168408984c6805b02ec016404d809a046c02742918522042a0e6c1cd02d10b5e1be843905ad00763fe801d0a4111a60cf894688b700d40e1445989420d7c38b4125817602a2066c1250246033222ac20f0fed077e0fb81e1023e077a1b3c00d06cd113612586a88003000444b401180d60042221c359109110be126878e870306341c081b487130d6444c82f084cb18bc687879084a703ec1e580b0820b09940e881050b56094a0dfc46d071204c206ac037084606fa046c50900d6078406a808c875308e40b74397872e0bfc40843978cf23042015c0bb005e00ac1cb830e81bf037c16042c586ae21b444e427b909e0222123c4210751087e2eb821f048d020e03882c5022e020a076c4610ad1035613d845501aa03b2216c06f0eb9084e111814d042510561bb81d8821711a402184d702150fd61bc84e48023004440643ed847604b2064c1250886219c06442d787ce0b5c6cc425b84b629920ecc45f03b103ce231809901e5031628480c481bb0fb406e816f038a1a3a1e0c40b1a150ece68e8d4301f207541cf84f30a75050e46788ff028606aa1b8c35703361aa21b3c00b13990d8e08680a8823b08a417740ad815a047218cc45906ea0c641b1430986122ad41258a7a861309441268a6885bf29ac1d78a7084b7061453a414f80da0ef40a74085884a36ec042825a8507001405d8087050616fa165c10d01550b1604183db01d203842eb42c180ce16ba15dc2b7046a16fa159c40b11e10a5e0cc856484830bfc16f414f84820e9a077c14f1a920bea008c01101dd090600883f4845300441e0421f802208a20dfc011037d070e00881c2834700442e6419180220a5a08fc011023d05ae00885f6820700440814025802200920a1c011119504c6008849e825b0044165412b85fe1a9c17b41138392246a075c693024103a610d81e280a31a1467b835f033a13bc0bc804b89be151200dc0330226211200bc071043602c2008c8eb0022012c4768037025604b400b84270be1005e0a188f3002e0f44008804b11da00dc02885530035012e4758017028623cc02883d1127e234c0088033026204ac026834f00a216d400b401b802204ac09682bb056603a407540118022087c46e8051091e12540b5804b0b8210ac00d823f0829012e0b589a9002e014416282b3131a257c0d18309009624520b5c2d300a20f72025c1310256012a0a1c21f002101464758011028604cc00b82c105760b14159816b043e239c41283d1032223941078050832323dc00880170932127445e8313060a0bbc1d683708287050c00488bd05820b140b4890282870b0415d82c50566238a074c85b01d104be0aa809383323424344403185a60f72008c8e903520034018842d11c2239c008801711ca083c166868f08b604ba018c1a9085a00c41b381a9001a238416082bb058a0acc049844c806323a41668143006210b412088d303220ecc6ae4191826204ac217803303223572216c00d02d509060a182cd11fa06746ae416b921623820a1c031047e006c0a1807902d617fc2e8840311da234c2e788f082d7237412889048287006c247812b025a1254216842900ea050a049c23d104900c6473809302d600c428f824103ca234c482824d03aa180467b8d5b11c900c6473809300620aec159825f085e240448288dd049a006c305817d032617243028d27100e2382049c06d012500c6018816b012701a4049403180da17cc296803111ce23a4482849b001a16a4470449b849a005c24d88e48be701b415d82b304be10bc47385f311ba241400b801b0c1605f40c985c90c0a11e410788e48b93100c00b81310256172429388d3009700d4025460b802e006c20185fb0b92149c40e88d28c0f092c17a45f3849609344a745d180ee174200bc01711b1087e036821e8a5b04ac09680370a5a03a22e8c12b025a17ca097c499025a125409785d1011d17fe095812d0066039a2f9c423006e03a22f2c2fd05dd174e03a8db28ba30f2403682408b97057409d45ad875a02da2cac595029d154e20185528a5b108c213816a86cf0aec1598421003609741b385d28a3f00cc2e944a5859e14b21b3c2bb0566232210fc12d025e0ef404441ab86820bb20c5c3570de1005e095812f00ce005a0b5c0930256) (ReplayFast.packedGroup 6 0x169c0048161060a199401082c50b8601622b0c14f14d5154e23285fa8aa30d5c237854591e218bc3f845418336128229fc3570a4d14de1878414887b0f4421e42a186ae19bc1d682a084ff09340fd40bf87620f1c033827f05e20e3c1898491017e09ea296c74906c114ae6a1830c83f710541ea859b03f605ea294c35901ea37144784527896e371406444f589ea1b1228fc35706411456126839081af191c1d680d68a27081c1f640d788de343c06b450d873229bc5e98be10b6e2f741ab816d114e0b141d683330df5142e6088c21183e157c5bb439d97a60e745ef450997a62f6c5ee8503833612d61ab84b489eb33ec23344f3833e0e32272c18509ab22cc20a44d386ae018a075c2fd01d513462cd8414898f08fc68344c39a86159a16ec3c107aa0b740b644bf82ba0e3201ec15d030a11cc238838d07f6177c67b81950b9600f40bd42cd83360e420a0c2cd0281004e166801283f70b340fd41df859a077a234c2cd08d112ce1668d3c84770b3411d44a7859a19d2250c2cd097d0c76166831c893f0b342a0449d859a134224dc2cd0965126616684d2892b0b342c8448b859a251a23fc2cd10c511de166858688eb0b342c64315859a0c52239c2cd0c6911c61668cf088df0b342504467859a19ca232c2cd0b2d000e166800288c70b340ae883c88c305740cd8357046e03bc2f583cb1a1e1ac42eb445986ae1442229c185009308dc6708d40805b00b40244447878219f40b64049824a0c4423a8048887f019c40d443d8a520d82071c357059a066c67c88f10a6e038a21dc2cd1a5110be17e84948857100c1e585d6883f0f2c188441982ba0fea047c08f0295105e101868f078e142a1c3c38706c100a6101868f076200a4047427f8176019c1e382f10cb2022c13f8452882b0b342ba408f878e023c178423386be067c07741cb840e0fea016c02d0d0e072c119816887f70b342d143f588e20b021f9c2cd10c90fb616688a087cf07dc1ee43df859a22421eec231023e1e8a09fc2cd027d0f5616683dc87730b3442e43b38d8a0d5c2fe439d859a19dc6a183b90cb60e745e883ad0bca0eca1dcc3cb07a22db41dc83d5062227ca1eac30507650ee61668b6d0ce6337c1038bcd02a21d340aa89f30d0e0bf41d9c2c517b90c36166867680cb0c34032439586ae066c1b54393833a0e461668cf886b734bc0a8405780ae0d6c665835919810d6e1af835b196d0c961f08324871b0b346b3432588be0bcc20a832507a90dde0c28aae86e7102c2088bf6815702b4055436b860a250445c434b859a0ecc33b432f9412289c0ae8a028657100c26142cf872a06aa098c03501fd042e1dc810b02620cbc19582ce8503141c1408502859f00141d5428185020daa166c2cd029e0b3a1a4c0750eb90c2e0e2865c838333dc45b4065861604c2026c04d00ca0704158882885a7094445b8d870a4d0b3e16782d315910cae235847306550d161a2830b05d90b3616782cd156d0d0e20681b7836e19f4323433d873e102c1d680d781ae0bc2191c8431a0a1b12109c63f04250b4612882d0863f023c0a5430f9aa2166c1464141830a050216dc2d31ab90b46207834a8597002c4e3410b8836042a163c2db04a209345f842a9950200244e940af87e602ba148c1c507d908d6316864904ea1a5449841fb8272348209dc185027503462a584f8802705740094049817600b401781cb009205a4157823501a2021a046c1fb01190a3e1e581b4851b356c07286a2850f0d7c38c8518844300dc03b81c283d30f4404f402b844200aa0d7c1e9035d09f62bc857b09e909e607d812484770cdc44f42138c4e0c7a100c233046a08c202fc39300bd077e0cc859483b30d6c0ce86a8839308f43fa41c782be21aa0dfc1bf193e104464641bf881a103c64b41bd85a615d20d7c185085d06b62cd843e834b01a45b94123847e0692047c08b011e01a416340559b5e0154594410b882e04c2084c06b03bd041e17f8241106e0be2082c38d004903d6167845881e70b441fd40dd8476037200dc48b003503b6191814a81ab01dc06a408d878e0232074c06f0595038614780ec81b701c407440c985a2357a03fc19b16cd01560cd8b3a808301fc054403d850e0412012c201004a14fc0e48040804b156c28184c70a5600f4012853f0402010613e8054807b0cf41a18131083a11da012c2010562156c281852b098e14fc0128347068a04c42b78543098a107c22340258ab6140c1c8803d004a08040e281bd0ab6140c29584c7095e13b4297850d0a2a144c262830f04f2106406d81bf01860d241b980411152224c458849d07ce041a020c12301ea1ce43b887770eae1df43c187450f0e088c1f38467051a13540d7403d804a156c281852b098e12bc297850d0a26131418782790832038406d81bf06921f8c3e8872b0fce1f243f287db06e615f423283e7019100962ad8503098e0f2c13c850d0402156c28188470186071c0e281bd035a14ac26384af09da14bc262846f0832107c06d8131037e00941b9851504260f7c079803d02120aa414780ed0d8e1b2c23f85ed02161f343d387d70dd2010426b81d8807b0f7c0918463013210ac42c87fb10be208c43486f510de0bcc26b803d094e0fd2079c3df01e60aa409184630856217c411829110dd0aa61bb872081e703cc084828f01da)) (q (ReplayFast.packedGroup 6 0x32c04f809b0416049c47782bc81d70f440758386837704d401e84a2826b00f417481350c1213440274135837600f409a8aa9154e0f44556815d08722ac209ac2d7037600f40e5815d026a0e7423783fb0c9a081c1f58dbb009d0e760728ad8826b04d456741cb85d200f456583d115aa174c0e542d7807a0b5c38a8aa885af06ec174803d01fe2b5418a8d4305ae0fac24542d781fe2b2a0e5c2d7009d06ee1748db3097e072c1ce81bb007a013c2588ab083970e7425f8aad0377131c0ae81cb007a013c2588a5f007a013c258840d037600244ec803d009e036c10d823f024a03ec2e28470898f0ba401e848b040a2baa25fc03d1552127c01e80ff026a2b62258c2371afa05f2250c00d14ad072e0e58dba893f00f456a448b9b66013a09bc20f026d11ee0368aaa80970ccc025446380d631e21bdc23d06f5112e034804e8873066c1ab80ee884f002401844218796081c0f5c357033607aa1d2c3cb06ff02ec0744377847e1aba1bac4030989091e1238842865f0d5c2a284b08317210c0c583230c6e0bf41e58cdf065d0ab62a982ac86c3003455b4135826a0c6a0b9c15d03f60e3423983fb03a205cc2ef85ca85d30ba41aac3d504670664119432f8d0e205c188432d80d6320a16bc52b0c2105f61ab8224828711d467b80030c7e06641908143019605f2129cd0b11e2119c323837506aa33ec21c82d705f20f346cc420586ae081425842479a1e12c2119c4630719001e06d83a5000d0816687822482d7343c1b0402d805a34ea0adc26508dd04fe103825281ff11942f5815d01fd04e60ad832e81ff0544440813e80ef009465c403d807a0b1409c803d01fe05ac03b8a6482d704e401e80ff0aee070a09cc03d00da04e401e842101fe0eac1258a370896083c1ed8a50827304e401e842101fe28dc03683ab079629fc04b8a8c827303fc541403d807a2a1c07fc16b027203fa0b5c0ff058a091a07fc03d01fe0b9c241842702d6290c01e820501fe109c173848302d6066455d834115c212342fa8cdf111608ca07fc24701fe08142848a6a848f00f407f8a70840b00f40068205048e0b9c241842702d60cb452182e70906109c0b581990942296a196c483084e0d241738aab02d701dc0b54247840a003407f803d065a29b4538800d06fe091a102c42d040a003407f803d14e201cc1234205807a0814037842705ce120c0b58ac8840b03fc5364175974e05d4659403d840a00f409cc069103900f601e813906ee28dc532819905ce120c1a7834115162a242458a8c86ef00f41028037069229fc54084511a762942102c03d0272299201ec87b007a00d409c8d3b040a29a4527820f07aa04de1f6813707f508166ac803c82eb066c24f409786be1c5c146403d840a04e423d8483006e0d2404b834106ee14bc0ba88d511a2291c01e8a4482eb1114574815d02ea34ec18d8bc886ef28ec1bb8160812f11ec241833305ce0d3c1a48037040a025c1ea800d147a36bc69d8a57093f083c1e881ea812f2a9404b8aac88f704e451a801314e50cb6527849f1469081643d813914d9050e0cc82e108e904e61cc8143027200d407f84bf04960a8c1028a50854700d469d429786be0a1c129829684f30d7c0cf86db065a081c13c4139828603fc1258139146d050e07f8a7f1ab203fc53f80ff028628da072c19b01c9050e15184bf01fe131c546819906be2a04264800500e2050c528847b151513261af8199037a12c4528862f004e0bec02383cb002f03ec00b44c781fe2a22068c0d1099112fe07f8a8281cb0fcc0728390854703fc25f8c41163e01ac15144bf81fe29fc11e8a3705470c3c457428d8bd617ec14641df9a762f0a0dec19909620d7c0138878827306641c840ff837a04e401a81df01fe13441bb8aad00922ac20dec139006a0a8c6ac81bd154a2aec0e180731582130452b41bd82720a8c1ce800d006a06f423285eb15be08dc57144b18bf617ac0cd84c719b90a8e09c8035073a077c1518aa5049634ec52b8205841e0f4410281d6854704e4108c0350961077e6ac8138837b108447a82a3066105d61e88211054d04e60de813909a228ea09cc1bd03660e7425f81990a16057444581df0bce17a467b8d1d091a1434125817502720752286caaf00a22ac2285caad09a3092c0fd44bf833212fc55e41bd837a0ba6522815d063629220dec39d037a0ba40cc823309a2222a119c50915bd06f60d9839d157a05740de8abb00f2244c1e58233158106f60cc81bc88d30d7c2344509884220e2268c5e719ee12340a78ae300a22b821d2c21b012904d609a83b885470ccc1a7854f074a12da123c913048e0f2c1d684b70a9e0d3c19982a288c704d40b041bd957a222c6a881bc888b06140b0439d959e118c565431b83360e32174c06b061e06f20ddc15d088a04fc2f581e503750b16036845a82c313443444105809e29bc0828a6d06ae05845f7840b17d622743178d0f0c9a0bdc18d891f0a220bf419983ad05d22f920b0ca6d020a29bc027816108c63084285840b06e2093411f80db17f105865368a6f06ae04140278bd90a2214345e8404f94ee013c533410580b229c2027c04f08c629ca027cbdd17a62f64537845917a229bc5ec805917ae0e745e983570a12066c082823f111a0ccc027405994ca06cc2b0402188de18bc23985810bbe) (q (ReplayFast.packedGroup 6 0x36c135823f00121c52007cb17008a30e2004c00906e2102c593800f140d002658b8009008b102c0ec402789a62e0200ac35f0551003e1af819b061e0a343188027002a0bda000c14f150e005c02f800f01e60d5c05184d316fe066c15080450a2e0f3c5c6800115f201746d98105049610341b840a3802e028c0af82a1079602da000c19b06ae042c13285eb0d1600042ab86a309ba088c0dc820d0ad2063c0b140b78622081c1f940a386ae187c0828613070e185202fc0f309a6017c5bf89e7072a2e2202fc0f306ae005c05b8113095e0304052815f033601140b4810b04ca137c2f585fb00021a8c6a08519041a08240bf82670146132c02f86ec82d327741ca8b2082bf056c58b40b78226057c2218c33016e319a0afcb170a062c8a089c59f081a187c08240f3802e2a12022c0f30c360da200ac0150089042e1ab82650d1613ba083c24b081a1aa2072c3411a2d02fe30f80be80f711cc2a684ba802f01ec0728a7d007a005c54740e5986a311c01e8c6f082a09342cd831d1ab62e2c1518b24802f0c5c0dd80168107105412688be80f7073c18b8016808f11bc32683d103da018a015c81d1631005e53e802b002e315461f8c5f008e01ec626823d01c901ee62f819b14de30fc1cc80e508fa017411a81c118c1011e03a8c5d008e280403d8db3163901ee1af8063170a00b601682fd04f1011e18281c7076e17ac58e862f0d0609d41e5807b1709005e53e803d0106005c5ec8c6905d231aa00bc08314fa00f400b8c47179e0ba46244017951a020c53e803d002e2f4c1748c58802f020c53e802b020e356401e8017000a08f40238c52820f00f4083803519fe042c17480eb1719042e0758b6c820f00f40838b2708d201446364107820e0d0402882f116120eb428d822c820f066c1c883b904a2096a05bca05076e2c8a023cbd11636103c1af8d3b008d020e53e802b069230f46218c47010630ec34e81a10a220fcc1e58b8106be081c0da8b18810700dc0d380eb1701011e28889091705005e51b819b06be025c187828d07960f443188027127a011c00b8b8280f7086c0da402b950a00ac53e8a87043e30f4623807b1b6a2c6203dcc4301060d7c2888c3a80572a145418a8714fa00ac03d408386be310c0cf836b13fe11a46228341068a042c178407b979e00f462482e9188d00ae0158d79077a20e405b8327079610bc175402b82262a340158bd9164201ec0418b8880f701e40de402b807a2a3c0af81690056020c083402b80f201ec01581cd15f105a603c8091020e0bfc0b48b09039b24f4317828c82d30b2c1eb823682bf057c041810702d20bfc1eb823705c505a657c83b713cd057e4f98b0902be13ca089c0791039041e03c8bd1170606f458d407b85fe01e401e8155040205a40e682b10572071413181e103c6081c0a8807b0bd6178c1e5862f0c4a160405b8107127a044c2748333099e2c8a1ebc35f09c50ede1af819f06d50b8e23b84a51a060f2c2d682e285530a54154862c876b36cc52143a3841e10546a886a307be2d7a1cec1990a290e6e0cc81768717093426a4387840e107a153c20f054d0dee24c8b0086cf2e440248b8286bb003453e43538016272a19cc4d9153909ce1d68272865b092c18e4303893a3022174c25105990b5e20a8d510b3613c210fc423006e087a165c25109350b0e1258392857b10542cd838a85770edc55c40099416002461c42a9833a0e8a153c2c302fe143a152c3fb103e0fb20e5c1cb15250a7614e800d001627fa14ecc3b00122832123c2cb147908de51b800d1479082e4ed800b1589072e00589ce8377093416641838bd617ec278418182920a740a540a78292029c0a5417389ce051a0b8c6050bf604e6126865e82170ed40854071826604e2003c071000d04d611c82ba805300a42b541278682133207fc367055103be0338124809304cc02440238016008a065c41111e1027e20680c880030d5c2f5868b09b6000204dc26505190176024803d00ba315402e803d0092316c04d8c5f07ae00f4024823d189a08d467b806908ba013a04dc05d007a0124275405d807a01a4027805d081a08f403380490136312c5c1857318a1026e01e80690686013a02ec05d00920e1401e80690aaa013a02ec04900d610dc15a8481188210341e8848f188d012e61d80711705012602483d5001a026c0778ade809305cc0258049013611ea025c06b00930174025804902690176024809f007a049c556404b8196012604f804900960034077814f009200f455c84611581012e183809e8093026c01e8ad315be01242298ae280932b84571835703360124123804b00b9027e5538acb013e03fc006814f156d04d60a78aa4824f2aa422c8ab081df053c55e40cb81362aaa04fcac9013704d401e844b013e032c04d813505d20014107840d04961fdc30a83ef0671032e04f80cb013604d407782a502ba0f4421c817081df032c04f84350135032e04d8135007a112c206823d01ae118a04fc0cb02e6027a065c09f026a13441ec409f826a026c1bd8343057d026e04d8135007a127c0ae809f041e0a9c2f48d1d03ae092c225409f863613f204dc1bb02ba04d411e803d080e100419683d10a02066c11b804901de17ac2f3818103060d4c1ae862f0b72193467b827519ba0bf4181824907f20bbc1d6839b080a) (ReplayFast.packedGroup 6 0x4ae25780f5022e049e304846f021612645be867f1775045e59b8499160d044e257806701ea044c08b861f15ce11c43598123093a29c2091cc9d191a2fdc128837304dd045e5988b5f16ba093425383b50b79044e25780f5020e187c0898117023b111c08cc49d14dd045e2238aa88227187c238830d08de33dc68e810b0cc229ea085cc970cfe2ff2083ca4d088e290207ec447165d03d603581f70296052418581e0811f1a3c2b5808f038a0ea2079c33f0676019408e40e98192039e0cc81610cf60e3204ac17f025d01d616a833880df01bc04a404f809e01d2070c097151d033e1a98a6a819b0d74549408f8406023a065c24d08160d2a064c001150503061a383c505e102de1b280d6810b34e41678084808b0d6402240b1888e2932056c3d1074102961d68a7505be009453c40a38b660efc195409b8b1e347404d409f87fe0c4a04dcd43049e103c1d080a303ad02661a08482812f00345624095821a039a03bc3ad075e01da048c43b15b5021609384931a7101f612684e480eb041461240738abe2b0202fc00118ad006e236801a801301cc0044059849e2f42025c53109850116377802d875a0e22000c00f00da003c00080450002003c016805f0392313c61d804b00ea0f445e8855900b2313202fc00f00be08f403e806917ae1304617407d847a0e1202fc001001e00b46278059189a134c14d4059807a30a2016c00f00da003c000802d008b314411e8c62805b003c016806b047a31946208385088230ba016c001001e313c629802d039e01d40258bd107a2103c12883a105a2351432484d710a500b60008c4f001e019c02f402785fe0052007c00f151900760058301002b119c67d809505f1003e007802d062e0d5c04b80c1002a0074013808500b2045c1978045033a029403e8b7e808b0cbc58b4027801e00b400e8001012e009c53f819d008a0eac1e5828702460eca013c2370a7d007604b802d001e14a40134015805a003c0008015065e30a41ae809e802b00740488097005a0d5c00780010136005458c8b1703360f6c00488310806113402c401581220d5c04c8059002a309c0a180e105390056022824b002902660ce852f06ae0e64061883107960a1c24783230d8a0ecc14583350131026e2978357073230ec58d819d008a0eac1e58287091e0c8c36283b30516092c21980998c5a104c1704045880610940ec824b00b100760168097001e000400e8357008a002420183210c6e33ec17b871505b21bf2022cc3b18a62c6c126804503b1025e0168357001e000404b8099065e30a41ae85268133026c04c853f06ba36d40cd8a7f14a2115402c409f86ae12dc21580c881370d5c5478db50196016204cc367187630a410784c103d620cc02c4097805a003c04b832f14f9025e05b802d001e29fc30f805906ae092c004840302560dc4618402d805a2a1204ac3cb04e60e9a016c02d001e00041ea881d012a244c0e18577046e29441e580fd06be06746bf82fa812b025c40e8237033a1d745288a8f012a0f2c2eb840305a614dc5e64095850e094404a4097903a025c0e18577046e29fc3038a50812f20743ae823706be067404b809b02320a1c2b282f50132089c5e7409b97c2181c6244097833a2e3428a8b80812b025c5e64015802a0eaa016c00107aa0aec0078001103a1d7407f802b81760f6c00482c1083602b200ac3cb050d003e5468a87001e000401580150556294200acb8307a20054626855f091e1b14629840d0c622f446a88dbb040e1a5c6144015970620743ae8b1b002a2f42015c00f0002017c016805f012a30fc5c083d101ea00aa04aca51013e2a1202fcb83187630a41e8820f088207ac629803d189900b61ab84d30a222e22007ca87005a025418b80b1001e04140be840d0c76086c06d858f0135003e04a800f005b02541ab8317005a04140be840d0c6e18ec31f8cdf03de163c2cd80cd00be092c30a890f014704fc067402d800202c404a802d06ae028c2888c31060e062c16c8279146d03860c582d904f1028e05d826906ae043405180e901de30cc1e5851d123204a44878c3906ea30da016c357187630a40cd810717a2028c0168b1a814702ec08680e9084203ba04ac00101460254616819b01b608fc15d82da812b02c4051821b01b634ec40e80948147028c0708c3f020a092c1668c2c81c329fc40e8a65058628da05bc001150102c600080ff060d028e3ae8a84813f114453e404588060022000c0011519009e58b80e3164d005e1ab84f50796175c201816b064100261ed83aa8003053c000801701e6002401381050fea0d5c0be863719f60a5415a402780ea01bc0138c40801303cc000801700122a1c1ab8045020a05f420686370c7618fc67d8cdf03de163c2cd8295019a017c1028b7f0436036c04dc23f019e03ec077405f86ae254c613819b06e21a5c435822d1a82123c26e82430492088c0d88d9301c1011653f800f1b66028c269809b15f1003e30f821b01b609ac11f800f06e20a5c2058b2680132a1c07983570002005c0048027008a04140be840d013e18dc2478cfb19be0f4417b89e700be2dfa022c04501460e542698b888147134c5bf404593ce27f42af83d103d6198c503400986ae29fc0048105081a027c24783cb0089017e00c886a808b086c06d80b1047e03ec2c940098c3e)))) (q (q (ReplayFast.packedGroup 6 0x23e24c8ba0811b301c25a8a6e810b0a3c094403581ce2902003c14f006a001c03fc049019101c624e8a6c806b00d4233841519be166c2788ace806b001c0248001021200d45558071021200d40af4071821200d403880670c3e20745548467082a0d0c66f859b09e22fea01ac007009200d40148000806b01c43048035000e01360248000806b073c038800700fe04c401a810300c234ec19f833b01e608a4177809f063e07fc3d2804d03221f542a3857104b901fe08c80b1093a29da038c00700920324038807b88e2119c67b8cdf09e22922038c007009203a2030c487083a15bc3ea402181ce28ea009c0bd093a039c5864007829e001c0608013016a01ec0038013015201840a180211555018600380130152008405b806109320c3420a80e71a3a166c0388139024d01c657f8447160d018623780e701d62e5c57d867f16e20afc6d940218212004e00380c100260d040d582f10ca201c2009c01301920084573827f1555008600980c9004201845548add010a0f7c10780bf14b1018622380d7081a182453d4021819201fc3288333082a0084030407f8026032403f808595ba2aa4126809080ff111c1aa8a4c8027001c04680c1002601ee1a081ab05e201c6142808512360ae4164401380d60324009841500e236cc2cd8a7115ce08b45714013802610542cd85d301da0414116834315b9004e03d8013020d01ee1aa8a4480e3290c0098ade80c329041e08a4c804308cc0014007800e04cc047807e800f01840108007019201c406980351a76045c56640618192001c0108061103a01a418484e480c310542f08445030a291420c85cb09ca074451d4021800e03240358021103a034a010c06b103a0084222812f02ba2d5a010c06b103a061422284150b3604bc0ae8b4316ca02045888037085a011c58140078192001c010806080e3326413f8cd480c32bcc13f8aae804306142398415088a177c6a880211a62172c27281d100c228ea010c44509ca0084030c609061100865b2824d1665001e064806115c203240308ad701920084030806b15d2004c0038db315e603f453a400796d2001c0c54061811a0184097815d15bd01860c2806b082a11142cd812f02ba055c0ac8acb00e2123427283b9032e0182038cccd169e02046d98a6e80c306145778081056609141a880611b6629ca030cb63122e35cc03d402180e2032403084730bbe00840c2813d142609fc515406180c20f1c1d88651071e0c4c24883fd0501018603880c9021610542cd84730bbe0614222813d01ea044c08e80810276288c5128061142104ee272843d049a27ac30f89f6823b28545188061145d01c6064811d00e200866698a29197a0084663407180e204be23983fb0bbe139410381dd02750476085818508e6177c09e84150b3635442728d41047e28b469885cb040e07942d84113943e283c0d78a208217109c4eb40fd881e06da07cc193070103d64f2827f13bd03b64078ad881a7291c0098ae8816f042405480b7197e321408e8bae816f04240698609016e048a058c18306ae18bc687861c815302a405a834103560bc40768285030e246a054c0a9016203d430f80f903ca2aac0b4811281eb02a4058861f01ea29bc24e8aa881eb02a4058861f01ea111c07e40f58c3e11bc223810a816302c407a80e702c62cc2058c0b1025e039c09f8b54825f039c59740b184aa02c2095c40b02e2343c326833c8247046464140d38246034c0738b3e8247039c5a040d381ce111c5a540bd81ce2cb2054c1f7029602a40fb891d1a760a0c0d1821704ae16c2054c1f700ce048c0c08215017a076c04380d3015103e60a580671a76187c141812281eb332412a8b5e818b102c28f40b5878e1a3c1d8856b0ca2080c20b80b5018901fe03f810901ea03e408b8499177d045e0758a5c81f332640758b9881eb2ecc24c8c8680ff03d40848067103a03e408b824d00fd045e0738b6881eb042407a811701ea063c095844701d62eda095cbb3023a321a08bc1170c3e04ac09740f581ea05aa0c7cc99023a2efa0c5cb59168a2d4421e8b0480ff05dc1cd807e82d72f2c24c8ca082d3020c64d82e917ed058e126839d059a2d6a09fc24d088e0b345a9412f9932127460c412b888e04646484117822e039c5ac4117888e039c5a840f981ce2cd207accd5199e328440480e71846187c5b4408f81d2032401480f5022e00a440e8069006a34ec047812f0256126424e80f916f504be0478109103a01a401a8d3b082a166c097813f092d04be20a859b02c603ac0974163991208b45f9408f8212207403480351a76023c24c849d16f905865d889ef038e2ed20afc0eb14a9023e0478c9e8247048c0a44117805203d4084811702be05841bd849d085a2c3a0b0ca4b06da1264519842d1469057e0848a3a822f045c59b842d093a2c520a1c49914b504fe1168bf681f30a941068209061a03e468e854d049a129c2bf853903aa162c0bb84090ada079c0ca86cf126a08ba097cb9b045a2dc2047cc8b01d62e72014c029011d048e09a8180823b09341534113893a307207ec49d14f503d6257811301fa03d408e812306f61824095c49d09322dd2091cb310c1211c43598122823b327c24c8bc481fb044c25780f5025603f4304811d08e21acc2238c9514de15340df826c81fb03f4223849915fd) (q (ReplayFast.packedGroup 6 0x18941238a4b075e269c09488a304fa0b9422b843307c20df409c892103f1004600d801100322aac00d868f02fe0e2c009806f0033021c00d856b02aa1a3c0bf80930032102c02b823d1a1a0e2c03b891d155a28ec5578aa7034614d40d083fb14d229541038111024901de2b58203030208e404583ad155a09c44e840578032006c347817f000e0e2c552401980262ad400d856b02aa1a3c0bf80930026015c24e801915de29345688a7b034201dc34e40198036015c11e856b02aa1a3c0bf8093038a080c00980070302082c01182af056e08e423f825f01160eb400c827115dd00664f2801913e1015e00d856b02aa021c347817f0126004c0038b3d00ae02540098007130e260c2768252812b004c00386090b7502460038ac4810f006c2b581550d1e05fc048809307162cbc20a859b0102021a048c01315b9023e126808d861a105468e859b0cbd021e3048a6e80df33240098c9f093a09540478b5e80370424037801b1566004c5558aa904c22ad2037c01b00de2b94009808680df006c037808d1591023e3048c1c811b004c1d78ac702da2b42037c06f15ca004c037801b010f2b6c16e8af680df006c009806f01ce127424c847119ee29c45738a4314b60f940c98adf05120632037c013000e0ebc037816d04aa0eec0d48499025229ec1058a4d00ef0e94531406f80262b7412683df073a127424c846f02ee081c5208a6f14b218bc07c4057800e004c654401b800e2b0c00d8033800e2a9200dc013000e2ae455d80cb158900660788033021a01bc07b842908d60b0400d401380320f9c00c8057044201b422d8013003201b402b89130796088422d80770d3a1054073859b0bf22ccc3308b1080ef006402b806d0442116c003841501ce166c2fc8b2b0cc22c2a02bc01900ae10542cd846719be07dc1188207106a08fc03b405780ae119c20a8cdf0b36021c2788c88810f10542cd846719be039c24e8499010e13c45a3861f1769021e16b8c1280af0064043808d10620f2c233869d19f60bec6da8056811b119c20a8cdf0b3613c453b849d1561021e00c806d000e00d6043803509322aa42a88c7e806b039c01a85511676187c5d44035806a187c5d04087882a166c2338cdf09e20c0c63f401982120064042c467082a337c2cd84f1156101ee1ac83d50dfa0b6408d407782f605fc0a24055829202540a5403181ce2caa011c13502dd00660118ac900460064018868f0ad6080c2ad802502fe062428283ad07860a4406e8571098a150c201823f023e0a641cf80ef0c92193c67b85f91a82075c1078bb48063008c018849908ce105466f859b09e22ed2018c0230032001c0338085010e01dc12a849d00f6023448e803100aa07fc08a8088811b14cc50f83af04e2287404689f880f7019c5a483af025209c41e5807b13c502260d18165025901de011806701ce01dc40e8a3e80ef021400c8023010e11cc68180e7039e001c59f80770246043405080551435021e6618067010e32dc1dd8c1101ce33040468b42810f20740738b42810b019c0118007010a328c40e80e7167102160118007194a006412a8467093a2ce466f8bff021a015450b81c7194d0156033803100aa03ba03dc031062201560f285128063052c0c4891d0176068c043808b0b7e043c10e844f015e0f22011c019095e015401181e5040607f420a84730932039c24e85f90b0602140aa8147034625142b885490a86100c2a5844900f61a741e580310706022410382a48113079429085230172031c27b808904f603640ef40318bf20794003823d0c8e074c27c80a5040e29840188a4a80f707941ec808f182e2d5c03d8bbc811f13e4576408588e6160c233858519f612bc1fd838d0636081c1048193010a144417f869d08be12b425583cb0a460f8c26f83790bde148434686910ae2195c6ce81a307a603442924023829205540a5817f0126119c2378499093a0fec1c6831b19f61614103819309f6021417f869d095a008c1e585230a4215c40d1891d13b101560038415013e015203dc21d0061006603d80190ad60554347817f0406024c24e841509320c6c2cd8b4718262ed4334809080f7006403d868f02fe15ac0aa8093011e0fec2338499071a127418d820719f6064c60d8bc107022d6a047c68f02fe15ac0aa8093040613b41fd846708e612641c6849d0636081c1048cfb0b0a340c0c980850a220bfc34e84ad079a148c29285070d420eb4321864706320902042cb61183e0e045e3407b8ad60554003805587f6119c24c838d093a0c6c02a820719f6064c604838117510066003801900f6021455b8211159102160038019156e2b1c5658acd014e2b3a00cc01900f5010611e83828033006424c849d09fe207200cc01900822b8c0428ad28083127424c84150b36119c66f803b054a081c278804115ea023c5784019800e006455d40a7866e066c25c407b80f6105404fc59b02aa051c0bf82a5029a05e203dc38d033201ea02ac0550719024601980a700dd023e1d78129093218cc192823a811b269c1bb82cc810b0d5c38a81830c5e343c17b82d9108501066688a6f010a2ee2018c03300de04340204019800e02342338031093a0a9424c8cfb1812081c5d48381021a06d40778193079628641c6801905f10236003819b0b16092c046861f0336023c1ab84b502e9) (ReplayFast.packedGroup 6 0xc342388d1d19ee2a443308a6680b3015c0108059001600ba02cc05700162a4202bc0c9009200ca026c00b1525012e0478ad080030004025804d07a9012e02580010016032409b8306800b001454d401f829e0332000c04b152a007c000402f893a299a00fc01f049a2a7c1c9802f1471007e18b8053154628e41108a9f0c0e299a000c001152a012c1078001009a119400f860508f2002c662804900bd01360058035000e0d84026400180ae012c0a7820f07be002c0008049012e0f5202bca97005700ac54f4053952e0b14551404b8096014c0d98a5080a7014c0a78b9080a7014c024827f00ad01360268c2a807b00340d6803c80a7001c5c1404d800e312a016c2250c76350c01688aa808704145f64027888e2a8a002c005004d00460028010808300140a0403d800a084a017c0051039008e69d8b6e803f1504007401b80162a5a002c005152a001c020801b041e002c01e823d0732007c02e806918a612545e8401f807a08f400f80410036083c0ae8049196201a424a8c04803f010400d820f007a08f400f8049083232c40348c05049e008a00fc01b001600f4020823d073201740348c5300b2008a002c005009a007a002c03d005e006c1e880050952018c201840d069e0cc454b402f807a08f402683f0803f010400d820f0966054c0a8846f02aa064c00d803d07a20104107823d000a18bc2dc82f9052a07a404e82fd069e03ec02180b3003e014c01789e0809b006c075803c8083003c0358a90807b01b4026803d008213441f4404d808230bc01e8041093a0fa2020c03d00360cb4003800b00d2300c0d98bd6807b01ac0078c728037019c270801b093a01340d2804109c2127400dc01b009a2e7c01e801b860e006c11e800d0709006e026806914a6138400d8929124e2e845c183f716e601242068bad049e10ec129404d800e294a025c00b14a5006e52980070096006c0d2404b8082006e00d803d00362e7a01ec23d0861006e529803d00360fda01ec06b047a2e4c5c8800b007a2eb4238830d081e093c359834b0a7a14ec0258baa8043008454a800b00922a0a010c04d00f60214173834f00410136005804c80f72a5c54a807b153220c41e5852d105501ee54a808515262a5c0d481cb153e0a7c269807b0796294c1bf8a38810b182403880848113002c54f408780162a52042c099152e28e40ad8a9480ff056c51c4079801e31c203bc185055a003a039c1cf001d01c6005807e80df34ec529405b801600f202bc007175901564f4861f13e900d60068a82806703341ea403184fe003a015c06d0aa1008654d85111525003e00781b300162a0c007801b8202005600580c8801f003c0038a3d00160d54064400f806601ac019800f000e005455b881d15722aec024800b0042016c10d80db04ee006c1ea80bb01fd0086005804907aa038403984a0802b001c00a401b8c060d8c131400f800e0e641a6881d0016006c02480071876312c005804900f2003a00dc00700162b0400d8db50209006e1748ac4802b002c540401386ae05f431b863b19f6350c17b86951155004600881f50112096410c81e2802307c40b3400b80220f9c04280110016004c6da849d0932293a009c00b0041002669d800907b6037c00d400b80160054008802b1b6a004c00d402b82e6055400883fb040e0f6c188401b8012237c1ed83f51099005600a801a804312640738a328037004400980d5061212641668a5e802b0044005806d103a0354015400b800e005400d80131902002c63d8c7901c631fa00dc015154e00544e8801d0021002e008806d103a002a00ac007002a105424c8d5100362e944f681c71751006e00380110026005420a85f9001601b430f8021058e199c0c04015802a006c20a84991aa2058200dc01100da126400d40158016187c03880070022002c30f806d093a0e5c0678014803b01b400e401b803a2722005c00b000e00c4003800b0036039c24e8b0a8037002c0738011000e2ce4036849915fa002421180348017002c00380e70035008e107835a804307f409a814880230424008400b80160f5200dc247060d006602b814a8023006455580190022006c40e849d09320e0a00dc0190026006c1d18b01073a2f1200dc0190022004c69d8037082a166c52183091ab5002e00589d480330044009800700321a3c101817f0042006c02b802319022e4c02a8b2b103a01a45f880810bf619340568c7880471a3c101801b00ae01ba00dc007154a004c003801b00d20b1c0bb819b1581006e0038013103a006a010c0190022008411e881d0406015451d4021847a0064101868f0022004c228802300ae207401040238022006411e868f0ad607143ae802280af34ec01b82828033006401980190022015c037c013000e10546a8806f103a126424e81a480df01bc5d68329167901be1ce83df041e2bf202bc0190022004c0038067103a34ec01b82c7061a0e440cc8b3d01362c2a00dc01b048e2cf418a8475049a167200dc39b049a2b1200cc011003608f4008881d0026114400c802194660e745314019847a004400c881d0026001c69d80bb006e008409483cb0156121c24483c904f5008611e830d00422dac04d8b1280430e7457b40198022006400dc23d103a008200cc011047a207418b8013000e0c3420a846f01ce127468e85990b36))) (q (ReplayFast.packedGroup 5 0x111c00d400180020074064400d8192002c00380191472001400b80c90016042400c8a39001a2a8c54880c900160af454f400d8192007c084801900c20034003803705ce00fc1b7400d801a032200fc0c90052001a00cc00501920a8c0058a530002001c064800b01d62a6200ac3571031001e003804d0191001e0648007061a34742388cf7003600543308018802b002c0848a90801b002c02e40078192002c0068aa3002a0084084801f005e00845f1840d0c8e269c1d68006802b03240058075153a032400f84710b1218e467b86fd001600940bf868f15420ebc00a8128804b05e425e8a9e802b005411d400d8192003400fc001003b002c54c400d8192003400d800b08de1934002801d127208ac43d8b6f03e62f8c090853307be0f2c24289f4803b0324006801b10f611c467b800b075e2a84347817f0102299a00cc00b10f6299a00ac2f300090036000800b05ba2a62003c0251541000e099803300062a5c002807f00062a5c00a81330c120d0c0214003882a000c0028007001a2a4c54e81311472005e0288a9e800f001c00c8a92800f0014003801708e233dc0c2817b047e036a00bc01700290066003813305aa03340204007952200140038015152e13445338037008e01ba00bc0eb14a500560008a98800f2a4400281b315261344533860900fd00160028a95000e021c54183610e29001654a800500b6002c00a803101910056005801918b1001654a800b18aa01240188cba8003005c00a8355002e001400a804b000201c452640058002001400b8071002a00740188b68803b00541aa801787aa0054099801e802b03240058015152e00ac54a401581aa002c01a4001803a00f400a80170092003c000800b0096038403b861f14f5012e03e800e802b005400b403d802e00140058a8b003a00140d98abe803b001c00bc005153a053c00e8a91002e03340208a7c803b005c5498a9514fa007400080171546014c162861f007a013a00bc0170002187c01aca67093a005e00b81f71521005e1ee8a908013003c63a4005801201cc0028a97002e2a7a002c0e5001201cc01a80cd0096001454940178096005c00440578c3e294a025c00900e62a5201ac3e70013015c0048079009600240a78057006a32a4625803118ed00d6004803507a9006654a803115a1002602f8059029e015c00c806300020c1c00480fe80c7002c02b808f15450066064800b0002015c551808307aa079400c81ca80bf003c548405980b200c4099814f00ae03841ea40599522015c551824d08762a84051830c803b093421d8aa10002007404181e5139e0efc21f4057829e015c084805880bb) (q (ReplayFast.packedGroup 3 0x3400d84d30026015c008401380020324003800d0026006a004c0c90016002400b8a390c12006600080c9000e003400d83430021005e064800b153e0324006801b0016212c54e40118192002c533400980020324003800d0036002c004803b06b20e2402283ad15460a4c010802d0072008a004c0c9001628e430480190012005c551400980020324003800d0036002c0088bed1012002200cc00700020324006801b0016007400c8011004d007600080c9000e003400d800b02562a8c06b888f011a100c199823f0a8e0bb42a4855d0ade019200cc0010192001c006801b0c12002c1a18be2802f001c0648001001a) (ReplayFast.packedGroup 2 0x40028007000606cc004824d0121002600281fb0001001e0388002800b003c001c003000303240058a9b003200040648007001a006c002801309a60044004800b018600845518045018a28e431b805519f60052008c0110027022406440118192002c00b8a390002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21191 : (runProg 6 (evenMask 217) (s21191,get4 s21191 0) p21191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h51 h53 h57 h59 h66 h67 h70 h74 h85 h115 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u123 (R u115 (R u113 Z2603 113) 115) 123)
  have u119 := (R u123 (R u115 (R u113 Z2612 113) 115) 123)
  have u99 := (R u123 (R u115 (R u113 Z2615 113) 115) 123)
  have u83 := (R u123 (R u115 (R u113 Z2616 113) 115) 123)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s21191 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5381,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u74 Z1352 74),Z6798,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2287 112),Z7445,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3557⟩,⟨⟨(R u74 Z498 74),Z5739,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1558 96),(R (R Z6949 u6 6) u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2466 48),Z7696,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3810⟩,⟨⟨Z737,(R (R Z6090 u6 6) u70 70),Z737,Z737⟩,⟨Z1822,Z7061,Z1822,Z1822⟩,Z2991,Z4910⟩,⟨⟨(R u21 Z1096 21),(R Z6556 u119 119),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2045 48),Z7309,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5178⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5524,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1414 32),(R Z6855 u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2338,(R Z7478 u116 116),Z2338,Z2338⟩,Z3620⟩,⟨⟨Z544,Z5816,Z544,Z544⟩,⟨(R u96 Z1607 96),(R (R (R Z6968 u6 6) u70 70) u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z7726,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3858⟩,⟨⟨Z777,Z6165,Z777,Z777⟩,⟨(R (R Z1897 u5 5) u53 53),(R Z7089 u116 116),(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R u123 (R Z3048 u121 121) 123),Z5061⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6616 u119 119),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7354,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3335,Z5227⟩⟩,⟨⟨⟨Z310,Z5573,Z310,Z310⟩,⟨Z1472,(R (R Z6893 u6 6) u70 70),Z1472,Z1472⟩,⟨(R u48 Z2363 48),Z7515,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3675⟩,⟨⟨Z616,Z5958,Z616,Z616⟩,⟨(R u96 Z1653 96),(R (R (R Z6997 u6 6) u70 70) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2775,(R (R (R Z7783 u99 99) u116 116) u119 119),Z2775,Z2775⟩,Z3879⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6308,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1956,(R Z7138 u99 99),Z1956,Z1956⟩,(R (R Z3152 u117 117) u121 121),Z5100⟩,⟨⟨(R u96 Z1235 96),Z6688,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2177 74),(R Z7379 u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3437,Z5264⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5691,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1515,(R (R Z6929 u6 6) u70 70),Z1515,Z1515⟩,⟨(R u48 Z2407 48),Z7545,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3756⟩,⟨⟨Z660,(R (R Z6046 u6 6) u70 70),Z660,Z660⟩,⟨(R Z1735 u50 50),(R (R Z7017 u6 6) u70 70),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2841,Z4757⟩,⟨⟨Z1005,(R Z6424 u83 83),Z1005,Z1005⟩,⟨Z1997,(R (R Z7159 u116 116) u119 119),Z1997,Z1997⟩,Z3208,Z5139⟩,⟨⟨(R (R Z1305 u81 81) u121 121),Z6738,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2247 48),Z7410,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3496,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5423,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1362,(R Z6811 u83 83),Z1362,Z1362⟩,⟨Z2307,(R Z7449 u119 119),Z2307,Z2307⟩,Z3564⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5746,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1575 32),(R (R (R Z6953 u6 6) u70 70) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2473 112),(R (R Z7701 u99 99) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3823⟩,⟨⟨Z747,Z6112,Z747,Z747⟩,⟨Z1844,Z7068,Z1844,Z1844⟩,(R (R Z2997 u114 114) u121 121),Z4940⟩,⟨⟨Z1139,(R Z6570 u99 99),Z1139,Z1139⟩,⟨(R u112 Z2058 112),(R Z7314 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3319,Z5183⟩⟩,⟨⟨⟨Z187,Z5538,Z187,Z187⟩,⟨(R u32 Z1425 32),Z6864,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2342,(R Z7491 u83 83),Z2342,Z2342⟩,Z3642⟩,⟨⟨(R Z559 u67 67),Z5841,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1635 32),(R (R Z6984 u6 6) u70 70),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2648,(R Z7740 u99 99),Z2648,Z2648⟩,Z3862⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6255,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1912,(R Z7097 u83 83),Z1912,Z1912⟩,Z3078,Z5066⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z6638 u119 119),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7358 u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3357,Z5236⟩⟩,⟨⟨⟨Z328,Z5580,Z328,Z328⟩,⟨(R u21 Z1480 21),(R (R (R Z6897 u6 6) u70 70) u119 119),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2377 112),Z7521,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3701⟩,⟨⟨Z628,(R Z5996 u99 99),Z628,Z628⟩,⟨(R u96 Z1657 96),(R (R (R Z7002 u6 6) u70 70) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7802,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3883⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6332,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1972 u70 70),(R Z7142 u99 99),(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R (R Z3157 u117 117) u121 121),Z5111⟩,⟨⟨(R u96 Z1242 96),(R (R Z6715 u6 6) u70 70),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2183,(R Z7388 u119 119),Z2183,Z2183⟩,Z3447,Z5271⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z5703,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1522 32),(R (R Z6935 u6 6) u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),(R (R Z7553 u116 116) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3761⟩,⟨⟨Z666,(R (R Z6062 u6 6) u70 70),Z666,Z666⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R (R Z7022 u6 6) u70 70) u116 116),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R Z2891 u116 116) u119 119),Z4782⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R (R Z6436 u83 83) u119 119),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R Z2025 u99 99),Z7166,(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R Z3234 u59 59),Z5144⟩,⟨⟨Z1316,(R Z6766 u83 83),Z1316,Z1316⟩,⟨(R u48 Z2254 48),(R Z7416 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3503,Z5303⟩⟩⟩,⟨⟨⟨⟨Z152,Z5453,Z152,Z152⟩,⟨(R Z1383 u59 59),Z6831,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2315,(R (R Z7455 u99 99) u116 116),Z2315,Z2315⟩,Z3591⟩,⟨⟨Z512,Z5752,Z512,Z512⟩,⟨(R u32 Z1580 32),(R (R (R Z6960 u6 6) u70 70) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2477 112),Z7707,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3828⟩,⟨⟨Z764,Z6138,Z764,Z764⟩,⟨(R Z1866 u99 99),(R Z7076 u116 116),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u123 Z3032 123),Z5001⟩,⟨⟨(R Z1147 u70 70),(R (R Z6580 u99 99) u116 116),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2070 112),(R Z7322 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3323,Z5189⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5545,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1432 32),Z6882,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),(R (R Z7495 u83 83) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3651⟩,⟨⟨(R Z564 u67 67),Z5862,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1645 96),(R (R (R Z6988 u6 6) u70 70) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2748,(R Z7758 u116 116),Z2748,Z2748⟩,Z3868⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6272 u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7121,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3108,Z5070⟩,⟨⟨(R u32 Z1212 32),(R Z6656 u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2159 u10 10),(R (R Z7364 u99 99) u116 116),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3394,Z5250⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5603,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1486 21),(R (R Z6918 u6 6) u70 70),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2388 112),(R Z7527 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3708⟩,⟨⟨Z646,(R (R Z6029 u6 6) u70 70),Z646,Z646⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7008 u6 6) u70 70) u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2795,(R Z7812 u119 119),Z2795,Z2795⟩,Z4147⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6348,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1978,Z7147,Z1978,Z1978⟩,Z3179,Z5122⟩,⟨⟨Z1255,(R (R Z6720 u6 6) u70 70),Z1255,Z1255⟩,⟨Z2204,Z7401,Z2204,Z2204⟩,Z3455,Z5286⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5712,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1533 32),(R (R Z6939 u6 6) u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2431 112),(R (R Z7579 u83 83) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3765⟩,⟨⟨Z670,(R (R Z6072 u6 6) u70 70),Z670,Z670⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z7027 u6 6) u70 70) u119 119),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2959,Z4822⟩,⟨⟨(R Z1041 u116 116),(R Z6510 u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2029 u99 99) u119 119),Z7296,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,(R u123 Z3250 123),Z5151⟩,⟨⟨Z1335,Z6778,Z1335,Z1335⟩,⟨(R u48 Z2261 48),Z7434,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3512,Z5309⟩⟩⟩,⟨⟨⟨⟨Z157,Z5501,Z157,Z157⟩,⟨(R u123 Z1399 123),(R Z6844 u119 119),(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2331,Z7469,Z2331,Z2331⟩,Z3616⟩,⟨⟨Z531,Z5788,Z531,Z531⟩,⟨(R u96 Z1601 96),(R (R (R Z6964 u6 6) u70 70) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),Z7713,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3832⟩,⟨⟨Z772,(R Z6148 u116 116),Z772,Z772⟩,⟨Z1873,Z7084,Z1873,Z1873⟩,(R u123 (R u115 Z3042 115) 123),Z5056⟩,⟨⟨(R u21 Z1160 21),Z6602,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2083,Z7348,Z2083,Z2083⟩,Z3327,Z5203⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5563,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u96 Z1456 96),(R (R (R Z6888 u6 6) u70 70) u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2359 48),(R Z7500 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3665⟩,⟨⟨(R Z591 u10 10),Z5872,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1649 96),(R (R Z6993 u6 6) u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7773 u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3874⟩,⟨⟨Z900,(R Z6280 u119 119),Z900,Z900⟩,⟨(R Z1948 u6 6),(R Z7128 u99 99),(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R (R Z3127 u53 53) u57 57),Z5082⟩,⟨⟨(R u32 Z1219 32),(R Z6672 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2167,(R Z7373 u119 119),Z2167,Z2167⟩,Z3428,Z5260⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5670,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1505,(R (R Z6924 u6 6) u70 70),Z1505,Z1505⟩,⟨(R u48 Z2403 48),(R Z7538 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3719⟩,⟨⟨Z653,(R (R Z6038 u6 6) u70 70),Z653,Z653⟩,⟨Z1725,(R (R (R Z7012 u6 6) u70 70) u119 119),Z1725,Z1725⟩,(R (R Z2809 u51 51) u53 53),Z4407⟩,⟨⟨Z991,(R (R Z6416 u83 83) u99 99),Z991,Z991⟩,⟨Z1990,Z7153,Z1990,Z1990⟩,Z3184,Z5133⟩,⟨⟨Z1281,(R (R (R Z6727 u6 6) u70 70) u119 119),Z1281,Z1281⟩,⟨Z2228,(R Z7405 u116 116),Z2228,Z2228⟩,Z3463,Z5291⟩⟩,⟨⟨⟨(R u65 Z452 65),Z5730,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1547 96),(R (R Z6943 u6 6) u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2457 48),(R Z7688 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3773⟩,⟨⟨(R Z721 u70 70),(R (R (R Z6080 u6 6) u70 70) u116 116),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1789 u3 3) u51 51),Z7054,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z2971 u50 50) u57 57),Z4854⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z6538,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2038 48),(R Z7303 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5167⟩,⟨⟨Z1342,(R Z6784 u99 99),Z1342,Z1342⟩,⟨(R u112 Z2280 112),(R Z7438 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3522,Z5353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z5402,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u74 Z1353 74),Z6799,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2295,Z7446,Z2295,Z2295⟩,Z3559⟩,⟨⟨(R u74 Z501 74),Z5743,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1559 96),(R (R (R Z6950 u6 6) u70 70) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2469 48),(R Z7697 u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3813⟩,⟨⟨Z738,(R (R Z6092 u6 6) u70 70),Z738,Z738⟩,⟨Z1826,(R Z7062 u116 116),Z1826,Z1826⟩,(R (R Z2993 u114 114) u121 121),Z4916⟩,⟨⟨(R u21 Z1100 21),Z6565,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2047 48),Z7310,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5179⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5530,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1418 32),(R Z6857 u116 116),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2339,Z7482,Z2339,Z2339⟩,Z3632⟩,⟨⟨Z545,Z5833,Z545,Z545⟩,⟨(R u32 Z1628 32),(R (R (R Z6970 u6 6) u70 70) u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2645,(R Z7733 u99 99),Z2645,Z2645⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6168,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,Z7090,Z1899,Z1899⟩,Z3052,Z5062⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z6628,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2122,Z7355,Z2122,Z2122⟩,Z3337,Z5229⟩⟩,⟨⟨⟨Z320,Z5574,Z320,Z320⟩,⟨(R u21 Z1474 21),(R (R Z6894 u6 6) u70 70),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2364 48),(R Z7516 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3680⟩,⟨⟨Z618,Z5970,Z618,Z618⟩,⟨(R u96 Z1654 96),(R (R Z6998 u6 6) u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2776,(R (R Z7784 u99 99) u116 116),Z2776,Z2776⟩,Z3880⟩,⟨⟨Z920,(R Z6316 u99 99),Z920,Z920⟩,⟨Z1958,(R (R Z7139 u99 99) u116 116),Z1958,Z1958⟩,(R (R Z3153 u117 117) u121 121),Z5104⟩,⟨⟨(R u96 Z1236 96),(R Z6698 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2178 74),Z7380,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3439,Z5265⟩⟩,⟨⟨⟨Z404,Z5692,Z404,Z404⟩,⟨(R Z1516 u85 85),(R (R Z6931 u6 6) u70 70),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2408 48),(R Z7548 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3758⟩,⟨⟨Z663,(R (R Z6048 u6 6) u70 70),Z663,Z663⟩,⟨(R Z1736 u50 50),(R (R (R Z7018 u6 6) u70 70) u119 119),(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2864,Z4763⟩,⟨⟨Z1015,(R (R Z6428 u83 83) u116 116),Z1015,Z1015⟩,⟨Z2001,(R Z7160 u116 116),Z2001,Z2001⟩,Z3210,Z5141⟩,⟨⟨(R (R Z1306 u81 81) u121 121),(R Z6739 u99 99),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2248 48),(R Z7412 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3498,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5427,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,(R Z6817 u83 83),Z1368,Z1368⟩,⟨Z2312,Z7452,Z2312,Z2312⟩,Z3566⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5748,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1576 32),(R (R Z6954 u6 6) u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2474 112),(R Z7704 u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3824⟩,⟨⟨Z749,(R Z6120 u83 83),Z749,Z749⟩,⟨Z1857,Z7072,Z1857,Z1857⟩,(R Z2998 u114 114),Z4942⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z6572 u99 99),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u112 Z2061 112),(R Z7316 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3320,Z5184⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5539,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),Z6868,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2343,(R (R Z7492 u83 83) u99 99),Z2343,Z2343⟩,Z3644⟩,⟨⟨(R Z560 u67 67),Z5849,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1636 32),(R (R Z6985 u6 6) u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7741,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6262,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7118,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u123 Z3081 123),Z5067⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z6640 u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7359,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3385,Z5242⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5582,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1483 21),(R (R Z6898 u6 6) u70 70),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2385 112),(R Z7522 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3703⟩,⟨⟨Z634,(R Z6008 u116 116),Z634,Z634⟩,⟨(R u96 Z1658 96),(R (R (R (R Z7003 u6 6) u70 70) u99 99) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7804 u116 116) u119 119),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3884⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6336 u119 119),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1974 u70 70),(R Z7144 u99 99),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z3158,Z5113⟩,⟨⟨(R u96 Z1244 96),(R (R Z6716 u6 6) u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,Z7391,Z2189,Z2189⟩,Z3451,Z5272⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z5704,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u32 Z1523 32),(R (R Z6936 u6 6) u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),(R Z7556 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3762⟩,⟨⟨Z667,(R (R (R Z6066 u6 6) u70 70) u99 99),Z667,Z667⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R (R Z7023 u6 6) u70 70) u116 116) u119 119),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R Z2892 u116 116),Z4787⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z6448 u83 83),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R (R Z2026 u99 99) u119 119),Z7171,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,Z3235,Z5145⟩,⟨⟨Z1329,Z6768,Z1329,Z1329⟩,⟨(R u48 Z2255 48),(R (R Z7417 u83 83) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3505,Z5304⟩⟩⟩,⟨⟨⟨⟨Z153,Z5459,Z153,Z153⟩,⟨(R Z1385 u59 59),Z6832,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2318,(R (R Z7457 u99 99) u119 119),Z2318,Z2318⟩,Z3613⟩,⟨⟨Z518,Z5777,Z518,Z518⟩,⟨(R u32 Z1581 32),(R (R (R Z6961 u6 6) u70 70) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2479 112),(R Z7708 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3829⟩,⟨⟨Z765,Z6140,Z765,Z765⟩,⟨(R (R Z1869 u99 99) u116 116),Z7079,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u123 (R u115 Z3033 115) 123),Z5007⟩,⟨⟨Z1148,(R (R Z6588 u99 99) u119 119),Z1148,Z1148⟩,⟨(R u112 Z2071 112),Z7343,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3324,Z5192⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5560,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1444 96),(R (R Z6885 u6 6) u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2350 48),(R Z7496 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3656⟩,⟨⟨Z565,Z5865,Z565,Z565⟩,⟨(R u96 Z1646 96),(R (R Z6989 u6 6) u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2749,(R Z7759 u119 119),Z2749,Z2749⟩,Z3869⟩,⟨⟨Z883,Z6274,Z883,Z883⟩,⟨Z1924,(R Z7122 u116 116),Z1924,Z1924⟩,Z3109,Z5071⟩,⟨⟨(R u32 Z1215 32),(R (R Z6660 u116 116) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2162 u10 10),(R Z7365 u99 99),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3395,Z5253⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5624,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1489,(R (R (R Z6919 u6 6) u70 70) u83 83),Z1489,Z1489⟩,⟨(R u112 Z2389 112),Z7530,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3710⟩,⟨⟨Z647,(R (R Z6030 u6 6) u70 70),Z647,Z647⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7009 u6 6) u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2796,(R Z7818 u116 116),Z2796,Z2796⟩,Z4171⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6359,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1983,(R Z7148 u119 119),Z1983,Z1983⟩,Z3180,Z5127⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6721 u6 6) u70 70),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2212 u59 59),(R Z7402 u99 99),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3456,Z5287⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5716,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1534 32),(R (R (R Z6940 u6 6) u70 70) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),(R Z7581 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3767⟩,⟨⟨(R Z694 u10 10),(R (R Z6074 u6 6) u70 70),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1770,(R (R Z7030 u6 6) u70 70),Z1770,Z1770⟩,Z2965,Z4839⟩,⟨⟨(R u21 Z1044 21),(R Z6520 u119 119),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2030,Z7297,Z2030,Z2030⟩,(R Z3261 u119 119),Z5152⟩,⟨⟨(R u74 Z1336 74),Z6779,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2269 112),(R Z7435 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3515,Z5312⟩⟩⟩,⟨⟨⟨⟨Z158,Z5505,Z158,Z158⟩,⟨(R u123 Z1402 123),(R Z6848 u99 99),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2332,(R Z7470 u119 119),Z2332,Z2332⟩,Z3617⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5792,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R (R (R (R Z6965 u6 6) u70 70) u83 83) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),(R Z7714 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3842⟩,⟨⟨Z773,Z6152,Z773,Z773⟩,⟨(R Z1892 u53 53),Z7085,(R Z1892 u53 53),(R Z1892 u53 53)⟩,(R u123 (R u115 Z3043 115) 123),Z5057⟩,⟨⟨(R u21 Z1161 21),Z6604,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2105 u9 9),(R Z7349 u119 119),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3328,Z5211⟩⟩,⟨⟨⟨Z300,Z5564,Z300,Z300⟩,⟨(R u96 Z1457 96),(R (R Z6890 u6 6) u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2360 48),Z7512,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3666⟩,⟨⟨(R u74 Z593 74),(R (R Z5879 u6 6) u70 70),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1650 96),(R (R Z6994 u6 6) u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7775 u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3875⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6284,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1951,(R Z7133 u119 119),Z1951,Z1951⟩,(R (R Z3130 u53 53) u57 57),Z5083⟩,⟨⟨(R u32 Z1221 32),(R Z6676 u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2170,Z7376,Z2170,Z2170⟩,Z3433,Z5261⟩⟩,⟨⟨⟨Z378,Z5671,Z378,Z378⟩,⟨Z1511,(R (R Z6925 u6 6) u70 70),Z1511,Z1511⟩,⟨(R u48 Z2404 48),Z7539,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3721⟩,⟨⟨Z654,(R (R Z6040 u6 6) u70 70),Z654,Z654⟩,⟨Z1727,(R (R Z7013 u6 6) u70 70),Z1727,Z1727⟩,(R (R Z2810 u51 51) u53 53),Z4511⟩,⟨⟨Z992,(R Z6418 u83 83),Z992,Z992⟩,⟨Z1993,(R Z7154 u119 119),Z1993,Z1993⟩,Z3189,Z5136⟩,⟨⟨(R Z1301 u81 81),(R (R Z6730 u6 6) u70 70),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u123 Z2231 123),Z7406,(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3465,Z5292⟩⟩,⟨⟨⟨(R u74 Z489 74),Z5731,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1549 96),(R (R Z6945 u6 6) u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2461 48),Z7689,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3774⟩,⟨⟨Z724,(R (R Z6084 u6 6) u70 70),Z724,Z724⟩,⟨(R (R Z1791 u3 3) u51 51),Z7057,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2984,Z4900⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z6544,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2039 48),Z7304,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5170⟩,⟨⟨(R u74 Z1343 74),(R Z6787 u116 116),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2281 112),(R Z7440 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3524,Z5361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5414,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1355,Z6801,Z1355,Z1355⟩,⟨Z2302,(R Z7447 u116 116),Z2302,Z2302⟩,Z3560⟩,⟨⟨(R u74 Z504 74),Z5744,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1560 96),(R (R Z6951 u6 6) u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2471 48),(R Z7698 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3820⟩,⟨⟨Z739,(R (R Z6098 u6 6) u70 70),Z739,Z739⟩,⟨Z1828,Z7063,Z1828,Z1828⟩,(R (R Z2994 u114 114) u121 121),Z4926⟩,⟨⟨(R u21 Z1102 21),Z6566,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2048 48),Z7312,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5181⟩⟩,⟨⟨⟨Z185,Z5534,Z185,Z185⟩,⟨(R u32 Z1419 32),Z6860,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2340,(R Z7485 u119 119),Z2340,Z2340⟩,Z3639⟩,⟨⟨Z548,Z5834,Z548,Z548⟩,⟨(R u32 Z1632 32),(R (R Z6982 u6 6) u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2646,(R (R Z7735 u99 99) u116 116),Z2646,Z2646⟩,Z3860⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6244 u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1901,(R Z7091 u119 119),Z1901,Z1901⟩,(R Z3075 u59 59),Z5063⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z6632 u116 116),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7356 u116 116),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3339,Z5231⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5576,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u21 Z1475 21),(R (R (R Z6895 u6 6) u70 70) u116 116),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2375 112),Z7517,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3684⟩,⟨⟨Z621,Z5986,Z621,Z621⟩,⟨(R u96 Z1655 96),(R (R Z7000 u6 6) u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2780,(R (R Z7793 u99 99) u119 119),Z2780,Z2780⟩,Z3881⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6320,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1962,(R Z7140 u99 99),Z1962,Z1962⟩,(R Z3155 u117 117),Z5109⟩,⟨⟨(R u96 Z1238 96),(R Z6700 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2180 74),Z7382,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3445,Z5266⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5697,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1520 32),(R (R Z6932 u6 6) u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2409 48),Z7551,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3759⟩,⟨⟨Z664,(R (R (R Z6050 u6 6) u70 70) u83 83),Z664,Z664⟩,⟨(R Z1737 u50 50),(R (R Z7019 u6 6) u70 70),(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2865,Z4773⟩,⟨⟨Z1027,(R Z6432 u83 83),Z1027,Z1027⟩,⟨Z2002,(R Z7162 u116 116),Z2002,Z2002⟩,Z3211,Z5142⟩,⟨⟨Z1307,Z6747,Z1307,Z1307⟩,⟨(R u48 Z2249 48),(R Z7413 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3500,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5429,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1371,Z6829,Z1371,Z1371⟩,⟨Z2313,(R Z7453 u99 99),Z2313,Z2313⟩,Z3572⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5749,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1578 32),(R (R (R Z6955 u6 6) u70 70) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2475 112),Z7705,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3826⟩,⟨⟨Z761,(R Z6134 u99 99),Z761,Z761⟩,⟨Z1859,(R Z7073 u99 99),Z1859,Z1859⟩,(R u123 (R u115 Z3030 115) 123),Z4971⟩,⟨⟨(R Z1143 u85 85),(R Z6574 u99 99),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2064 112),Z7319,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3321,Z5185⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5540,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),(R (R Z6870 u116 116) u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2344,(R Z7493 u83 83),Z2344,Z2344⟩,Z3645⟩,⟨⟨(R Z562 u67 67),Z5852,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1642 32),(R (R (R Z6986 u6 6) u70 70) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7747,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3864⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6264,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7119 u99 99),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R Z3104 u116 116),Z5068⟩,⟨⟨Z1201,Z6644,Z1201,Z1201⟩,⟨Z2136,Z7361,Z2136,Z2136⟩,Z3388,Z5247⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5586,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1484 21),(R (R Z6900 u6 6) u70 70),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2386 112),Z7523,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3704⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6012,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7004 u6 6) u70 70) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7807 u116 116),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3885⟩,⟨⟨Z941,Z6340,Z941,Z941⟩,⟨(R Z1976 u70 70),Z7145,(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z3163,Z5114⟩,⟨⟨(R u96 Z1245 96),(R (R Z6717 u6 6) u70 70),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2191,(R Z7398 u83 83),Z2191,Z2191⟩,Z3452,Z5275⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z5706,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1531 32),(R (R (R Z6937 u6 6) u70 70) u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2429 112),Z7560,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3763⟩,⟨⟨Z668,(R (R Z6070 u6 6) u70 70),Z668,Z668⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z7024 u6 6) u70 70) u116 116),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2946,Z4818⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R Z6498 u99 99),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R Z2027 u119 119),Z7293,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z3236 u59 59),Z5146⟩,⟨⟨(R Z1330 u10 10),Z6769,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2259 48),(R (R Z7419 u83 83) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3506,Z5305⟩⟩⟩,⟨⟨⟨⟨Z154,Z5480,Z154,Z154⟩,⟨Z1389,Z6838,Z1389,Z1389⟩,⟨Z2319,(R Z7460 u99 99),Z2319,Z2319⟩,Z3614⟩,⟨⟨Z519,Z5785,Z519,Z519⟩,⟨(R u32 Z1582 32),(R (R (R (R Z6962 u6 6) u70 70) u83 83) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2480 112),Z7709,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3830⟩,⟨⟨Z767,Z6142,Z767,Z767⟩,⟨(R Z1870 u116 116),Z7081,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u123 (R u115 Z3034 115) 123),Z5008⟩,⟨⟨(R u21 Z1149 21),(R Z6592 u99 99),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2073 112),(R Z7344 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3325,Z5197⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5561,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1450 96),(R (R Z6886 u6 6) u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),(R (R Z7497 u83 83) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3660⟩,⟨⟨(R Z588 u10 10),Z5870,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1647 96),(R (R Z6991 u6 6) u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2750,(R Z7769 u99 99),Z2750,Z2750⟩,Z3870⟩,⟨⟨Z895,(R Z6277 u119 119),Z895,Z895⟩,⟨Z1929,Z7123,Z1929,Z1929⟩,Z3115,Z5072⟩,⟨⟨(R u32 Z1216 32),(R Z6664 u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2164,(R (R Z7366 u99 99) u119 119),Z2164,Z2164⟩,Z3397,Z5256⟩⟩,⟨⟨⟨Z359,Z5649,Z359,Z359⟩,⟨Z1499,(R (R Z6921 u6 6) u70 70),Z1499,Z1499⟩,⟨(R u112 Z2390 112),(R Z7531 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3715⟩,⟨⟨Z650,(R (R Z6031 u6 6) u70 70),Z650,Z650⟩,⟨Z1712,(R (R (R Z7010 u6 6) u70 70) u116 116),Z1712,Z1712⟩,⟨Z2797,Z7826,Z2797,Z2797⟩,Z4211⟩,⟨⟨Z989,Z6384,Z989,Z989⟩,⟨Z1988,Z7151,Z1988,Z1988⟩,Z3181,Z5131⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6722 u6 6) u70 70) u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2214 u59 59),Z7403,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3460,Z5288⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5720,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1535 32),(R (R Z6941 u6 6) u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2434 112),(R (R Z7584 u83 83) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3769⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R (R Z6076 u6 6) u70 70),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R Z1787 u3 3),(R (R (R Z7031 u6 6) u70 70) u119 119),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R Z2967 u50 50) u57 57),Z4847⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6532,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u48 Z2032 48),Z7300,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3264,Z5160⟩,⟨⟨Z1338,(R Z6780 u83 83),Z1338,Z1338⟩,⟨(R u112 Z2273 112),Z7436,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3519,Z5332⟩⟩⟩,⟨⟨⟨⟨Z159,Z5508,Z159,Z159⟩,⟨(R u123 Z1405 123),(R (R Z6852 u99 99) u119 119),(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2335,Z7473,Z2335,Z2335⟩,Z3618⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5813,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R (R (R Z6966 u6 6) u70 70) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2485 112),Z7715,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3847⟩,⟨⟨Z774,(R Z6156 u119 119),Z774,Z774⟩,⟨(R (R Z1894 u5 5) u53 53),Z7087,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R u123 Z3044 123),Z5058⟩,⟨⟨(R u21 Z1164 21),(R Z6608 u116 116),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7352,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3331,Z5217⟩⟩,⟨⟨⟨Z308,Z5565,Z308,Z308⟩,⟨(R u96 Z1458 96),(R (R Z6891 u6 6) u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2361 48),(R Z7513 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3668⟩,⟨⟨(R u74 Z594 74),(R (R Z5954 u6 6) u70 70),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1651 96),(R (R (R Z6995 u6 6) u70 70) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7777 u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3876⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6292,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1953,Z7136,Z1953,Z1953⟩,(R (R Z3131 u53 53) u57 57),Z5091⟩,⟨⟨(R u96 Z1229 96),Z6680,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2171 74),(R Z7377 u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3434,Z5262⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5679,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R Z1513 u85 85),(R (R Z6927 u6 6) u70 70),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2405 48),(R Z7540 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3735⟩,⟨⟨Z658,(R (R Z6042 u6 6) u70 70),Z658,Z658⟩,⟨Z1730,(R (R Z7015 u6 6) u70 70),Z1730,Z1730⟩,(R (R Z2813 u51 51) u53 53),Z4739⟩,⟨⟨Z993,(R Z6420 u83 83),Z993,Z993⟩,⟨Z1994,Z7155,Z1994,Z1994⟩,Z3192,Z5137⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z6734,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R Z2237 u99 99),(R Z7407 u119 119),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3467,Z5293⟩⟩,⟨⟨⟨(R u74 Z495 74),Z5733,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1556 96),(R (R (R Z6946 u6 6) u70 70) u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2462 48),Z7690,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3793⟩,⟨⟨Z735,(R (R (R Z6086 u6 6) u70 70) u119 119),Z735,Z735⟩,⟨Z1818,Z7058,Z1818,Z1818⟩,Z2985,Z4903⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z6548 u116 116),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2041 48),Z7306,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5172⟩,⟨⟨(R u74 Z1347 74),(R Z6793 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2285 112),Z7443,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3525,Z5362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5417,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1360,Z6805,Z1360,Z1360⟩,⟨Z2305,Z7448,Z2305,Z2305⟩,Z3561⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5745,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1573 32),(R (R Z6952 u6 6) u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2472 112),(R Z7700 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3821⟩,⟨⟨Z740,(R (R Z6100 u6 6) u70 70),Z740,Z740⟩,⟨Z1834,Z7067,Z1834,Z1834⟩,(R (R Z2996 u114 114) u121 121),Z4932⟩,⟨⟨Z1134,Z6567,Z1134,Z1134⟩,⟨(R u48 Z2050 48),Z7313,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3317,Z5182⟩⟩,⟨⟨⟨Z186,Z5537,Z186,Z186⟩,⟨(R u32 Z1420 32),(R Z6863 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2341,(R Z7490 u83 83),Z2341,Z2341⟩,Z3641⟩,⟨⟨Z557,Z5837,Z557,Z557⟩,⟨(R u32 Z1633 32),(R (R (R Z6983 u6 6) u70 70) u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2647,(R (R Z7737 u99 99) u119 119),Z2647,Z2647⟩,Z3861⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6253,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1906,Z7094,Z1906,Z1906⟩,(R Z3077 u59 59),Z5064⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6636,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7357,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3351,Z5233⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5577,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1476,(R (R Z6896 u6 6) u70 70),Z1476,Z1476⟩,⟨(R u112 Z2376 112),(R Z7518 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3699⟩,⟨⟨Z622,Z5992,Z622,Z622⟩,⟨(R u96 Z1656 96),(R (R (R Z7001 u6 6) u70 70) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7798,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3882⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6328 u116 116),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1967,(R (R Z7141 u99 99) u119 119),Z1967,Z1967⟩,(R (R Z3156 u117 117) u121 121),Z5110⟩,⟨⟨(R u96 Z1241 96),(R (R Z6713 u6 6) u70 70),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2182 74),(R (R Z7384 u116 116) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3446,Z5267⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z5701,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1521 32),(R (R (R Z6933 u6 6) u70 70) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2410 48),(R Z7552 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3760⟩,⟨⟨Z665,(R (R Z6058 u6 6) u70 70),Z665,Z665⟩,⟨Z1749,(R (R Z7021 u6 6) u70 70),Z1749,Z1749⟩,Z2866,Z4779⟩,⟨⟨Z1029,(R (R Z6434 u83 83) u119 119),Z1029,Z1029⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z7163 u119 119),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,(R Z3233 u59 59),Z5143⟩,⟨⟨Z1314,Z6765,Z1314,Z1314⟩,⟨(R u48 Z2253 48),(R (R Z7414 u83 83) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3501,Z5302⟩⟩⟩,⟨⟨⟨⟨Z141,Z5430,Z141,Z141⟩,⟨Z1374,(R Z6830 u99 99),Z1374,Z1374⟩,⟨Z2314,(R Z7454 u99 99),Z2314,Z2314⟩,Z3575⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5751,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1579 32),(R (R Z6958 u6 6) u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2476 112),(R Z7706 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3827⟩,⟨⟨Z762,(R Z6136 u99 99),Z762,Z762⟩,⟨(R (R Z1865 u99 99) u116 116),Z7075,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u123 Z3031 123),Z4992⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z6576 u99 99),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2067 112),(R Z7321 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3322,Z5186⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5541,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),(R Z6873 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2345,(R Z7494 u83 83),Z2345,Z2345⟩,Z3649⟩,⟨⟨(R Z563 u67 67),Z5859,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1644 96),(R (R Z6987 u6 6) u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2734,Z7753,Z2734,Z2734⟩,Z3866⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6270 u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),Z7120,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3105,Z5069⟩,⟨⟨(R u32 Z1210 32),Z6650,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2144,(R Z7363 u99 99),Z2144,Z2144⟩,Z3392,Z5248⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5597,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1485,(R (R Z6917 u6 6) u70 70),Z1485,Z1485⟩,⟨(R u112 Z2387 112),Z7524,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3706⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6020,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7005 u6 6) u70 70) u99 99) u119 119),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2786 u114 114),Z7811,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3886⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6346,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1977,(R Z7146 u116 116),Z1977,Z1977⟩,Z3168,Z5116⟩,⟨⟨Z1254,(R (R (R Z6718 u6 6) u70 70) u83 83),Z1254,Z1254⟩,⟨Z2200,Z7400,Z2200,Z2200⟩,Z3454,Z5280⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5707,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1532 32),(R (R Z6938 u6 6) u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2430 112),(R Z7563 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3764⟩,⟨⟨Z669,(R (R Z6071 u6 6) u70 70),Z669,Z669⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z7026 u6 6) u70 70) u116 116),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2958,Z4820⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z6504,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z7294 u83 83),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,(R u123 Z3249 123),Z5147⟩,⟨⟨(R Z1333 u10 10),(R Z6770 u99 99),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2260 48),(R Z7422 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3510,Z5306⟩⟩⟩,⟨⟨⟨⟨Z155,Z5484,Z155,Z155⟩,⟨Z1398,(R Z6839 u99 99),Z1398,Z1398⟩,⟨Z2326,(R Z7468 u116 116),Z2326,Z2326⟩,Z3615⟩,⟨⟨Z522,Z5787,Z522,Z522⟩,⟨(R u96 Z1599 96),(R (R (R Z6963 u6 6) u70 70) u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2482 112),Z7711,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3831⟩,⟨⟨Z771,(R Z6145 u116 116),Z771,Z771⟩,⟨Z1871,(R Z7082 u83 83),Z1871,Z1871⟩,(R u123 Z3035 123),Z5053⟩,⟨⟨(R u21 Z1159 21),(R Z6600 u99 99),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2074 112),Z7345,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3326,Z5198⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5562,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1452 96),(R (R Z6887 u6 6) u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2352 48),(R Z7498 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3663⟩,⟨⟨Z590,Z5871,Z590,Z590⟩,⟨(R u96 Z1648 96),(R (R (R Z6992 u6 6) u70 70) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2754,(R (R Z7770 u99 99) u116 116),Z2754,Z2754⟩,Z3873⟩,⟨⟨Z897,(R Z6278 u119 119),Z897,Z897⟩,⟨Z1930,Z7127,Z1930,Z1930⟩,Z3121,Z5077⟩,⟨⟨(R u32 Z1218 32),(R Z6670 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2166 74),Z7372,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3399,Z5259⟩⟩,⟨⟨⟨Z360,Z5658,Z360,Z360⟩,⟨Z1504,(R (R Z6922 u6 6) u70 70),Z1504,Z1504⟩,⟨(R u48 Z2402 48),(R (R Z7535 u99 99) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3716⟩,⟨⟨Z652,(R (R Z6032 u6 6) u70 70),Z652,Z652⟩,⟨Z1723,(R (R Z7011 u6 6) u70 70),Z1723,Z1723⟩,Z2807,Z4235⟩,⟨⟨Z990,(R Z6408 u83 83),Z990,Z990⟩,⟨Z1989,(R Z7152 u116 116),Z1989,Z1989⟩,Z3182,Z5132⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6726 u6 6) u70 70),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2219,Z7404,Z2219,Z2219⟩,Z3462,Z5290⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5727,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1546 96),(R (R (R Z6942 u6 6) u70 70) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2456 48),(R (R Z7588 u83 83) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3771⟩,⟨⟨(R u74 Z704 74),(R (R (R Z6078 u6 6) u70 70) u116 116),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7035 u6 6) u70 70),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R (R Z2968 u50 50) u57 57),Z4848⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z6536 u99 99),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2035 48),(R Z7301 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5166⟩,⟨⟨(R u74 Z1341 74),Z6782,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2279 112),Z7437,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3521,Z5334⟩⟩⟩,⟨⟨⟨⟨Z161,Z5521,Z161,Z161⟩,⟨(R Z1407 u83 83),(R Z6853 u99 99),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2337,(R (R Z7475 u116 116) u119 119),Z2337,Z2337⟩,Z3619⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5815,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R (R (R (R Z6967 u6 6) u70 70) u83 83) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2487 112),Z7717,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3854⟩,⟨⟨Z775,Z6160,Z775,Z775⟩,⟨(R (R Z1896 u5 5) u53 53),Z7088,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,(R u123 (R u115 Z3045 115) 123),Z5060⟩,⟨⟨Z1167,(R Z6614 u119 119),Z1167,Z1167⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7353 u99 99),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3333,Z5224⟩⟩,⟨⟨⟨Z309,Z5571,Z309,Z309⟩,⟨Z1466,(R (R (R Z6892 u6 6) u70 70) u99 99),Z1466,Z1466⟩,⟨(R u48 Z2362 48),Z7514,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3670⟩,⟨⟨(R u74 Z595 74),(R (R Z5956 u6 6) u70 70),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1652 96),(R (R Z6996 u6 6) u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2774,(R Z7781 u99 99),Z2774,Z2774⟩,Z3878⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6300 u83 83),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1955,(R Z7137 u99 99),Z1955,Z1955⟩,Z3147,Z5097⟩,⟨⟨(R u96 Z1232 96),Z6686,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2172 74),Z7378,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3436,Z5263⟩⟩,⟨⟨⟨(R Z401 u70 70),Z5685,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1514 u85 85),(R (R (R Z6928 u6 6) u70 70) u119 119),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2406 48),(R Z7542 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3741⟩,⟨⟨Z659,(R (R Z6044 u6 6) u70 70),Z659,Z659⟩,⟨(R Z1733 u50 50),(R (R (R Z7016 u6 6) u70 70) u116 116),(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2840,Z4751⟩,⟨⟨Z999,(R Z6422 u83 83),Z999,Z999⟩,⟨Z1996,Z7157,Z1996,Z1996⟩,Z3207,Z5138⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z6737,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2243 48),Z7408,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3488,Z5296⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5738,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1557 96),(R (R Z6948 u6 6) u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2465 48),(R Z7693 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3794⟩,⟨⟨Z736,(R (R (R Z6088 u6 6) u70 70) u119 119),Z736,Z736⟩,⟨Z1821,Z7060,Z1821,Z1821⟩,Z2988,Z4904⟩,⟨⟨Z1095,Z6552,Z1095,Z1095⟩,⟨(R u48 Z2044 48),(R Z7307 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5173⟩,⟨⟨(R u74 Z1350 74),Z6795,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2286 112),(R Z7444 u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3555,Z5368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21191 ok21191)
