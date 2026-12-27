import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s20801 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 90168610930724) (lf 1335435) (lf 1335435)) (node (lf 16577454263) (lf 1098989367538106442) (lf 16577454263) (lf 16577454263)) (lf 1941613) (lf 3342697)) (node (node (lf 14429905049) (lf 6051225688587089690638) (lf 14429905049) (lf 14429905049)) (lf 12819292335) (lf 1135043461982863540) (lf 1080971123422527516)) (node (node (lf 161631833489447) (lf 9224119719063502241818) (lf 161631833489447) (lf 161631833489447)) (lf 1679437) (lf 139105000063164) (lf 927848737702264884)) (node (node (lf 855780697969049742) (lf 882796791933206566) (lf 855780697969049742) (lf 855780697969049742)) (lf 5973401673) (lf 3506485) (lf 1144052856904466556))) (node (node (node (lf 10403045515) (lf 108857154650145) (lf 10403045515) (lf 10403045515)) (node (lf 16711622837) (lf 9224435013918372233320) (lf 16711622837) (lf 16711622837)) (lf 1080994218401956012) (lf 3211639)) (node (node (lf 6107160603) (lf 7453232281387094294542) (lf 6107160603) (lf 6107160603)) (lf 1614019) (lf 1144050661371822294) (lf 963859941058854942)) (node (node (lf 97318121824421) (lf 8560181047596826542106) (lf 97318121824421) (lf 97318121824421)) (lf 5302214727) (lf 3318163) (lf 1116994973108994106)) (node (node (lf 11879702673) (lf 1107993268392067122) (lf 11879702673) (lf 11879702673)) (lf 16846119115) (lf 3195205) (lf 9297942731852075089960))) (node (node (node (lf 1171471) (lf 693629114908885000) (lf 1171471) (lf 1171471)) (lf 1548349) (lf 16175169768) (lf 3473789)) (node (node (lf 1302559) (lf 9076680867865308987406) (lf 1302559) (lf 1302559)) (lf 179226167279687) (lf 136905708339384) (lf 1080956280485314600)) (node (node (lf 8560081976655523119240) (lf 747687701452734500) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7583965201) (lf 3522841) (lf 1135019269370642508)) (node (node (lf 63225878470707) (lf 129749620506674) (lf 63225878470707) (lf 63225878470707)) (lf 1761487) (lf 3391821) (lf 9371900848231422787630))) (node (node (node (lf 10035389090458612408328) (lf 74772294025224) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 16980091061) (lf 16846332147) (lf 1144003925214478352)) (node (node (lf 270353) (lf 6125057707475405668378) (lf 270353) (lf 270353)) (lf 128106595131529) (lf 9372081034555501134010) (lf 1144008874291871788)) (node (node (lf 12684992677) (lf 8560181053094384680996) (lf 12684992677) (lf 12684992677)) (lf 64327403610181) (lf 3211559) (lf 1080981569252753494)) (node (node (lf 12685058213) (lf 1044942872669470788) (lf 12685058213) (lf 12685058213)) (lf 1908841) (lf 3375457) (lf 9372081028500401651824)))) (node (node (node (node (lf 40134926016521) (lf 891802894830452772) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655849) (lf 9076861044835752968266) (lf 3825655849) (lf 3825655849)) (lf 1639378441600868428) (lf 3211631)) (node (node (lf 14362787992) (lf 693632413443768334) (lf 14362787992) (lf 14362787992)) (lf 17114325167) (lf 2023543) (lf 774708756708950046)) (node (node (lf 95668787273890) (lf 84667898675226) (lf 95668787273890) (lf 95668787273890)) (lf 59928551710789) (lf 8523800639) (lf 1116991674574110772)) (node (node (lf 104465350049934) (lf 8707773021182350671910) (lf 104465350049934) (lf 104465350049934)) (lf 5973385241) (lf 3359035) (lf 9297942725255005323292))) (node (node (node (lf 13758505099) (lf 639585917232857096) (lf 13758505099) (lf 13758505099)) (lf 1531963) (lf 8523751471) (lf 3424633)) (node (node (lf 120409073885339) (lf 891790796242960398) (lf 120409073885339) (lf 120409073885339)) (lf 46734412161093) (lf 1144050111280234678) (lf 1134996726899245086)) (node (node (lf 97318121824393) (lf 909811792627712026) (lf 97318121824393) (lf 97318121824393)) (lf 12322785372643846045710) (lf 3514795) (lf 918844288233209928)) (node (node (lf 16174686381) (lf 1044943972181000242) (lf 16174686381) (lf 16174686381)) (lf 6241869909) (lf 3162439) (lf 9298086847040151207976))) (node (node (node (lf 43433863667727) (lf 6125057697579801018376) (lf 43433863667727) (lf 43433863667727)) (lf 8389107771) (lf 1990771) (lf 3408255)) (node (node (lf 1288063580436160526) (lf 909805195557945358) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 117661570228418) (lf 69827377979451) (lf 783720904101576748)) (node (node (lf 3959808045) (lf 882795691481907236) (lf 3959808045) (lf 3959808045)) (lf 63228026200147) (lf 3359007) (lf 1080977171206242382)) (node (node (lf 1482805) (lf 1062977062656868402) (lf 1482805) (lf 1482805)) (lf 1695903) (lf 3293523) (lf 7600959378354602573878))) (node (node (node (lf 417819) (lf 1125974681821003784) (lf 417819) (lf 417819)) (lf 1564735) (lf 64329148440629) (lf 734173611149213724)) (node (node (lf 29140078370853) (lf 738675006787321882) (lf 29140078370853) (lf 29140078370853)) (lf 127556839325832) (lf 9372076526007534436538) (lf 900827139535339566)) (node (node (lf 1062952877965025444) (lf 1062939679261343780) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 16443416773) (lf 3424553) (lf 1080983768276009050)) (node (node (lf 1098981675520925860) (lf 1126007667170099268) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1621361843598065704) (lf 3490145) (lf 78068681285646)))) (node (node (node (node (lf 110512261243017) (lf 108856349179937) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 1108013059601662034) (lf 8120639541) (lf 8120639541)) (lf 139104396091627) (lf 3342703)) (node (node (lf 10330573028833030774792) (lf 6125057700878335901710) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 96718788214909369626001440) (lf 69826975260759) (lf 878304192522305566)) (node (node (lf 22542605918217) (lf 1107970178647736346) (lf 22542605918217) (lf 22542605918217)) (lf 130305886871749) (lf 17114816703) (lf 900822190994817082)) (node (node (lf 7583703087) (lf 1107976775717765158) (lf 7583703087) (lf 7583703087)) (lf 51133398278219) (lf 3506491) (lf 9372080982320913285148))) (node (node (node (lf 13758603409) (lf 639585919380340744) (lf 13758603409) (lf 13758603409)) (lf 8254873627) (lf 201219084517422) (lf 3244411)) (node (node (lf 981886983952621706) (lf 1062927584633176078) (lf 981886983952621706) (lf 981886983952621706)) (lf 117111747322053) (lf 66528440295481) (lf 900827139132686376)) (node (node (lf 128104447402121) (lf 1107970178647998490) (lf 128104447402121) (lf 128104447402121)) (lf 113813011087502) (lf 3211535) (lf 981894680869027912)) (node (node (lf 8855234388183685070992) (lf 1126008766681628722) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241820701) (lf 3293511) (lf 9150566937645734903848))) (node (node (node (lf 1216014783430770703) (lf 738665111182671880) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 8389107757) (lf 7852679219) (lf 734172510832263184)) (node (node (lf 105014032031887) (lf 1098956382189273102) (lf 105014032031887) (lf 105014032031887)) (lf 40136939708425) (lf 69827243499579) (lf 927836092177694764)) (node (node (lf 1417261) (lf 1044925280483164196) (lf 1417261) (lf 1417261)) (lf 6107619411) (lf 3490079) (lf 963886881576763476)) (node (node (lf 64325524299813) (lf 1108015258624950322) (lf 64325524299813) (lf 64325524299813)) (lf 12987084339227268874272) (lf 3539285) (lf 9371900852629469298742))) (node (node (node (lf 14295474329) (lf 891787498513547272) (lf 14295474329) (lf 14295474329)) (lf 4228309039) (lf 13724936103172250681396) (lf 900827138327379996)) (node (node (lf 1315079681447624741) (lf 9224110711864247484442) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 181424653697099) (lf 114852675792889672658288700) (lf 1080959579020197934)) (node (node (lf 3154436111) (lf 882796790993535014) (lf 3154436111) (lf 3154436111)) (lf 65426781003847) (lf 3244331) (lf 1135026963804553306)) (node (node (lf 65424633258023) (lf 1044943972181098566) (lf 65424633258023) (lf 65424633258023)) (lf 136904835670185) (lf 3195235) (lf 84671052791834)))) (node (node (node (node (lf 109962438312073) (lf 891820483057057825) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639145) (lf 1126029657402867794) (lf 12416639145) (lf 12416639145)) (lf 132507057627309) (lf 3539313)) (node (node (lf 12416393353) (lf 8560027918612425900046) (lf 12416393353) (lf 12416393353)) (lf 1548473) (lf 13798732086666477846582) (lf 918841536971112478)) (node (node (lf 57727112241161) (lf 8560172040397571784730) (lf 57727112241161) (lf 57727112241161)) (lf 129756131049668) (lf 1056881) (lf 963872585778118714)) (node (node (lf 7583703081) (lf 107757643006002) (lf 7583703081) (lf 7583703081)) (lf 67626072694811) (lf 3440961) (lf 9298239963929923944478))) (node (node (node (lf 112160656195722) (lf 6051225685288554807304) (lf 112160656195722) (lf 112160656195722)) (lf 104466222637210) (lf 7584194665) (lf 3375485)) (node (node (lf 1286299) (lf 7305793436785970806798) (lf 1286299) (lf 1286299)) (lf 1630279) (lf 136905775456441) (lf 954870334661230632)) (node (node (lf 128104984289417) (lf 9076861018447473901594) (lf 128104984289417) (lf 128104984289417)) (lf 5436465169) (lf 3440913) (lf 927853686511222860)) (node (node (lf 3959857203) (lf 1098989367538040882) (lf 3959857203) (lf 3959857203)) (lf 1794263) (lf 3195211) (lf 7600896323561772761134))) (node (node (node (lf 927837190414786698) (lf 9002758780282980319240) (lf 927837190414786698) (lf 927837190414786698)) (lf 12685107357) (lf 8255332435) (lf 981891930814890000)) (node (node (lf 1302671) (lf 9076842997451894620174) (lf 1302671) (lf 1302671)) (lf 99135164195684672269221896) (lf 140204713140467) (lf 981879287706239020)) (node (node (lf 7315365933) (lf 7305793448880598712356) (lf 7315365933) (lf 7315365933)) (lf 1744981) (lf 3227941) (lf 1135023665269669972)) (node (node (lf 11363716799950966136868) (lf 1126035154961088562) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1925283) (lf 3391835) (lf 9372081009808703979598))) (node (node (node (lf 14228357272) (lf 1098953083654389768) (lf 14228357272) (lf 14228357272)) (lf 12819325111) (lf 139104933028021) (lf 954852741669879836)) (node (node (lf 98967590576290) (lf 747682206042079258) (lf 98967590576290) (lf 98967590576290)) (lf 8634058124478226456770) (lf 139105067245757) (lf 837768497676632116)) (node (node (lf 385039) (lf 1044926379994791974) (lf 385039) (lf 385039)) (lf 1761479) (lf 3227955) (lf 1144046257687216240)) (node (node (lf 135802102669479) (lf 1126008766681727046) (lf 135802102669479) (lf 135802102669479)) (lf 136355079848104) (lf 3342691) (lf 84671053053978))))) (node (node (node (node (node (lf 1597579) (lf 882795691481792545) (lf 1597579) (lf 1597579)) (node (lf 16577388711) (lf 1107996566927065162) (lf 16577388711) (lf 16577388711)) (lf 68727060930605) (lf 3178861)) (node (node (lf 14429905055) (lf 6125012664882062114830) (lf 14429905055) (lf 14429905055)) (lf 12819292319) (lf 1117027414004367540) (lf 1135014318951071772)) (node (node (lf 161631833538599) (lf 882790193923768346) (lf 161631833538599) (lf 161631833538599)) (lf 44535388921925) (lf 139104597409980) (lf 954870335466537012)) (node (node (lf 104465417232550) (lf 7453376409769309945894) (lf 104465417232550) (lf 104465417232550)) (lf 8120901719) (lf 3359031) (lf 9371657643955939688476))) (node (node (node (lf 13624270987) (lf 108860308865094) (lf 13624270987) (lf 13624270987)) (lf 12416524441) (lf 1135037413930401964) (lf 3252619)) (node (node (lf 50031738740763) (lf 747675608972312590) (lf 50031738740763) (lf 50031738740763)) (lf 1630403) (lf 1144050661371822262) (lf 963877533244899358)) (node (node (lf 101716168335525) (lf 8707755000186771390490) (lf 101716168335525) (lf 101716168335525)) (lf 43435743043599) (lf 3350935) (lf 1135009371618508858)) (node (node (lf 16174686383) (lf 1126007667169984562) (lf 16174686383) (lf 16174686383)) (lf 16846119067) (lf 3227973) (lf 9297978760649094119464))) (node (node (node (lf 25840603766799) (lf 8559982879317617229832) (lf 25840603766799) (lf 25840603766799)) (lf 4094124085) (lf 16175169712) (lf 3506557)) (node (node (lf 1288047087694594062) (lf 891790797048430606) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 179226167328839) (lf 136905574121656) (lf 1116985077504344104)) (node (node (lf 8560118005452542083208) (lf 7231871364596804927524) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 50033618231379) (lf 3375389) (lf 1144026466477916236)) (node (node (lf 7717969971) (lf 134148203888690) (lf 7717969971) (lf 7717969971)) (lf 2089175) (lf 3457357) (lf 9298122879135705120814))) (node (node (node (lf 9731956873) (lf 1044909887320375304) (lf 9731956873) (lf 9731956873)) (lf 12684992669) (lf 16846348531) (lf 837759151089598488)) (node (node (lf 1351843) (lf 738675004639838234) (lf 1351843) (lf 1351843)) (lf 127556839325892) (lf 9372081034555501002938) (lf 810743601377476654)) (node (node (lf 130304812884133) (lf 909817290185850916) (lf 130304812884133) (lf 130304812884133)) (lf 64327672045637) (lf 3227943) (lf 1135024764781297750)) (node (node (lf 134702859460773) (lf 1062957271447388228) (lf 134702859460773) (lf 134702859460773)) (lf 1621361844068098120) (lf 3408225) (lf 74772293885960)))) (node (node (node (node (lf 1188989886728962057) (lf 90165456699425) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639543) (lf 9224434997425697816650) (lf 8120639543) (lf 8120639543)) (lf 1639378441600868396) (lf 3244399)) (node (node (lf 14362787998) (lf 8559982882616152113166) (lf 14362787998) (lf 14362787998)) (lf 17114325151) (lf 69827109511255) (lf 783715955963707422)) (node (node (lf 100066833784994) (lf 1044919782925025306) (lf 100066833784994) (lf 100066833784994)) (lf 59929625469003) (lf 14093889002893577470014) (lf 1144013272338382900)) (node (node (lf 1450033) (lf 9224281855247157641254) (lf 1450033) (lf 1450033)) (lf 8120901705) (lf 3391803) (lf 9371765730346996776988))) (node (node (node (lf 13758603403) (lf 7231763262812585050120) (lf 13758603403) (lf 13758603403)) (lf 4228341811) (lf 7583948847) (lf 3449251)) (node (node (lf 837756402579759242) (lf 909805195020877838) (lf 837756402579759242) (lf 837756402579759242)) (lf 178125984563269) (lf 2039929) (lf 1135014319085289502)) (node (node (lf 128104984289447) (lf 1044919782925287450) (lf 128104984289447) (lf 128104984289447)) (lf 13893198023) (lf 3547567) (lf 927851487487967304)) (node (node (lf 11879653521) (lf 1062958370958917682) (lf 11879653521) (lf 11879653521)) (lf 6241869901) (lf 3211591) (lf 9371873823335123632168))) (node (node (node (lf 1215997190170869775) (lf 738665109035188232) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 4094074925) (lf 7986913395) (lf 3441023)) (node (node (lf 10671579279) (lf 8560199055398266290190) (lf 10671579279) (lf 10671579279)) (lf 1646665) (lf 68727731871803) (lf 837764099630121004)) (node (node (lf 19998818348) (lf 891802890870865956) (lf 19998818348) (lf 19998818348)) (lf 6107603027) (lf 3408159) (lf 1135020366734786638)) (node (node (lf 31339638579237) (lf 1099005860212703282) (lf 31339638579237) (lf 31339638579237)) (lf 2089119) (lf 3391829) (lf 7822347328837284118582))) (node (node (node (lf 679963) (lf 7305793433487435923464) (lf 679963) (lf 679963)) (lf 4228341807) (lf 68727597867061) (lf 783715955829489692)) (node (node (lf 160531650773029) (lf 8560027925209495666714) (lf 160531650773029) (lf 160531650773029)) (lf 127556839309448) (lf 2072701) (lf 927837191689322542)) (node (node (lf 1433647) (lf 1098968476817178660) (lf 1433647) (lf 1433647)) (lf 16376307908) (lf 3522857) (lf 1080983770423492698)) (node (node (lf 1499191) (lf 909835981883523142) (lf 1499191) (lf 1499191)) (lf 136905372803273) (lf 3514795) (lf 78073983025166)))) (node (node (node (node (lf 92369178460297) (lf 108860308766770) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825541145) (lf 1126027458379579474) (lf 3825541145) (lf 3825541145)) (lf 139104127639757) (lf 3457393)) (node (node (lf 1253513) (lf 738668407570071566) (lf 1253513) (lf 1253513)) (lf 1564861) (lf 69826975260727) (lf 900809546275553310)) (node (node (lf 57727112241189) (lf 1125984577425653786) (lf 57727112241189) (lf 57727112241189)) (lf 13758980293) (lf 1056895) (lf 900827140340645946)) (node (node (lf 3288703017) (lf 1125991174495682598) (lf 3288703017) (lf 3288703017)) (lf 67626206978123) (lf 3350935) (lf 9297915704756752678942))) (node (node (node (lf 13758734481) (lf 8559928836122088685576) (lf 13758734481) (lf 13758734481)) (lf 94905178124558541550665754) (lf 201218144714798) (lf 3277179)) (node (node (lf 1286173) (lf 1098956382189010958) (lf 1286173) (lf 1286173)) (lf 112163609419970) (lf 113643749955258445950943288) (lf 918841537642201128)) (node (node (lf 97318121808009) (lf 1125984577425915930) (lf 97318121808009) (lf 97318121808009)) (lf 5436465229) (lf 3244303) (lf 1135017068199903304)) (node (node (lf 32439284441139) (lf 111056177938482) (lf 32439284441139) (lf 32439284441139)) (lf 8389369933) (lf 3342663) (lf 9372026945722454507560))) (node (node (node (lf 113811198828687) (lf 8560027915313891016712) (lf 113811198828687) (lf 113811198828687)) (lf 8389107741) (lf 8255365235) (lf 734173610343907344)) (node (node (lf 10671579279) (lf 1107963581578231822) (lf 10671579279) (lf 10671579279)) (lf 57729259986953) (lf 67627683373115) (lf 927848737165393964)) (node (node (lf 7315267629) (lf 1098968476816916516) (lf 7315267629) (lf 7315267629)) (lf 7718232147) (lf 3522847) (lf 981901277938794580)) (node (node (lf 11363464596172608782372) (lf 1126029657402867762) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 2900082) (lf 3359063) (lf 9372026953419035902006))) (node (node (node (lf 14295670937) (lf 909801897023062024) (lf 14295670937) (lf 14295670937)) (lf 4228309023) (lf 13724918087124272185396) (lf 918841536836894748)) (node (node (lf 99517413531813) (lf 747682203894595610) (lf 99517413531813) (lf 99517413531813)) (lf 181425459003467) (lf 114852675792889672121417788) (lf 1116988376039227438)) (node (node (lf 385063) (lf 891803990382493734) (lf 385063) (lf 385063)) (lf 1540295949653041234) (lf 3309867) (lf 1144034163059310682)) (node (node (lf 65425170161703) (lf 1062958370959016006) (lf 65425170161703) (lf 65425170161703)) (lf 136355549880520) (lf 3228003) (lf 882790193923629082)))) (node (node (node (node (lf 1171595) (lf 891820487016497220) (lf 1171595) (lf 1171595)) (node (lf 12416639129) (lf 1108019656671526994) (lf 12416639129) (lf 12416639129)) (lf 139104127393965) (lf 3178869)) (node (node (lf 1269787) (lf 747675606824828942) (lf 1269787) (lf 1269787)) (lf 1548465) (lf 13798705064518622036022) (lf 927831144039825438)) (node (node (lf 57727112224777) (lf 9076680874462378754074) (lf 57727112224777) (lf 57727112224777)) (lf 1695823) (lf 3187075) (lf 981886984287633466)) (node (node (lf 7583703057) (lf 1044942872669356082) (lf 7583703057) (lf 7583703057)) (lf 67626072629275) (lf 3506497) (lf 9372026940224896368670))) (node (node (node (lf 112161729937546) (lf 6125012661583527231496) (lf 112161729937546) (lf 112161729937546)) (lf 137451705696443) (lf 7584194641) (lf 3391869)) (node (node (lf 12684861595) (lf 7453367389375915655182) (lf 12684861595) (lf 12684861595)) (lf 47834058006599) (lf 136905641238713) (lf 963862690173468712)) (node (node (lf 128105521160329) (lf 9224434971037418749978) (lf 128105521160329) (lf 128105521160329)) (lf 5436448841) (lf 3457297) (lf 963882483530252364)) (node (node (lf 63225878454323) (lf 1107996566926999602) (lf 63225878454323) (lf 63225878454323)) (lf 1794255) (lf 3244363) (lf 9298086850338686091310))) (node (node (node (lf 927837191354310794) (lf 882780298319118344) (lf 927837191354310794) (lf 927837191354310794)) (lf 16980091067) (lf 8255332403) (lf 1080953530431176720)) (node (node (lf 270367) (lf 9224416950041839468558) (lf 270367) (lf 270367)) (lf 128106595147973) (lf 140204713140459) (lf 981891932693938220)) (node (node (lf 11879686309) (lf 882795692421578788) (lf 11879686309) (lf 11879686309)) (lf 48933972369477) (lf 3309861) (lf 1135023667417153620)) (node (node (lf 12416622757) (lf 891820483862380612) (lf 12416622757) (lf 12416622757)) (lf 1990851) (lf 3440987) (lf 9372026969911710318676))) (node (node (node (lf 14228553880) (lf 1107960283043348488) (lf 14228553880) (lf 14228553880)) (lf 12819325103) (lf 136905641074869) (lf 954870333855924252)) (node (node (lf 1368103) (lf 8560036932408750424090) (lf 1368103) (lf 1368103)) (lf 8634004080183119200394) (lf 139105067180221) (lf 900827139937992756)) (node (node (lf 3154436111) (lf 1107976775717503014) (lf 3154436111) (lf 3154436111)) (lf 2023639) (lf 3326259) (lf 1135043458626453624)) (node (node (lf 16577405111) (lf 9224434995226674561094) (lf 16577405111) (lf 16577405111)) (lf 16846266603) (lf 3178857) (lf 1107970178647597082))))) (node (node (node (node (node (lf 13020446858) (lf 882795695575695396) (lf 13020446858) (lf 13020446858)) (node (lf 1107989974287311014) (lf 1126010965704982602) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 62129722466349) (lf 3244397)) (node (node (lf 12215107736) (lf 693632411296284686) (lf 12215107736) (lf 12215107736)) (lf 17114325175) (lf 1135041812513849524) (lf 1144003926019784732)) (node (node (lf 100617059377319) (lf 891797393312727066) (lf 100617059377319) (lf 100617059377319)) (lf 59928820162635) (lf 2089087) (lf 981883685752750132)) (node (node (lf 96768768655502) (lf 891803991187963942) (lf 96768768655502) (lf 96768768655502)) (lf 5973385289) (lf 3424567) (lf 9371702679952213475356))) (node (node (node (lf 13624369291) (lf 5682236760618164142088) (lf 13624369291) (lf 13624369291)) (lf 16711622825) (lf 1135039063399170220) (lf 3277175)) (node (node (lf 6107389979) (lf 8560036925811680657422) (lf 6107389979) (lf 6107389979)) (lf 1663171) (lf 1117028513516011702) (lf 981874339568369694)) (node (node (lf 92919941079177) (lf 9002902905366661087258) (lf 92919941079177) (lf 92919941079177)) (lf 5302214671) (lf 3449251) (lf 1144016570873266234)) (node (node (lf 11879686313) (lf 909835981346619442) (lf 11879686313) (lf 11879686313)) (lf 138003407790235) (lf 3293509) (lf 8043618178033072422952))) (node (node (node (lf 43432789811215) (lf 8707556831907562078216) (lf 43432789811215) (lf 43432789811215)) (lf 4094124077) (lf 16175136944) (lf 3359103)) (node (node (lf 1288063580436160538) (lf 8560181040999756775438) (lf 1288063580436160538) (lf 1288063580436160538)) (lf 113263121064130) (lf 2056315) (lf 1134999476013858856)) (node (node (lf 8560118009301034123400) (lf 7453232293481722200100) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 63227757764691) (lf 3391773) (lf 954876383787122766)) (node (node (lf 7718002739) (lf 135247849734194) (lf 7718002739) (lf 7718002739)) (lf 1761439) (lf 3457359) (lf 9371909855430677545006))) (node (node (node (lf 11879456905) (lf 1098953083654127624) (lf 11879456905) (lf 11879456905)) (lf 16980091053) (lf 2007157) (lf 981891931351760920)) (node (node (lf 1368227) (lf 7305649328194964455450) (lf 1368227) (lf 1368227)) (lf 110514207752328) (lf 9372081034554964132026) (lf 837765199141748782)) (node (node (lf 15906218149) (lf 9224281854147646013476) (lf 15906218149) (lf 15906218149)) (lf 12544308438262711230546) (lf 3309863) (lf 1135024766928781398)) (node (node (lf 16443220149) (lf 1098986069003223108) (lf 16443220149) (lf 16443220149)) (lf 1621361844068098088) (lf 3440993) (lf 74775448403976)))) (node (node (node (node (lf 92919001391241) (lf 90168611192868) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825639465) (lf 1062977062656868434) (lf 3825639465) (lf 3825639465)) (lf 1639371844329504812) (lf 3285391)) (node (node (lf 1253401) (lf 8707556835206096961550) (lf 1253401) (lf 1253401)) (lf 1056831) (lf 69827109511223) (lf 810737553727979550)) (node (node (lf 100067236438178) (lf 1062934181702942746) (lf 100067236438178) (lf 100067236438178)) (lf 100344827939109294114947140) (lf 17114816759) (lf 837769597188259894)) (node (node (lf 3288719405) (lf 1044926379995054118) (lf 3288719405) (lf 3288719405)) (lf 8120901657) (lf 3440955) (lf 9298086840443081441308))) (node (node (node (lf 13758734475) (lf 7305550239107557474312) (lf 13758734475) (lf 13758734475)) (lf 3959840795) (lf 8523472943) (lf 3187075)) (node (node (lf 981871590655615114) (lf 78070828908558) (lf 981871590655615114) (lf 981871590655615114)) (lf 178126521434181) (lf 66528440393833) (lf 1144003926154002462)) (node (node (lf 101716168335497) (lf 1062934181703204890) (lf 101716168335497) (lf 101716168335497)) (lf 13893197967) (lf 3211529) (lf 954873085252239432)) (node (node (lf 16174686377) (lf 1098987168514752562) (lf 16174686377) (lf 16174686377)) (lf 6241820749) (lf 3227975) (lf 9371900844932887904296))) (node (node (node (lf 1216014782356914191) (lf 7231862342004387381256) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 8389107765) (lf 8255348851) (lf 3506559)) (node (node (lf 12819095707) (lf 1044913185855520782) (lf 12819095707) (lf 12819095707)) (lf 48933166964805) (lf 69827243696219) (lf 900827139401121836)) (node (node (lf 19998916652) (lf 909817289648783396) (lf 19998916652) (lf 19998916652)) (lf 7718215763) (lf 3440927) (lf 1135020368882270286)) (node (node (lf 33538661834789) (lf 1108013059601662002) (lf 33538661834789) (lf 33538661834789)) (lf 761945) (lf 3424597) (lf 9298086854736732602422))) (node (node (node (lf 679987) (lf 7453367386077380771848) (lf 679987) (lf 679987)) (lf 4228341791) (lf 66528305913909) (lf 878297595318222876)) (node (node (lf 160532187643941) (lf 8707601877799440515098) (lf 160532187643941) (lf 160532187643941)) (lf 1663051) (lf 68727732084845) (lf 927848737299611694)) (node (node (lf 401455) (lf 1107975676206137380) (lf 401455) (lf 401455)) (lf 1761367) (lf 3162411) (lf 1117012565295038554)) (node (node (lf 31339772796967) (lf 8560199086184591867974) (lf 31339772796967) (lf 31339772796967)) (lf 136905372803241) (lf 3539297) (lf 738675003700289562)))) (node (node (node (node (lf 109961364504713) (lf 111055640870945) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639513) (lf 1099008059235991634) (lf 8120639513) (lf 8120639513)) (lf 139104396091597) (lf 3482023)) (node (node (lf 1515673) (lf 7305649321597894688782) (lf 1515673) (lf 1515673)) (lf 1564857) (lf 69826975031351) (lf 900827138461597726)) (node (node (lf 26940786663433) (lf 7305793443383040573466) (lf 26940786663433) (lf 26940786663433)) (lf 15906480331) (lf 1056893) (lf 918836589504331834)) (node (node (lf 3288702993) (lf 891820483057057842) (lf 3288702993) (lf 3288702993)) (lf 67626072694859) (lf 3375425) (lf 9371873817837565493278))) (node (node (node (lf 13758734493) (lf 9076437670186895654920) (lf 13758734493) (lf 13758734493)) (lf 138001394393243) (lf 201219084238894) (lf 3309947)) (node (node (lf 10478164998020239958042) (lf 1107963581577969678) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 116561655931074) (lf 113643749955257345633878072) (lf 927833893154439208)) (node (node (lf 101716168319113) (lf 8707908122574102265882) (lf 101716168319113) (lf 101716168319113)) (lf 5436465225) (lf 3293455) (lf 1135017070347386952)) (node (node (lf 3691421747) (lf 1044946171204288562) (lf 3691421747) (lf 3691421747)) (lf 6241755165) (lf 3457353) (lf 9372080988917983051816))) (node (node (node (lf 783713206245908618) (lf 747672308289945608) (lf 783713206245908618) (lf 783713206245908618)) (lf 12685107381) (lf 7986896979) (lf 783715955024183312)) (node (node (lf 12819095707) (lf 1125977980356149262) (lf 12819095707) (lf 12819095707)) (lf 57729259970569) (lf 13946306041455445950522) (lf 954870334929666092)) (node (node (lf 4094009381) (lf 1107975676205875236) (lf 4094009381) (lf 4094009381)) (lf 7718264915) (lf 3178789) (lf 981901280086278228)) (node (node (lf 93091568025198314593337380) (lf 1108019656671526962) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1990891) (lf 3424599) (lf 9298122896727891165262))) (node (node (node (lf 14295670941) (lf 1044909887320637448) (lf 14295670941) (lf 14295670941)) (lf 4228243487) (lf 139104933028083) (lf 927831143905607708)) (node (node (lf 94569275629730) (lf 7231871359099246788634) (lf 94569275629730) (lf 94569275629730)) (lf 181425459019851) (lf 114852675792886373586534460) (lf 1135002774548742190)) (node (node (lf 4228243471) (lf 909818389160411174) (lf 4228243471) (lf 4228243471)) (lf 1540295949653041222) (lf 3326251) (lf 1135039058432458864)) (node (node (lf 11437512784544570728486) (lf 1098987168514850886) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 136355549880488) (lf 3260771) (lf 882790198017556506)))) (node (node (node (node (lf 1269899) (lf 107757643005985) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 1126034055449444434) (lf 16711622839) (lf 16711622839)) (lf 1135039063399416012) (lf 3195253)) (node (node (lf 32437673631771) (lf 7231871352502177021966) (lf 32437673631771) (lf 32437673631771)) (lf 1515697) (lf 13798732086116386258998) (lf 954852741804097566)) (node (node (lf 57728185999369) (lf 7453376403172240179226) (lf 57728185999369) (lf 57728185999369)) (lf 44535523139655) (lf 3219847) (lf 981891933633462330)) (node (node (lf 11879702701) (lf 1062957271447273522) (lf 11879702701) (lf 11879702701)) (lf 12765696388745191374874) (lf 3522881) (lf 9372080983420424912926))) (node (node (node (lf 112161730035850) (lf 693629112761401352) (lf 112161730035850) (lf 112161730035850)) (lf 137451571470490) (lf 111225898279994892218925104) (lf 3416479)) (node (node (lf 12684861595) (lf 882783597793673230) (lf 12684861595) (lf 12684861595)) (lf 1468220762757857351) (lf 136905708437736) (lf 981877088682983464)) (node (node (lf 6789194545579406164104) (lf 9224470999834437779482) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7583965261) (lf 3490065) (lf 981896882039767116)) (node (node (lf 7717953587) (lf 1126010965704917042) (lf 7717953587) (lf 7717953587)) (lf 2089179) (lf 3293515) (lf 9371873826633658515502))) (node (node (node (lf 1187857) (lf 891787497708077064) (lf 1187857) (lf 1187857)) (lf 12685058221) (lf 7718199347) (lf 1134996725959720976)) (node (node (lf 270365) (lf 9224434964440348983310) (lf 270365) (lf 270365)) (lf 110514274869385) (lf 139105067032763) (lf 1080958479508570156)) (node (node (lf 130304007577765) (lf 8560172045895129923620) (lf 130304007577765) (lf 130304007577765)) (lf 51132995625029) (lf 3326245) (lf 1144030864524427348)) (node (node (lf 134702591025317) (lf 8560181070686570725444) (lf 134702591025317) (lf 134702591025317)) (lf 1990819) (lf 3539291) (lf 9372081013107238862932))) (node (node (node (lf 14228553884) (lf 1125974681821265928) (lf 14228553884) (lf 14228553884)) (lf 12819325087) (lf 139104664330421) (lf 963859940924637212)) (node (node (lf 30239724216359) (lf 8707610884998695272474) (lf 30239724216359) (lf 30239724216359)) (lf 8634058123378647646346) (lf 139104664527037) (lf 918841538447507508)) (node (node (lf 97318524477583) (lf 7305793449980110340134) (lf 97318524477583) (lf 97318524477583)) (lf 16577650887) (lf 3391797) (lf 1144050655733727352)) (node (node (lf 12819292327) (lf 1044946171204354122) (lf 12819292327) (lf 12819292327)) (lf 15906726091) (lf 3211625) (lf 1107970179386490906))))) (node (node (node (node (node (lf 1122313) (lf 891802890870751265) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 8707908148962381332554) (lf 3825655861) (lf 3825655861)) (lf 68726792233005) (lf 3342701)) (node (node (lf 14362591384) (lf 7305604285601620901902) (lf 14362591384) (lf 14362591384)) (lf 12819226783) (lf 1135043461982617780) (lf 756694358199435294)) (node (node (lf 819750800968704162) (lf 909811792090644506) (lf 819750800968704162) (lf 819750800968704162)) (lf 51132458688581) (lf 8523833463) (lf 981891933230809140)) (node (node (lf 104465417232526) (lf 909818389697478694) (lf 104465417232526) (lf 104465417232526)) (lf 8120901717) (lf 3522871) (lf 7822203199355556839452))) (node (node (node (lf 11611021451) (lf 6124958618387998687240) (lf 11611021451) (lf 11611021451)) (lf 16711622809) (lf 8523751503) (lf 3408249)) (node (node (lf 102815008792731) (lf 882783596854001678) (lf 102815008792731) (lf 102815008792731)) (lf 1613893) (lf 1144050661371592886) (lf 1080953531370700830)) (node (node (lf 128104447402149) (lf 9224263834251578359834) (lf 128104447402149) (lf 128104447402149)) (lf 5302181903) (lf 3482023) (lf 918844286085726280)) (node (node (lf 11879686289) (lf 108857154650162) (lf 11879686289) (lf 11879686289)) (lf 137453651968154) (lf 3342661) (lf 7822347321140702724136))) (node (node (node (lf 43433863553039) (lf 9002704737087451774984) (lf 43433863553039) (lf 43433863553039)) (lf 4094124061) (lf 132506990739632) (lf 3383707)) (node (node (lf 10551816850933027127310) (lf 8707754993589701623822) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 117661167575234) (lf 69827377979483) (lf 1144006675268616232)) (node (node (lf 8560118009301034107016) (lf 747687703600218148) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5839167571) (lf 3490077) (lf 981897979403911246)) (node (node (lf 11289920815357227335731) (lf 137447141425202) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 2089167) (lf 3277139) (lf 9372080992216517935150))) (node (node (node (lf 96766755192968) (lf 1107960283043086344) (lf 96766755192968) (lf 96766755192968)) (lf 16980091037) (lf 66528306159669) (lf 1135014318682636312)) (node (node (lf 1351717) (lf 7453223280784909303834) (lf 1351717) (lf 1351717)) (lf 1044945627757707400) (lf 9298289549712696230074) (lf 900815593925050414)) (node (node (lf 15906349229) (lf 1044925280483426340) (lf 15906349229) (lf 15906349229)) (lf 12544308438262711230532) (lf 3326247) (lf 1144031964036055126)) (node (node (lf 16443154597) (lf 1107993268392181828) (lf 16443154597) (lf 16443154597)) (lf 1621357445551554600) (lf 3473761) (lf 738668412871671822)))) (node (node (node (node (lf 110512261177481) (lf 1044925280483049505) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639449) (lf 1099005860212703314) (lf 3825639449) (lf 3825639449)) (lf 1639378441399271468) (lf 3309935)) (node (node (lf 1261056277933719577) (lf 9224065669270903930894) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 401441) (lf 66528440148023) (lf 837759151492251678)) (node (node (lf 1384489) (lf 1098962979258777626) (lf 1384489) (lf 1384489)) (lf 12249124504285802504260) (lf 140204578889919) (lf 900827140072210486)) (node (node (lf 3288719401) (lf 1062940778772971558) (lf 3288719401) (lf 3288719401)) (lf 1794139) (lf 3473723) (lf 9371900838335818137628))) (node (node (node (lf 11611119761) (lf 7453124191697502322696) (lf 11611119761) (lf 11611119761)) (lf 8254873651) (lf 201219084517454) (lf 3219847)) (node (node (lf 981886983818403978) (lf 1044913185855258638) (lf 981886983818403978) (lf 981886983818403978)) (lf 178126521466949) (lf 66528440295513) (lf 783718705078321192)) (node (node (lf 128105521160359) (lf 1098962979259039770) (lf 128105521160359) (lf 128105521160359)) (lf 13893165199) (lf 3293449) (lf 963880284506996808)) (node (node (lf 16174686353) (lf 1107994367903711282) (lf 16174686353) (lf 16174686353)) (lf 8389369941) (lf 3260743) (lf 9371909852132142661672))) (node (node (node (lf 1216014783430656015) (lf 7305649318299359805448) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4094009373) (lf 7852679251) (lf 3539327)) (node (node (lf 1302683) (lf 1062927584633438222) (lf 1302683) (lf 1302683)) (lf 57729259987013) (lf 69827243696187) (lf 918841537910636588)) (node (node (lf 19998916654) (lf 90165456814116) (lf 19998916654) (lf 19998916654)) (lf 63228026216531) (lf 3473695) (lf 1144027565989544014)) (node (node (lf 64324987412517) (lf 1099008059235991602) (lf 64324987412517) (lf 64324987412517)) (lf 729121) (lf 3490133) (lf 9371873831031705026614))) (node (node (node (lf 12147990681) (lf 882780299258789896) (lf 12147990681) (lf 12147990681)) (lf 8523341883) (lf 68727329169461) (lf 900809546141335580)) (node (node (lf 160532187676709) (lf 9076536759274302636058) (lf 160532187676709) (lf 160532187676709)) (lf 50033081294923) (lf 114852675792889672658419804) (lf 963865988708352046)) (node (node (lf 4228243495) (lf 1125990074984054820) (lf 4228243495) (lf 4228243495)) (lf 65426915254355) (lf 3195179) (lf 1117012567442522202)) (node (node (lf 65424767508519) (lf 9224281872839343685702) (lf 65424767508519) (lf 65424767508519)) (lf 132506789159081) (lf 3162467) (lf 84665751052314)))) (node (node (node (node (lf 109962438246537) (lf 111059332055090) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416639157) (lf 1108015258624950354) (lf 12416639157) (lf 12416639157)) (lf 139104396091565) (lf 3506545)) (node (node (lf 12416393353) (lf 738668409717555214) (lf 12416393353) (lf 12416393353)) (lf 1564849) (lf 13798732086666477846614) (lf 918823944785068062)) (node (node (lf 31338833174537) (lf 882790194863439898) (lf 31338833174537) (lf 31338833174537)) (lf 15906480325) (lf 1056889) (lf 927843788759089210)) (node (node (lf 7583703085) (lf 909834881834975282) (lf 7583703085) (lf 7583703085)) (lf 50033349713947) (lf 3408193) (lf 9371909846634584522782))) (node (node (node (lf 94568470151306) (lf 9224011622776840503304) (lf 94568470151306) (lf 94568470151306)) (lf 138001528610971) (lf 1974385) (lf 3342715)) (node (node (lf 1279072875734892573) (lf 1125977980355887118) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 116561924366530) (lf 136905775554793) (lf 954855490918711336)) (node (node (lf 128104447385737) (lf 9224416956638909235226) (lf 128104447385737) (lf 128104447385737)) (lf 7583965263) (lf 3326223) (lf 1144024267454660680)) (node (node (lf 63225610018867) (lf 1062960569982206002) (lf 63225610018867) (lf 63225610018867)) (lf 8389369885) (lf 3162443) (lf 7822239238048180518958))) (node (node (node (lf 927828394321764490) (lf 747672310437429256) (lf 927828394321764490) (lf 927828394321764490)) (lf 12685107373) (lf 7986896947) (lf 927831143100301328)) (node (node (lf 12819095695) (lf 8707908115977032499214) (lf 12819095695) (lf 12819095695)) (lf 57730333745161) (lf 13946306040905085960250) (lf 963864889196724268)) (node (node (lf 7315234853) (lf 1125990074983792676) (lf 7315234853) (lf 7315234853)) (lf 12470512453668972429395) (lf 3195173) (lf 1080980469741125716)) (node (node (lf 11363716799950966136882) (lf 1126034055449444402) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1925315) (lf 3359067) (lf 9371909873022863589454))) (node (node (node (lf 12080873624) (lf 1062924286098554888) (lf 12080873624) (lf 12080873624)) (lf 8523341855) (lf 139104933028053) (lf 927848736091652124)) (node (node (lf 98967322140834) (lf 7453232287984164061210) (lf 98967322140834) (lf 98967322140834)) (lf 120410416455883) (lf 139105067245805) (lf 1144009973803499566)) (node (node (lf 516143) (lf 91264968441894) (lf 516143) (lf 516143)) (lf 16577650887) (lf 3162419) (lf 1135039060579942512)) (node (node (lf 12416639143) (lf 1107994367903809606) (lf 12416639143) (lf 12416639143)) (lf 131957033337000) (lf 3309923) (lf 84667898535962)))) (node (node (node (node (lf 1663115) (lf 107760797237316) (lf 1663115) (lf 1663115)) (node (lf 12416622761) (lf 1126035154961088594) (lf 12416622761) (lf 12416622761)) (lf 1135039063399415980) (lf 3342709)) (node (node (lf 3959676955) (lf 7305658328797149446158) (lf 3959676955) (lf 3959676955)) (lf 104466222612656) (lf 140204310192311) (lf 954870333990141982)) (node (node (lf 89464347826477860678582280) (lf 891797394118197274) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 44535523106831) (lf 3252619) (lf 1080966176089964602)) (node (node (lf 11879702697) (lf 1098986069003108402) (lf 11879702697) (lf 11879702697)) (lf 12765696388745191309338) (lf 3178821) (lf 7822203205952626606120))) (node (node (node (lf 112161730035856) (lf 7305604282303086018568) (lf 112161730035856) (lf 112161730035856)) (lf 137451705688218) (lf 132507057856689) (lf 3441021)) (node (node (lf 1548445) (lf 8560172033800502018062) (lf 1548445) (lf 1548445)) (lf 179225630408775) (lf 136905708437688) (lf 981891932425502760)) (node (node (lf 8560118009301034123428) (lf 9224480007033692536858) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436416017) (lf 3424537) (lf 1135019267223158860)) (node (node (lf 3959873587) (lf 127550328815666) (lf 3959873587) (lf 3959873587)) (lf 1794207) (lf 3342667) (lf 9298113871936450363438))) (node (node (node (lf 10035389090458612408334) (lf 909801896485994504) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 12685058205) (lf 16577896691) (lf 1135014318145765392)) (node (node (lf 270361) (lf 9224470993237368012814) (lf 270361) (lf 270361)) (lf 128106595147913) (lf 9372081034555501134042) (lf 1116987276527599660)) (node (node (lf 15906250925) (lf 891802891676336164) (lf 15906250925) (lf 15906250925)) (lf 64327135158341) (lf 3162407) (lf 981902377450422358)) (node (node (lf 16443187381) (lf 909834882371895364) (lf 16443187381) (lf 16443187381)) (lf 133056612024482) (lf 3318163) (lf 9372081014206750490710))) (node (node (node (lf 14429708441) (lf 9003056017858387312648) (lf 14429708441) (lf 14429708441)) (lf 17114325179) (lf 1135043461982863572) (lf 1080953531236483100)) (node (node (lf 161631296618535) (lf 9076545766473557393434) (lf 161631296618535) (lf 161631296618535)) (lf 8634058124478159274122) (lf 139105000128700) (lf 927840490224205876)) (node (node (lf 105015105872015) (lf 7453367402570055188518) (lf 105015105872015) (lf 105015105872015)) (lf 5973401685) (lf 3424565) (lf 1144052854756982908)) (node (node (lf 135802505322663) (lf 1062960569982271562) (lf 135802505322663) (lf 135802505322663)) (lf 16846250187) (lf 3309929) (lf 90163309215777))))))
set_option maxRecDepth 524288 in
private def p20801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ca05ac0dd0169142e289850a80c30384030405f81c2017a21ec5190879023e06f808e89e3145427844f58a2a13d2277c51509dd13ce28a84f28aa317ac2a8457b8b2615ea297c5df0a5d171630a85c48b8718542e145d58c5617522e6c62b0b99161631585848bb318f42ec45c18c7a17022c5c63d0b15175e32385d68bf7188c30245f78c5e17f2296c62f0a59179e316861a8bcb18b42fd43d38bee0f4a1e8c5e707a1178e2f283d08bc3178c1e8459b8bc20f42148c59b05212b661508a3c8187036c06140c581b60312063c0db018d032606d80c8849b09345754ac381c22ba22f6c51915850ace15082b285f70a9417d42c785460b1a162c2a305890be615282f885ff0a9417f410781ca041a084c0e502110bf615282fc82170394085410d81ca043207ac0e301e903e607180f88b330a8456c4569823e0a442cc862b0ad1167614883d10bda167259ac06d12812cce08985bd82ae16f22cac291046616242ca4b318b2a0a42597c01b00c600ea596cab711c92c1e0dc80ee9497044c0804a1f80422c1a4ecc60b1496276422e8a1e9497116422d89c494530dc41ca8a4a8c17115422b8453138d06261e98a290c1506160c28297031118d618482aa8b7b146c07544d789ae18d42de4a4994920bd2595c2cf158f2b1c15f4ac5958a0aaa55bc0cb156d2ca61678b2786be0ab2592c0510a6f164c29b4a87950e040a29ac5df0a692c8e256849a8c4b0464080460d8c1a1892319c60d0c652c860878560963f28b453d4b1d85862c6e2d5856e9633055c0a64b178612148258ac2c308662c442d64b1394fa040a588c6230c151556316855501d518c622985070c6128c62cf82ae8c63135c518863081e3044c0784b0f8c46182c21a4b0d8b620b0a31bc0cb011515d62ba84d70b2618da2fac5f507a52c2e53281009613141c21a4b078196016a582c5b9086a1826317860896070c6c17a4a6f94de040a580ca65020517e62fc83d28be317c41e94aff85e216f42ef857315fb05e40a54afb864a0bd42de85df0ae62be60bc814e95ef0b3c1554af59502053251bc3d3146e0afa579c43305e22bc6528860e95df06bc0334aed88fa13fa2eec25309e50c3e154833b061d14ee1e8853b0191154e062839d0bba154a575c515075e11bc27a4ad195a20ab230bc093002514f630b85eb0a792ba60cd834100bd190e15182dd0565151e32185eb0a8d2b9e22f83de95cb0b7400c452b8a56154a571c23102992b8616e80148b9f166414845298a52173a2c3c52b0b0d160e323858295bf038c00242b785420c5c15b4ac188d62b0229dc5490bc1149e293853a8bbb14ac2ee45498c8e152229cc5390b992b7615082b68a37155428d85ef8bde0f4a310c62f0c412b6e04980888c4f0a8431345418a820ab207bc0e301ed189e1b482b68afb11ac12681d7096a15f431e862695b30b841594ad7855e2b562a080ec95a728dc1e94a5b87a6296c1784ad18a8203aa309c5270c252b3e01380048b6b18542da456b8a5615aa566c01f00092b2e0128004871b0e34048c0df012100b6016800495930b04563c2ad158b290c2d440b781ba0edc12984f50c8614a42a380b69587066c1a0843c9583093427a4abf8c4e18ee31e863a957b28b40a64abb855e2ae62d3855d01dd169653c81008a83156c29fc5df0b4914e6315863e8a4b14ac2a040f381e604fa048c0910a7e149429c80608b3f0f4c2cf862d0bdd2ade01080b0956b032c0564ab380420012558c3ed09850b2615182c88b970f442e58366955f0964556c279053d2aae23083de85cb0ac41724aa9803a00122cbc597052128ae1e98a2b02952a9e21c8432856b0a8415a4aa581c6039409e4aa385460012550c01d006d25be23184a08bdb14ac2f646298a4a18a22e5c5e30c7a172a2f4c5290bd20f42322c6470c8925964b7839712c92a7e31e857c953b0a442be863d0b2d2a6e1fd842295330fc42614a9787f610822bfc62b0afd2a5623183de952709740f44a9184ba069414f4a8f87f60f7a546c27904712a2e07181db024603da529c2f114a6053231ac5df0c6915861e9856101fd2a2602885330b592a1e02885630a67188c29945898c8e16222a2c63d0a892a16311863095070f442eb86470bc1174e32385d28c0718b43014a8194a60bca53fc1e701f129f653682be8b63177c2d8457186da022a28fc51f0ae129ee0b8814e94f329742af4a77812601e2291c5230ae929d617a8a7394a6053a538ca49057d159e291856694df159c16185230b6514c6317853094db16c42ef856494b329641e945bb8c4616ea2aec5230ab929ae0778a6994ba15b22e4c5df0b91171e30685c694cf05cc0a54a6587a615862b0862f0be1298e08980ec94c305ec0814a5f859e0afa52ec62d0aa9148629082f294b728a42dd4a598bee295e52882f494ab29141554a538ae629462ef85bc949f0c2417945218b7a0f4c29085f68a3b05cc28e8a22949b0c84525c2f5058629262d585b8948f0bcc1578a458b6e290e316859e80b3006c03180589483043c07f4a3f864210ca28ec56f0a3a158407f4a3d8036001251dc309055d28e60ab80ee946f17c42d5c62f0b5515c62b8814c946b0f4c515814e9467188c2b84a318a3e17ce2f983d2945f288c516c3d3145715c4514c6230be5289e2b78a258c5e1582511c173029d) (ReplayFast.packedGroup 6 0x180c2f7462d863618b241dc98105b60aca3f6c98d16ae215a08ac1150fda20262f983d30b7614fc5bc434b86960aba282c2cb0589045608a8504900f0f4c1918b0c900b04bc0fb810a8fdb04541848505900a2d7205ec0bd015510c615c8309079e17cc2f88a330b7617ec58885f70c422d6c25782d886df0c8452d41158a0a0dbc08a8805107603941e982a10861141608a880506de20ec15080e506e22aa403588e486df2014153850506de0a8408a80e507a610c62d8806b11f622621b7c37106de2584403880909ca17cc2188a330b7605e417882f3112a0c6c1c7839715ca2392282c7ed00d6045440280e50be616ec178831b058a0b2c28285f10bee10e42048b4107cd1fb6596811505720a9c150880501ca17cc2f883cf0b7617dc310806b0a0a2d6c28b84af09ca2aa43f645058c4623aa1e7c5f30be228cc2dd85fb0c42052c0a6816b045204340f5849d0a0a10b421483cf05e92cb61b682c9063617cc2dd8b5e92e301b444948e18b620b0244ccaa911c920162f381149007055c5a145e782ae17bc52e80eb021e055c2f98a33167e052a1e7c38f079e13ac20545cf88720f9a2c8c12b021116260368aa9120512c629a857287ab17cc5a985ee876701ac08bc06d1209045608a83b3096213140b9811700d617c41e985f30c1218845288a330bf60bcc178814b029e0e3c0a9815904520f5428c8427093a07c40f981ef04661624598862b0fd9045e1b683d30b2229442e782f0822b0ecc262811709620c240e98309100620140b9836d06e20dbc4ac84e512ba0b1c16f8115109912c60ab88a50767045c258894306120f4c2f98a5114660eca258c11702ae0f4c2f98a51146617ec0a584b10c3516361b88b9289630c244b8430586360b2c52a4117898a12c44708305022e16342c8c17307a6294417883210861163615381d2822f0c140b98371022e10c61e985f314a228cc17882f3029e0c941c7839704522cb444a4409887217c41e985f30c12294451985fb08620bcc0a784090a0a0e3c11484eb079d045e1b88809100e0dbc0b982a7060213944b08599109e04562f885f30ac2289451981150296056408b44e58be217cc2fb8609146617ec16c44e38a46052a21dc2dd05690c1621d8173054e13142f883d30be618245288a330bf601ac0a7822903a60bc4179831b064a0e3c1ea8439060a11c616d82c487ab102421884eb0a0a0f3e27283d509c50c164758ab71131074e0b985f31466052c0ac8153029e0f4c2e4806b0bde179c2f88609144a0c2c202840708660c1421882ef0a260d5c0368561020608cc104848d0b2216342c485290afe2cc40e983cf08e20d9a407c495086110ee1b681730be20f4c2f98a250c122944519814b02a605645cb836f166a146421c843b080a203c5cd82f2966b10c424a810291c3055c452c5f31466299a448c11101d517ae56988fa8b6b05e451544b18bd62cd216cc43905b20c140a9815902390ece17882f306360c941c7839711c2224208ec30b02390c160bb850908610b6621c814d0296102c206826b02da0ecc124811d860a16741e884b10b6a0f8c1f2811d05b120ee16d82c506362e3a2f5c8a502ae17ac1e985f314a228cc2fd814b0c360c0441d835915b923ee19082c290770f4c2e485f10b5601b41ab82ef058625ca413c321057917ae1e985eb05b60b1418d8b8c8c370bc4215840c8bd7055c2f98a33029605e40b5814d04520f4c03585ef14ba2944153861b000e01b4075810f0bd5186e41d861b104d22961b88b8906da055c5cb82c9058e0c6c16e83d30be617bc5288a3314ba0bd40a6814b071e0e5c1148179104e2adc41dc8fb16ae20ea413c8a516ae209a5cdc3911736040a5cecb910636287a0b7ca270295045e18583051736040c080816f022e16725cdc1f303de16725ccc9151172186e55b861b143d2e5e16d82c691c32b944704b9595a60b025c9cb91058625f25c8c30914b52e3e1e98b8d94a218b631682f092e301b44b84b8b839e03ba5c4c06d12e52e1e15083de970b024c00c4a45948a0bc25c1c2051703086c0434b7f85960d6415a4b7d8be605c4519814a96f704442b04b79855e0d2c1794b7782e2052a5bac063002d2dce16982c096e30c6c5b7c2c5059618d25b6c1eb021e042a5b5c301080a0acc16583e696d301ac48a4473895a11ca5b3c9dd12420c241cb852096cb08d45b241dd83ba048c07b4b65846e0a7a5b1c1e101f12d86114814c96bf0d4417a4b5782ae2d5a5aec06d12912d6e24d81eb0216043c1f483e505961014323c64705892d66036894a96af046c0754b5583d604322e7c31b059106460c885ce96a728cc52e8b4296a3043c0844b4f858a0b2c1554b4d821a042c0b5810f02962d2e53480ea9693156c2b98b42968f0c2452aca5505e12d162d185fb081d2d0e075814b1683043c59fc16b02112cf600e8b3b8542001259cc2a115552cde25685f10c42126a581c06d15d701ac4794ae989d610dc2044ae5943e2adc0b58229029d2b061518a9181c62aa2323c31b05e118f6178862f859618b618082b28c57007405c80ae8c470a8c554461b871e2c0a2f5c9710bd6215230ac3230585181605c807c8bfb184c1e845eb81262b922a9c0db0aa515f628a857c861f0eb418745dd8a2a17722efc5171581164e10f8a90896b145c25a44b38a2e)) (q (ReplayFast.packedGroup 6 0x28ae31d85e08a7b17b429e8ac293bb0d6448cc59f0559245652b8572917318342fa488786d20ad2435c37d059120761be82c6901f17c42fb83e8901b0c84404ca7105e11fd62f982311466053a3f9c3fd003e0c5417d47ed80460a94002461b82de03fa2f3c2cf158a0afa2e7c3fd05f5162610e84c08a0b068c22144e5830a10c60c3819f02150f9621c8895081905660bc8408823b045408e83e502b110be16583f6881317cc51985bb16222e921f2c12711ea05ac51543d585020b6610d820482b304541e9853f02b20b645c8831b06420b5c5b7898485b3056408a8ba913020b5e0b98b2082b320242f98b110b7628cc08a8ba902b2052c272832105ae2c844be42d797520a8c035811501c616220acc3d30b6217cc5d385bb175204540b58173113a056418d806b101905660ac897d03a70dc416141598546179a08ecba9023a074c16b830917220c840ac840905b105665c88321063617c431083d30a7e17cc5d3816b05b218d40ac8b6b11850f3e034899885b31fb44f842d783a62ea408e85f10bee17cc58885fb146604544f0881f103a10e416b843308120c6c19082d913b612bc28283e285af207440f83d30b6205ac16b89db06422de41c5c12502110b5e0b585f10c4217cc2dd810d021207ac08783d507160bc20e9cba9023a0f4c29f85f3174e16ec51982d703a60c245c882f306360f3c204814f014a24aa0e9c5f10bee17cc5d38b110bf628cc4f0881f103a260445e843902e610cc204814b06420c0416c8151095e006c0e942d7975204741e9853f0be62e9c56082d706122e4418d8321079e10244f842d78be62c444f0898105ae10e40b98a3e879f05ac0b988a3131a18d45b042d78be217dc2f98ba7162217ec51989e1103e20744c088bd087205cc010840902960c0416c8151095e074e01d83e500c60464437415987aa054e0b58b54823b2ea40e9811d0be62e9c2dd815302b20bc41798321072e221c5b388b902d610220acc3d30b6217cc2dd815906120b5a0acc58d1229054e03681530be62e9c58885bb022a038c151815909ca0c6c164836d00d60f3c2048a3d11150f3e18489190fe61fd421841598be218842f985bb02d60424086810f03d60f541788405061217cc58885bb05ea10bc1cb851312321fcc1c541538be616ec2fd8a330296186c184815302b20b5e1908b6882b30bd41cb890282a717cc2fd85bb1466052c30d83090be217dc58883cf06da0b24163831b05960bd45d58397123104765d481d300da17cc58885bb15820b5c08e84e506422ee41848994823b2b0416b815902a617c42fb83d30b6217cc2dd811502d605dc08e82f1064226542f98ba7173a22a208ec109021e049408e858d86e223ea16bc09b0b19047618484051036277440c886b0b9e0b5c08e458d8be62e9c2fd85bb1466052c0a683cf02d6186c114837106122e620e9c5f1144a045407384c50b1a01b458181730206074c03584091215074e2f98a3302e6052c5888309080a203c0e9458d80da2ea45db858c977310244d44bb782e62c8408a458d9582163419089728b1b0f4c2d88b910b1a25f2560cac10229179e2f382f0976b0c8417840d181a205fc02d4bb382e615825d4cba90be62e9c08a82a101c6001400e801b176322145d7c06b11592ea608a82a101c62ea40024bad8c76165a5d5c43907c6122c2174ba98be601a45d3801d003601b44444ba7962216ec519832502f22e96272814a974705c45904ba187e2120a5cfc1f102012e6e12a8238972f09740ce829e8fdb0f4c29f87ed13c12e4e25683e894ff038c53f4a418296054452080f496432c84515c0f502a228aa5c7c5f307a616ec2d88b3e90130c24404491597220bd41cb8914971b01b44544b89812601ea5bccb9110de0b4c15f4a8395060e725b8c06911592dae02c887096c3016442b4a4f8126005245cc3d30a7e2d9c48a8b910636016431a883e910f221c45c8397149d2d7e03688a696bb0dc41604a2d80d2245a47ac127021118d616a8634907705445b0480d943e23d22f3c0e3061228f444e44e389c616fa272c2f1080a10ca1c5c3090be217dc15c84390b9e0f941c584e487ab0c6c21682c906da127208ac3d5022a179c406895e8c23148c308480d86422e444ad880b8be60f4c2dd85b10c7918b60728ad88bcf0f5408a83d30a7e20ec2f885f70be62c442dd83d5022a0ae4405880d054e179c316896708721024219831b058a139416584af07c5179e15385f10c4217dc2f985bb07aa04542f389470572202c406816b0212043408781eb145a0db424d849d085a0bc43168967095e1392516cb97058e259c16585ce8bcf0f5408a83d30a7e179c41dc95b0fdb2dc45c845e787aa04540b98a2d029617c42fb85f30b7618b44b3840916d60c0408c864310a10f562f985bb02ae17ec519814b0c360c240b981150bce0f544c045e78be616ec0ab8a33029605e40b9814d022a1fb42f382291146261419082f512ee0e3c1168ab711f11fb62f985bb02ae17ec519814b0c360c2418081730bde297408a83d51076190c3f64b5b85c20ad2572c30915c92d4e2738b4f877a138259acb3500712d0e034894e8c5b0b6c31682c4967f0c8c31e451f8a3e156231ec63d057d2cd613181688147028c0284b2d80d223a2572cb9111330f4c18d853f169d191e1658646912b) (q (ReplayFast.packedGroup 6 0x8641024ce5886e10ca671c461151d338627b848499bf07c45304cdd821e040266dc12701e933660878c3a99af0e541178a7499ab0b7c4204cd38ba60dd24c5c3971315264622b845d132124fe49f8455197933460b98cb69897073c6254ccf878e12822acc1c90ab1333625b8c2f07f2332e0d6844286bb0d741ad859c893b17d4306849c998f117c663452b8a56193a664c3ff1529331e25b84828c37079c30d8a7e998b0c6c435461b81ee0544087861a948305cc5204cc3896e12825fec45712d90e2e5fe838b024a2de408580f7033a0a0460e829e998308bc48048f591ea049c604c0f7181203d2459c8b7089a22ca65fc32505e132961ff8ca4997b24c422989329977271422589c29973114c4894c7588aa26ea0fbc1f718e92efe1928bbe996732cc5a44cb782ae052a65ac157112132ce184864686ef0ddc19782c88c8f14fc5288647055532c60b88b98995f0c9452c4cad874a0bf2655c459136132a622a811c994f0c945794ca58742329253cc11302e629e25dfcbbf154d288e1168a22994b0cac17f4ca385020602524c157192d18561918a490c2917362e68364994316fc5da4a7994f22e6230cc203169915ae65085ee823f047c2b5861895132a2415f4ca194862bda50ec45108b6287264fc3a505fd15662758558993b26fc22d8a129693055c5a44c9b89560fa24e5c45d089e272a64cc05d009d325e116814c992b0b3c429495192a204644a04c5b8236316a649c45d08aa2682648c2d1057d323e22d88d492a7113c22e8952991b113c22e88b29917068414f4405859e297452185e501d62bdc20283e6974b0b2c5d24c8985960db41634c87817201e2642c1a9035e00ea641c067006d310e12e816884bf07a412f80788b3f167c6214c6d859e31b2640c20317a131fe08d80ed001614bc2ad4c7d983a07a263dc32114b11566077840f0bf6156251cc5ef14ba28e25a8c55d02d62d440764c7986120dba63bc3c105fd2fde0fb8bf7021531d6096810a98e70c845634c718406042a637c16702be0a7a636c2d1106531ae098801898d305cc5cc4c678462288a632c2d1055925c64b888968133026400c4c219842228a631c5a905813186046800a98bf01b44584c5d85be0b1a62dc0ed08da0fa262cc11318af073c0764c5582a22f121a3c3d30a7e0d1c1564c53861228c2628c3011789222e035888a989f0b3c48c4c4d91560c244584c4b845e29aa58cc22f029929ae0ab8a6b163131260358884988f01b44594c2180da226a60ac1a30301126e225849a8bfb14642fe449788a6125a239c44b08e52f8e10c8c148b9f0c442e7425184a22f8a0a1c3b7184105060a1829d028117761db85dc956308945584c45844e130a247c48f07d1310e16a82ac98830a8c07283de893b114c24e4c3f8406043261ec26109fd30ee0b280f4918b231419088ca820b067c140810503012a7e082818280bf149c02f44f5876e13d22fec3410bfa17b22cbc597153e075a24dc4ad09352e1e1808a3089b313645c34c3982d628d261bc61108691276283849c986b0ff400f831505f930ce22b85f2986304dc07a4c2f896e0fca616c4b707e92bfe1928afe8bc7178c292c5d506e5023e292808e972b0b3c5ca4c2b82f210ca614c46307f613a2273c3fb08c213dc2734c2785ba0b1a2e7c5cf184b0eec17e4b6782222d9c4484a7994f203aa611c4b70901150e2a180b49843094c2784c1f8436042a60ec21f042e042a607c2d5095a0ab460783e89837059407c4c1982fe08e260bc2df0589305610b80f694bf0c9c52f4c1385420a8c1714c1186060c1c2f1416385420a9427b831882bb058c0ae829e82b7056c0b0829e95db09845764c0f8a7e17fa606c2eb0589302e0fe810c9813042c1408217172d2efe5df860e980f0bac1634c039806301619283271349300e45483211155291652282ae980303e410f80f4826b04d407b4bfd824a2ff25ffc9a905a2266a5fec0f504ba03da5fdc37d01112fe626184a297ef088c0424bf5826204225f9c32505e92fc6101895497df049c1fc4beb97d6111419881af17db0f2402a4beb834611125f4c5b10bfd2f9e222841e97cb0c24178448f944a16ac160848f02012a661128a9897c70edc20380b50a8e13ca2e7c3110b9d106e132841b0a0102fe05f807697c30c5c1594bdf807a00e40d38066847f04bc0fc810a847b08f4149823e96372c6c15f4189831210d228fc51f01dd2b5656a82ac96db0494085440d8872103224dc5f70c420fa45b6849a97bb0e542904bdb823203fa5ecc231029d2f5e18484e297ab060c50f4bd3845e28d25e8c15716992f3e22983d2963f08bc22d8b1e979b0e6c1188a74979729442ad4bc98a3603b25e3cb0908a606225e2c01d178702e401e4bc182ae2af244ac895081d2efe29a8050977b14d42ad4bbb829e12c40284bb980e6021a404c32310112ede18088089757182421945438a862ea62a480c4892f141c24b4ba586360b125cec22f029d29ce53982f09733044c07f4b79824a03d25b7c44b07a52dae1af891896d3044c0758b6794f203fa5b0c5670c01138e27182f096ab0b3c51b4b4b895a125a55ccab905552c8e2d882be8aeb15d40a74b2188962c8a581c17b01fd2b16227835f06ad2b0e37b84270de12b060b980fe94e3038c1ef4a3f969605322bec2110af9) (ReplayFast.packedGroup 6 0x178c48f82a707c20c1c2848931103a0df443583c905d51426036806908ae30cc2998b110a12222468280e511f22c260f88b008a130c940bc8caf161210d402885090aa50bae43f82ea8937188403680691642126c0f888f88bc701b403482cf0bc624c422b8dc88bc71224167806d00d2377449687f90fee374418083071bc2178c22d81c5037a1144499892f153605440b2851f11d1178e16782ad0be22e542d5837f0bc537862d085ab1bbf0c8415f4ddd80d201b41848ddd08ae24c41828dd1123d0c1640e830510d53776034806d1b9a2b9448f4cdd83d633726edcc0b03fa0a1c0424cd5822604446ed8cd51255376e0878111170a21022f1c2c1057e0aac19985e2836b06d40764dd98126375a6eac1111ba9375e171801884bf097c03d4dd583e216962d280ec9ba70a6c14e81e89ba30c842f34dcf86462e426e6c3090ad5202618488089b970c944614dc9864228da6e3c37d0406022462284a49b8b03040564dc3860232b26e0c95f039e27d26dfcad3192136f60bc8a349793046c5e44a39839e28e26ddc06d12b536e6228851a98c714b42f8440585aa046c2028c629b6f0c9c2f34db5835a086414f41f5841203f40fa411f823e17b26d9c3b704a602d26d8c273019136be149829b030d36b6150836b00f936ae22c845d122536a61e483c1010d369e227845d10c913d612984f4945703741db8a2b0bb90fbe0d683ef0889172e1c282a90b95369623b84c29b47099c03b4da1882a110a6cec2991b39367e1a185e284c7006c5978263007112fe11384be8c7f0aec1ba41918a3206422e6c4f10b9a18fa6cec29b04c2099407c813c9b3705e44514d9984aa09ec14f4bdd88b22f726aec4591ab9365e036806b120d302660481089b2b01b4035890e9b270c840b98a749b2311545698b5c82df05bc0814d8f843a089c6c049798dd61d24214874e90b30a7414a81829093215442c81cf109125464a88111023625e26c6c1131095325642d82cf10b9213e4278c951099362e1e184de9b132ffc42d885d059e218a5ffcbff1b0f0b4c16a89949b0b1abc07486c89b0719bc33e82bb0ce936060448d7f878a0212295c0c50a56142a598c51903322cc2271c15709c50b66045808704f20b62693c001047a09ec6934d7d81ca06126bdc55f144a29746bcc0ed037a17c21eac0e5010e0f540454d7787e205022a0c54101dd35d64a7806b11c535ce07189ef01c6255c11688f0896b000407182570969177e1cd82310e3512d601c81a702d111ae184844f1461084610885df08d612d26b8c26501c6105c0d481689adf05cc3644d6d81ca06740c14d6b85be20722a3c5470285347e00082551a3d35a60d784429acf032c0554d6582e61b926b1c0111549358637a877508561d2a013c093004e004a6afc0cb010d349e056825904752b3e1928d2705e921fe0498086825b04a4096829e90a721fc42981cf10c504de15180e3186204dc5678cbd85be005a49fc93f08b232f26aec39514b1356e499822f121135660b88bba8e5301b448147278e4e1ca41ef4d5784aa0a7a6aac09318d5354e1fd8d0c9aa30e541794d4f830e04326a6ca511769352e0a88a9a9a930c8c5914d4788a217c26a2c11101d91ea61ac8ac68f431e843d480490f2534e669c8a7a9a870c441594d41864e0afa69fc3fb15cd29c62318a708aeb114c2ba4d3d82f22f1a69dc32502f22c225bbcb771a73289c5304a7187f629c248ac915029534de0b88b6895af01e40e4835915ad34d605682389a6703945514d3182e60c842714d2f844a06940a24d2d9a520434143829e9a570b3c5644d298216067c0864ce787f62d4a645c12902fa04225a7c27b181527be118822f11c524765a7891d13de27aa5a7cb4f13f20e6c48f4b4f872e0e544934acb854a2b2a55fc2cb00311a461408c8a83b318fc2bf81d88d1f1a3c34880048b0306840c3452984b208e225acabf096911b61418ce68417044c16785e7057e2b1c2d485b30b560eb452e85e50ace03b41f481010496082c1c3846d036a075c2c0852906ca2ab61a685f09327085c556498b89ee0fec4b2cb4f09cd2406297853f00160ab4046835900f5239e48088f111d20e54473490192ca0e6c1cc896291ef23dc4c988f90736261a47bc90107320e5447b490193162402693c5b90c122c222c7c6130b1d193e1218d268b0f161c3274d27841a2cc2692c28103460a7a691c3c705fd348610b821d0901347e11e8d1d847609f40564d1b8002346605c80ac9a2f0f0c27440af81560efc0574d158de21b2420186f49a2703940024b0182e62c02688c1e701ed343e05c8c828bfb03842fe4d0d81ca2a52685c0e515cd33261528cc89697112c5a540b78a2a02da50ec45d1439173e1fe85ce995b00946564c9f804a327a684c0b90155341e028838f045203040584d05854628f2681c46107f63102680c257047133fe27b84de95570a9407283ff155533f6098810a999b0b7c6664ce581ca1fb2611c45f184510be672842e953713dc54d4cfb82d6041a67cc4f7083d10be2d58a25057e10bc07f4cad87fe32b264fc3ff193d33de07b80f90246056a67ac1ff02fe0432679c45f096e11fa4f7c39913dd33c627b841c99df059453f4ced99da0fec1fe89bc99db274c1ff89b699d70e5c17a4ce98356019a2bac5070ae910be087842e99cf)))) (q (q (ReplayFast.packedGroup 6 0x105420b87270d9a03a44a487ff03aa253c4a6880106b615fc60840fd8d62068c0d786e9002e03f442a421d88220a8c15082e30e2608742c484c309fa06a40d186cd02921ba227ec21d09f911e61108479098521361308b1a882321342084943882a0c6227ec20109f921360008445109a110237fc70b0dfe10b437146d19b0a03a4370842d0da1213620a8c8489fb111c27e829e8b970cd4289830e8b87170c42782d505a225822e1c84d12ba04644a141ad835a11121e8c22709810eb619d83ad0b950c3e1d6838507a2170c1874bbd9b762522208c445053a1044261447589ee1102208c47507be10442204b21853a1112209c4130a012c6e110847903d1151e13b850a8383151c6d941b7836e070428f4b0d87862b3217cc3ff05f12c262dc85ab11f52c162308ce095ef0eec1df805a95bf11642f74acd88c20fec67f4a8983ce29fc6888d2f0905129625283c309452a1605c807694370f4c1938b0c93270de461348b999ea34a414f489982fe302a407c279050602aa321cd99050e02aa312c83100da20a20acc32302b1187e5828bf2805304c4014461d818215c205ec29f16ca02f22d9c58b04650a460c9824b052111be00f8ca4849b09544c941d988de076412645af98ba0f0460b455785460f7a014c2a105c2166400b80291a25142618b859888e70c8c15f4407854a2b32195cafd064e2c6a15ac44b101d06d610b8205052607a20a9c1f10c49051622b8451143504061118144812b044c2f885ef144a29740da8100805b363c0fd84a4804701a40368023122e0a841f0832b01c6025415a8add161200b403c8a7f01ea0234049892f021e2104174845106f2101a04ac09500d201b4011891706560a8456f409588e60254034806d0046245c420891f05a60da44978451003e054a239c06d00d202544208023122e0da4497845106562a141bc82c90792021c0468406812b0cac071806900da008c48b82a1000a025448f861f0c850256034806d0656038c0118917054200141b4892f08a2025415c84730aae222419382cb05722a2415f80c10b5e21fc30685088aaf036443f88b90a1111ce034806d0656038c01189170542001404982b300520052195c09500d201b4011891711d211cc1958887125e11440e78bc91082024c2ab887f0032005444480c1021e01740768bbd00950cae239806d00d223a4195891f012a0f8416582e910fe030406c8889064e2a22239c06d00d223a4195891f012a008c48b82a106da11cc16582c10b5e16cc3068567173223e407280050a130db41f0837b05d224c40498d7f03d62c84497836915ba00ac03c447386da01b4034832b123e008c48b8887056a24bc1ac81cf06f60f1449884730c3a16ac31082c116420b4c0f588410877024c042432b86f20b241bc832a880f17c429682c70596002a195c31b00d201b404a832f06560f24444892910fe021c0458841011a101c4988457178e30cc6578a5b0a662c441d58051086a09dc2a9440782360254034806d103a080c16588f918fe06f42b0409580d201b4011891702d6101c48f843b05662b7432182cb06b20da4420892f06f2025447481cf0a1231fc498808d10d60f24043409580d201b40118917080e247c21d8add06f202540398898812b01a40368023122e101c48f843b06f2190c0b583e101ee03e40d28af7126221ac61f83c9028a02540434af780d201b40118917080e247c21d864310822a1456e8369125e114415982cb101f12b4407443b80d201b40118917080e247c21d82b115c30b141e082c68c3f024c0148ae08a1301a403681cf08e6187c2ae80ed021e335408488f8887701a40368023122e101c48f82b508760b2c4208509125e114457b8379161223a40e78c7f011a022403d821704bd2c26150802b15bd2bde03e80790392023463f88e9150a318c0054a85821e046460488f88a1301b40348023122e101c48f843b10820ad4165850900fa01e40e481e7011a31fc474450980d201b4203891f006a29fc1bc88e90a1201bc44cc08707920b22284c06d00d2008c48b8407123e10ec420811b056a0b2c03d808d001614b4284440780d201b40bc8889080e24a46728898880f05ac034806d02f222242038457126230fc44cc17311f1101e2038dc88aaf036443f440780d201b4011891705960b4c4438841125e024c22880d9010a21fc0f5836d06f62cdc49842a78be216ac6a041539b9224a2011c06d00d2054c48f82a700460ffc1fe8933125a116c6ad849b16aa17cc2b58abd085a2a1420384d4804701b40348153123e0b3c15382a500460c6c15f85a90b6629742b3855711f22c2447485e3803e2b7a2abc06d00d2054c48f802306360b3c15f85b10aae0a9c1528d0d1262115c1e940238aae01b40348153123e0a9c15285e315ee16842d38a43144a157444c888900462b7c4748b0911f234344988b9588ae17ba584ca4b022606d244cc06d00d2054c48f8db70bc70a9c180801f05f5155e036806902a6247c153893308b62d5418d83270ad62224180802305f514262ab8d7882a70a9c19581528937116c5e9415380d201b4153886b1262115c2f8830511f20b24162836d0596126c49785091266356c24e8153146914261ff846118810c1622b8b08854f01a403689290bc6247c15383051262115c175c89914b50a9e034806d1252) (q (ReplayFast.packedGroup 6 0x330c17142518802100c3bc83eb088d04ae1c082bb066a334c2cd40f787ba12a44b78d8f07b2138413c84df0912131407b828f053608e404d80a9066e04ac18f86e10d0a09443bf43378d2e1d0c18fc2770a550a3e1ec896f1b1e0f7427084df095209e407b842301ca060c22183bb03eb25e40c8cac3085a10ac3bc412b8d121aa4128866881ef34040548c6f096903ce5328a4a810b00041ec8c25066100ce23084f7160a11fc110812b04ba00cc0d4829f0c2209fc56683bb00662c1409581a908c213dc23f822101ee097414f8611049a09f40c8808504fe0fec0798419080211941ef802f075a037405b87590e661d2c39f85cb0efd0646095846109ee11fc01981a907d61112079c28904f61382042cb05025600cc20c80f3000200e4037808481e7118407b8a8e806711841fd80f707be13dc1fd841d08c211fc07980f7051e2c14095831f03ea0f84110840108ca17345a981910066358426283850c82184c19b86570bda1d2219bc4c5070a1904309803507a2066419b43d18cfe1d8432d875701ba0ce42774337866e10f21c2c38509ea00d433c431f87c213dc1fd841d0442100423084650b260f7c01980350a2213840c883d1016e19ac3288675063e19fa1e8c74b0eea197437a831f808e14f2147c3bb04130f1c56641f58b9a03cc1f080f708c213dc1fd840108ca13141ef86b50d761b1435b86c1066e13bc1c2828f0c82184c21e41d584f208120c8c27b172d03ce27b8b0508c211fc11084c1160a118427b847f044204ac07b83fb1a1610741e880f304ba0a7c28784e1006a2b341dd827d1b32093413484890802119426283b90ba2064410481d506fe170c06e83b103ea0c7c3ce87c70fc2012428c83370a750c7e289850b0c9619342ea85510bd20dd418f833701921e620fac7cd0fb21eec285858703e907561bf83850c7219142a485830ba6142c2c285dd01b603240ea837503ea0c7c3de45dd8a2a1e0c3cd85e10f29161628a87cf0f1617843e9420984ba088414f826908ca08241c286390c8a152428587d70f2e1f1402480c884131f0c3ef842d0fa9064612e8221053e09a42fe82090bba142c3c787c10fba1f6c12981f50b0a03740c845dd8c92192c31d858503ea1e1c2ee87be8bfb1f443db842d0f9517462e885fd0a161924326863b0aa20e143d187930f4236c22fec7af0f6a1eac3d9878506fe14542f0c337145517463d6879f085a1e9a277c37f03a90f460af812a875b1a14335842d0ce90e161d784ee83ab14541d785e081ef118427b82a30542075417180f719cd0d9e0d4844481ef04ac2e880f704fa340207bc1d508c213dc582847f0256174412e840108ca131411c8a8d04fe03dc01a80790b9a12a41e840f7870a036c042806f01ee0d9c3ad87810e82144c1d64367816e19ec1b3867283ab118427b8b0508fe0884095825d08ca075420c81a907d60a7c308827f04fa09345668571077217f21c2c69f0d561a6434a8367870a0aa41b345e18bc218ec27745fd8d461cec3b287510e5e036c2fe461188c2262a2fec515075906b607083810359075627b846108fe04ac582822118de118427b847f07f6107458282210256173401a83e10802119414b803303aa14441dd84e104f6184405b875b0eee1d9432f837f076217f2308c6810cda10ac33b45d188c213dc23f8b05044204ac12e83fb0ba210743088c6f000609fc1458035015518461fd84f708c2138411b8c6e8ba30fec27b846103522d9414f851109c117361dc8b0c8a73000c02d8057034236620eacacd09ce14446ab412b87f613dc20f846108fe2c140ea8acd0a720fac09583bf0b130ee4045453983aa2b341fd84f7083e118458283a309c209542c44367875e0d9c29c84ee8b871e343c8842d0f11075627b846108fe2c141de83fb09ee107c11084e704aa09fc14f843f03a916262228297047115fe1d785cc82570fec27b846102560e8c1de84e104aa2a32095c221159a139c142850d049a1624102843f02560fda27eccf315d230ba26dc8e1179d11d640e820318e20fc423a41f983fe07e414f40a3864a028c5f944d989b61362253c19f05022a7a23cc0b9154111d6435837d078e129a20bcb03144e2bf2208c2db15c10d9615f8ac70b562ab21adc17915fa1844553420f8c9617541ba408f841e0d9404785d0835b0cfc2f040f78ce202dc39a40a781ee096c20882a108f215fc0d6807b07a20dec03e823d014e022c100823a835b11d42e140f7835a104415182a105c603dc00b80fd835e111207bc5c308ca104415282a1128615fc27e81ad082e03dc23c80f9054603f435886b306b6213a359c2a10d6601b443746b385420a8c08d82d30d721acc40c881b07591ac603689e08b871044150857f08f2311403d457f88ee0daa27ec1ad01ee104415182a105c611e420b80f909fa15fc22281a3035e042400b85c2882f06a420b84468aff13f42bf80e90e060aa437e457f8daa0aa436744fd8d720aa4359435b85420a8c16982d512b1087600180ae83ab143459084c081fb0a841518d8881ef104415182a105c611e438986fb043a1c3c0d980fd188a2ac46eb80f70d62042c4a888531b1a212207ec41105460a8417184790df61c4c10e870f0366090c23b872d035a119415182a105c61bec387820707b60f5c15280f70d62042c4a880fd088e) (ReplayFast.packedGroup 6 0x6d4107887f027a0764289848b0e421bcc361822d0371076606d87250dee1df4363822d0a2e06e60c78ba90c9d0666042804301ca03dc0cc837107aa022c043821b016a08141498297037221fc0ec420f8e16122c38441d981ca25dc071894f027a21840ec81110d8d076624581730de50756370848b0dbd06e61ec83dd09c20dc407280e3097e13dc4e08169129e25dc0ab8d6e833303dc042804307ba03941ec80e307aa022c043821b016a081427084e905260a5c061894b03321bdc24586f3097e13dc4d5816902ae1b220ccc0e502e625ca07bc76700860f741ec83d50116021c377821b016a138438c81490dae35c4214876081bb03940b9889a810b022c021808501ca25ec03984c507aa021c10d80b501ba027c6b240dd81ca021c10d820504d202d40008911063e031405587250a9601bc2c5870b048608ca042c043010a01cc02184c5000201a40368931063e02ac3928087037201bc38540c387760b22039c04307ba0f64039808509d102d607281d4810b039416c40738d5a010c1ea868b077610b434d404387ba1224254804300e6021435080b50d3a0eec1bf83dd07b2131427486a504b609e411c83a90686026c1ce85250bb502d6039804307ba12a400083d9077613a412d8279047202b40388086810b01cc1dd848907ba12a44b78d8f008601cc0428281010e0374061800107b21314274825b0472026c056831f0169037614083dd07b213141dd84e904b608e43488d2501360c7c3bc83410cc1030e1ee84a912de363c042828101b6010c24483d9098a030c274825b0472349404d831f0ece1dcc3bc837f075214646cf40c3877601ca042c07300860f741ec808504b60662042c073008625bc6c783dd0952122400084c5010a030c26e827904720a7c04d80ad010e037418f87730dee1b1c13a81ab018a01542a583310bb20bb41cf83a90169030e03983dd07b20662042c96f008601cc071884d1b1e0f74254848900020f6426280dd010a010402a80f71986029c0618199877613a207bc073000203744b78043010a015402080e3109a363c1ee84a909121314281819901ee030e06d827904720a7c04d81a7063e030c38586f70ef21b842a8820d04ea14641484199835e0a7c13c80f7877630a206ec07307ba12a4244800107b2131415c83bb09d209e411c809b015a021c18f87670dee09d4062854d0baa0dd41bf80b580e21d72042c96f008601cc05a8331010a036c03980e312de010c42683dd0952122400083d9098a0bdc27482790472026c056831f0e161bdc3bc820d04ea14640628551052200d437040b5814e12dc1f58503058e1054042407381c625bc021884d1b1e0f74254848900020f64262807309d2096c13c8239013603dc02d80b50dfe036c18f874f0dee09d402480c50aa20374363820d03ea35c437086d10fce0a4206ec27901b903de07280010d22015c0c240b58d361ab4216868a80e70f74254820100e502ce37186af03b206640c986f11ae21b22039c04309ba038c4b7884d1b1e0f74254848901ca131403980b301b602d407b851304ee151c32686450aa203240208185075a1bfc133829f0316076421687170c9e1ad20ecc6e50c9e1aba07bc7250e161a14363826d0486099c10680f71ae234940a1c6e1020b052437b40f78e9e036c07287791662152406480410092061437b40b58166010c4b78d8f07ba12a426280f70d0a099c05a829e81ef0f74254848904ee151c32685510192010408283ad04ce03766da81f48167038c4b78043109a363c1ee84a909120004262868f0d5a19a434d868d04de099c285829f0c8a02cc34380b59b6a067c0fa40b38316144c137864f01c2109c32981af0d4d027607280e31aed01ce4b7808700861374071884d0912000426280b301ba03dc0a18513016a0274347826f0a161914039807c813b122407284c504ee151c04e864d0e2e154421680c90dca01040c240739b1e11dc6d2807315320fac34686870d4e066432740b5898a122407b82c900020c7c347824704de142c324854510fe02d41da83b10d2e0b9434e414380861374356872504da091c04e8143079a150a0a1c4dd0e4a027413684c5048e1d9c062854b0b1608cc2a685d5091204ae036837281ef03dc3b386ad0e4a1d3c39b826d013a0aec1c080c506ea17542a640f7828603dc388812b0d25050e35087190257027418f40f780020e0407b868f0d3609bc15d820f0a1503de1c0831f0a8e027432587170baa18fa021c96f07ba12a424483d9098a138426f827901ee0eec16481d90152090409580430e661d8c354874b07020aec1078546825719a433e8d830cde151c1c0820e815302a4294404392de0f641ee84e109be12a413c8d8f010e03dc1dd82c9016609041db825301ba07642898489098a04ac18f82770a8e1924326863b0aa2050c27980c908ca130c04d82391a020a6c020840101ca038c65184431a2a0fdc2168043027a003432b412b8d421a6c095869284830eec6c783dd07460e8411c8d010536095412084c305c60ac4242424181ca00041ec83eb083e060c18c805b05622d6c64141d987b20f7426f896f0952363c2708279010e03dc1dd82c909121d9c356877f0e9e036c28a83a30472340414d824104aa0964370870b0d0a0edc09587371ac61b1c10680e904a207643ae82b106d6))) (q (ReplayFast.packedGroup 6 0x341d384b101ca0444270caeb12ed137e07280e30282254435e4415891e0e6c3a3800d047a1c6c20a84e90e0a1384132c00d01ca13fc1328d9d09bd13a6006823d0e3630f4270c77109920f0c3b94415801a08f438d848f06d2221c56e83c30ee613243b8841b0db2120c38281e50a021054213876889070f740e480e90906027435e44df8db203a435e44dd801a35ca261c48f001a08f441e885f09830e9c2ef44b5891e12d425f839b0e8e12fc006823d091e0e6c38d8993064210a21cdc3950736242225fc48f001a08f4483823105221c6a25ac00d074d12c6247800d047a038c47185df1299123e006848f138d127e045849d85020212247c06b1225122e1698a7d17b51216242822f045a24ea242c9d30462243202fca9700bd11de65b8a6916ad111e42b887502262142220c37d011510f60bc817311410fce21c83f2885b106c280826101f110ae46a84ed11a110a6214822d046226c2214c905045e249a20bc157082d0fce5ed8b6107e510961658be088330c045ee440396122ed2178cc2b048b10dc54b40c582e205bc5308d39150e09142b2826d14a20bd417883ab018a154c2a5806d0b650a3e22e828e87e704641f343df905205c442a43d180d60f3603688e2876b0ed41dbc99900d6240a1dac06d14590ec60728b3a82470484091829e83c704840918cf703c60a7a131c06304c50eb615a8c89035d0ea6663855919e50e8623084f909010e7e0ab8a3e8723179452e82d50236316c6074389822605c42b04385863605ac50f4375859620721b9ca3b06122d121b2c327163a2be21adc2d1164d0cfe010805a867323744fd832314150cde22985f8825b04b4084431f803a342217bc36900f50b961ff8b3885b3046456042c78962013a111c223183d0a4614889c7073626ca148c397073226f2147c44f08b2275a144c295028d0a160878b7484fb07dc14f4275872e32ba135c32506b5099e5198af884a70fe466583f2834305e40d04251861228ec1558359059613f2124c1cf03a9091e1be886b079221fa120c17b194d083e16981190bee123a053c3eb014d08160be81f9117107d6101808a83ab046c07641d1852e190a0d7c44b166d06661678364811f0e240474195864a187a0c7cd871929017e02f80f8819309dc064418b854a178a0a2c45f1985050e22e814481ef114c24e40c7896e117c23f8261198d02ce5f0831702ca30ec60d83ef152e017a040c1a51669003e0078ce880bf03d456e82b315da0fbc212404982ae156c2b980eb01de05340a5820d031e073c0e8826b0b2901161848157148e28ec1c885a30b4e28cc2fd855d029a052c20780eb01de09ac0c7824909e208345d6400d810206640068a9b0092065402f804101ee083c0598d69008902ce07281f4801b01240ca805f0082031c04080f7001a039400083d9077231dc1e18143041e2b344a1844101662bbc0fa804481672d6c170847707f101260ca805f0082003407283c30091017e00683c101ee0034000805f0786083c059805b015309ec042405f83aa020407b800d07720f0c10780a9159a1414221868b0dd61bdc14b818b035e09dc11c865501360ce402f41f584f630520eac195001a0ee41e1820f01520204566816b033207d42218297035e11e411c40c7818e020400683c107720f0c5668ccb03e9031e072819f018e060a0dac457022902a60a1825b041d020600681d5036a0f0c0408295043602a404082950532066400082050482083c5e18238848303dc006800100620ee469a820e840b020414c8503053a039414a8183001a0f0c1028415078207d2102c001033200ea040c00d03aa0f0c0728081052e0dec102408183aa020414f8279041d02060ea81b5001a02046d181d50526003404081b5015302a403b41b5801a0f7407283d901c6374c10b81b5049a07a424f826109c1075600683c101ee075404280c784f6083a02fc0c700be153a0eac1d5041f00341ee83d90772345a0eac1d501ee066400683c303ea000402d803b15de07660498d8083ab00341e1814303ea096c20a8502833306640ea8063001a0f041e181431afa35c40fa41d583aa00341ee83d91ada09ec14483b909d107560cc81a700ce03dc00681b980020f0402d41a182e622720ccc00d0782050c6b880f701ca000402b818503ea0f0c0064195878200320b4cb7703862292054c3dd07b2137c05484e0828700341ee83d90772362a022c04502f21baa09ec35f1a5504160db88a4801b003407bc3dd07b20efc1e580f709be09f412d80cf047103de1ee83d9077e0f2c27440dd82ae0c2469840b381ca01260c281f4808f000401b402d87ba00b2022c0450d16011c32940458092011432a400d801a022a042c0e50002060c0c281a100ad00365c0800d050a0394286820480e705e406e400d801a03da030c6f709161bca021c72509161c82006c199010a01cc02183dd01ca0f6407183d50116021c10d80b5040a13841348293052e04f427b8169020a050c030884d001a1be2030c14303920034372842908861c7a006c51301b608b4062854f0a92149c0dc80b30d922a946b1800d000e1b9c32a8195067e01820dcc1490852110c36e414382861c92082c1d50372122c082872483731c840a486f2827b0394021808b010e086c102829704d202d41ea8199010a01cc06d80e3097e) (q (ReplayFast.packedGroup 6 0x6d447142cd91f20a8c0a288e9125e112c2f78a5d059a073c531892a859b0004225890b0712098651e8884820b098408282b180da2442082c10504c21ca422a85ef148601b44878279964e0b2c570427780da23ca130c931020a036c13b892d04c2045213bc00105462a3c47c84490be224245128cdf1a0a2222130c4570896243a082c2a3098a036c2328145020a09343fd87fd11de23fc48d893902ae011418488a514ce0d24540424d88aa04540f6c06d12190416151814501b6041448b8c170636036c0f688ef11fe24e40ab817317ad07b660b831b03da24b408a8be508ae16e42df8a250a4623cc000817314c232dc682888083db24b408a8be508ae124c2dc8609063a10d2082c2a3028a24240f688ef11fe24e40ab8173020a05ba0f6c457022a211447e88ed03b7044406941b982222c2a0d7c359006506ae43583c908810646044810f18c105160008ce28057079c443801105ed001600082a1000a0da456e802b14ed04f616d881c826b0004150836915ce2b7467980c7082613641bd8144825704ac5ae40e385ba038a095cbe91725039652780e5170903fe1b8813c81c7293c5c280e301cb06ac10c813e81c70de456d40db9b2e24a206cc0010aad034e5328b9e8193043c63840c386b2313a05ac46707d102c65a885f8815f076c09a40a980022a8a053c1090a0a30b204ec20319f9023623184f7096e30bc4c58c2307f210fc1268255043e128c287829e810f0dc40d7408587a614fc594407f879a23a2039c2cf101101c6000840680df000469f4053864205cc245404786920bca021c0650252004a016c001000900364628327064a27b2000c0530126010c0008085063d0006046800100e601fc0168053010a022c0378aaf00f90006039800100a600340388085010e022c046827900ce08ec12b8046810701b4461407f80e6014c02180cf0116086c05a831e80e70ee41e28d1b008500060398043001a000403f83c507720cfc69380b080ff01cc021800100fe034c058833f077a0f5403983dd010612a2046c00d00c101fe039804301a602a419f4053808602e4021800d00ee021c0298d1f01aa01fa043c043000202ba042c0cf008501be021800100de02ac056824d0b1101fe1dc808680e701cc05c804280e7010c00080cf077602b2030c297053608ea029c00d04aa08ea021c09d00e6036403f8043011601cc06c80828087003411e804300fe01cc0458053010a1b92021c3c903d60c6c006823d00fe1c64039804100860004347808d078e1c94064854d0baa029c244832d065e0eec030871b123a05cc58983810255029e0728b82811b003411e82810dca01cc042c32d02e60182041c001093a016a03fc3b907b2000463b8061001a08f41e1872500e6010400083c50d1e03242a8864d0a9e17142a686290a9617041e0807f0dca021414b8717084e1c7c2218401088a0f84140870d0a260a4c13b80db07721c6c02181f103da142c263872309fe3684232871509660ccc17783ab0e420ca4186853b07d60b34388407f80e605ac03f8083037101fe0b58073001a08f4046866300fe06e2046c08d1b0101ce6be80a7018601cc006823d02f21b92061c0a70086003411e80e5111e220c1178d6480e7010c0068072814f01a4021409d80860034116807380da356a030c00d074e010c11e80e511ee1c6c1168cc08087010c0398261008605ac0008af6808709841dc82610776003411e806105fe1c9413080430186027400083d905f61c5c053831305c60fac213871e814f0184006823d0e2e1c6413080c30e220aec482806b134d010e13083bd001a08f4030871904c2027424783dd0942010c4888bd90ade15cc512853f077603944bd80e312aa1c6400083d905f60b2438b8301135e0aec07f8b990e220aac08889cd1342219c1588b5a80c30c3c1a1806104c20efc24f4061801a0c3c1a182c908520bfc24786eb0dee0bf403084c90dea029c0c8434387760982030c30f0dde0bfc24783dd094201841188910861f0ee413042ff877a098217ec6eb0dde0aec373426581d22c2a130c00d047a098438d84dd013a0f6400082fd091e099436c841b0ee21324691877284c3003411e848f013a09841ec800105fa0c0417f80e3061e1c641a3816b078e1c9426684c70e46106c36587f51212238c1a181571462243418b8902868f0c3c247800d047a03943728347073205cc4bb4347861e003411e86e501ca0c760b988f2861f02741ec800105fa123c26e84d109960994691800d0efe106c3704265801a055c61a848484c30f640008c77013b123c006823d074e09842ef800d091e09841cd809d063624246d58a58813b123c006823d013a0e9c130839b04ca1d1c18e85df0fe21fbc4848dab0bea0f4c58b85210b8e16c41368347058109b615d830f06ad0986006826084cb123c006823d07361c6c21483790591027604e848f001a08f448184c1132d0276006809d04c30e9c25f409d896a123c006823d074e0e6c258871b0e8e10543af82c908520c8c18e82bb0e6200341d3875f047a1c6c247809d0e0a09843b884c90ee60f2c352826d04ca2ee43a9426581b614541bf83af0a7509860068aed04c22b7418b8500813b130c00683a7096202743b8826506d22b74241841b0db1027600683a709be0f8427486bd013a1db41c1857c89d3) (ReplayFast.packedGroup 6 0x21403f80db011a04f4072408d81b6118c0eb88e9011a24b4071891e811b16bc420892d022207ca042c08d010a1ca20c6c81d05ca0b2c64d408580fe02340428dab03da036c1e683c706ea0b7456f8a5d14c6044c075824b0be228940368b9916162f743f887ef120a09c40c6820706060d7462741ed811a07b43944375998a35721a6c06d069335741a3c321120907b6046808500fe036c1a381ed078e0e54435881d06360b2c17a85b714862c9c6ca434781b60c3c0f6c3c7072a36ac1e98a510bf2148c17a832103d90c3e22f84b705cb21ac1be8cce85770f4c29f85c9164e296415d8ac48377055c2ae852301de06ec0a6420f804624aa046c085011907b649383471209039649983bd123d023604680dd9266116c484408d9ab628ba042c0dd0e5203741e680db011a021407282dd03da0c24107845d1ba22412107cdcd18a617bc1ac8a5d1486298c31a81c9171220fa0c4c34d05590396042808d01ba0f3406d820f098a119416e811301ca11743f887ef121a0c240228157069203ac5e582f281cb044c2f78a5d01d60e240ab83a911190216046807f01ba0f3407282e504a206240368d95010a242a172c463131608a406d81ef08ba24140a9890a83df00cc1ac830e81cb0a8c03782511b2a0d7c1ba8918811b01fc06e83cd01b602340f780e4837306e46ca40e5841e082c072400180020b921e1c00116750ebe0008aca87530004682439980021fb21c8c00115290dee0008cc886e7000451e436380022a3a1b0c00116790cd60008ab2865b0004311431380022b9a186c00115510bfe0008ad8858b28ec024c53f009107be03f808d01b607bc1074251889e1174487420f9b2a06e40f641ef83de1174486820b82ae040a0f7c5f307a617c42fd853f144a07bc0888ac083df09446668844811b00041fd84630aae036c0f7844f08ba2414046890e83df00041fd84630aae17c408b81db82e60c8406941d986f62b6a0dcc35f08d5037606e8332831324944828db90619054e190817304162da206ec07f01b6037448b892f02a6247c0b9832101a6351c48441538002118c06d82a3151e24b4484845115c9041618480490a7e294451d82ab17ca0bcc1b08363066a2a0a06ec07f01b6245c06e88e882070c241d4835906e62aec27581c918450376081891f011a0374496408d806602341ac82cb18e5040e000846305462a3c4968ccd02e621040ab8cb714d22242072c923121a0c840b980d30ade17c40e2814e81c705cc1908cb70ade034e304842e80ff0cb41668103020a036c03f80d3074e083c0dc83c702a611542f88a2505ba044c1ca862101c60764036890f056a0b2c07240e380da038c41e415388aa0b7408983c70be228940c48153121e0ad416582c48373036c1e381db03de11541e383950bea171c2f88a2502222e7c0dc84111209083e06d83c706d2106456e41d9828220fc42383af10860dc408983d51695039607281d883b710642cc41b988aa0dc426d8b7f06ad06261cc818903e217c4485820f120906261cc81b881a70414081807f03120cfc49589090226034a0c4c33f121207c40dc8b0b1082043c1708b8482570c845144103859a036c189824d01b6041403f81890626040c0ed82dd022e044c6ca84250255076e08280db00fe062418981031326115416e811303b6109415a41db921e076c423410388aa0a840a282ff1326045408142ff88aa0f2c17f431383120cca029c935108a014c49142fb822607ca0c4c2cd020a01fc06d818905f6093217fc11510890bee0368411120a10946c8418981b6062442085af0b32247c18082ff05f624b217fc2e105420514497890903e2073c18985a4831304440c4892d03e705cc5608a27196d06261508145125e24240e78dd4820717c42d5892311f60c840b98103092a06220ebc00105422a3a082c1050e520bfa082c2ff05620bfc13b810505fe075c49f80db078e045c2fa85c7072a0dc46c8835705522f720ebc3c3020a0bfc49f80db03e60f1c19b856715be29740eb83dd058a0b2c16e8a6303920faa0ebca5d0222075c5cf839112150b161ec82c487d724641ac8b8887bb00044218d05071220921eac48d097a1ec20f9c0db078e24fc1ee83d483df01b441e41d7822206e46a28891173e15840f781f30496075c0c687f10fde2a721eac3370a460f2c1ea43dd982e0f6618d8d5c87ab0d1c41e43cb82222eca1e3c06d12250f0e1e682ff85fe24c21dec17306420ef41e184cf09a610d457882f487870c840b98d93029e133461b43bd82e628d452c84d103110ebe525884284c30004130439b8392240217fc10505fe23e21ccc44b08a624f21a3c17317390d0e1848157162e22542658abc85ff23a417f833f1266242419b8d5b0a4615ec0a6826584ca071a19fc45719710cce49580231211040e4918321160205cc0818a6f0ac612445874105820a0b361588930820b0414166832d84ee23e2189c10f17090b3618982cc8653045448643138626036a18ec37108aa17aa189c455022e0dc42f5430f94622af41808d4a861b24844928c5912090bfe0f8890885f7055c69842cd860a2422082c105059a0ac413b83cd08aa0b741c4806d0002341444242dd80da242a166c931020a036c16682dd05f623f40da88f285f7036c17d82fd88ae242217dc115126a025448642dd91da))))) (q (q (q (ReplayFast.packedGroup 6 0x13c21a826f02aa17b42c78232869b01c41a682a313490d3603880a306930c340114347864233aa19fc06b13310cde5368c9086670e3c5f9432988aa113c4ea430f889e26b2122c4550229028e0358b7100e201ac05182f303db0c8c0b881ed0a62014404f80a114e907b62b785b903da29ea0e5ccb11369028e122807100d6028c0e580691382081c4df41cb83960bcc0b880691382083c0ab856d14ba03ac448810f10c2305c65e831b00ba013c298856f0b72053c0f6c0a505e9028e038806b03da0bcc0b88069137e2e642b285630a6a294451980a314f507b61fd81cb01b211240b880690ac22dec08781ed10c10bf607d8111088d0bce03489b285cb115422e88b485bf118c0eb42cd86d601ea158c025015105a60ab816884f30a9419a402d804a00b213bc025078509ce19383650c3a3562138c45111a10936227899e8497043c55f424580d62dc2108c15716f9083e0b88cb6840f044c20b41ef88aa11744d741ed85be2e120e5c069134d06ae1b4803282830b4c6e4411784e6154a071c32300a502c61118146811b01b4107405386d2221c56e82cb176d008e058808d00a6036c6388c3f021e05ac0718117028201b44998b9d0ada2974011892b026a315c497414181c6242448980f70691045e07b8c3f02d623c447488e511c60c8466b40e381ee30fc0b5820308c6075c07181ed00da2f4449640e391c623a447288ed08ba03761908408816302c4488806d022d02c606e80db01c6050402980e303560cfc4748909125e356c0e780b1146906ae07180dd01b602340e581aa800b221c00282e88397221c31382cb06020f1c1ca82f30b7216ac0368b5d120906ae04680dd01b6221c31382cb0602203448f40dd859a036c071808d01ba07bc1e6833f0822264c0d58d5d174a072a0f7c0dd01c6036c046841106d22b741808bdd035724dc011891281c7023406d811703de0ac40d580e3054205140368905121e0dc45b785b111f507be08b82b101b607bc08b81ab01c701b407141ef80a6340c08b81ab079a02344c9841115c20b2c0e5c5f10bee01b46ca883d121612b408d83e8822f023406d81171262242422b83d30b62294459f82ff1111045e48f80dd81ba0232071c329122103764848023082224aa046c0dd0e52036c04680dd022e01b403f8912811b038c08b808d01ba014c0e5806d03db320448641cb81b601b410183210332242c67e8207107a094448782d116d5045e06e808d00a601b407b8904811b037408b808c838f05f42c8411781b60c74158408d81ba038c0468116831b11844c5822903dd023606e872901ba0ac404680dd0752036c49f85f10c1201b40c641ab88aa1174488408d81ba014c06d81ab049a02320d5c2a306c611240298d0307a614fc13c8d9481c70f3406ec0e301ba245a07bc2030355037602988e9066603dc06e81c70396247a0e3c0dd121224cc0e381cf061e24ba07bc0db1212118c26280f7123e07b4496820703961144497420788c612dc4c584f709022d3c5cd41ed8ff21fdc1058105125d072e2f783d314ba31c4087813101da21040e482d1120103de1518cb306c624b2071c0e3066502d608d855b0bfe02d40ea40e380a6036c47480e3039624c407b893282930c8464840f7866e03dc2ae8523100503de22983e10a0e0cdc2f885f50aba188431981ed02d6043408481eb021e03dc24c80ed01d60e0c0a4863109aa0e4c10841ed866e148c5ce8347178d072e07188e900a6036c48b8931127e24cc4848d5b03da07ac0e381cb039a1fe43fb8507179e03dc31885f1146a191c1c9862102da05dc1818499070616720f6cc390219071e11781ed03d6071c2bb857914ba28cc0768b41173907b6085810d021e05ac0768a69173906364898d3b1109038e47480db098a038c0c68931122e1fdc3fc892f03da041449641ed925e247c06d805308962dbc2f885f914a218242ae8909039e03bc0768151021e04240b58321176a10cc1808244831b038c06d8931122e247c0c6892d0642242422b8b90831b11844c5822905fa07ba08cca511691038e474805301b6038c4988917125e112c08c8ae51259046649789311212073c1fd844b0bf20f4c2ae864701de03b41808151021e2a5c211810b0212201427d8d2481c7014c47480db1a06245c659892c811b246c6598938810b135c17a407f86423572029c07f00a609da03fc8f900a7038c029807f079a09442f88a2518d101fe071808d05b9014e071808d010a01fc06d845f0232014c0a0c06d069a244a029c1d7049607b400282fb00a50466042807f01c602344c981411326117c06d8207074e09c408c8dab0be217dc089818c823308f41d3883911e2239c08c89ef0f4909c611e88eb108624dc4858111072a08bc3d242079326117c0eb824b079a044c103837d103a0b2c64d8270840f18042fb855d0be2117410342718a1a25ba125c8eb126a242c0ab845d114907b647588e511da10e40b9832108662c54204860f069e295a09ec51b0491038e199808d811a036c03f808501c604f40f64207921a32d441e41ed81b601b41e3839501ca241209ac2a10626189c1b480c7082633ca071c46303ae038c09a82510bf2148c09e81ed04a207ce0ed85f083db334449140e391c623b422e817308120c6c19080e281cb0c840ed85b905e9038e23888e4811b) (ReplayFast.packedGroup 6 0x254c072442f80e210a44a6408588b608bc283808486eb01a41ba8022885301c4214806d12c625ac1908451101510a6038806d06ce258a00fc01f0b9d106e22e8bfc88330c9c615441394f6289c581437d85a628da060c37d180d012e060804a83ab0e3c05d80ac811f2fcc19281791a0e2be2005c00b011e075209bc32d026d09460ab82ff119d04de176839080df104c09b806f0546106418682a3083604dc037826102e22e8c30d82508837104c09b806f05460c341c588f288330cb44844415854629c209bc1370825070e0e281c31a7104de09b82a3061a023204ac45b0129104e03783f385460d22123c45b08ba27a2120c06d11f1004640e8c71040600445fd406f813601bc6cb82f300df264c037417b997e29441f540d9864a296a037c06b00dd02965e689c680df01a403782b901b101be035806900de266445680a5048e0e2c4bb89c5064a05ec5e389c704820ca466c8560848305ec1928165041d02964e08309026e26fc1c5897708720902037c06f00d20a44052806b129e25dc456824713b2296418d8c17079f0e244df40a580de01a403580f7115a0a444ec8cae80df01ac0378d6b00de0f3c4b380a501ee251a1e7c06f066603dc034897680df0f3c19483f90826117422a895500de25ec68183f28827104c4b68457129d104e1998413132225da209c3291a0632cc204c9c108ae285a1e7c06b079e01a44a7833312ee2b944e08d0303ee1022021cddb00860a7a204c093080f0dac12f43298652050a1fccc9313ce115c4cc4133826603d21f9ccb313a1042661c8108851334a4085828909c90fae2b2857314810fa622683ca87bb116c22888de820b01a408243ad82f211da084c10d021207ac08783ac845708ac2a98050823f066c08f42fd81ce0bf21ecc01d1a1d074614a81d087ab11d46e3432988ba0ca2015c02b1a210f361fd8cf88667039c037427382f22b3a119c22f1b7906fe1928d3c818b0a8c19a40a580de253c062896d03e2131403480a50466225a052c3a901490316052846300de0a8c0b9837d10d6207418d82cb018a256c52a830906c625a2062c06f05be309c4b483f310a10296037894f12be02944ad82cf064237242f38ac708a20c241ac896b006625a2052c06f12be253c150832100de01c4262806900460cd444b80c503d606fc139406f80e202940348023066601ba1c9c071072301a40114153845a008a046c069011902961c980a5072201bc03889b3137e0bfc0a9899887270e4406c806e831316840c485f0872301bc038806b0666008a1c1c45513990dd601083c286cf0c84029436582a22cbc43b435d8642039204cc13b01310d46088834f9af62b0219bc3011489029603780a5066702e40b7430b80e2217a182c0cb10fe10ec1b681eb064205cc537416f80420e8c55a40e58be229642d58351058503661d489a6814b029417f806e814b05bc06c8071004602941e782f300d2218408880e485f72dbc0f9c5b119210396190833715810296038802301b205bc1798071004601bc04980630026039408780a50a39050e0a18cba82df01c4011806902de0ea4037416f934e036603880d380d6008a051c36d05960362037c06f00e2028c054c361004501be06980a9039605bc03880d3015205a40f9806f00da054c466406f88a2115c03682b901f6234c468820b119e01bc0c2833102e60c8437641f380da02540f988cc82df05bc03880a3004602a419688c2839701b445e416f80da034a0b4c06d119102a603880a30046034c05480d300e2028c01180b902e200740b4832514a214d417a8051071e37120b4c573029e07141e940a980da05c407d80a902d227fc1fd830514060e4408bc2b9064e061419886ec8153007405489ea8227115c43d40d9970a337456d40d381a603641ae88b105f622ba06cc0d300e2036408b88ad115e044c53c817302a205bc0e5820f191a2eca107c3fb153633e4180843715e5072e18d886b180505be1728bb2822f036406980710146008c08b89bf02f62e642b2856314a228cc0a78229066618aa08bc0d9022e044c0bd856117320d3c2b2411781b2034c03880a300460c9408b89cb14b62df40aac30118a9045e1fd803309ee0d641b4899b148a0c0454d83670839036606980710146008c45589b50226072c2b2855f1a6e14fc52e815101da07245e2860506020c5c1ac82af132d034e06c815500e2028c1b282b91806034c458817302ae138c5b38301061220a42cc88a681a713140bd80d31382083c0ab84e30ade05bc48a830b0a62045c02840d382f6034c07283550be10d9606c835d115222c40b98157196e15b452e88910b5e20a21aec0710146008c196817b01f606141988c0304dd0d3e1aa8a5117e503660aa80710146008c06c832d066222a4601834f05e222b21a7c3fb072203ec0c281730dd90bc618e88b481b3036415c833101f606140b8832304df1bb418640d981b20cb44d340d987f603ec0b8818504de118c1c880d90662300c376426f864a0fec13780d90892229452d85f302a20c0458882f0869b10dc615426f82e207bc1378a35071e08a4315426f980607bc52c4233864a03120aac07111560d3403880a3136605c415c80fb030a0cc460186ed02aa05c41088cb706a62c720aac3e1098a33b41c889bb03a616b42998a3316220c9c57c8afd1856)) (q (ReplayFast.packedGroup 6 0xc8459589be817b26cc190862d13320f4c52d85b10602324406388608143047401080bb0732021405089f708ae18b44ed85f90aba06344fa8069004602f44388249078e27c2050c021023a02ec1cc808502da0734050832907220f4c0db83c70486026c1e985b10be616ec262832118f62ed464883ab06060aa4413837f073a175c05e82058fc61f942cd41a9835231ea0dbc20518f6071c0d4c38f04f102860e68399004202ec08e816d010a0fec019835904c6115c1fc8321148a0c0400d8a9b19e205440d48167036e09f40118611045a306454680a1147d09f6085845314220b8c5f582cf0f91098e042839100660d6408583d3040a090e29f8c4f18ca02f443a420593c2050405e886e839b0e6413e839082db0214501845706ea277c2fc855d031a28041c880bd10e609241e389fc823b008405d8399010a04bc08e832902da27ac4fb811513e505b6194862d0bf215740b689ff1402055c5c5412f934e26cc4e083210c5a04644cc411d804202ec1cc8085025e27ac4fb89f308ae0472097c62d025e05b420483f903760c24650416d810a17cc1e98a330b7616c40e6811d02da278c0118321176a325c648830106c9073650b8c7913cd05b61e985b1023a278c1908c91017a21da097c465010a131450189ff13be115c5ca815704b629742f2860301de008c0e683c713fa10e41678c4f08160f8c257857e808b2dbc15d853f01ca0bbc1a5402180da0e640428021008a26b40b6812e83df33d41fd81c7047e0a7c63784fb084504be4ca835f089e24640358023017a21741e38bfe808b01b40108045010a18b44ca812f03de0632010c021032305dc1ae416d84fa034a097ccf50197032c023c46b0472051a010c06d008a0e644d280471372113c1e9853f0042265c1af8a3118ca0c0442f80c784c604ba010c3c30042365a023c08500660d643168997008e33d406580c70b4205b4235885e82db14b42d582d1025b064416040c798ca0ab442f82cf013a26d2023c03306b226ec22a8c4f1b2e042c4da404580da0e6404284c5018e04b4022816d135626b406988111026026c13e8047132905b6069827d06420d74227899f0232273a023c35f058901161cc80d308ca01b409680850732031c262816d102620444d58ca9135e081413e899506122d240228a51008d08160ab827d132a0c2410583e5135105b603680850732031c0bb816c823304645f2417786a60d54526416d86ba031a096c1171295031e4d280c71372365c22783d30a7e00841e18997164e0b4405e885e818f365c4a689b702ae26940b68455137609f44cb80c7047226d416780c915a1031e22a89bb19ea0d641a280c7136a18142028c1d03ca217c102812c82db11944a68157102e20542fc855d0a462af42de80ef0296090c106817702da165a13ec021076108e667a81c7047e12dc14f81e50741032e30880cb053608e2097cc8b113209f2085c4f708c20fec0e38453021604bc5b2896488a713dc2308d2116ca339a065c61109ee08e406583fb0c2234045f340cb89f6184412a8c22817b322c01080cb03ee226405e43c7838e032c4028b65063d09e60658279156d051e065814684f32fdc5b2426f862e189a12dc5f90a462922068ca05026e271a042c08501a23394011823d06e6096c1d382310e3a01a4148425b80d2271a12cc06b078d04ae1188a3e81a3021467280d2811707f404540ab84de253a042c45300420f0c12c838f019602ac13c83bb01a202e4233831f13b208ec12a82570c0a00f41ac83011462277c04289e88177045c4af40ab804234cc229812b0042032c61f8bf7028e05ac10280bb015608a412a825b18460a3c51a412b861a0a9405c89d900420f0c03680cb04b2226418f838f045208ec12a82570c0a00f41ac8301025626bc31889b0825728c44d189a10256265a235c0cb040610ea229c0cb08a5119e18683db0172032c5fb8c3f04060c7c0a38205094a095425b8dac88a70964219c3b910fd051e61f8c7117ee05f40a340c799ea071c11f80c7053d09660658021156e02b412c8b4f047502164f38085133110a6031801286270a94189441b975617c21c2c45d19550c7650e89c7089a270a053c131014d0c161b8849684df04dc4b14085845e02141c28574844707d404482231a59041e1b88a1a8163080c6388d2901623602050c10f020d027e050809f15f5075616882a6830f00946894117830e253c596818708660ebc4b181d5128e05cc1828897022e0c320eac187075e258c4a78433025210cc04981870642106c13780cb0042357c1b681f71916376c14f81d5149909be214895b08962d544b3418787a210cc0c3831d06420bb415c806d128205cc1828331030a09ba18ec3d1063a04a4219431d830e0c7403689548897024c67e813117ea07f42c08012830f0f4403683af129904a60498203187e31c40948ddb0876032c0c3431387fa0c4a0c8c36d0321111e6e182aa88832f1441d862a886710cc22082ed004601ac5a144418866111c2258441064210bc4b8444b81960084225844188822142225c321192216b42dd82f5071e3462223c42917791106036884a886710cc1e88435968623a20c8c203032231c2219c3af12c601b44a6442f82f20b44648832b0b5a05442998c9908f110a621784290866253a047ca330b76023a219c32100a6) (q (ReplayFast.packedGroup 6 0x424191804f00da029401289e514aa0c0400e80b917bd0426027806d018600044ef8a0110e611440ea404f86c20292026c04f009a05d42a940c3875e0292058c06d106102960528071004502961c98baf000202941c9807100d621844d9832300a60cfc16880f7018604244e2845f0162080c085c4b70949042615f8ac70b560d642f880330c1502961c980a5175d03de19182d1168d02961c980f700e200040358861138626cc4cc832305a22954180830901860bec4e28c3f18e2032c0b5819f014a118c1b18067000600ea081c9b913660d6c4cb40f780e20e4c000806b10c226cc19180f705220c7452c40f79366270c150800101ee030c6a98be1138a0b2c6a48b6e81ef0004004c15715fa0cac06c856d0012155206cc32702f20b1c57e40c78b4216ac05a40c380d6270205ac3271921021622e845110f1012622e8270804b21e416889e48017117422b88d28003002c00080c3129500060058001010a255c449894f004a01bc4a68395009202d413989548093002c0428025129a00044ab806f0822253c1ca8893018e09cc5f84025801602146ba80251a65002e0058085000226c44d383b300e226941ca80d9132a02e418680490126010c53b8a8506b209746288a4681b302a44d340c984063602042c07100d2008c0428093061a02e4542804304aa0872042c00100e201a40118083861a012605c821d169e08ec12b829b07b1002e15180490016020c456400b809200040058071019226cc4e38475037e2712005c04900020214038806f019226fc4d98861023603644cc82d5016a27144ec82b505d60f4c2fc859f060e14bc2ae800a81b301bc430811b06c2008c07b8231138a27641cf8109138209bc4e140c980e204f2042c049054600044e3808380e20452024c0710191000604180011296012409e894e8093253c151802d07a100060418001134e00040418085132a051c08589a5009226ac4ca810b01b222a2024c811102613140ab8309048a26bc08189ad06be01ac02482ae8217269c55589ad089e0d7c1e9853f02160aba0a3c001010622a403889a7134a051c4d580d9934a03044d6844f04ea16d406c81551209051e0a389a88217370c1d94085810600044d382a100d60c34482400181060214681810b116200044538cb300e222aa000cd031162055c4568001115609145a682031169042e0428d030106042c555813d1382266465989b282bf01c44d94011802202d20a2c07100dd042e20880851326340c041810b10c227041d689be8217021400080a8810b0a8c041810b05da0214456811580d60d22042c10b05da0a8c0418145022a021465989c106c61124186802302a705e419285f9013e2c9208ac115082226fa08ac2ed00de218408d811505be27040a3c15704d504564e189c50652045415a84251381051608582ed027b01ac1f940a980d602a2085c083027a26cc08588ad02f20ffc19485f90be6148c5888cb715fa27040a887f3062a0c6c6158437084104f603882a3061a365a085c46307a903b64ce815715f903061fd832502f2083c0a88afd15fe15bc1808609069a33c2041c0ed018603b4041810b01da01b4060813d013611942628147028a13dc05c89eb0662372c33b81c10e99051e4f589f3036a2f4410189f68183042c076806d13d601a4011830d0662372c06081791b5e1bb2060cdc118fa030209ec10b072104be22889f4823b0b2c635410b80da03b41528069030e247a082c311195903b623780c9854601a41a440c785120432061c06d12bd03061988dcb0e0102fe034891e8177079405f4043812607dc02140b588ea0302050c2cb1aa902164ef8137133100861d48020808f01ac16e404182ae103a010c0210732021405d80a108c601044d389b3025e0c840eb89990196011c05e89c301860c040f78b2f137e21840c781f30169030e1908bb5148a29542db846905960b4452e80ed050a218205ec03315360d6419b404786420f4c52d85b10602324459788608083028401080bb073201044f5862d13b6011c22889f5017a11444fa81570612082c0dd89f10c0e1032023c021017601041cc80a10c5a276c4f5882110460214262804713ea04144f980c313e201a409e802308d621c2061c0cb010a0fec67a8463038e08fc14f84fb083e080c63883ed0949011e0108041073202ec050862d13b627ac02380bd818627ca023c1570612082c1f289f08083028401080bb0732010402380bd0192114406389e501960c84042810b141e37441808b2f028e0232085c1ef013a0c0443c82d114a9031e1cc80210176028402080c6819705440af816703f22d32064cc3f010a05ac0be8a350352054a063c0c3008d02f60428399004202ec0508041008e277c05e84511402030e67a80cb010902f62fc855d017a28040e780c901d902f6019823906b2313c4fe4047817a11440618321008e279408c8a14808f02140238390818732044ff40bd817a030c4ff8a39140102f605e80c387220c8463d85f314b60e3c5198301156e08a462a814c817b02144ff89df02ae096c2fc80230aba03bc11c80b9039227f4061807c8083008405d80a10082021423181d704a21862050c02101760e64042811d0142269c4d98321017a1124194803309ee0d643168999148a0c0454d815102ce031c0858b4d151a339a063c03306b2) (ReplayFast.packedGroup 6 0x25441440b5877e10ca055c06d136d029e036806b121902866338904813b311c468405381f6014c0c682d680a700ac04e8a7f1a22014c0d28100813b0da44438d110c4e079c1f8842d090d023e1fd8cf081070f74459407f81ce04da029c1e705ed0136176806e804300840004043867609b2012c025086a00940218963022e0ac44af4043822e00944af82ed0155009608b8b59065a0f42005c171173900262268b8e8003000408b804d0002023c00588ad001222dc029807f11550026026800b115a023c01280090002014c4558043115e027417840439ba20c0418488b106ba323417280cb1535002e047804d0002002c05a805300da235446483210bf2148c1178a5b02aa0532005c08f004a0134004800100a601b446483210086002c0248083019602f2021cc7b071e18ac11a8042811f01341c98bb08107233c1848c791ba2002c05388cc804b013401281cb114d013602680830002009400482b90142031c60183310186032407189b3003a0c340bc86ed1b5e030404785ad14be0afc4df82cb026233f411f8691002d023e299808e81c70ae4601835506a6066430a80e28187013400082b9018e300c0128009018603941e98b550b6226fc15f813117ea0b2c0b583f7086e106a072c2b918062d541ae80e3889626d2061c0010572300c06189988193265c0bb8998818f014c050c04d01060024038802300d626cc04980c9014203064ec80c106510286035815313650136000807100d2008c0368083004a00240508323018e116c0e280e501c62fd40b5814f14ea29cc5dd856f0756154c2d58531009a0e7414682c3057e17640d640e3838a116c03680eb01c6297c13385ac81d701b4094814281cb091c06080d8818f00040048025010601c403480a100da08cc06340a180da100400380fb13be0c9c2258179014227f45aa849b02a2179c2288a0506022a6c50040e38182284a06cc45d08a22792050cafd01b20cac2b7856d059e182452e841901de03ac106811e8107009400080a100e2020c4cc89c113660c8c08c408381420004041807106aa0d4c30a89b719020382041c0a1004a00240008071010626644e08dcf1365020e03880830572300c5aa835d01c5020e041899681c726d4049811d054d030e07289968143000401280090142117422b807100d206f40e28023018629ac28f89ff01da05441918c510bcd030e53589e281430004012800900e201b406180a101c503b6506809d142d02861918b550be22e442d58a0d014211ca071c15913c5030e4ff8bc11902055c5018b9514ba2c1a029c2a5030d00960128053115a0d8402980251891014e1b0800100120094061807100460ae4601806b1366024c02980c90651030e1b08001171e009403880a59b2e26ca027c3af11910096150830d004900a622d8a04804b0024014808c8013009400488ad009e009400082ed0572300c0b4404f804a002406188aa801300040528025009e00240718323085e0c8c07640e383222182004c009009e0094052800101ee041c168810301c604541898167023504564ec81d48207040c0c681d4820f00044cb8999054a0ff408a812d1a1604f408389a0822b0c9c4cf844f07a616c416181d306da26840fa8203187e033421840e3857200cc07187a882070b4415c80e3192216a45218447020503de000885f10c20a941fe80f70162342c6d340f7864e0f4c2d881d30586219c1b68203187e36bc1114009809e00040128009064605b407b8169138103de19180f701db05a44cc40098012013c012800102920454076813d064e051a0b3c9b308b226f20a3c2d1192216ac0c48146827b268c22c899881db0c9c07681158572217c09e816707a60a9c19385b1031e04544314149801200940ba8001155605220bacaab10bd00260278025014a00040048175031b0a3c18e4175864e03b418540098572038c0ba814701da113c00489ce81db0f4c2f985b114663244076417590b62194430885f06be113c5c38cac82db21840b4c17701c9059e430845910d1052600489b6828f00244e0413d93b22184083886681c70c6c64f8c0481c331d44d940b190c21154433409b974e273a041c32301c90096070809b004a029400080e3010602c409e845d117a0b4440681470612233a09ec3d30b6205240e540e381c200941b3800081c3026c0368071119102d622e8c8e813702940418001014a009405a806d01361314071813d01c2051e0de81c50a3e05441e68aef08f104f607184c5027903861918a5b0bf20f4c4038a590a6e16c41d58473073a01341c0833b0bae0384102859b1922207a09ec3230136031c0de81c514d621dc21789e2818f05e41918a5b0bf231ec6de8537075608aa05ac025014a0004063806d06c204f4502845b016904f603682a5027a0ff468589d9016b0f4c11985b113d202d443e413d80da05e409e849b10f904f603681790012126c50c40c780da000401280a502ce051c096813d13be031c439414780da01c40a34167835601b413b814793fe0024439413d80660d6409689df18ca21ca096c3a50412327a08dc2d107a616c4297812c822b12dc18982bf0596094a084c45d08ae280a012c001014a030c0128169009201b4418832107a616c41b08c911179009605280010212009422881cf0646296c2f7830114ba315407740258002)))) (q (q (ReplayFast.packedGroup 6 0xc5c0b2803f056d025601480948103020407a40a9824203d2052c1dd03c6028a050c45f021501ce5f180728103048c0ae8b6280e707f40ae406f8716008202ec125187501360368974809700142fc81f1045e148c2bd8265163100de22a845d12f500b62708069048100261e98a510012227c4508347110500262fc852301ce00dc004802c8087261c4c2898f1302263403988a2806f0f4c52885f90a462fcc016c989087a32da00dc08100750016038801b006e17e42ae802d0666001407d804300d6012c6a280d9065a2212025c06f0bf2148c151830d01b9010e1d48004806f00b422c801b066600141968258805b057c00d802d000a0ae41e5804c805b006c1998005031a27641d488ad005a26cc18989c1082e081c0888c9d199a2182016c00500360ea445681710666271c15c804d0222104c26784d30329006e0148024800b01c401b8005134a00b419989b1003617e45ee85230602028462a88a4806f00144d3401b800a006c1998385134d00b6002801b8052252a002c00500960344038801b005a029401683330052017406581ed004500b62f78a5d07a617245288333003a02e401b802d115622dc3f487eb115a20a41a183951aba354453b804313b9006e1998029003601741b9401b8036054405485ef14ba0f4c5288333178a00b4180886110be3544434401b80362af411480b91acd0346038804b0666034400540dd87be21a45ec883c81972ebc130405d874e08f4011806b0522271c118871c809700a408b4037817217cc51983d30a6a05c45be8a7b02a208a401b831f00ba012a016c11105a20e6c6a24005800a032c152802d076d03660b88b7d01d21582068c0d102ee002a068c3bd138d032e01480cb066600144a440cb800a265c4ca83bd13450326566827f09cd031e0ad81330305031622e8112809b269c02688608187143c5fc40c185820b0c00682cf16e620ac192886c817b0a7c0ad813280a70c846df402980520b5c029818c816713fc20f407f8172007468e862a808307840b080f88053014c01482d706f60ca2014c05300520b5c0028329016602f420a807f01820fac52880c307520102061c17b17e60c241aa89c08183117422881c300d20104062892e80ff01fc22e84511401011e1c189be8053014c16b8005017a00a4061807f0182011a061c029000a0b5c05e845d08a2280450780c1859e0fac1908b228053001416b80bd018201fc0ed83eb064215bc2d88a6719220544618802881830b5c22e84511402076c06083210ade16e41808a2305ea24bc1c78440818335341f540bd81b209344cc40ab80de217a054c06308f1028e0ad80f4813717c451283d30b62201c0518472810b109c1f1405382e6186a024c8c906be22ea002c005066600940558049000a03ec0298329016602f41bd806f05be0214023807f00520b642b180c101362e9c0544085800a03ec02980ab0652012405982df06f601bc05e845d08a202145008a0f142a0b642b18ba701830ddc02040bd809202ac00280fb00a61044059c0b3061e269a059c45d025d02ae16b8005012b0ccc0124049800a0ccc08b8095000a03ec029832906f602ac024807e815711742288049140102a622789c0812b0b5c0028333022d012619083eb0b62294431e40418092010203fc9b9089e26ca029c46100a60da40158a88807f01d4007803e80a70da44438d1103ce2e82023c9cb137d010664688ac8053369c430401f808e26fa005c16708ba00a2004c3970045001600280b3000a007c01280050152002417f826f031a0104029809513fa233403f800b13e1014e1e788ac8083063406889f900162352004c2ff01f606140548025000a2f84284826f06c20b6c0048023047a0cc40b982f306422f343dc822d138d002e1c48b8f13f900265f082db13f227d41f48870800b014c0388009017a009415080050156189c180800b01860f4c52880c10712010404a8d51136d03065038d51144102ae01280bd001200140c6800b05420302020c37311b900161508041000a055c0c685ef0422297405580f301e22f040d98373115902ae50989bf1896283a020c005031a2ccc10882a11782010419a80468083236c11788ae801728344e0809514310026020800b05c2221c05e82a1015628544ff8a1913e600241b988ce8083002c1708887031a166418080250542055c2fc85ef0a46180c0558041066a008c5248ae3138d02ae15080e3004a002c1708887031a02f406e400b804a02f40558135110e0b2c313830105fe27642fc85f10a4616ac06380e5057e0ce406488cf00162702064c5f10b56032c5ae8a08818f27642f78a5d02ae08444488624815702f401282a106e6063406480c701ca02ac1e98a510be216ac59f8c5e81cb26ac4638b1f13f5038e19a80d281bb166418085ef0c0602a402089ff143228544f98009119d0106108842b0081032e1e98a511aa20ce452d40c9818e27fc4678b8f13e5031e2f78a5d02ae08444488173105a037441740bd80e202f2061c45908ba274a05ec411004a02f4061815700de0bf406883610256008a061c9ff00fe270205ec411004a0d8405e845904b102f603785ef0bf2297429180c302ae08440a5889102d602f400d832f00b60f1416440c181820cd4061c485145d0306060838918bd03064e488d7163e288205ec833106e) (q (ReplayFast.packedGroup 6 0x9ec02d4009800e000c23c801d0172033c056800b063e018403383bb001200845ea400b8746007405c80cf0159001e0038293001618ac11b807e801701c40a8838f077e0e8c18f8229001a0c0457a800a801b001c1df831f04f60eec00180b9003a287c5ef400b80162af2003c0cf065a0024010800f02a202e400e831f015a08a412b823b071e0e9404a800d000d003e05c801d1ace095c0b7823a801302e400e8009156a00241df83bb063e003c07c8c010a720dca007c3bf063e0ee41d18009017200740b0823b101e18da004c01d0172002401c8aa102ca0d840388318801301c40048361063230ec0018ce8801300240018066801b30840a6857314a2003c17a40098172007401c81a71789001e026898680070c3400380af0012018c00380030026015406b800c80270024009806307920054029843a802b001c03780c68027018c003800300b2015c143800d808202f2004c00700de0a940148c2105460cc40c28009001e01b401f400985460a944ba8973064605e437640078126005c03782a3054a0024009806500c630840038019021e0034007c327064a260a006c025001a061415182a5066200fc395800f06020aa43a28015150a034a00ac00300ea00f45498c4308ca11f42008032801f1ce40188ad700ed00360c282a3054a0cc461082a112fe068419286ec800f0a8c152801300c60cc400b806f1842009403280090542001c165800f05c60f8400d8015060200c403b807903920d6418c836b0802119405d847b08fa0a7c1fa8269086e00340178ad5032600cc60280370cce1dec34180df0426145c1278568806f061405b866d00da366a019c677016e1d32017c0371841003615182a50662308415086d3064a003200dc151005e01dc03c81c906b2026a00ac017178a0212009c2a1054600541718009002a004c1f78043002e01bc150800307ae0a9400383f1006600e401d801b017231bc20e836b09ee0e9c0254033802600541f8813900120fbc02182cb002e01bc1508003054a0c041b5831901760a7c03d8a85017211e406a81c903a208740a88055045200340198325184101ee0378007016a012e15280c911ee1dac3b786650cb2066c1a082150719010e0098015002e01bc15083db05460a940038c8700f2097c17183f108fe012c01a8163074e23dc3b5876f0cca1d5436d8659032e0d04021404b80060a9400d808f074e23dc39e876b0ede19943aa8659067a066c021c215070e024201bc97f0342329a004c06f10b2010c01b80088087016404083c1011100de1508221012e0b32004c025002e01bc15083db05460f5c152804b0032005404c821f043203f45428077005e00c42108043094a00dc004404b809604ec609404b802e01bc012829d05420a8c15280131bae0fd422180a1009601dc03d802f00620dac54d83a711ee020a025c217009502865428c8703be0daa04dc541065625f204bc2a10546089411384bb1bad0216037802c8097025c6c04017802e018c001804b010a2fb402c408583b2129c04984288097005c031806f0006024c2148085078a36a402b4017854a009404a801713b2024c002806900da008c64383590136234c02588d48137276404980b300da0a8415180a10136276a050c093014102ce03682a1054a277c050c91904960d3a042cadb08da21fa00bc06f05420f6c151801705260a5414b8201010a07a421d828b094612dc059408580de005c14a8297010a04fc15082a31bb1021600b820101420a8404982cc802f005c04280cb053d02161ed80848197024c15082990176101a042c1fb010a1292059c13f1bb1005e0328017034a185a00bc0650166034409c80cb002d034603282a105460b8c52740cb85420a8c00182a5036200ec171843f063102ce04a82a10546000c1eb82a501960a6c032819d033e068c00b803b05c630b40598318819701bc0c0408585420a8c11282270972375a041c7070d7e03a436d408184360864214405380060a041418054807f0a8c15283311b361bb2019ca53001b251455c897e8003003404e8cef00010036000803f0002017401982b90002062c0b28cdb001a119404183d30a7e17d43068085010220c402988c8810b20ac45d8141117d02060008b27059631b41688bef024e20dc2558c71060a20d2019c0d9006600041c588f500e730341e08c0680932a2c0ae8080801b0034019cb8d1185003602480cb00e6003401982d1059e20d422588d8806700cc1728918801b00cc042837108aa17d42f885ef1592171c2d58a4305a20d5c2c682af05860e3c180831b05f20034225882e80670d641af8032810b0dc422a82cf010a2b240d7809c80e7234c45680d1119a0b3c22b8b95186617945198073021e0ad41f3809d086e15ac180808e80e7000407a815100e633ec0a540cb8196036445e40cb8196230406cc03f0001034647a80008197000447a8b5f019606ac04e40cb86e211540658085059601b46a185eb1155032e1b880cb0596350c15988cb0602100a065c0cb1196041444540cb88aa0dc45698826810b2dbc25685f50be216c430685f7057a02145a5404987f60004686837b11ea0e2c15082e70662012441588bb01960c84395404985420b9c1988c6d0e560c840068c03119220bc22e859f06b20124019c0330139032e16882d3117d00fe60d8c3b17c2) (ReplayFast.packedGroup 4 0x1740048cef0012012447a800d001e00441d785f10b5601cc00c8032802300240078001009223d400680730be216ac019808d1b123502006c329001a0632004c01d00da062c00e8015187e0044101816b16da00dc47a8d890066007400480070372029a004ca7f02a2052c2b785730b5614fc23982ab0012313200ac8f5003a00bc0b580070036005c6888a7f024a05440a58573146614fc2f98455008e005431a89d0802f0ca42f78a4300d6243400b86351215005e41e890f1222051400b8032803726d44dd801b0be628cc0a5815114fe26e41af80ff0b3e02ac019401d803a00be5458041181600ba01ec0070119007600388f5011a27044df80711366001c484816b1516010400e88ad013e2efa01dc007076900e60038025005200b2019c033134e001c05f403780d600da015c88700560ba201bc00701b500ce035806d0065002e0208c090246002c1bc808a8067001c482403180822a2c017c1230145008e0bc8aa6803b05f40bf829e803323d402480c1019a07f42b8400380e2000c00c8022801b0a54006401b8212038200cc0690009002e14a800a802f113c0224015818a02c2009c0070059003e44c8048801b118c0ff80c280170a4c1418d2c801333d40524007803a02e400384790016033c001831f015a0eec03080670012))) (q (ReplayFast.packedGroup 3 0x840008b8f11ea0044037810d02d6052c0a880191a8626d4601837d10bd006601982cb088a0afc02f83111805002e0108019001600ca00cc02111ea00640068016803300641e985b1004223d4150808d00da006c19a804e80370dbc3178dde80330f4c29a801102f20c9c50d861d00a1004615083730022005600580208023008400883b1024a009c5bc4011802a00cc0f58021040623d40158011013a22b445a8087115d00461948b8f00320ebc00f801110ca219c043886080230ca40084019937226d44d980871375005e0188020802b008447a803c80230b4c153400f801a05740548d4e801300ec01280390012) (q (ReplayFast.packedGroup 2 0x24001400d80da0016002800b80260084004c0e7000300240128007005200b400080210c4e0da453f81e7006a01f2000c2ff0016008447a82a1002a00cc000801703162a440068c0307a617cc2d88a5116222ec459f89b7004626d2000c0150016008447a8a8b0022012400782970bf2148c1e985b10066) (ReplayFast.packedGroup 0 0x4005800506a20014006800300d2001c42040038016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20801 : (runProg 6 (evenMask 217) (s20801,get4 s20801 0) p20801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h70 h74 h75 h85 h89 h105 h111 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u6 := (R u70 Z247 70)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s20801 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6359 u89 89),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u75 Z1405 75),(R Z7800 u105 105),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2734,Z3800⟩,⟨⟨(R u75 Z548 75),Z7068,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u96 Z1603 96),(R Z2994 u114 114),Z4176⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7422,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1924,(R (R Z3208 u110 110) u128 128),Z4440⟩,⟨⟨(R Z1195 u85 85),(R Z7590 u105 105),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2247 48),Z3569,Z4732⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6573 u105 105),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1452 96),Z7836,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2783 u114 114),Z3852⟩,⟨⟨(R u9 Z631 9),Z7099,(R u9 Z631 9),(R u9 Z631 9)⟩,(R u113 (R u65 Z1695 65) 113),(R Z3046 u115 115),Z4230⟩,⟨⟨Z1016,Z7455,Z1016,Z1016⟩,(R u55 Z1989 55),Z3326,Z4542⟩,⟨⟨(R u96 Z1235 96),(R Z7695 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u111 Z2335 111),Z3633,Z5338⟩⟩,⟨⟨⟨Z300,(R Z6786 u105 105),Z300,Z300⟩,Z1519,(R (R (R Z2887 u104 104) u119 119) u128 128),Z3877⟩,⟨⟨Z724,Z7135,Z724,Z724⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z3103 u108 108) u128 128),Z4298⟩,⟨⟨Z1038,(R Z7490 u89 89),Z1038,Z1038⟩,(R u48 Z2050 48),Z3439,Z4616⟩,⟨⟨Z1267,(R (R Z7713 u89 89) u105 105),Z1267,Z1267⟩,(R u112 (R u111 Z2432 111) 112),Z3672,Z5571⟩⟩,⟨⟨⟨(R Z379 u6 6),(R (R Z6832 u89 89) u105 105),(R Z379 u6 6),(R Z379 u6 6)⟩,(R u96 Z1558 96),(R u113 Z2924 113),Z4046⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7398,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1860,Z3153,Z4366⟩,⟨⟨(R u70 Z1138 70),Z7533,(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2150,Z3500,Z4678⟩,⟨⟨(R u74 Z1350 74),(R Z7748 u105 105),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2628,Z3758,Z5871⟩⟩⟩,⟨⟨⟨⟨Z160,Z6367,Z160,Z160⟩,⟨(R u32 Z1418 32),Z7810,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R (R Z2755 u50 50) u53 53),Z3820⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z7075 u105 105),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R u96 Z1607 96),Z2999,Z4194⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z7437 u89 89) u105 105),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,Z1930,(R u55 Z3229 55),Z4458⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z7607,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u48 Z2255 48),Z3589,Z5113⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z6737 u89 89),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1466,(R u55 Z2796 55),Z3860⟩,⟨⟨Z654,(R Z7119 u89 89),Z654,Z654⟩,Z1723,(R Z3051 u115 115),Z4246⟩,⟨⟨Z1021,(R Z7461 u105 105),Z1021,Z1021⟩,(R Z1999 u47 47),Z3337,Z4556⟩,⟨⟨(R u96 Z1242 96),(R Z7699 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2349 48),Z3642,Z5395⟩⟩,⟨⟨⟨Z320,Z6793,Z320,Z320⟩,(R u32 Z1523 32),Z2893,Z3882⟩,⟨⟨(R (R Z749 u11 11) u47 47),(R Z7145 u105 105),(R (R Z749 u11 11) u47 47),(R (R Z749 u11 11) u47 47)⟩,(R (R Z1817 u67 67) u115 115),Z3109,Z4314⟩,⟨⟨(R u21 Z1044 21),(R Z7512 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2089,Z3460,Z4634⟩,⟨⟨Z1307,(R Z7718 u89 89),Z1307,Z1307⟩,(R u112 (R u111 Z2436 111) 112),Z3704,Z5664⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R Z6838 u89 89),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z1572,Z2956,Z4122⟩,⟨⟨Z894,(R Z7404 u105 105),Z894,Z894⟩,(R (R Z1869 u104 104) u108 108),Z3157,Z4384⟩,⟨⟨(R Z1143 u85 85),(R Z7547 u105 105),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u74 Z2182 74),Z3510,Z4694⟩,⟨⟨(R Z1355 u89 89),(R Z7753 u105 105),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R (R Z2652 u50 50) u51 51),Z3762,(R Z6125 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z6497 u89 89),Z187,Z187⟩,⟨(R u32 Z1426 32),(R Z7821 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2762,Z3825⟩,⟨⟨(R Z591 u10 10),Z7082,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u32 Z1642 32),Z3011,Z4212⟩,⟨⟨Z992,(R Z7442 u89 89),Z992,Z992⟩,Z1956,(R u111 Z3253 111),Z4514⟩,⟨⟨(R u32 Z1210 32),(R Z7616 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2300,Z3595,Z5192⟩⟩,⟨⟨⟨(R u70 Z288 70),(R Z6741 u105 105),(R u70 Z288 70),(R u70 Z288 70)⟩,(R u21 Z1486 21),(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3869⟩,⟨⟨(R Z670 u73 73),(R Z7123 u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1749,Z3061,Z4276⟩,⟨⟨Z1025,(R Z7472 u105 105),Z1025,Z1025⟩,(R (R Z2026 u104 104) u119 119),Z3384,Z4570⟩,⟨⟨Z1250,(R Z7704 u89 89),Z1250,Z1250⟩,(R u48 Z2361 48),Z3649,Z5409⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6799 u105 105),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1534 32),(R u49 Z2902 49),Z3978⟩,⟨⟨Z764,(R Z7155 u105 105),Z764,Z764⟩,Z1822,Z3121,Z4338⟩,⟨⟨Z1095,(R Z7516 u89 89),Z1095,Z1095⟩,(R u9 Z2096 9),Z3465,Z4652⟩,⟨⟨Z1325,(R Z7725 u89 89),Z1325,Z1325⟩,(R u48 (R Z2471 u47 47) 48),Z3715,Z5692⟩⟩,⟨⟨⟨(R u74 Z498 74),(R Z6849 u105 105),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u32 Z1577 32),(R Z2968 u50 50),Z4152⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z7410,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3181,Z4406⟩,⟨⟨(R u21 Z1160 21),(R Z7578 u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2203,Z3521,Z4702⟩,⟨⟨Z1375,(R Z7776 u105 105),Z1375,Z1375⟩,Z2674,Z3767,(R Z6307 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6533,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R Z7826 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2776,Z3832⟩,⟨⟨(R u74 Z605 74),Z7089,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u96 Z1648 96),(R Z3021 u51 51),Z4220⟩,⟨⟨Z999,Z7447,Z999,Z999⟩,(R (R Z1971 u104 104) u110 110),(R u48 (R u32 Z3284 32) 48),Z4530⟩,⟨⟨(R u32 Z1219 32),(R (R Z7690 u89 89) u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2314,Z3616,Z5308⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z6779,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,(R (R Z1513 u85 85) u89 89),(R u55 Z2841 55),Z3873⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z7128,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,Z1765,Z3087,Z4288⟩,⟨⟨Z1034,Z7481,Z1034,Z1034⟩,(R u48 Z2039 48),Z3394,Z4592⟩,⟨⟨(R u9 Z1260 9),(R Z7709 u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u112 (R u111 Z2428 111) 112),Z3663,Z5534⟩⟩,⟨⟨⟨(R Z349 u67 67),Z6815,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1548 96),(R u49 Z2910 49),Z4032⟩,⟨⟨(R u111 (R u75 Z768 75) 111),Z7161,(R u111 (R u75 Z768 75) 111),(R u111 (R u75 Z768 75) 111)⟩,Z1840,Z3132,Z4350⟩,⟨⟨(R u21 Z1104 21),Z7522,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2136,Z3491,Z4666⟩,⟨⟨(R Z1333 u10 10),(R Z7732 u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u113 Z2517 113),Z3735,Z5837⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6866 u105 105),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u96 Z1599 96),Z2985,Z4162⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z7416 u105 105),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,Z1918,Z3191,Z4426⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z7582 u89 89),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,(R u111 (R u75 Z2233 75) 111),Z3557,Z4718⟩,⟨⟨Z1395,(R Z7781 u105 105),Z1395,Z1395⟩,(R (R Z2678 u114 114) u115 115),Z3774,(R Z6323 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6361,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u75 Z1406 75),(R Z7801 u105 105),(R u75 Z1406 75),(R u75 Z1406 75)⟩,Z2749,Z3810⟩,⟨⟨(R u75 Z557 75),Z7069,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u96 Z1604 96),(R Z2996 u114 114),Z4184⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7434 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1925,(R (R Z3210 u110 110) u128 128),Z4444⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z7597,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u48 Z2248 48),Z3572,Z5072⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6575 u105 105),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1456 96),(R Z2785 u114 114),Z3854⟩,⟨⟨Z634,(R Z7100 u105 105),Z634,Z634⟩,(R u113 (R u65 Z1701 65) 113),(R Z3047 u115 115),Z4232⟩,⟨⟨Z1017,Z7456,Z1017,Z1017⟩,Z1990,Z3328,Z4546⟩,⟨⟨(R u96 Z1236 96),(R Z7696 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u111 Z2337 111),Z3635,Z5361⟩⟩,⟨⟨⟨Z308,Z6787,Z308,Z308⟩,(R u32 Z1520 32),(R (R (R Z2890 u104 104) u119 119) u128 128),Z3878⟩,⟨⟨(R (R Z746 u11 11) u47 47),(R Z7138 u105 105),(R (R Z746 u11 11) u47 47),(R (R Z746 u11 11) u47 47)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z3104 u108 108) u128 128),Z4302⟩,⟨⟨Z1039,Z7491,Z1039,Z1039⟩,Z2084,Z3451,Z4618⟩,⟨⟨(R u9 Z1270 9),(R (R Z7715 u89 89) u105 105),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u112 (R u111 Z2433 111) 112),Z3675,Z5575⟩⟩,⟨⟨⟨(R u70 Z380 70),(R Z6833 u89 89),(R u70 Z380 70),(R u70 Z380 70)⟩,(R u96 Z1559 96),(R u113 Z2930 113),Z4078⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7400 u89 89),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1865 u104 104) u108 108),Z3154,Z4370⟩,⟨⟨Z1139,(R Z7539 u105 105),Z1139,Z1139⟩,Z2153,Z3501,Z4686⟩,⟨⟨Z1351,(R Z7749 u105 105),Z1351,Z1351⟩,(R (R Z2649 u50 50) u51 51),Z3759,(R Z6001 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6373 u105 105),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1420 32),Z7811,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2756 u50 50) u53 53),Z3821⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z7076,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R u96 Z1608 96),Z3005,Z4198⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7438 u89 89),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,Z1932,(R Z3234 u47 47),Z4466⟩,⟨⟨Z1201,Z7611,Z1201,Z1201⟩,(R u48 Z2259 48),Z3591,Z5137⟩⟩,⟨⟨⟨(R u70 Z282 70),Z6738,(R u70 Z282 70),(R u70 Z282 70)⟩,(R u21 Z1477 21),(R u55 Z2797 55),Z3861⟩,⟨⟨(R Z665 u73 73),(R Z7120 u89 89),(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3052,Z4248⟩,⟨⟨Z1022,(R Z7468 u105 105),Z1022,Z1022⟩,(R u111 Z2014 111),Z3339,Z4560⟩,⟨⟨(R u96 Z1244 96),(R Z7700 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2350 48),Z3644,Z5396⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6795 u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u32 Z1530 32),(R u49 Z2895 49),Z3883⟩,⟨⟨(R u75 Z761 75),Z7146,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1818,Z3115,Z4326⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7513 u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R u9 Z2090 9),Z3462,Z4642⟩,⟨⟨Z1309,(R Z7720 u89 89),Z1309,Z1309⟩,(R u112 (R u111 Z2437 111) 112),Z3708,Z5680⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z6839,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u32 Z1574 32),Z2959,Z4134⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7405,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R Z1870 u104 104) u108 108),Z3158,Z4390⟩,⟨⟨Z1148,(R Z7549 u105 105),Z1148,Z1148⟩,(R (R (R Z2183 u105 105) u108 108) u110 110),Z3515,Z4696⟩,⟨⟨Z1360,(R Z7769 u105 105),Z1360,Z1360⟩,Z2671,Z3763,(R Z6127 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6499 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),(R Z7822 u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2768,Z3829⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R Z7084 u89 89),(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,(R u96 Z1643 96),Z3012,Z4214⟩,⟨⟨Z993,(R Z7443 u89 89),Z993,Z993⟩,(R u70 Z1957 70),(R u48 (R u32 Z3274 32) 48),Z4516⟩,⟨⟨(R u32 Z1212 32),(R Z7617 u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2303,Z3613,Z5206⟩⟩,⟨⟨⟨(R u70 Z289 70),Z6742,(R u70 Z289 70),(R u70 Z289 70)⟩,Z1489,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3870⟩,⟨⟨Z671,(R Z7125 u89 89),Z671,Z671⟩,(R (R Z1761 u66 66) u114 114),Z3074,Z4280⟩,⟨⟨Z1027,(R Z7473 u105 105),Z1027,Z1027⟩,(R u48 Z2032 48),Z3385,Z4582⟩,⟨⟨Z1255,(R (R Z7705 u89 89) u105 105),Z1255,Z1255⟩,(R u48 Z2362 48),Z3651,Z5414⟩⟩,⟨⟨⟨Z346,Z6800,Z346,Z346⟩,(R u32 Z1535 32),(R u49 Z2904 49),Z3982⟩,⟨⟨(R u111 Z765 111),(R Z7156 u105 105),(R u111 Z765 111),(R u111 Z765 111)⟩,Z1828,Z3124,Z4340⟩,⟨⟨(R u21 Z1099 21),(R Z7519 u89 89),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u9 Z2099 9),Z3467,Z4654⟩,⟨⟨(R Z1328 u10 10),(R Z7726 u89 89),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3716,Z5704⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6856 u105 105),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1578 32),(R Z2970 u50 50),Z4156⟩,⟨⟨Z920,(R Z7412 u89 89),Z920,Z920⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3182,Z4410⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R Z7579 u89 89),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,(R (R Z2212 u11 11) u47 47),Z3524,Z4706⟩,⟨⟨Z1378,(R Z7777 u105 105),Z1378,Z1378⟩,(R (R Z2675 u114 114) u115 115),Z3769,Z6309⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z6535,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 Z1445 96),(R Z7830 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2780,Z3842⟩,⟨⟨Z618,(R Z7096 u89 89),Z618,Z618⟩,(R u96 Z1649 96),(R Z3023 u51 51),Z4222⟩,⟨⟨Z1005,Z7451,Z1005,Z1005⟩,Z1977,Z3318,Z4534⟩,⟨⟨(R u32 Z1221 32),(R Z7691 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2315,Z3618,Z5309⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z6780,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,(R (R Z1514 u85 85) u89 89),(R u55 Z2843 55),Z3874⟩,⟨⟨(R u74 Z703 74),Z7129,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1770,Z3093,Z4290⟩,⟨⟨Z1035,Z7482,Z1035,Z1035⟩,(R u48 Z2041 48),Z3395,Z4600⟩,⟨⟨Z1261,(R Z7710 u89 89),Z1261,Z1261⟩,(R u112 (R u111 Z2429 111) 112),Z3665,Z5564⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6829 u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1549 96),(R u49 Z2911 49),Z4034⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7162,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1847,Z3133,Z4352⟩,⟨⟨(R u70 Z1133 70),(R Z7524 u105 105),(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2138,Z3495,Z4668⟩,⟨⟨(R u74 Z1347 74),(R Z7734 u105 105),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u113 Z2518 113),Z3737,Z5849⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6867 u105 105),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u96 Z1600 96),Z2988,Z4164⟩,⟨⟨Z936,Z7417,Z936,Z936⟩,Z1920,Z3193,Z4432⟩,⟨⟨(R u55 Z1167 55),(R Z7586 u89 89),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u111 (R u75 Z2234 75) 111),Z3561,Z4724⟩,⟨⟨(R u75 Z1396 75),Z7790,(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u113 Z2712 113),Z3793,Z6341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z6363,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R Z1408 u89 89),(R Z7802 u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2750,Z3813⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z7071 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u96 Z1605 96),(R Z2997 u114 114),Z4186⟩,⟨⟨Z967,(R Z7435 u89 89),Z967,Z967⟩,Z1927,Z3211,Z4450⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z7598 u105 105),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u48 Z2253 48),Z3575,Z5087⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6733,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1457 96),(R Z2786 u114 114),Z3855⟩,⟨⟨(R u9 Z637 9),Z7101,(R u9 Z637 9),(R u9 Z637 9)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3049 u115 115),Z4234⟩,⟨⟨Z1018,Z7458,Z1018,Z1018⟩,(R u55 Z1993 55),Z3333,Z4550⟩,⟨⟨(R u96 Z1238 96),(R Z7697 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2341,Z3639,Z5368⟩⟩,⟨⟨⟨Z309,Z6788,Z309,Z309⟩,(R u32 Z1521 32),(R (R (R Z2891 u104 104) u119 119) u128 128),Z3880⟩,⟨⟨(R (R Z747 u11 11) u47 47),Z7139,(R (R Z747 u11 11) u47 47),(R (R Z747 u11 11) u47 47)⟩,(R (R Z1814 u67 67) u115 115),Z3105,Z4306⟩,⟨⟨Z1040,Z7493,Z1040,Z1040⟩,Z2086,Z3452,Z4624⟩,⟨⟨(R u9 Z1273 9),(R (R Z7716 u89 89) u105 105),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u112 (R u111 Z2434 111) 112),Z3684,Z5576⟩⟩,⟨⟨⟨(R u70 Z391 70),(R Z6836 u89 89),(R u70 Z391 70),(R u70 Z391 70)⟩,(R u96 Z1560 96),Z2946,Z4104⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7402,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1866 u104 104) u108 108),Z3155,Z4378⟩,⟨⟨(R u70 Z1140 70),Z7545,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R Z2159 u10 10),Z3505,Z4688⟩,⟨⟨(R u74 Z1352 74),(R Z7751 u105 105),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R (R Z2650 u50 50) u51 51),Z3760,(R Z6003 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6375 u105 105),Z184,Z184⟩,⟨(R u32 Z1424 32),(R Z7818 u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R Z2757 u50 50) u53 53),Z3823⟩,⟨⟨Z565,Z7077,Z565,Z565⟩,(R u32 Z1631 32),Z3006,Z4202⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7439 u89 89),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,Z1945,(R u111 Z3249 111),Z4470⟩,⟨⟨(R u32 Z1203 32),(R Z7612 u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2261 48),Z3593,Z5170⟩⟩,⟨⟨⟨(R u70 Z283 70),Z6739,(R u70 Z283 70),(R u70 Z283 70)⟩,(R u21 Z1483 21),(R u55 Z2807 55),Z3866⟩,⟨⟨(R Z666 u73 73),(R (R Z7121 u89 89) u105 105),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3054,Z4250⟩,⟨⟨Z1023,(R Z7469 u105 105),Z1023,Z1023⟩,(R u111 Z2018 111),Z3352,Z4564⟩,⟨⟨(R u96 Z1245 96),(R Z7702 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2359 48),Z3645,Z5402⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z6796,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u32 Z1532 32),(R u49 Z2898 49),Z3885⟩,⟨⟨(R u75 Z762 75),(R Z7152 u105 105),(R u75 Z762 75),(R u75 Z762 75)⟩,Z1820,Z3117,Z4332⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7514 u89 89),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R u9 Z2093 9),Z3463,Z4644⟩,⟨⟨Z1312,(R Z7721 u89 89),Z1312,Z1312⟩,(R u48 Z2461 48),Z3710,Z5685⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z6840,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R u32 Z1575 32),Z2962,Z4136⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7406,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1871,Z3163,Z4392⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z7550 u105 105),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,Z2189,Z3517,Z4698⟩,⟨⟨Z1362,Z7770,Z1362,Z1362⟩,Z2672,Z3764,Z6293⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6501 u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),(R Z7824 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2774,Z3830⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z7086,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,(R u96 Z1644 96),Z3018,Z4216⟩,⟨⟨Z995,Z7444,Z995,Z995⟩,(R u70 Z1960 70),(R u48 (R u32 Z3280 32) 48),Z4518⟩,⟨⟨(R u32 Z1215 32),(R Z7688 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2312,Z3614,Z5291⟩⟩,⟨⟨⟨(R u70 Z293 70),Z6746,(R u70 Z293 70),(R u70 Z293 70)⟩,Z1502,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3871⟩,⟨⟨(R Z694 u10 10),(R Z7126 u89 89),(R Z694 u10 10),(R Z694 u10 10)⟩,(R (R Z1762 u66 66) u114 114),Z3078,Z4282⟩,⟨⟨Z1029,Z7474,Z1029,Z1029⟩,(R u48 Z2035 48),Z3388,Z4584⟩,⟨⟨(R u9 Z1257 9),(R Z7706 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2363 48),Z3656,Z5417⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6807 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1546 96),(R u49 Z2907 49),Z3994⟩,⟨⟨(R u111 Z766 111),(R Z7157 u105 105),(R u111 Z766 111),(R u111 Z766 111)⟩,Z1834,(R Z3127 u53 53),Z4344⟩,⟨⟨(R u21 Z1100 21),(R Z7520 u89 89),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u9 Z2102 9),Z3488,Z4656⟩,⟨⟨Z1329,(R Z7730 u89 89),Z1329,Z1329⟩,(R u113 Z2515 113),Z3719,Z5826⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6863 u105 105),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1580 32),Z2973,Z4158⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z7413,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3184,Z4414⟩,⟨⟨(R u21 Z1162 21),(R Z7580 u89 89),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R (R Z2214 u11 11) u47 47),Z3525,Z4714⟩,⟨⟨(R Z1385 u11 11),(R Z7779 u105 105),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R (R Z2676 u114 114) u115 115),Z3771,Z6311⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z6541 u105 105),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1446 96),(R Z7831 u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2781 u114 114),Z3843⟩,⟨⟨Z621,Z7097,Z621,Z621⟩,(R u96 Z1652 96),(R Z3025 u51 51),Z4226⟩,⟨⟨Z1009,Z7453,Z1009,Z1009⟩,Z1978,Z3320,Z4536⟩,⟨⟨(R u96 Z1229 96),(R Z7692 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2318 u47 47),Z3619,Z5312⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),(R Z6782 u89 89),(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,(R (R Z1517 u85 85) u89 89),Z2866,Z3875⟩,⟨⟨(R u70 Z705 70),(R Z7130 u105 105),(R u70 Z705 70),(R u70 Z705 70)⟩,(R (R Z1786 u33 33) u51 51),(R (R Z3099 u108 108) u128 128),Z4294⟩,⟨⟨Z1036,Z7487,Z1036,Z1036⟩,(R u48 Z2044 48),Z3397,Z4604⟩,⟨⟨(R u9 Z1264 9),(R Z7711 u89 89),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u112 (R u111 Z2430 111) 112),Z3668,Z5565⟩⟩,⟨⟨⟨Z353,(R Z6830 u89 89),Z353,Z353⟩,(R u96 Z1556 96),(R u49 Z2913 49),Z4042⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7166,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1848,Z3141,Z4354⟩,⟨⟨Z1134,Z7525,Z1134,Z1134⟩,Z2141,Z3496,Z4670⟩,⟨⟨Z1348,Z7735,Z1348,Z1348⟩,(R u113 Z2519 113),Z3741,Z5852⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6868 u105 105),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u96 Z1601 96),Z2991,Z4166⟩,⟨⟨Z941,Z7418,Z941,Z941⟩,Z1922,Z3202,Z4436⟩,⟨⟨Z1180,Z7588,Z1180,Z1180⟩,(R u75 Z2235 75),Z3564,Z4726⟩,⟨⟨(R u75 Z1403 75),(R Z7797 u105 105),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u113 Z2713 113),Z3794,Z6343⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z6365,Z141,Z141⟩,⟨(R u32 Z1414 32),Z7803,(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2754,Z3817⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z7073,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R u96 Z1606 96),(R Z2998 u114 114),Z4190⟩,⟨⟨(R Z983 u67 67),(R Z7436 u89 89),(R Z983 u67 67),(R Z983 u67 67)⟩,Z1929,(R u55 Z3222 55),Z4452⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7605 u105 105),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2254 48),Z3579,Z5108⟩⟩,⟨⟨⟨(R u70 Z276 70),Z6735,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u96 Z1458 96),(R u55 Z2795 55),Z3859⟩,⟨⟨Z647,(R Z7118 u89 89),Z647,Z647⟩,Z1712,(R Z3050 u115 115),Z4238⟩,⟨⟨Z1019,Z7460,Z1019,Z1019⟩,(R u55 Z1996 55),Z3335,Z4554⟩,⟨⟨(R u96 Z1241 96),(R (R Z7698 u89 89) u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2346 u105 105) u110 110),Z3641,Z5390⟩⟩,⟨⟨⟨Z310,Z6790,Z310,Z310⟩,(R u32 Z1522 32),(R (R Z2892 u104 104) u128 128),Z3881⟩,⟨⟨(R Z748 u47 47),Z7140,(R Z748 u47 47),(R Z748 u47 47)⟩,(R (R Z1815 u67 67) u115 115),Z3108,Z4310⟩,⟨⟨Z1041,(R Z7494 u105 105),Z1041,Z1041⟩,(R u9 Z2087 9),Z3456,Z4630⟩,⟨⟨(R Z1276 u17 17),(R (R Z7717 u89 89) u105 105),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R u112 (R u111 Z2435 111) 112),Z3703,Z5586⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),(R Z6837 u89 89),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u96 Z1561 96),Z2950,Z4116⟩,⟨⟨Z883,Z7403,Z883,Z883⟩,(R Z1867 u104 104),Z3156,Z4382⟩,⟨⟨(R u70 Z1141 70),(R Z7546 u105 105),(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R Z2162 u10 10),Z3506,Z4690⟩,⟨⟨(R u74 Z1353 74),(R Z7752 u105 105),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R (R Z2651 u50 50) u51 51),Z3761,Z6115⟩⟩⟩,⟨⟨⟨⟨Z186,Z6377,Z186,Z186⟩,⟨(R u32 Z1425 32),(R Z7820 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2759 u50 50) u53 53),Z3824⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z7081,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,(R u32 Z1639 32),Z3009,Z4210⟩,⟨⟨Z989,(R Z7441 u89 89),Z989,Z989⟩,(R Z1950 u6 6),Z3250,Z4476⟩,⟨⟨(R u32 Z1206 32),(R Z7613 u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2295,Z3594,Z5177⟩⟩,⟨⟨⟨(R u70 Z287 70),Z6740,(R u70 Z287 70),(R u70 Z287 70)⟩,(R u21 Z1484 21),(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3868⟩,⟨⟨(R Z669 u73 73),(R Z7122 u89 89),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3060,Z4258⟩,⟨⟨Z1024,(R Z7471 u105 105),Z1024,Z1024⟩,(R u111 Z2021 111),Z3357,Z4568⟩,⟨⟨(R u96 Z1247 96),(R Z7703 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2360 48),Z3647,Z5407⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6797,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u32 Z1533 32),(R u49 Z2901 49),Z3886⟩,⟨⟨(R u111 (R u75 Z763 75) 111),(R Z7153 u105 105),(R u111 (R u75 Z763 75) 111),(R u111 (R u75 Z763 75) 111)⟩,Z1821,Z3118,Z4336⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z7515 u89 89) u105 105),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2095,Z3464,Z4646⟩,⟨⟨Z1316,(R Z7724 u89 89),Z1316,Z1316⟩,(R u48 Z2467 48),Z3713,Z5686⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6841 u105 105),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u32 Z1576 32),Z2965,Z4150⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7409,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1873,Z3179,Z4398⟩,⟨⟨(R u21 Z1159 21),(R Z7551 u105 105),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2192,Z3519,Z4700⟩,⟨⟨Z1369,Z7775,Z1369,Z1369⟩,Z2673,Z3765,(R Z6305 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6503 u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),(R Z7825 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2775,Z3831⟩,⟨⟨(R u75 Z599 75),(R Z7088 u105 105),(R u75 Z599 75),(R u75 Z599 75)⟩,(R u96 Z1645 96),(R Z3020 u51 51),Z4218⟩,⟨⟨Z997,(R Z7446 u105 105),Z997,Z997⟩,(R u70 Z1969 70),(R u48 (R u32 Z3283 32) 48),Z4522⟩,⟨⟨(R u32 Z1216 32),(R Z7689 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2313,Z3615,Z5302⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z6747,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,Z1508,Z2840,Z3872⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z7127 u89 89),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,(R (R Z1763 u66 66) u114 114),Z3080,Z4286⟩,⟨⟨Z1031,Z7478,Z1031,Z1031⟩,(R u48 Z2038 48),Z3390,Z4586⟩,⟨⟨Z1258,(R Z7707 u89 89),Z1258,Z1258⟩,(R u48 Z2364 48),Z3661,Z5525⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6811 u105 105),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1547 96),(R u49 Z2908 49),Z4018⟩,⟨⟨(R u75 Z767 75),Z7158,(R u75 Z767 75),(R u75 Z767 75)⟩,Z1838,(R Z3131 u53 53),Z4346⟩,⟨⟨(R u21 Z1102 21),(R Z7521 u89 89),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2104 u33 33),Z3489,Z4658⟩,⟨⟨(R Z1330 u10 10),(R Z7731 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u113 Z2516 113),Z3733,Z5827⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6864 u105 105),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u32 Z1582 32),Z2984,Z4160⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z7415,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,Z1899,Z3189,Z4418⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R (R Z7581 u89 89) u105 105),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,(R u111 Z2232 111),Z3553,Z4716⟩,⟨⟨(R u75 Z1394 75),(R Z7780 u105 105),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R (R Z2677 u114 114) u115 115),Z3773,(R Z6321 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z6543 u105 105),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1450 96),(R Z7832 u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2782 u114 114),Z3849⟩,⟨⟨(R u9 Z630 9),Z7098,(R u9 Z630 9),(R u9 Z630 9)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3044,Z4228⟩,⟨⟨Z1014,(R Z7454 u105 105),Z1014,Z1014⟩,Z1984,Z3322,Z4538⟩,⟨⟨(R u96 Z1232 96),(R Z7694 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z2319 u47 47),Z3632,Z5333⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z6784,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,(R (R Z1518 u85 85) u89 89),Z2879,Z3876⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z7131,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z3101 u108 108) u128 128),Z4296⟩,⟨⟨Z1037,Z7488,Z1037,Z1037⟩,(R u48 Z2048 48),Z3434,Z4614⟩,⟨⟨(R u9 Z1266 9),(R (R Z7712 u89 89) u105 105),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u112 (R u111 Z2431 111) 112),Z3670,Z5570⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z6831 u89 89),(R Z377 u6 6),(R Z377 u6 6)⟩,(R u96 Z1557 96),(R u113 Z2921 113),Z4044⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7171,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1854,Z3152,Z4358⟩,⟨⟨(R u70 Z1137 70),(R Z7532 u105 105),(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2144,Z3498,Z4674⟩,⟨⟨(R u74 Z1349 74),(R Z7741 u105 105),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3756,Z5862⟩⟩,⟨⟨⟨(R u75 Z545 75),Z6871,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u96 Z1602 96),(R Z2993 u114 114),Z4174⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7421,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z1923,(R (R Z3207 u110 110) u128 128),Z4438⟩,⟨⟨Z1191,Z7589,Z1191,Z1191⟩,(R u48 Z2243 48),Z3566,Z4730⟩,⟨⟨Z1404,(R Z7798 u105 105),Z1404,Z1404⟩,(R u113 Z2724 113),Z3799,(R Z6357 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20801 ok20801)
