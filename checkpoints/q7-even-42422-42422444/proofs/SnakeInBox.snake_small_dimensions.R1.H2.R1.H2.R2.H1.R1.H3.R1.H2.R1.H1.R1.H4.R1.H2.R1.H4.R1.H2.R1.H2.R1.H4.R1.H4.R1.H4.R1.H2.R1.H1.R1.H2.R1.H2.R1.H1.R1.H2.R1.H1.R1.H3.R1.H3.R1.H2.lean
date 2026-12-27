import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s20730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043618178033072422952) (lf 57349) (lf 57349)) (node (lf 30239992635415) (lf 891787497708077064) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 1126035154961088550) (lf 8120901657) (lf 8120901657)) (lf 3211543)) (node (node (lf 927837191354318991) (lf 9372026969911710318676) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1056831) (lf 891789699281633292) (lf 1056831) (lf 1056831)) (node (lf 761945) (lf 1098993765584797778) (lf 761945) (lf 761945)) (lf 3293515)) (node (node (lf 7969822190145161576596) (lf 1098966829697499156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 181425459019851) (lf 1098959680723795988) (lf 181425459019851) (lf 181425459019851)) (lf 140753663295664) (lf 8043483056850111528976)) (node (node (lf 7046766601) (lf 108862456561734) (lf 7046766601) (lf 7046766601)) (node (lf 185823237144659) (lf 7453376400973216923670) (lf 185823237144659) (lf 185823237144659)) (lf 138004481663163) (lf 6863008536317934354460))) (node (node (node (lf 1543626759) (lf 9371765743541136310324) (lf 1543626759) (lf 1543626759)) (node (lf 3825541145) (lf 891787500258377736) (lf 3825541145) (lf 3825541145)) (node (lf 8255135827) (lf 111057922768946) (lf 8255135827) (lf 8255135827)) (lf 3195173)) (node (node (lf 1728663) (lf 17247862817) (lf 1728663) (lf 1728663)) (node (lf 2105505) (lf 909805195020779534) (lf 2105505) (lf 2105505)) (lf 2105553) (lf 3375457)) (node (node (lf 121506572181645) (lf 88520753250326) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551661581) (lf 9002893894868871446548) (lf 59928551661581) (lf 59928551661581)) (lf 139104664576213) (lf 6862891440528599253016)) (node (node (lf 7315234829) (lf 1157562557281550418) (lf 7315234829) (lf 7315234829)) (node (lf 64327672045637) (lf 1098960780235964438) (lf 64327672045637) (lf 64327672045637)) (lf 2089087) (lf 8855419025868775440412))) (node (node (node (lf 92369178460297) (lf 9371909859828724056118) (lf 92369178460297) (lf 92369178460297)) (node (lf 1007675) (lf 7231790286609372577804) (lf 1007675) (lf 1007675)) (node (lf 6241869853) (lf 891820485607211076) (lf 6241869853) (lf 6241869853)) (lf 3326251)) (node (node (lf 99516339658901) (lf 88520081686540) (lf 99516339658901) (lf 99516339658901)) (node (lf 5302198343) (lf 882783599270068238) (lf 5302198343) (lf 5302198343)) (lf 7584161865) (lf 3539313)) (node (node (lf 999887088878010510) (lf 141303753916454) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 114912858300615) (lf 945837292856688660) (lf 114912858300615) (lf 114912858300615)) (lf 69827109511223) (lf 8043618169236979400728)) (node (node (lf 3288719377) (lf 630578717978099720) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406036) (lf 945863679390810150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105585) (lf 6862999530218191224862))) (node (node (node (lf 94568470151309) (lf 9372026955618059157562) (lf 94568470151309) (lf 94568470151309)) (node (lf 16980091061) (lf 909804095509151756) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 108858899759174) (lf 6376087631) (lf 6376087631)) (lf 3473729)) (node (node (lf 10256777044239291965446) (lf 945844441963970574) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 57729259970569) (lf 675621311321653268) (lf 57729259970569) (lf 57729259970569)) (lf 1639371844329504812) (lf 3309947)) (node (node (lf 160532187676712) (lf 141304022384690) (lf 160532187676712) (lf 160532187676712)) (node (lf 5436465169) (lf 1125982378402299926) (lf 5436465169) (lf 5436465169)) (lf 113643749955257345633878072) (lf 9150296715071022415900)) (node (node (lf 3557187605) (lf 675614713446580232) (lf 3557187605) (lf 3557187605)) (node (lf 135804116164759) (lf 1098989367538040870) (lf 135804116164759) (lf 135804116164759)) (lf 3383707) (lf 8043681222930297585694)))) (node (node (node (node (lf 73733) (lf 9372080988917983051816) (lf 73733) (lf 73733)) (node (lf 93696104730989123407757334) (lf 74774038855688) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 107759387836466) (lf 14564368585) (lf 14564368585)) (lf 3473689)) (node (node (lf 44533509398537) (lf 9372081014206750490710) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564849) (lf 76973062553612) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 134148204101736) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162451)) (node (node (lf 6107160605) (lf 88520752676886) (lf 6107160605) (lf 6107160605)) (node (lf 1053962173398221003) (lf 891794094777843732) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16846348531) (lf 7895918111459421437968)) (node (node (lf 11812544648) (lf 1157540566511796298) (lf 11812544648) (lf 11812544648)) (node (lf 14430150867) (lf 9002902903167637831702) (lf 14430150867) (lf 14430150867)) (lf 9372081034554964132026) (lf 7600896313666168111132))) (node (node (node (lf 4764917767) (lf 9298077846437966217268) (lf 4764917767) (lf 4764917767)) (node (lf 16711622839) (lf 9076707886164538376200) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 115455700910130) (lf 122610245066955) (lf 122610245066955)) (lf 3326245)) (node (node (lf 46731190542357) (lf 725162012505718792) (lf 46731190542357) (lf 46731190542357)) (node (lf 1459212463857270853) (lf 1098956382188912654) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1990885) (lf 3490145)) (node (node (lf 8117414157133615890572) (lf 1125988427595989014) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 121509793849541) (lf 891794097059708948) (lf 121509793849541) (lf 121509793849541)) (lf 136905641074869) (lf 6862900447727854010392)) (node (node (lf 11812577420) (lf 137449758998632) (lf 11812577420) (lf 11812577420)) (node (lf 119311307530437) (lf 1125982378402873366) (lf 119311307530437) (lf 119311307530437)) (lf 14093889002893308837950) (lf 9372026939125384740892))) (node (node (node (lf 900812294652559497) (lf 9372080996614564446262) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 137451705696443) (lf 666609717644263436) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369933) (lf 9224281871739832057924) (lf 8389369933) (lf 8389369933)) (lf 3195187)) (node (node (lf 954862087519273109) (lf 88520082128908) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4899528711) (lf 891790798793261070) (lf 4899528711) (lf 4899528711)) (lf 66528037642313) (lf 3342709)) (node (node (lf 1318945) (lf 108862456250418) (lf 1318945) (lf 1318945)) (node (lf 122609439695047) (lf 1125981278891212820) (lf 122609439695047) (lf 122609439695047)) (lf 7986667575) (lf 9372080980121890029592)) (node (node (lf 7583703057) (lf 639585916427550728) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1107993268392067110) (lf 1761367) (lf 1761367)) (lf 3227907) (lf 8043600158137004769310))) (node (node (node (lf 918828892453732493) (lf 9371927884122838220872) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228341807) (lf 1098955282677284876) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 1126008766681940038) (lf 6376054815) (lf 6376054815)) (lf 3178821)) (node (node (lf 12282224791) (lf 1157559254183215118) (lf 12282224791) (lf 12282224791)) (node (lf 119310502125765) (lf 675621314945531924) (lf 119310502125765) (lf 119310502125765)) (lf 17114685647) (lf 3416479)) (node (node (lf 3691323431) (lf 141300398358596) (lf 3691323431) (lf 3691323431)) (node (lf 7583965201) (lf 945838390623223830) (lf 7583965201) (lf 7583965201)) (lf 1153058410315055288) (lf 6715371533333206204444)) (node (node (lf 7852171285) (lf 675614717875765256) (lf 7852171285) (lf 7852171285)) (node (lf 9076798002144061571270) (lf 115455969345574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326221) (lf 8043744273325080887326)))) (node (node (node (node (lf 4630618117) (lf 8043618180232095678508) (lf 4630618117) (lf 4630618117)) (node (lf 135252279746710) (lf 7305793433487435923464) (lf 135252279746710) (lf 135252279746710)) (node (lf 1794139) (lf 945864778902454322) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 79724190736521) (lf 9372063002007264231514) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548465) (lf 7305577264003856629774) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 1126035154961088616) (lf 1826977) (lf 1826977)) (lf 3293523)) (node (node (lf 155037179559964) (lf 1157532866440626198) (lf 155037179559964) (lf 155037179559964)) (node (lf 128657491869899) (lf 81371108622356) (lf 128657491869899) (lf 128657491869899)) (lf 68727597867093) (lf 9371765723749927010320)) (node (node (lf 19998818348) (lf 1107996569813041226) (lf 19998818348) (lf 19998818348)) (node (lf 1089990970954121427) (lf 909809595080851478) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 68727732084845) (lf 8855274910680699322396))) (node (node (node (lf 13745036271621) (lf 9298140896832749518900) (lf 13745036271621) (lf 13745036271621)) (node (lf 16711622809) (lf 1107960283043528712) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867210) (lf 7248609330) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424553)) (node (node (lf 10182836931263069331460) (lf 1157532865501102088) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 117111747322053) (lf 909805195020877838) (lf 117111747322053) (lf 117111747322053)) (lf 16376438980) (lf 3178861)) (node (node (lf 6375596055) (lf 141300532297766) (lf 6375596055) (lf 6375596055)) (node (lf 121509793800333) (lf 9224263830953043476500) (lf 121509793800333) (lf 121509793800333)) (lf 134705544077493) (lf 6715371531134182948888)) (node (node (lf 3288719375) (lf 137449758998636) (lf 3288719375) (lf 3288719375)) (node (lf 134704470319253) (lf 115454224252966) (lf 134704470319253) (lf 134704470319253)) (lf 2105473) (lf 7895963155152276619294))) (node (node (node (lf 42334217707533) (lf 9298077849736501100602) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124061) (lf 7231799293808627335180) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 107759388131396) (lf 14832853197) (lf 14832853197)) (lf 3326259)) (node (node (lf 47830836387863) (lf 1107974028415385612) (lf 47830836387863) (lf 47830836387863)) (node (lf 118211393167559) (lf 9224281842053018107918) (lf 118211393167559) (lf 118211393167559)) (lf 2056427) (lf 3449251)) (node (node (lf 270353) (lf 10805379122) (lf 270353) (lf 270353)) (node (lf 122609439694991) (lf 882787994900414486) (lf 122609439694991) (lf 122609439694991)) (lf 1144050661371822294) (lf 6641539521041959993372)) (node (node (lf 16174686383) (lf 5534689829625983565832) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 108858631045158) (lf 65426780905495) (lf 65426780905495)) (lf 3318163) (lf 7600896314765679738910))) (node (node (node (lf 25840603750407) (lf 9298140910026889052236) (lf 25840603750407) (lf 25840603750407)) (node (lf 4228309023) (lf 945832893065084940) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 111057923014730) (lf 14967070927) (lf 14967070927)) (lf 3211591)) (node (node (lf 13745439023113) (lf 88520618557460) (lf 13745439023113) (lf 13745439023113)) (node (lf 972891882211819716) (lf 9224047658170929299476) (lf 972891882211819716) (lf 972891882211819716)) (lf 139654084772014) (lf 3383707)) (node (node (lf 3154436103) (lf 1107993271278157892) (lf 3154436103) (lf 3154436103)) (node (lf 14027448465) (lf 1107967979624480790) (lf 14027448465) (lf 14027448465)) (lf 69827377979451) (lf 6862963500321660567580)) (node (node (lf 1098981675520925844) (lf 909801896485896200) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5973401685) (lf 134148204068902) (lf 5973401685) (lf 5973401685)) (lf 3440913) (lf 9371927861033094037534)))) (node (node (node (node (lf 1006706695) (lf 9372026947921477763116) (lf 1006706695) (lf 1006706695)) (node (lf 8120639543) (lf 9076680864566774104072) (lf 8120639543) (lf 8120639543)) (node (lf 6376087627) (lf 1107994367903711282) (lf 6376087627) (lf 6376087627)) (lf 3490077)) (node (node (lf 7674638256168252850312) (lf 9372081032898448162936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515681) (lf 675618016410648590) (lf 1515681) (lf 1515681)) (lf 1810593) (lf 3359063)) (node (node (lf 1946329101) (lf 1157536164975558678) (lf 1946329101) (lf 1946329101)) (node (lf 42336231399437) (lf 7305793440084505690132) (lf 42336231399437) (lf 42336231399437)) (lf 1675407239156768852) (lf 9372080975723843518480)) (node (node (lf 401453) (lf 141301337882706) (lf 401453) (lf 401453)) (node (lf 64327135158341) (lf 9224281846451064619030) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672121417788) (lf 9371846795140289593372))) (node (node (node (lf 92919001391241) (lf 9150422830154240180278) (lf 92919001391241) (lf 92919001391241)) (node (lf 8254906427) (lf 639588119879991308) (lf 8254906427) (lf 8254906427)) (node (lf 1126021967331868874) (lf 134148204101682) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195179)) (node (node (lf 14295441557) (lf 1098966828892192776) (lf 14295441557) (lf 14295441557)) (node (lf 125358017413317) (lf 1107963581577969678) (lf 125358017413317) (lf 125358017413317)) (lf 974919) (lf 3441009)) (node (node (lf 34636696838159) (lf 115459526115366) (lf 34636696838159) (lf 34636696838159)) (node (lf 1695823) (lf 9002920916466635718676) (lf 1695823) (lf 1695823)) (lf 9298262528114529304756) (lf 6862999526919656341528)) (node (node (lf 11879702671) (lf 1126035157578367094) (lf 11879702671) (lf 11879702671)) (node (lf 121510330671253) (lf 135247849472038) (lf 121510330671253) (lf 121510330671253)) (lf 1056881) (lf 7895981169550786134046))) (node (node (node (lf 9887797121271134789636) (lf 8855419042361449857082) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4094009373) (lf 675616917167456268) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 909835983359918150) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 47832447049751) (lf 88520215805966) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 1098956382189453326) (lf 1646665) (lf 1646665)) (lf 68727060930605) (lf 3187075)) (node (node (lf 1319057) (lf 134151224066098) (lf 1319057) (lf 1319057)) (node (lf 13893165199) (lf 82470351716374) (lf 13893165199) (lf 13893165199)) (lf 1144050111280234678) (lf 7822131141761518780444)) (node (node (lf 168229171789875) (lf 7305577260705321746440) (lf 168229171789875) (lf 168229171789875)) (node (lf 135804250415255) (lf 1126008766681628710) (lf 135804250415255) (lf 135804250415255)) (lf 3449251) (lf 8855274911780210950174))) (node (node (node (lf 113811198713999) (lf 9372062994310682837068) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226783) (lf 7305793435686459179020) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 1126010965705195594) (lf 17114587351) (lf 17114587351)) (lf 3539273)) (node (node (lf 84122774184073) (lf 909815645347594260) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663051) (lf 909808493555662868) (lf 1663051) (lf 1663051)) (lf 62129722695729) (lf 6346364587667236257808)) (node (node (lf 2751782921) (lf 945864784204152902) (lf 2751782921) (lf 2751782921)) (node (lf 14027399313) (lf 7748515298953851863062) (lf 14027399313) (lf 14027399313)) (lf 1702429936633724986) (lf 6862999529118679597084)) (node (node (lf 1499191) (lf 1098953083654029320) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 135247849947174) (lf 8120901717) (lf 8120901717)) (lf 3178773) (lf 7822230227550390878248))))) (node (node (node (node (node (lf 17314136068) (lf 9371846801737359360040) (lf 17314136068) (lf 17314136068)) (node (lf 65424633258023) (lf 909801896485994504) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384981) (lf 909834881834975282) (lf 14564384981) (lf 14564384981)) (lf 3277079)) (node (node (lf 113261375897743) (lf 9372081013107238862932) (lf 113261375897743) (lf 113261375897743)) (node (lf 96718788214909369626001440) (lf 909804097791148044) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 1108000964973756498) (lf 761937) (lf 761937)) (lf 3342667)) (node (node (lf 7969822190145161576584) (lf 1157559254585868308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 120410416455883) (lf 1107966880112754708) (lf 120410416455883) (lf 120410416455883)) (lf 16577896691) (lf 6346391609265000529936)) (node (node (lf 57727649128457) (lf 141300532609094) (lf 57727649128457) (lf 57727649128457)) (node (lf 185823505580115) (lf 7748524306153106620438) (lf 185823505580115) (lf 185823505580115)) (lf 9372081034555501134042) (lf 8043600157037493141532))) (node (node (node (lf 2617368583) (lf 7822257255745224917044) (lf 2617368583) (lf 2617368583)) (node (lf 8120639529) (lf 909801898499457032) (lf 8120639529) (lf 8120639529)) (node (lf 8255135819) (lf 1098989367538040882) (lf 8255135819) (lf 8255135819)) (lf 3227941)) (node (node (lf 14094090388) (lf 141303619682337) (lf 14094090388) (lf 14094090388)) (node (lf 9445588753034933305504) (lf 945833992576614414) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1712289) (lf 3408225)) (node (node (lf 846764701413179532) (lf 141297311383574) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 100344237589254090412032012) (lf 9076680871163843870740) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664576181) (lf 8043483061248158040088)) (node (node (lf 7315234829) (lf 17247862888) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 1107967979624923158) (lf 64327135043605) (lf 64327135043605)) (lf 14093889002893577470014) (lf 9150566931048665137180))) (node (node (node (lf 109961364504713) (lf 9371927874227233570870) (lf 109961364504713) (lf 109961364504713)) (node (lf 12752224443) (lf 7305577262904345001996) (lf 12752224443) (lf 12752224443)) (node (lf 6241820749) (lf 9224263857341322543172) (lf 6241820749) (lf 6241820749)) (lf 3457327)) (node (node (lf 117108525703317) (lf 882794047046451212) (lf 117108525703317) (lf 117108525703317)) (node (lf 43435608825863) (lf 9076680867865308987406) (lf 43435608825863) (lf 43435608825863)) (lf 7584161833) (lf 3178869)) (node (node (lf 999903581619609750) (lf 137449758998566) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14027448523) (lf 81371109064724) (lf 14027448523) (lf 14027448523)) (lf 66528440148023) (lf 8043744270026546003992)) (node (node (lf 7583703085) (lf 7305541231908302716936) (lf 7583703085) (lf 7583703085)) (node (lf 9002984002601856041108) (lf 107759119400998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162371) (lf 7822230222052832739358))) (node (node (node (lf 112160656195725) (lf 9372080998813587701818) (lf 112160656195725) (lf 112160656195725)) (node (lf 12684992669) (lf 945832893064986636) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 1098987168515031110) (lf 8523604059) (lf 8523604059)) (lf 3506497)) (node (node (lf 10671562903) (lf 1157540562485264398) (lf 10671562903) (lf 10671562903)) (node (lf 99135754527527676485877768) (lf 7231799298206673846292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1639378441399271468) (lf 3342715)) (node (node (lf 160531650772996) (lf 891820489163980868) (lf 160531650772996) (lf 160531650772996)) (node (lf 7583965261) (lf 882787994900512790) (lf 7583965261) (lf 7583965261)) (lf 136905775554777) (lf 9297870667660967264284)) (node (node (lf 7852171315) (lf 675614714251886600) (lf 7852171315) (lf 7852171315)) (node (lf 135804653068487) (lf 1107996566926999590) (lf 135804653068487) (lf 135804653068487)) (lf 3178765) (lf 7896125284738862252062)))) (node (node (node (node (lf 4630585349) (lf 9297969755648862617644) (lf 4630585349) (lf 4630585349)) (node (lf 104465954168982) (lf 1098953083654127624) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711885001) (lf 1107993268392067122) (lf 16711885001) (lf 16711885001)) (lf 3490073)) (node (node (lf 82209907429036952849072140) (lf 9298239996915272777818) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564833) (lf 1098955282677825548) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 135247849947240) (lf 1827037) (lf 1827037)) (lf 3195219)) (node (node (lf 6107389981) (lf 141297310810134) (lf 6107389981) (lf 6107389981)) (node (lf 119860593524939) (lf 909808493555761172) (lf 119860593524939) (lf 119860593524939)) (lf 16577880275) (lf 8043492064049366286352)) (node (node (lf 12349415560) (lf 111061479784522) (lf 12349415560) (lf 12349415560)) (node (lf 14698586323) (lf 9076689879462610255894) (lf 14698586323) (lf 14698586323)) (lf 9298289549712696230074) (lf 7822257242551085383708))) (node (node (node (lf 4765048839) (lf 9298086853637220974644) (lf 4765048839) (lf 4765048839)) (node (lf 12416622761) (lf 945830695518486536) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 115455969345586) (lf 138003676356811) (lf 138003676356811)) (lf 3211559)) (node (node (lf 46732801155093) (lf 1157507576733286408) (lf 46732801155093) (lf 46732801155093)) (node (lf 1459208065542299652) (lf 1107963581577871374) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1990891) (lf 3514795)) (node (node (lf 1302559) (lf 3355754529) (lf 1302559) (lf 1302559)) (node (lf 112713566560397) (lf 891794097328144404) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461525) (lf 8043492068447412797464)) (node (node (lf 12617883788) (lf 141304022384744) (lf 12617883788) (lf 12617883788)) (node (lf 121510330785989) (lf 107756703334438) (lf 121510330785989) (lf 121510330785989)) (lf 17114816759) (lf 9372062967922403770396))) (node (node (node (lf 1155085) (lf 8043681238323460374586) (lf 1155085) (lf 1155085)) (node (lf 16778756283) (lf 9002677717688710758412) (lf 16778756283) (lf 16778756283)) (node (lf 6241755165) (lf 945863680867319876) (lf 6241755165) (lf 6241755165)) (lf 3227955)) (node (node (lf 1237015) (lf 141296640262156) (lf 1237015) (lf 1237015)) (node (lf 47834057990151) (lf 909805197034340366) (lf 47834057990151) (lf 47834057990151)) (lf 66528037642281) (lf 3252619)) (node (node (lf 270367) (lf 141300532297778) (lf 270367) (lf 270367)) (node (lf 13893198023) (lf 1098959680724369428) (lf 13893198023) (lf 13893198023)) (lf 140204444672215) (lf 6198817663272125448220)) (node (node (lf 11879702701) (lf 639585917232857096) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003847) (lf 1126007667169984550) (lf 65426781003847) (lf 65426781003847)) (lf 3252619) (lf 9371765731446508404766))) (node (node (node (lf 1171471) (lf 9372026963314640552008) (lf 1171471) (lf 1171471)) (node (lf 4228341791) (lf 1107962482066243596) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 945866979402203210) (lf 8523604047) (lf 8523604047)) (lf 3227973)) (node (node (lf 14429708439) (lf 1107974028549603342) (lf 14429708439) (lf 14429708439)) (node (lf 110514274869385) (lf 675621315213967380) (lf 110514274869385) (lf 110514274869385)) (lf 17114685615) (lf 3506557)) (node (node (lf 2751782919) (lf 107762944933956) (lf 2751782919) (lf 2751782919)) (node (lf 14027448525) (lf 82470351814678) (lf 14027448525) (lf 14027448525)) (lf 1153058410180837560) (lf 8043537106642709839900)) (node (node (lf 93091568025198314593337364) (lf 9076473698983914684424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 1098993765584617510) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211535) (lf 8855419026968287068190)))) (node (node (node (node (lf 172037) (lf 9371783753541599313964) (lf 172037) (lf 172037)) (node (lf 135252682399894) (lf 7453367386077380771848) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869899) (lf 108858631045170) (lf 6241869899) (lf 6241869899)) (lf 3293467)) (node (node (lf 114908697059469) (lf 9372081016405773746266) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548449) (lf 9224038647673139658766) (lf 1548449) (lf 1548449)) (lf 1810649) (lf 3342675)) (node (node (lf 155037179789340) (lf 891801246972297238) (lf 155037179789340) (lf 155037179789340)) (node (lf 1679437) (lf 1098959680723894292) (lf 1679437) (lf 1679437)) (lf 68727597867061) (lf 7822257235954015617040)) (node (node (lf 19998916652) (lf 1157560357721391178) (lf 19998916652) (lf 19998916652)) (node (lf 1744981) (lf 909809595349286934) (lf 1744981) (lf 1744981)) (lf 68727732084797) (lf 9150422815860589019164))) (node (node (node (lf 22541666230281) (lf 9372026952319524274228) (lf 22541666230281) (lf 22541666230281)) (node (lf 1531963) (lf 1125974681821446152) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051474) (lf 134148204068914) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3506473)) (node (node (lf 10182981059645553156100) (lf 1157533965012746248) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 125907840344261) (lf 945833992576712718) (lf 125907840344261) (lf 125907840344261)) (lf 974953) (lf 3244397)) (node (node (lf 4228112399) (lf 111061479538726) (lf 4228112399) (lf 4228112399)) (node (lf 990906280989769924) (lf 7748542319452104507412) (lf 990906280989769924) (lf 990906280989769924)) (lf 9298276040563618513108) (lf 7895963151853741735960)) (node (node (lf 3154436111) (lf 141304022384748) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771141) (lf 6979731494) (lf 134704738771141) (lf 134704738771141)) (lf 1056895) (lf 8043537107742221467678))) (node (node (node (lf 42334217805837) (lf 9371873833230728282170) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107771) (lf 7305586270103599759372) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 1107993268392362052) (lf 16980353243) (lf 16980353243)) (lf 3391797)) (node (node (lf 30238247673863) (lf 725160913396727822) (lf 30238247673863) (lf 30238247673863)) (node (lf 13826064583) (lf 945833994053369870) (lf 13826064583) (lf 13826064583)) (lf 1925323) (lf 3473785)) (node (node (lf 1319071) (lf 17247830066) (lf 1319071) (lf 1319071)) (node (lf 13893197967) (lf 891795194289373206) (lf 13893197967) (lf 13893197967)) (lf 1144050661371822262) (lf 6862900449926877265948)) (node (node (lf 11879686289) (lf 666607514191822856) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 108858899480614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211) (lf 7822257243650597011486))) (node (node (node (lf 43433863536647) (lf 9150666036628746534988) (lf 43433863536647) (lf 43433863536647)) (node (lf 8523341879) (lf 76972793675788) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 1098989367538286666) (lf 17114587355) (lf 17114587355)) (lf 3424585)) (node (node (lf 84628054252200188107210772) (lf 141297176690708) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7969930299079227113608) (lf 81367216209940) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 131957100495022) (lf 3408255)) (node (node (lf 3691307015) (lf 1157562556342026308) (lf 3691307015) (lf 3691307015)) (node (lf 14027432137) (lf 1125982378402398230) (lf 14027432137) (lf 14027432137)) (lf 68727731871803) (lf 7527046286976412385308)) (node (node (lf 134152768102548) (lf 945830694041731080) (lf 134152768102548) (lf 134152768102548)) (node (lf 8120901719) (lf 135247849914406) (lf 8120901719) (lf 8120901719)) (lf 3457297) (lf 9372026940224896368670)))) (node (node (node (node (lf 1543577607) (lf 9372080991117006307372) (lf 1543577607) (lf 1543577607)) (node (lf 3825639465) (lf 9224254817156718952456) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 1126008766681628722) (lf 8255168603) (lf 8255168603)) (lf 3359007)) (node (node (lf 7674638256168252833928) (lf 88520619204628) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105529) (lf 78068681326606) (lf 2105529) (lf 2105529)) (lf 1777873) (lf 3424599)) (node (node (lf 6241361941) (lf 945844442500841494) (lf 6241361941) (lf 6241361941)) (node (lf 59928551710733) (lf 7453367392674450538516) (lf 59928551710733) (lf 59928551710733)) (lf 1675407239156768820) (lf 5829873772398985314328)) (node (node (lf 7315267629) (lf 141301337915474) (lf 7315267629) (lf 7315267629)) (node (lf 46734814781461) (lf 945838392099880982) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792886373586534460) (lf 8043699236229295472668))) (node (node (node (lf 110511187435657) (lf 9371846809433940754486) (lf 110511187435657) (lf 110511187435657)) (node (lf 483379) (lf 5534689831825006821388) (lf 483379) (lf 483379)) (node (lf 6241869909) (lf 7453376426261984362564) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 12147990677) (lf 725157614727577612) (lf 12147990677) (lf 12147990677)) (node (lf 125358554284229) (lf 7305793436785970806798) (lf 125358554284229) (lf 125358554284229)) (lf 974887) (lf 3457393)) (node (node (lf 52228882882575) (lf 10805379110) (lf 52228882882575) (lf 52228882882575)) (node (lf 43435743043599) (lf 9076707892761608142868) (lf 43435743043599) (lf 43435743043599)) (lf 9298276040562678857908) (lf 8043591147639215128600)) (node (node (lf 104465417232526) (lf 1157562559697469558) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704470204565) (lf 137447141163046) (lf 134704470204565) (lf 134704470204565)) (lf 2105599) (lf 8043555122140730982430))) (node (node (node (lf 112710479126669) (lf 9150566947541339553850) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107757) (lf 9002686724887965515788) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 909835983628353606) (lf 16980353229) (lf 16980353229)) (lf 3375425)) (node (node (lf 47832446984199) (lf 1157532865903755278) (lf 47832446984199) (lf 47832446984199)) (node (lf 57729259987013) (lf 1107963581578412046) (lf 57729259987013) (lf 57729259987013)) (lf 62129722466349) (lf 3219847)) (node (node (lf 3557138473) (lf 135250735710258) (lf 3557138473) (lf 3557138473)) (node (lf 8191291231262545068174) (lf 82470620151830) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528440393833) (lf 7895918118056491204636)) (node (node (lf 168229171806259) (lf 7453151213295266594824) (lf 168229171806259) (lf 168229171806259)) (node (lf 122609976631495) (lf 945866977925742630) (lf 122609976631495) (lf 122609976631495)) (lf 3482023) (lf 9150422816960100646942))) (node (node (node (lf 95668115996815) (lf 9372081008709192351820) (lf 95668115996815) (lf 95668115996815)) (node (lf 17114325167) (lf 882782499758440460) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 9076897073632771997770) (lf 14967038111) (lf 14967038111)) (lf 3162443)) (node (node (lf 119307280507017) (lf 88520618999828) (lf 119307280507017) (lf 119307280507017)) (node (lf 50033081294923) (lf 945837291111497748) (lf 50033081294923) (lf 50033081294923)) (lf 13577380161132188794928) (lf 5829873768000938803216)) (node (node (lf 7046766631) (lf 1157540566243360838) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 882787997316579350) (lf 1728595) (lf 1728595)) (lf 140204713140459) (lf 7822230220953321111580)) (node (node (lf 31339772796951) (lf 1107960283042988040) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385241) (lf 137447141638182) (lf 5973385241) (lf 5973385241)) (lf 3277077) (lf 7896026211044618059816))))) (node (node (node (node (node (lf 872488965) (lf 9371864816135868874792) (lf 872488965) (lf 872488965)) (node (lf 65424633258007) (lf 945830694041829384) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384969) (lf 945863679390810162) (lf 14564384969) (lf 14564384969)) (lf 3408153)) (node (node (lf 1187857) (lf 9372026971011221946454) (lf 1187857) (lf 1187857)) (node (lf 1564861) (lf 9076707888363561631756) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 1126015363751673938) (lf 729169) (lf 729169)) (lf 3457357)) (node (node (lf 7969822190145161560200) (lf 1107974028952256532) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 129206509478091) (lf 1125981278890672148) (lf 129206509478091) (lf 129206509478091)) (lf 16846332147) (lf 6862900443329807499280)) (node (node (lf 89464347826477860678582280) (lf 1098987171535028294) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 185823505596499) (lf 891795196571336726) (lf 185823505596499) (lf 185823505596499)) (lf 9372081034555501134010) (lf 9371765730346996776988))) (node (node (node (lf 4764852231) (lf 7896044232040197341236) (lf 4764852231) (lf 4764852231)) (node (lf 8120639513) (lf 909801898767892488) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 1107996566926999602) (lf 121510733439179) (lf 121510733439179)) (lf 3260709)) (node (node (lf 1220629) (lf 725156514947497992) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 78072305205262) (lf 1613893) (lf 1613893)) (lf 9445732885817342951584) (lf 3440993)) (node (node (lf 990895282853224596) (lf 1098966829831716886) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 114912724082885) (lf 9224254823753788719124) (lf 114912724082885) (lf 114912724082885)) (lf 139104933028053) (lf 6198817661073102192664)) (node (node (lf 103365905588364) (lf 141303619682408) (lf 103365905588364) (lf 103365905588364)) (node (lf 102762089264516544363790356) (lf 1125982378402840598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 115457138711704186634616894) (lf 9298140883638609985564))) (node (node (node (lf 109962438246537) (lf 9372026953419035902006) (lf 109962438246537) (lf 109962438246537)) (node (lf 137451705696443) (lf 7453151215494289850380) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369941) (lf 7748542345840383574084) (lf 8389369941) (lf 8389369941)) (lf 3506479)) (node (node (lf 117110136316053) (lf 891801246301208588) (lf 117110136316053) (lf 117110136316053)) (node (lf 5839069255) (lf 7748524301755060109326) (lf 5839069255) (lf 5839069255)) (lf 8121032745) (lf 3277173)) (node (node (lf 999903581619609742) (lf 141304022384678) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912858300559) (lf 1098959680724336660) (lf 114912858300559) (lf 114912858300559)) (lf 8523800663) (lf 9150566928849641881624)) (node (node (lf 3288670225) (lf 5460875831733246869512) (lf 3288670225) (lf 3288670225)) (node (lf 9003002017000365523092) (lf 107759387836454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075) (lf 8043591150937750011934))) (node (node (node (lf 112161729937549) (lf 9371864833728054919240) (lf 112161729937549) (lf 112161729937549)) (node (lf 16980091037) (lf 76972793577484) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 1107994367903989830) (lf 6376087583) (lf 6376087583)) (lf 3522881)) (node (node (lf 12282175639) (lf 88520216346638) (lf 12282175639) (lf 12282175639)) (node (lf 99135754527527676485861384) (lf 7305586274501646270484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114734799) (lf 3375485)) (node (node (lf 160532187643908) (lf 1157533969039278148) (lf 160532187643908) (lf 160532187643908)) (node (lf 7583965257) (lf 891795194289471510) (lf 7583965257) (lf 7583965257)) (lf 1153058410315284696) (lf 9371657643955939688476)) (node (node (lf 64324987412501) (lf 7231799291609604079624) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976533143) (lf 1126010965704917030) (lf 122609976533143) (lf 122609976533143)) (lf 3244301) (lf 8043699237328807100446)))) (node (node (node (node (lf 1409392645) (lf 9371765739143089799212) (lf 1409392645) (lf 1409392645)) (node (lf 135252682408119) (lf 1107960283043086344) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564270233) (lf 1126007667169984562) (lf 14564270233) (lf 14564270233)) (lf 3522841)) (node (node (lf 82209907429036952849072136) (lf 9372026973210245202010) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105535) (lf 1098955282677858316) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 137447141638248) (lf 1827033) (lf 1827033)) (lf 3227987)) (node (node (lf 6107389983) (lf 88520752775190) (lf 6107389983) (lf 6107389983)) (node (lf 128656686547147) (lf 945837291111596052) (lf 128656686547147) (lf 128656686547147)) (lf 16846315731) (lf 6641584550441164013584)) (node (node (lf 101166882300040) (lf 141300801011786) (lf 101166882300040) (lf 101166882300040)) (node (lf 14698602707) (lf 9224263832052555104278) (lf 14698602707) (lf 14698602707)) (lf 9372076526007534436538) (lf 7896044218846057807900))) (node (node (node (lf 1122313) (lf 8043735278220454035508) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 74774039298056) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 1098993765584617522) (lf 138003407855819) (lf 138003407855819)) (lf 3309863)) (node (node (lf 29139004465157) (lf 88519813152776) (lf 29139004465157) (lf 29139004465157)) (node (lf 1459212463588810756) (lf 1125977980355788814) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16242262244) (lf 3539297)) (node (node (lf 2080563215) (lf 10804936742) (lf 2080563215) (lf 2080563215)) (node (lf 121509793849485) (lf 9002902902068126203924) (lf 121509793849485) (lf 121509793849485)) (lf 139104664461493) (lf 6346436649659320827928)) (node (node (lf 103365905588364) (lf 141303619682412) (lf 103365905588364) (lf 103365905588364)) (node (lf 134704470319301) (lf 108856349179942) (lf 134704470319301) (lf 134704470319301)) (lf 17114783935) (lf 9372080982320913285148))) (node (node (node (lf 24740957921293) (lf 7822338323837052616762) (lf 24740957921293) (lf 24740957921293)) (node (lf 16778772667) (lf 9224038646573628030988) (lf 16778772667) (lf 16778772667)) (node (lf 8389369885) (lf 9076743947946906239044) (lf 8389369885) (lf 8389369885)) (lf 3277107)) (node (node (lf 17044108140551) (lf 141296640294924) (lf 17044108140551) (lf 17044108140551)) (node (lf 5839052807) (lf 909805197302775822) (lf 5839052807) (lf 5839052807)) (lf 62129453998121) (lf 3408249)) (node (node (lf 270365) (lf 141300800766002) (lf 270365) (lf 270365)) (node (lf 113813078204559) (lf 9224470996535902896148) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672183) (lf 6346391615862070296604)) (node (node (lf 11879702697) (lf 7748272096877392019464) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 909835981346619430) (lf 47834326425623) (lf 47834326425623)) (lf 3260675) (lf 7379535385880762466334))) (node (node (node (lf 25840603766799) (lf 9372062992111659581512) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341883) (lf 882782497342373900) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 945866979670638666) (lf 8523603999) (lf 8523603999)) (lf 3293509)) (node (node (lf 963870386419859607) (lf 1157560353694859278) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 114912455598217) (lf 9002686729286012026900) (lf 114912455598217) (lf 114912455598217)) (lf 17114456239) (lf 3539325)) (node (node (lf 30239724199943) (lf 141300398391364) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027448521) (lf 82470620250134) (lf 14027448521) (lf 14027448521)) (lf 2056315) (lf 9371702679952213475356)) (node (node (lf 103366442524820) (lf 74770146443272) (lf 103366442524820) (lf 103366442524820)) (node (lf 9076798002144061571222) (lf 1108000964973576230) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244303) (lf 9150566932148176764958)))) (node (node (node (node (lf 4630683653) (lf 9371864818334892130348) (lf 4630683653) (lf 4630683653)) (node (lf 3825655861) (lf 7748515291257270468616) (lf 3825655861) (lf 3825655861)) (node (lf 8255152219) (lf 108858899480626) (lf 8255152219) (lf 8255152219)) (lf 3326235)) (node (node (lf 97316510998665) (lf 9372063014101892137072) (lf 97316510998665) (lf 97316510998665)) (node (lf 2105533) (lf 675618011981463566) (lf 2105533) (lf 2105533)) (lf 1810641) (lf 3391829)) (node (node (lf 155037179789342) (lf 1157533965952270358) (lf 155037179789342) (lf 155037179789342)) (node (lf 59928820162635) (lf 1107966880112853012) (lf 59928820162635) (lf 59928820162635)) (lf 66528305913909) (lf 8043618164838932889616)) (node (node (lf 19998916654) (lf 1157562556744679498) (lf 19998916654) (lf 19998916654)) (node (lf 48933972369477) (lf 9002920917566147346454) (lf 48933972369477) (lf 48933972369477)) (lf 68727732019261) (lf 9297996768450533867548))) (node (node (node (lf 40133852274697) (lf 9372080995515052818484) (lf 40133852274697) (lf 40133852274697)) (node (lf 499771) (lf 9224479997138087886856) (lf 499771) (lf 499771)) (node (lf 1126021967399051466) (lf 135247849914418) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3522857)) (node (node (lf 10537345173) (lf 88519813693448) (lf 10537345173) (lf 10537345173)) (node (lf 1026937276964864197) (lf 78072305303566) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 860231) (lf 3309933)) (node (node (lf 6375596047) (lf 111059332055078) (lf 6375596047) (lf 6375596047)) (node (lf 990906280989769868) (lf 909808495569223700) (lf 990906280989769868) (lf 990906280989769868)) (lf 9298276040563618513076) (lf 7527046284777389129752)) (node (node (lf 4228243471) (lf 1108019659557224564) (lf 4228243471) (lf 4228243471)) (node (lf 119311307415701) (lf 7248166950) (lf 119311307415701) (lf 119311307415701)) (lf 1056893) (lf 6862963501421172195358))) (node (node (node (lf 9887652997286160605188) (lf 8043735281518988918842) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094074909) (lf 7748308127873434304524) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 1126007667170279492) (lf 14832853149) (lf 14832853149)) (lf 3473719)) (node (node (lf 47832447000599) (lf 725162012908371982) (lf 47832447000599) (lf 47832447000599)) (node (lf 14362935495) (lf 945833994321805326) (lf 14362935495) (lf 14362935495)) (lf 16846250187) (lf 3506553)) (node (node (lf 1319069) (lf 10805411890) (lf 1319069) (lf 1319069)) (node (lf 14966972615) (lf 909809593067290646) (lf 14966972615) (lf 14966972615)) (lf 1117028513516011702) (lf 7526983236581629083676)) (node (node (lf 1378133375436881971) (lf 666607514997129224) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 119311441748167) (lf 1098987168514752550) (lf 119311441748167) (lf 119311441748167)) (lf 3350935) (lf 7896044219945569435678))) (node (node (node (lf 9961593097067841052678) (lf 9372026965513663807564) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 4228243487) (lf 76973062111244) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 1107996566927245386) (lf 14967070879) (lf 14967070879)) (lf 3457353)) (node (node (lf 84628054252200188107210760) (lf 882794047583322132) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 972891882211819656) (lf 882786895388786708) (lf 972891882211819656) (lf 972891882211819656)) (lf 139653681889454) (lf 3506559)) (node (node (lf 10846928735012546469894) (lf 909835987185123398) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14027432081) (lf 7305793441184017317910) (lf 14027432081) (lf 14027432081)) (lf 69827243499579) (lf 9371720694350722990108)) (node (node (lf 134153036538004) (lf 74773770321928) (lf 134153036538004) (lf 134153036538004)) (node (lf 5973401625) (lf 137447141605414) (lf 5973401625) (lf 5973401625)) (lf 3490065) (lf 9372080983420424912926)))) (node (node (node (node (lf 2617319431) (lf 8043618181331607306286) (lf 2617319431) (lf 2617319431)) (node (lf 3825639449) (lf 7748524298456525225992) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694859) (lf 945866977925742642) (lf 67626072694859) (lf 67626072694859)) (lf 3522847)) (node (node (lf 1237141) (lf 141301337702433) (lf 1237141) (lf 1237141)) (node (lf 1450145) (lf 882783596853903374) (lf 1450145) (lf 1450145)) (lf 2105561) (lf 3539287)) (node (node (lf 6241361933) (lf 88520753217558) (lf 6241361933) (lf 6241361933)) (node (lf 59928820162629) (lf 7748515297854340235284) (lf 59928820162629) (lf 59928820162629)) (lf 1675405039931916340) (lf 6346382606463792283672)) (node (node (lf 368653) (lf 1108000967859552338) (lf 368653) (lf 368653)) (node (lf 64327135158293) (lf 945838392368316438) (lf 64327135158293) (lf 64327135158293)) (lf 1153060609606779068) (lf 9371864809538799108124))) (node (node (node (lf 110512261177481) (lf 9371864823832450269238) (lf 110512261177481) (lf 110512261177481)) (node (lf 8254873651) (lf 666609713215078412) (lf 8254873651) (lf 8254873651)) (node (lf 6241869901) (lf 7748524331441874059332) (lf 6241869901) (lf 6241869901)) (lf 3260715)) (node (node (lf 14295474325) (lf 725162012774154252) (lf 14295474325) (lf 14295474325)) (node (lf 125358554316997) (lf 7453367389375915655182) (lf 125358554316997) (lf 125358554316997)) (lf 581671) (lf 3482023)) (node (node (lf 52231030431767) (lf 17247830054) (lf 52231030431767) (lf 52231030431767)) (node (lf 100948774286038799349235726) (lf 9224281845351552991252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2023543) (lf 9297969744653746339864)) (node (node (lf 3288719405) (lf 5460866824533992112136) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406084) (lf 891820483057057830) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105597) (lf 9371720695450234617886))) (node (node (node (lf 112711552868493) (lf 9298140900131284402234) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107741) (lf 76969169698828) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 945864780378947654) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 10256777031044749778950) (lf 891801246435426318) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 40136939708425) (lf 1125977980356329486) (lf 40136939708425) (lf 40136939708425)) (lf 68726792233005) (lf 3244411)) (node (node (lf 3557138437) (lf 141303753916466) (lf 3557138437) (lf 3557138437)) (node (lf 5436465229) (lf 1098960780235423766) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445950812216) (lf 8043492070646436053020)) (node (node (lf 1482805) (lf 7748299118475156291592) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 111057654333478) (lf 135804116164807) (lf 135804116164807)) (lf 3514795) (lf 9297996769550045495326))) (node (node (node (lf 113260302041231) (lf 9298276019115222040654) (lf 113260302041231) (lf 113260302041231)) (node (lf 516153) (lf 882782500026875916) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 9224480033421971603530) (lf 14966972575) (lf 14966972575)) (lf 3244363)) (node (node (lf 119307280490633) (lf 141297177133076) (lf 119307280490633) (lf 119307280490633)) (node (lf 181424653697099) (lf 81370840088596) (lf 181424653697099) (lf 181424653697099)) (lf 13577380161131920359472) (lf 6641530507245635469328)) (node (node (lf 57727112241161) (lf 108862456528966) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 9076680872263355498518) (lf 50033618231379) (lf 50033618231379)) (lf 140204713140443) (lf 8043591149838238384156)) (node (node (lf 34638307680295) (lf 1125974681820905480) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 1108019656671526950) (lf 8120901705) (lf 8120901705)) (lf 3293461) (lf 9150404808059149271080))))) (node (node (node (node (node (lf 1409359877) (lf 9372026945722454507560) (lf 1409359877) (lf 1409359877)) (node (lf 65424633159703) (lf 74773770420232) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 107759119401010) (lf 16711885015) (lf 16711885015)) (lf 3424537)) (node (node (lf 9346855575561) (lf 9298276023513268551766) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564857) (lf 945832894541742092) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 1126015363751706706) (lf 1056857) (lf 1056857)) (lf 3359055)) (node (node (lf 3959676957) (lf 1157562553120800788) (lf 3959676957) (lf 3959676957)) (node (lf 129207314800843) (lf 882786895388885012) (lf 129207314800843) (lf 129207314800843)) (lf 16443662547) (lf 7526983229984559317008)) (node (node (lf 12349472937) (lf 1107994370789785670) (lf 12349472937) (lf 12349472937)) (node (lf 120410953392339) (lf 891795196839772182) (lf 120410953392339) (lf 120410953392339)) (lf 9372081034555501002938) (lf 7379535384781250838556))) (node (node (node (lf 2617434119) (lf 8043618184630142189620) (lf 2617434119) (lf 2617434119)) (node (lf 12416639145) (lf 9002920909869565952008) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 1126010965704917042) (lf 138003542139083) (lf 138003542139083)) (lf 3309861)) (node (node (lf 29139004497941) (lf 725160912994074632) (lf 29139004497941) (lf 29139004497941)) (node (lf 46734412161093) (lf 78072573640718) (lf 46734412161093) (lf 46734412161093)) (lf 1925349) (lf 3473761)) (node (node (lf 990895282853224588) (lf 1157560354231730198) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912724082829) (lf 7748524305053594992660) (lf 114912724082829) (lf 114912724082829)) (lf 139104933028021) (lf 6641539518842936737816)) (node (node (lf 12617908397) (lf 141303753916520) (lf 12617908397) (lf 12617908397)) (node (lf 102762974726248130400518164) (lf 1098960780235997206) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14093889002893577273406) (lf 9371927859933582409756))) (node (node (node (lf 109962438312073) (lf 9372062982216054931510) (lf 109962438312073) (lf 109962438312073)) (node (lf 137451705696443) (lf 7748299120674179547148) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820701) (lf 909834883848290372) (lf 6241820701) (lf 6241820701)) (lf 3162419)) (node (node (lf 117110136348821) (lf 909815644810723340) (lf 117110136348821) (lf 117110136348821)) (node (lf 47833655336967) (lf 891790798524825614) (lf 47833655336967) (lf 47833655336967)) (lf 7047028777) (lf 3309941)) (node (node (lf 8191210140627843072142) (lf 107762944606258) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027448519) (lf 1107966880113295380) (lf 14027448519) (lf 14027448519)) (lf 8523800631) (lf 9372026936926361485336)) (node (node (lf 7583703081) (lf 5534662808028219293704) (lf 7583703081) (lf 7583703081)) (node (lf 9003002018649834291348) (lf 1098986069003108390) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195139) (lf 6863008537417445982238))) (node (node (node (lf 112161730035853) (lf 9298140907827865796680) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228341815) (lf 76973062012940) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 1126008766681907270) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 14429659287) (lf 141296774479886) (lf 14429659287) (lf 14429659287)) (node (lf 114912455614661) (lf 7453160227091591118868) (lf 114912455614661) (lf 114912455614661)) (lf 17114734767) (lf 3391869)) (node (node (lf 160532187676676) (lf 107762944901188) (lf 160532187676676) (lf 160532187676676)) (node (lf 5436416017) (lf 909809593067388950) (lf 5436416017) (lf 5436416017)) (lf 9445854497302812229816) (lf 6641584557038233780252)) (node (node (lf 4094074901) (lf 7305586267904576503816) (lf 4094074901) (lf 4094074901)) (node (lf 135804116066455) (lf 115455700910118) (lf 135804116066455) (lf 135804116066455)) (lf 3293453) (lf 8043735266125826129950)))) (node (node (node (node (lf 106501) (lf 7527109346167288709164) (lf 106501) (lf 106501)) (node (lf 1107989974287310998) (lf 1125974681821003784) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711884953) (lf 909835981346619442) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 82209907429036952849055752) (lf 9298276025712291807322) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548473) (lf 666610812726706190) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 1108019656671527016) (lf 2105567) (lf 2105567)) (lf 3277139)) (node (node (lf 155035032076316) (lf 882794047717539862) (lf 155035032076316) (lf 155035032076316)) (node (lf 128657491853515) (lf 81370840186900) (lf 128657491853515) (lf 128657491853515)) (lf 2007157) (lf 6862963493724590800912)) (node (node (lf 101166882300040) (lf 111061479817290) (lf 101166882300040) (lf 101166882300040)) (node (lf 16309215443) (lf 7748542320551616135190) (lf 16309215443) (lf 16309215443)) (lf 2072701) (lf 8043618171436002656284))) (node (node (node (lf 13745036271623) (lf 9298113875234985246772) (lf 13745036271623) (lf 13745036271623)) (node (lf 16711622825) (lf 1098953083654569992) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675210) (lf 1126015363751493682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408169)) (node (node (lf 46732801187861) (lf 88519813251080) (lf 46732801187861) (lf 46732801187861)) (node (lf 1459212463857246212) (lf 891790796242960398) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 16443547845) (lf 3211625)) (node (node (lf 4228112407) (lf 108862456250406) (lf 4228112407) (lf 4228112407)) (node (lf 114912724033677) (lf 9076689878363098628116) (lf 114912724033677) (lf 114912724033677)) (lf 139104664330421) (lf 6641584554839210524696)) (node (node (lf 1433647) (lf 141303753916524) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 111055640870950) (lf 117112149942421) (lf 117112149942421)) (lf 9445881521099733975230) (lf 6715371534432717832222))) (node (node (node (lf 42333143965709) (lf 8043699252721969889338) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124085) (lf 675616913275142156) (lf 4094124085) (lf 4094124085)) (node (lf 14832853205) (lf 9224317900536851087428) (lf 14832853205) (lf 14832853205)) (lf 3309875)) (node (node (lf 30238650343447) (lf 1098966829160628236) (lf 30238650343447) (lf 30238650343447)) (node (lf 12027664488512367419398) (lf 9076707889463073259534) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 13282196226605859799080) (lf 3424633)) (node (node (lf 270361) (lf 115459526115378) (lf 270361) (lf 270361)) (node (lf 14966972619) (lf 82466727837718) (lf 14966972619) (lf 14966972619)) (lf 136905775308983) (lf 6420178592157042720796)) (node (node (lf 11879702673) (lf 639585920856735752) (lf 11879702673) (lf 11879702673)) (node (lf 65426781003799) (lf 945864778902454310) (lf 65426781003799) (lf 65426781003799)) (lf 3293443) (lf 7527109338470707314718))) (node (node (node (lf 43432789811215) (lf 9372081006510169096264) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228309039) (lf 891789696731332620) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 9224317903835385970762) (lf 14967070935) (lf 14967070935)) (lf 3342661)) (node (node (lf 1253401) (lf 725162013311025172) (lf 1253401) (lf 1253401)) (node (lf 119310502109321) (lf 9076473705580984451092) (lf 119310502109321) (lf 119310502109321)) (lf 139654084772046) (lf 3359103)) (node (node (lf 3691372583) (lf 1098986072023400516) (lf 3691372583) (lf 3691372583)) (node (lf 16174948559) (lf 1098960780235522070) (lf 16174948559) (lf 16174948559)) (lf 69827377979483) (lf 6641602571436743295004)) (node (node (lf 134153036562613) (lf 882780298319020040) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061472918) (lf 7248609318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408145) (lf 9298140884738121613342)))) (node (node (node (node (lf 565253) (lf 9371927868729675431980) (lf 565253) (lf 565253)) (node (lf 3825655833) (lf 882780300735184904) (lf 3825655833) (lf 3825655833)) (node (lf 6376087635) (lf 1098987168514752562) (lf 6376087635) (lf 6376087635)) (lf 3391773)) (node (node (lf 7674638256168252850316) (lf 9372081028500401651824) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515697) (lf 675618012786769934) (lf 1515697) (lf 1515697)) (lf 2105565) (lf 3539285)) (node (node (lf 1286173) (lf 909815645481811990) (lf 1286173) (lf 1286173)) (node (lf 59928551710789) (lf 1125981278890770452) (lf 59928551710789) (lf 59928551710789)) (lf 68727329169461) (lf 9371864802941729341456)) (node (node (lf 1417261) (lf 115459526295634) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 9076707893861119770646) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672658288700) (lf 9371783744745506291740))) (node (node (node (lf 40134926016521) (lf 8043618185729653817398) (lf 40134926016521) (lf 40134926016521)) (node (lf 8254890043) (lf 639588115450806284) (lf 8254890043) (lf 8254890043)) (node (lf 1126020867820241098) (lf 137447141605426) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162411)) (node (node (lf 12147957909) (lf 141296371826696) (lf 12147957909) (lf 12147957909)) (node (lf 116561924391109) (lf 78072573739022) (lf 116561924391109) (lf 116561924391109)) (lf 860199) (lf 3285391)) (node (node (lf 6375858207) (lf 141300800765990) (lf 6375858207) (lf 6375858207)) (node (lf 990906280989720716) (lf 909808495837659156) (lf 990906280989720716) (lf 990906280989720716)) (lf 9298276040563618382004) (lf 8855211858086892765208)) (node (node (lf 11142112670088899641358) (lf 1157562559563251828) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206597) (lf 134148203626534) (lf 134705007206597) (lf 134705007206597)) (lf 1056889) (lf 7527046288075924013086))) (node (node (node (lf 9887797121270329483268) (lf 8043744288718243676218) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8389107765) (lf 675616916899020812) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9224480030123436720196) (lf 14832804045) (lf 14832804045)) (lf 3522871)) (node (node (lf 30238650327047) (lf 1157507577135939598) (lf 30238650327047) (lf 30238650327047)) (node (lf 14362984647) (lf 78072574181390) (lf 14362984647) (lf 14362984647)) (lf 68727060930637) (lf 3539321)) (node (node (lf 1319065) (lf 17247862834) (lf 1319065) (lf 1319065)) (node (lf 122609439662223) (lf 945838390623125526) (lf 122609439662223) (lf 122609439662223)) (lf 1144050661371592886) (lf 7600770212876601507868)) (node (node (lf 168228903354419) (lf 7231790284410349322248) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804250415303) (lf 1107994367903711270) (lf 135804250415303) (lf 135804250415303)) (lf 3416479) (lf 8043618172535514284062))) (node (node (node (lf 9961593105864873598982) (lf 9298276018015710412876) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8523341855) (lf 1098955282677383180) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 1126010965705162826) (lf 14967038159) (lf 14967038159)) (lf 3490121)) (node (node (lf 84628054252200188107194376) (lf 891801246838079508) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 972891882211803272) (lf 891794094777745428) (lf 972891882211803272) (lf 972891882211803272)) (lf 62129722695761) (lf 3539327)) (node (node (lf 1384489) (lf 1157536168196784198) (lf 1384489) (lf 1384489)) (node (lf 16174948553) (lf 7453367393773962166294) (lf 16174948553) (lf 16174948553)) (lf 1702428837122097210) (lf 6862972507520915324956)) (node (node (lf 1098981675520925844) (lf 74774038757384) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5973385289) (lf 134148204101670) (lf 5973385289) (lf 5973385289)) (lf 3522833) (lf 6715425583125804515368)))) (node (node (node (node (lf 4764803079) (lf 9372026949020989390894) (lf 4764803079) (lf 4764803079)) (node (lf 8120639541) (lf 891787499989942280) (lf 8120639541) (lf 8120639541)) (node (lf 6107586635) (lf 111057654333490) (lf 6107586635) (lf 6107586635)) (lf 3178789)) (node (node (lf 1728661) (lf 17247830049) (lf 1728661) (lf 1728661)) (node (lf 2105521) (lf 891790796242862094) (lf 2105521) (lf 2105521)) (lf 1777825) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 141297311350806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59929625468997) (lf 882786897804951572) (lf 59929625468997) (lf 59929625468997)) (lf 1675407238955171892) (lf 6641530511643681980440)) (node (node (lf 892973) (lf 1157560358258262098) (lf 892973) (lf 892973)) (node (lf 64327403610133) (lf 82470620692502) (lf 64327403610133) (lf 64327403610133)) (lf 1153060609204125884) (lf 8043735265026314502172))) (node (node (node (lf 110512261243017) (lf 9371900852629469298742) (lf 110512261243017) (lf 110512261243017)) (node (lf 8254873651) (lf 666609714020384780) (lf 8254873651) (lf 8254873651)) (node (lf 8389369947) (lf 891820485338775620) (lf 8389369947) (lf 8389369947)) (lf 3309867)) (node (node (lf 14295670933) (lf 88520081588236) (lf 14295670933) (lf 14295670933)) (node (lf 1630279) (lf 7748515294555805351950) (lf 1630279) (lf 1630279)) (lf 8121098345) (lf 3506545)) (node (node (lf 86441664369572614550765582) (lf 135250735710246) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12322848423588720590862) (lf 945837292588253204) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 8523817079) (lf 9371765728147973521432)) (node (node (lf 3288719401) (lf 630578717172793352) (lf 3288719401) (lf 3288719401)) (node (lf 8117540287063797563540) (lf 909834881834975270) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2105593) (lf 8043564129339985739806))) (node (node (node (lf 112711552966797) (lf 9371927876426256826426) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058221) (lf 882782497342275596) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 945864780647383110) (lf 6376087639) (lf 6376087639)) (lf 3440961)) (node (node (lf 10256777044238889312262) (lf 1157536164438687758) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 57729259986953) (lf 675621310516346900) (lf 57729259986953) (lf 57729259986953)) (lf 1639378441600868396) (lf 3277179)) (node (node (lf 1315079681447624708) (lf 137449758998578) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 7583965263) (lf 1107967979624382486) (lf 7583965263) (lf 7583965263)) (lf 113643749955258445145505848) (lf 8855148809891132719132)) (node (node (lf 4094074931) (lf 666607518621007880) (lf 4094074931) (lf 4094074931)) (node (lf 118211661586583) (lf 111057922768934) (lf 118211661586583) (lf 118211661586583)) (lf 3547567) (lf 9371783745845017919518))) (node (node (node (lf 113261375783055) (lf 9372081009808703979598) (lf 113261375783055) (lf 113261375783055)) (node (lf 516145) (lf 891789699013197836) (lf 516145) (lf 516145)) (node (lf 778329) (lf 115455969525842) (lf 778329) (lf 778329)) (lf 3260747)) (node (node (lf 7969714099905612644488) (lf 88520619032596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 181425459003467) (lf 81371108524052) (lf 181425459003467) (lf 181425459003467)) (lf 111225898279994892218925104) (lf 6862891436130552741904)) (node (node (lf 7046897705) (lf 141300532576326) (lf 7046897705) (lf 7046897705)) (node (lf 1522266157846528083) (lf 9224254824853300346902) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204578791643) (lf 9371756723147742019612)) (node (node (lf 34638307680279) (lf 882780298319118344) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973286937) (lf 1126034055449444390) (lf 5973286937) (lf 5973286937)) (lf 3326229) (lf 9371765736944066543656))))))
set_option maxRecDepth 524288 in
private def p20730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35143e584d70e22017441e415f8a1e0a9c1c985bb0b8221142df88470bde20ec26483fd0b7a212425084971346136426b880d107a20fc19b804b00ba017c38887850f96088c112821f0e7e2084062815e907f16ec2e088450b7a21242df88470bde20ec26489a309ae20f4153829b052a0eec1d684af107e0cac421850503da14d241fc5bb0b8221142df88470bde20ec26488fd092e0a8414a88cb025204643c242a78b76170442285bf108e17bc41d84c90b7a212441f851110820a9a69cc80d09b2268a420c2bb095e2692153c5bb107e125c25085bb0b7a21242e088450bde20ec153883d066e012c2df884709920a6c14a89a309b2203402e805f0e221e1469c8225043e1cfc41080b703d90a9e26b82a712d91ffe25782bc8bdf16ec2e088450b7a2124420883d09ae17bc01685bf108e0a7c14d89a3099606343ff48418b76170442288410ffe17bc01685bd10921274150829b1a9e136440686290e2200cc6aa4d4f8b7616fc42385c1108a21043ff84cb1345352600582aa8f9716f42dd8849089a17044228369039205442df88470b620a843e54d398b7a16ec424844d0b8221141b481c902a216fc42385b1054214441fc87cb8ac21b3c2ec85f10d4a022c244813500d634943e548418bde00b414f829b031d17be2dd85bf108e1704422829f053617bc26587ff031e16ec2e088450b7e211c2f784cb0ffe00f4388803f0e7e35446a7849705420a544208d491a9a20340268d389a9b0a7c14a81ac9a9316f42dd88490b82211414f8295119a13640d6880c908316ec2e0884506d216fc4238401029e125c15082950096023c2f885f30bb2176c30386610d4e03dc07a80a5027a04943c2413d819616f42dd88490b62123c150828d089a09742448283027a050c3e545ef8b7616fc42385c1108a16f442484a1093a125c4d184d909ae203441e8d571aa6353419b804b00ba017c388878502a20724226825d1a8e17bc2eb8617023e02946a483bf07e60e244204d578b7616fc423849d05420a6c1128d511aab1cfc082809d0205354e45b85bb0b7e211c41f83f90b7a212428885b10ac21b3c2ec85f10b8221144d184d7107a1364406829f052a353c0d68d478096017438881511a8d354611182250ffe00fc39f4d4f838e07243ff803d0e2135362dd85c1108a16f442482b11a9720f426b89a29a9316ec2df88470b8221142de88490b62128424e849705420a5405283c7024a143c3c285611a8a046436784d909ae1764406883d0be20cdc02e87110392351e1b4808e9a8b097422685610b361b346a1c6e90dcd18a625082a1053e017404d415f92d223f4009862902bd35063138cd78d3e19b2314c62919ae0aba69fc5df0c19210e4c689ab0b76125c247842f133210744214d3d833a233269dc49705420a540934d39824e1e122c4c4d10b1134de14a828d07c2091a69ac23d198134ce1c2868f80061a3c35b85cc9a6312cc4d14d2f825a1f5a696c3df05ad325e0f48c969a5710741c14d29847a0762693c5b707e6117c2444d0f9a1e047a692c28d091e05120e6c1cd0319348e0aa81249a4314142564d1f947a12dc5244d1786da11c468e8d17094a0c0c20482bc9a0f170468345018b82140268ec44f08a20af268dc50919d5346632e82829a2f0db468b84a48283054c0a04d1785d20d6a591caf509762c8a68ac23d03b5344e2ef86ac9a2317643674d0f8912185c37486a29a1b10ec22f83f106fa12241d286a30d2b1ba434a46a98bba1aa424446ef8de21bba300c6db0c01194e37486529a170454346860f8d96183a684c37b0145341e1bb85009a0b0eec0f74d0384762302680c509095933fe12f81ee99fb0a240d34cfb85620bda392c15302ae1c9267cc23b175d33de1c2867d8cfa180231ec6b70c7933d617e8ca99952064a081c157020533ce1c18cf185fe33be31d868c99db097467245ed8d9617b2675c4d1095933a62d5855886470bec1914ce78b56134427745a98b6616a2672c5b5089a0a0c08f865d19c71ba430b4ce18b7213f414186bb0d7a198266fc5b50b72137a66ec68d0dbb1b2c36e46998de21a6266dc6f10d0d1ac636c86b08c071adc3014caf995e0c0266cc97b032917262e48002995b06cc0ca4641995a183a2eac5d50c81335e2ea866e92f718fc2e7c0030ba2173a4a5c301195206521f0c4d10b8216fc2de85bb092e123c66b85090b0616141f084ef0aa2154c208823308620f240fc834b1296330425e897a929712f44a54cd78976335a2f5c6db0bd5335e25b89a68cfb1b6c345463b8d9619f22e5c63b02c6172c3114cd58baa18a2669c32b0579334665b8636999f19a43444ccd8232003402c4c9b8006326c0b345f98db217e2665c119022533262898511198f076465f8382998b1a7c3484cc38d6e1a3a660c38503b632fe348869f0c9d0f862df85bb05360a342a8855307c2082a65ec119001a02ca65dc20303b532e63238cb78db2187a65ac1e303b1178e36c85e299671adc3264cb185fe32be001867d195b1b2c2e44cab802e058a652cca5055532a631f86818d3e1a02653c31705fd329633d86698db219a2651c5bf0b760f742a84ca1812201fa64fc165193b000c64dc61f0db2170a64cc01303460c6c08c8058992f004c0b346718db619c264ac6cb0c7518ae36d862a99270d940e384cd09f9) (ReplayFast.packedGroup 6 0x1e6401e818e85bf113416f86050b35144628882a68c530bac15c461d8942125c19b4183895e060a302c6eb0be31aac30c45e18a0612b219ec33d052a0a3412145d9895e12b22e8c6050ba217c219ec33d0c0e176219ec33d092e16fc2de85bb091e14142c284a709aa14cc1c584308bb30a5414f81a5018e16f42dd88631026136469e433d867a16f42dd85050b0d0cf624b82950542049c2dd861d0c0e217c19e8d250bb10cf63038497052a0a84093833d0c3914d61588336867b01ac2dd85bd10c60974226885f0a1e0afc06385b1091e0a8414681090fbe050c05085351342165c20f84170dca26542f0834d0d0e214c1af833c8a6b16fc2de84a1092e108c2108989069a0c2c18884a7095614d42998629066d181e12086068c3b16f42dd87ad0f4e1e5c2b9860784762582302c7650f4e04343cb45df8bbe18722f8c85f0bb304243ef45d78b761ef408488168ba3042c08387f08aaf09040c9453b85d6010a288c6e911990fce05281f6818f031c2e085bb053e0a540d68819033e16ec2e080c7052a0a7c0d68d3d10310f860a7853a843300b40c7418d85360a540f641838b7e16f41d685070a6505f614180f50cbe03ae368860681d3197c14140e5892e0a8414a8124818f17042dd85bf112a05f406387f301d203ac06188850aae150c4a0895d07c234dc4dd823f10c1031e2de85bb0b82225c14a817d092e0a8404e81250f5209740728747018e143c06585bf112a0894200814f0b620a7c14d828d0432175c302865d0d9a03d42b0855d005a14f40c6820d100e030c0c185d0843316f42dd85c1112e0a540be84970542027409287a904ba11340728747018e143c05085b1091e1b9c2cb81090ada10cc44640c78b7a16ec2e088970b7e225424e849705420a6c14a809d014207c41e08125106622040638513120505f6072817d0b7617043a385c10b76123c150829b051a050c10587f3019e030a0bec21912160fcc46b85bb0b820a7c14d835905a613bc269851105d6247c0c688ab02fa201a288c9191246128424b891106660c5c15343f38b8216ec14f828d00d606cc0dd881e8433242c25e89148273053c07b808f0203181c36885f081cf053c36786d50bb217742f8865f0c16022c141813901e5039608080cb0b8216ec2de88970b7e22542d880e30a22039c07280a10fe61ea444280c30aae0fcc2a1821904e2267c4ae8109020e3324430855d1a6e1b5c10485df0cad187e0dd84f08a23125c1508295016a0492080c04b05420a6c24e8101014a16f42dd85c1112e16fc44a85b1092e123c146809f017202dc05a8143110220cc09e87a90fe61114288825711460b7c30c81090bba223437584330ada165a30dc6ab0c151746138828285bf097408f41c38e22070c4b282df12d1171635086f10c350fae24e848f013e02741f543b18b8a027c1d8453b81ee14ec08f43b18c3e12a425383b10b7a16fc09e81dd0b76266c4ab89a30ffe15442a983c903f2075c32785d10d220e142088583084226ca30fc3b10b7a16fc29985030cda17163bf82a687630a9c2e2877f07620e4c4cd89570c3e268c3ff85bf0b7a16ec28185510aa614d41e481f903ba0e0465f81d68c3f0ec41c984a70952268c4cd87cb0c3e1ffe25989ae8c3f16fc2dd861e8f97255c2df85bd0b761c5c2a88553079207e41c086910ba2193c0ed82330b0a08f44d947179246255c14d828d041e26bc10280c28cdb34c44d7461f87ce15422e2c6b90942127417882a70d7217042df85bb053e0a6c27f86e912da260c4d182db10d621b4265818710050b1e30f86270b8a17442e186890cda000c1c082c705591c460e182e10e210f2e4c1899b079626ba374c5c10b7a16ec3748717112d1e7620e8d348eff16f42dd877f09ae136c3c2c4ff10351dfe2e085bd0b76225c27f86e88e7f16f42dd85bf1132170444b84a1093a0bdc43784c9006a22da38bc4db10351ba62e085bb0dd11c4616e897e8dd3135c26e8818817716fc2de80bd017604f235cc3bb0ffd18a614d82951a0a07b230bc5df0bed0a9e27f85bb0b7e21e42de887b0b8221d424b82a1053e0a6c14a881509b2268c26484cb10ca20140c7803d0e2e0a9c3ce8065024d0efe2df85bd093a125c29a813d0a0e0efa2f7c2ab1a82058a2edc29b052a07ba29dc6170dd2181227fc29f052a069a153c117032e136402680691199070e45988b105b622da0afc56105ca1b4c35e8674827b14ec2548536818f02ac054877e818716ec2e088450bde20ec1b285bf108e13242de88490c52203426c85b1038613fc35d85db0d4e198435c85d90c0e057c4d685131042030c39f8225029e0a9c1fe829b052a07dc05280c701e604f43c246298b76170442285bf108e17bc41d84c90b7a21246a585bb0b7e211c061873f044a053c2f7883b07fa170442283650c52353402f805d0f0a1c440e48d470be217cc2ec85db0c0e1984353813d01e918d62ef86348c5316ec061873f0bde20ec01680350c521c42061c2a70b7616fc423829f052a20f441f8841018a030c4108785043e1f2c0d6484182be0a9c24e849705420a6c1e080a1020120fe0af82a70b7616fc42385bd10920a6c14a8513104203140f8483d8b76170442285bf108e17bc41d84c90b7a34e442447cb809616ec2e088450b7e211c2f7883b09920ff42de88490b62)) (q (ReplayFast.packedGroup 6 0x16fc44c80c7093a125c14f829b052a01740fb82f3106a132c404818f05d600fc0c683c70e9202ac441405d818216f42dd85bf1132031c06284cb10120a7c14d818f00720bac2dd85bd007a1c6405281c700ba00b42df8899007e1d242008225024e04e2062c0b7134a16f42dd829b052a07bc4a981e31069030601c82bf0b7a16ec2df8899018e21bc1b284c907fa041417186750d7a182444f82f3014a03043a4822501ed03062dd85bd067a20d406385bf113221bc264810505e6227c45b836507fa00e415f82e30ce61b4435285b10542123c14680f9018a03040a3891f11061eb43fa813b088e122219ec105018e16f42dd85bf113221bc26482f3014a227c05b89a506ca0ff401c82bf05c619d435e8609043e145407b888301721d22179c0b7134a16f42dd829b052a0cf2082c5bd0b7621bc15084a1053e0a6c01680990e3200dc082422391d2239c2ad88ec83870ef41cc8882824f012c2de85bb0942125c69d83370f5a013c43d40978a16328a01cc4a10072127417a80970b7616f4250829f054200e404c87190b7e2264063886f0992239c45b80871195025e2de85bb0542123c14684f7012e128414f82a1007202642de85bb093a049c09282f3038621ba093c5bd0b76025c3d684a10b82125c247835b0212041c4498863086a160427741258656018a04bc09701ca031c2de85bb0b7e226443784c9013a0efa04bc4a10072127417a40398b7a16ec2df8899018e0a8424b8295005a00e426484cb10de20240e3803f007a1d2438c822508020da40938139014a049405280b70b7a16ec14d8295012d04a60fb8834824f012c06385bb0b7a16fc44c8039099221bc2658809007a1c6401f87490942127417880b70252063409385db1a760322093c04b0b7a16ec1508497052a0ac443d804f024e1eb20c6c0b70b7a16ec14d8295120607dc41a81e311e504a605b85bd0b760a8424b829b052a0294094809783ee1eb4053883480bb00b405b85bd0b7616fc44c80c70542128424e8497053e1214241836906c61c6443d8097007a00ec02e805b009620243a4881b0f5a088c12c83e101520ec201cc039038e031c2de85bb0b620a84250849d091e0a7c178818d09fa0da41af83630e3221fc43d809706560d6a0c6c0b7134a00b42de85bb05360a5435d86bd031a1d241df80f9067b23f40fb81e91069063630486d3113e25fc2de85bb0b7e22642d8849d091e0894200855f01ea14f41e880cb0319071e06385bd0b76071c0e48809007a1c6201cc02d016e16f42dd85bf1132031c2d8886f06ca0ff41df83a10e9203e44d288fd067a0b9433b86ab0d7e13f464981c9101200e438c433d816e16f42dd849d092e0a941d1833c874316f42dd85bf113216c4112886f07fa00b41df80cb029e03d406383650c1a199c35682a1091e0a341d08489079613de0a287f4879704d447343a1818e16f42dd886f06ca00b42df889907fa032c0a7822501ea1834333867905ca0a942d8860b0d561b542b080b7093a125c1d08883013a0f1a1dfc5bd0b76123c14682a1028e1fd4473812d123d0ec6052833d878e220a191c6ab0be9022e0e48369011506361f78888817f134421a40b7816e0a8424b8295024a02fa0afc43d064502fe2dd85bd017e20d405b818c820b063c40440bf8b7a16ec3d680bf016e143c2df8899018e16c4150849d0536077410f83bf054a0cf43a48105005a057c1d8886e82bf0d9426483fd02bd0ec605f80b7077e0a8414d849d020a16f42df813d0b761eb4158803b10f61c6402784ff00d2144219ec5bf0b7a02dc2dd8899018e029c25f88fc817f16f42dd87850b7616f405f8531106a02dc1508497052a0ec4092833c876316f42dd829f0536063c0ad8808867b0cf40cb80610b7a16ec3d680bf0a6220d405b85bf1132031c1d8886f099223f40ad80a7101200e43a443b18b7a16ec01e80bf101214c40ad883486fb065c033433d895e02dc2de85bb0542125c14a8d4d0c3a04a440d887b0a22014c3d640bf852a02dc14d85bd0b7e07b409e40bb815204943d640b78b7a16ec2df8899018e128424e80b7017602fc25782f110de132404f809d07d625fc12dc999123e0f3444440bf8b7a16ec05b80bf0176206c2df8899018e128424e82f110de1324073c19f134502fe05b80bb014a16f42dd80c70b7e16c424e8497091e0a940c183bb110614cc282850308660fa4449888906fa0f2c44e899909ee343205bcd4d0762029428785bd0b7616fc44c80c70542123c146804b00ba017c38c87ad03920da412d832b013e02740a187f50186140c05f88830a6e0fe405b8749044a1cfc0168138817f027404f80c30a7a031c1b481c9014a16f42dd85bf113216c405f80b9106a1d2410f82550802039c2ae425b8b7616f41d8805f0f5a16f42dd82a1092e123c146809f013a10c40a1889302121fd205dc50f067a029402585bd0b7616c424b848f05420a3405d809f013a01840a1825b10361dd412e814d089a047c30c85dd0dd6165c2b684330bad096e19e804b033e096a061c5bd0b7616fc44c849d091e0a6c14683ed041e2224061854301b2249a12dc28d091e0a840a185bf0b7a16ec38b89571336140c2a9855103f20f2412d87ad0fea04240838cc084b7096c052850f0b62228416f85bf0b761eac063829f0536268c26584c90eda) (q (ReplayFast.packedGroup 6 0x247c06f88fc8f4f07a40b247998d020bfa2f7c0170bdd1e5e25b89368f0b25dc25e89368eeb125c2478387085d1dc600b8ca48cc3198417e476d838612fc2df85bd111e15c442d4765852a0a3412447498b7a16ec42588690ae2219a3a3c5c10b760a7c14681bb06a613ba39fc12d00ed1c660bb8caa8e2f350c2254711883a0e12387c08300fa073e0e7809a8de3007401389e68547247c48e82a28dd325ec0c946138036184a373c0210d951b9612d852102211b7e0a180828407080c0eb468587322c02154c2a90cd618ec17e83390d0a0b5a36dc1970325199e1e7866686df0dbc1694619803a1862308c2e10c211b6631d82fe8ca3005432885cc85530aa416c82d50d0b0f2434246d387020b641e482d48cc3198434146d184760bca367c23b13d91b36005801b0b911b2e2e486790c761792362c1db0d8732cc12d46bd868e197235dcc9d02c51ade10281da8d6708ec60346af833e1ab60f186ab84760a1e0c982e303b1084e17582d48423084c14382108397018c0e58263034d1a9e32882ae8d2312bc34846a58c7e335c34082ab0bcb179417e46a380262bd2350c4bb0d3f12cc5e1469b897612cc5f34691875a0af2343c66905551a161c0868d0d1218ec33482fd0bca0aa233cc651055519de26884f88bfb107c2fe467599de0c02339c68f070119b615e83930705199e103802701c115a62b4866e8ccb0b5c16a866386720b6465282fc8cc317540c8465f85d60aea32ec2e705a518260bc86088cb7007c4f045f3801217ca32cc3390256020a32bc4110709194633480028c9b00342e74643833e059a320c1b3032114762ad851c81bf03c4003801b01be180c12d463d8032173a318c5cf0c9e075a30ec3f90d060bf230cc00707f1185619882bc8c27001c2e74611862e3522306c19f0c15173618b839b0b99182e0c086098012058a303c5b1060218161e4833905ad17fe20f82d305aa0ce41e485fd860233bc2d845fb883e17de67885b08beb0ce431d83008be7006c2e745e9998a189a2f3c35905a5179616c833905a5171e1cd85c6810f006404380050b9213fc02b45dd83ae176e65c81668bb3067c11d83648baf003c0b144f98a0a17620cdc4f9033613822e9c6a90de90ff60db853707f9173600a82ae8b8f00541c08ccf055d145e28b81d88b8b0c6c17e45c3883e08ec18081db0b0e1a0a2d8c41f070916be22884328b4f053468742df829a0b7a2d2c14d19c9168e0a68cec81f30fec07c40c18b6a03022b0c5b70ac1047e0a6811e8b3f16cc2d2459d8b66169a2aec5b30b4505462db855c811f054404740f7829e03da079c14f01e503d60a780f48b2f16d42cb45998b6a166227dc5b909f5166e355867687f319641fc45878cb219422c0c6590c2915ae32c85fe8ad319642f445678d3e184a2b2c69f0bf9157e34f85e68a871af434245378d7a190a298c6d10d3514ae35b86c48a431adc30845158d6e17ea288c6cb0d6513fe36585e489fb1b6c35744f78db21b0a244c6ad09111216353848889071a94244444b8d46122221ec6a109110a0e331828287fb198414140038b86000a1fcc5d30005052e2e38002811b0544046413f829604fa045c15101150fce1158cfe8137056404d409982b20262091c1550245050e0a9814287d716e464940ff82ae03fa1f0c5bd0b3d0f2e2df856a878f16fc2b443bf8b7e159a1d8c5bf0ac905160a98144874316ec2d743898b7a16721b9c1850506197c368863086cb076c171819286c70a0c2448d130cc90d7e32d8282867b0a0c333866485e7076c0ca82e38c7a1932158c35905ad0a860488064835b0cac0d6425b8b9a000a111c4bd12fd07de35b86de838f125c2478434838717042de80c7111615c442c418d931a051e2118300827715e466e8384825315d42b98038824f16f415388510ade213a082c771009e1c3a07cc14d0152088407b40e58a4214ac25640c586e6114425240c38b7213f2060c25d0b3102ee24485c5027d02de0a8804f0896047a02ec14d04b2013408f403f83c607a4584403d800619040874039807216f42dd82a1092e123c14a828d013a027c121814310c61fd430380c30a1216142c384d5086100e62de85bb01ca1eb401c80b70b7a16ec24e849705360a541e38883031a02bc0944039807201ac2de85bb0b7e226406382a10942127424b829500ba030444183f9018a1324265886f10120bd401e803f005a071c38c874902a20da404682250be61af430480f7014a02ea062c05d0b7a16ec4bf80f90b7616f406088830b7e226405b89a50a2a20d414d829507e5030602e80c512fe16f42dd80c101f323f404e809f07d6096a060c0b7134a16f42dd829b052a029406040c580ba00e403580b70b7a16ec2df8899018e128424e84970992132c437880905ea0ac401e802d038e00fc43d87190e920d8c0a88225080202342fb85f30cce1af4356860901ee02941e0838907162224449843d1a4d017602e80c70b7a16ec2df889910de1324062405d85d60172060c1f112a6079441a405d8b7a16ec2df8899018e0a7c14d818f1012132c06240398b7a16ec2df8899018e0a7c14d803900ba030447384c9099621bc40482eb031d030602e8039016e16f42dd85bf1132030404b82228183017446d80b711d216f42dd849d092e070c471405d818200e405b85bd0b76) (ReplayFast.packedGroup 6 0x41c3f687ef0e161cac3f5472382b205240aa81570f1e1e943d187010e461e8411b82390e5716d4112840103920da419e85758dae1b040a8859109f515be083844d0fdd0fc60a9815502ae1cac0838722851b1264149856d071205640a9815509460a742e8828d0ade1c541f881c90ba50fc60aa878f09320a4c2b6838910ba113412e81530fae11b413b85b30292128c14e83f1067a1bdc2d4853d0aea174e28088588aeb05240ab874102b21c5424f829906d20d8c20083c710b50fc60a987d708da09dc0ab874102b21c542d9849f0532052410b8225043a20dc42d88270ae221641b483c7106614f42a788550b52215c1f885d28ae3128c14e8500851b054c0aa85750ae20a322b7c15302aa15bc111c2230fb92106149829d034d101e2d58553080e33a241fc32b0fe60c3c30f824d05711fc614e829302aa05643f8483d88aa348a41dc2d305ae0b641e48660906b11541c3481b833a058a17bc81b05ed20ce116852907950ece1d983b7049520860cf819290370b541b682d6903333440b3481783561084685480f84b61454659880981661fee08581d889bb002c26e47f98d060c023f2c32b06151f7e17482ba8f970e6c1c147bb833a32f40b385150c491ebe3d787b592fa12dc49747af896a12f449d47ad879e33023d4c15902a601f23cdc15902a61e5e1a6807c8f0b07842edc5db03b11dfe46c84b711c91dd607580e88edb0a4c14582488ecf09742cb4765872607740644749942a28ac16d8a1c81cf113c23780e6835710841c241a983520a440d5422783920da40614101844a100407a81010119073611381cc8e8f10841c147458812100c16a46618702194e66782ac8c3f0d34186436f9a0e0dbc28045c189aa34022dfc4d30b7b0d4c18645bb879a0e0217bc2f705a9162616d82aa8a8316242c6850507c1148e277851989ea07460e885008a270b4c16b803988de00e227bc7170b2d13c622b824a880f101c1e544dd85ba0aaa01cc4050071129619482e9049512862118578893b0abc24bcccf0705123e23d8140885f16ac2a8440f81220a84031838784c6348a03cc4ef00f213c21adc4d5061d08a611483ca854f101c1e342a388060e1c1f6422f845e0f2a10fc21f0a2605420f5c6531a8607ac11f8596853f0f9c16b429b881e0f2a142c72f0ff202a43b342618a46098425684d10711074e216830e818b019c03181d3013100e601c80c4849b00e468b424b807212920fac24b050a09320f9c1f5051e07ca14ac0fb01bd0a3609387ee844704243ca4039807217042dd84d30e8d070e2f48382818f161c0ec4039818e00e44d584b7128906363cd87e5020e213a0c1c80f0ee6041c3db410390421dca078c74d0f76042c3da40e7870e10c206fc0910085031e30f822280731984211856d092e123c21a80c7007215b414a828d04921db2063c0390b7e16ec06384bf1121025e36e8c95032613742bb40398ada088c07389a300720ce416b83c9031a0a9c0e183130efe0af41c98775012e2664120837f0d1a325436e8182812f088c16982eb116e0b5c1e485bf093a0a7c14d8295051a0dec04b8d2d075e206c4d382a30206037c07885410e89070e0c6866105fe1a0c2ea867f03ee06342b68497091e10d40e142a7831a268c330856d0942125c2478295051a0ccc4b48317049210d4120884e831b108c3304039831a19842b68497091e19fc34181f70baa00e42178999083a070e1208183934615b414a828d0aee064c26c8245038500e634185d50cf613dc4d182230b7e16f404b89a7054e060c1ad89a50b2200e429f887c854f268c33085c10b7e16f42508497066625a418b82a70a7e21dc439857109b2064a1adc223012e269c4d180e70b7e16f40c189a50b2200e429f8545110e146416883930575088e3ef82230fbe24f20e3c7af0ff6034439841298402075a093c85d020e1e92073c0e7101216ec2de84a7095204a42c28995024e264c2e085bf0aa607e427881af129a08f4179412981ce129c2e085bb09de20240e3880901ce1d942dd84a70b8213bc250848f00d60d6c40b8128824f202407381268cc31e5c4c641c791be0d643c241299326049e259898c81cf129c2e085bb09e206bc277833909521ea409383131032198417e81c70f961a0c07385d5032a08cc09481c309821d22093c4a70b7617042778339095213c40d787a90f5a198417e87cb0d0617540ca81c7024d1eb625385bb0b8213bc19c84a909e206bc3d4880910661f2c3d68191095e18fc31b89b70d0232dc1808c97083e241c04f89a09067129c2e085bb09e206bc2778339084609044a547ad8f5a26ca093c2330252049a0e3c809038d049e2de82a710e215c4093482182121eda3d3c0130f4d207e20f8382903723f41d7899890332024250849705660cca40bc5bb0b7a129c25485850466160c20888090b7e15442a98097079207e44c48cc11299205600b82aa902732cc0eb480d99520bfa3a3c74709e1202625385c10b7613c42538746900f108469a4805835e020a401c51109c11ffe31c85eb0e7f008439f47f58faa1f1c06a87288fe70cac18647f1834e01823efc4b5096e24c230fc5c10b76134427785c10b760a7c146835909a2187a3e5c19f13651ef628483ec8f5b265418b89728f57005c15747a98b7a16ec2c18585082208cc4a540df916e)))) (q (q (ReplayFast.packedGroup 6 0x128c354843d09121afc66d861701860cfc04684c9057e00b417a8786806305640aa805d02121bfc27d808902a609fc13b8133025e09d413885d10eee1e0427380eb0f221c8c1b48101005e00cc01885cf0c5a05d44a185ab01e9017602e84a3053a174c0ab805d0e8202ac42d8401044a03040aa878f02b21c540a987d702920a4c14e81c906d203a40458259034e2042074c1570e82056438a81530fae04cc097827504e2040440e8837005a00cc0e68800811703a41b481c906c60a0c08d811d0646186c045812d01e503a60e48137026a04c414183230c3608e2055c0c100ba055c3a0815502b21c540a987d70112127c07b80ab0442085c10e8801106e209c2b880eb10b217441b4846d045e055c3a081550f1e054c3eb81490a1e14a42938855024e111c1fd84f681830174251829d0b72174a055c05d031a03dc05581570e8205543c781590e2a054c3eb8089093e0a640a482831a32186c6a180e9100200cc07c885501820f2a074c05d031a03dc05581590e2a02242b880e906d221620c6c1530fae055413b82710ba203ac41b40f782aa01743c781530fae0a4c24c825504ba209c0c6812681d3055c3a081550f1e054c3eb849f02920a0c68c861b1a8608bc0608855088e0fec0548363026203ca060c50f0a4a049c22685968157056438a81c90ae2216202ec08902b2054c0a4815507e202ac08382510e16017423f848709020fec1fa84010fce1fa43f680f702a21744060821901d20cf210cc49f02a6088410e87b30f8a14a411740c1893e0a640a986f70dda167c29e83bf0a1e14940604151893e0a642a583c681ef054c0aa826704da1f2407585d080bb054c055810702b21c2c1f8808902920554149849902a2017413e8217044a08743e487ed0f8a15c43f5836901d6174407b853d0a9e1fa4233859f0dea1aa42b7818d8a4e0f8207bc49f05320f1a075c49f053215341e3405d8156041c0a9808902aa0174134826704da1efc3e485d109ce1fac07580f585320a2c10640eb82a616ac2a687ed097e26a202ec0ab020e05640a9870b00ba03a60e480f48183165c3f7405d8156041c0a9805d0f8a0fc40ac870b0292054412880e901d60a0c19180350ae21fac2f8833d0d2e1bb4149849901820f84287852f0fce111c05b405d829202ac083815104a203a407583f1014e017407b40b7815203dc05b83a7005e00c433c40c18156041c044815302aa0a4c14e856f0fde0304047c4d9034e03c201ac03506ce03dc08c808e82a3054c2dc80f58ae21faa02ec1530156041c251829d00ba16e428087ea80bb02ac0a9810707e20564385802f00620fe434980350fc200b405381dd04a2127c0a4815509460cf407482830d2e03ac2f880f3016e063402e8cfb0fcd017605b815902a60554251849902ae0e4c22380c900ba047c0258087066e0cd446982a50f2e0e9447b83cd070902ae1f8829902b2054c0a481550526126414e81570eba1c0413580f50f4a0f840a885270a4a1df4064879f049e087405583fb113608dc3b585710f42072407480eb043203da11bc033038a1dd407b415189320a4c0aa80f50f4a0e241f0850502a61d7413583f109460a743d185010f4205442bd8237049e1df429684ac846f05540ac87010392100411285b70a1e052419e86d7097e15820a8c15501ea1e9424c829307120f8428284d10b1903d60a981550eba09ac1f8825301ea1e8c112815502b21c040a484a3053a14043d081c906d233840aa829d0946140425f87a081eb094c2da815302aa1d7413581590e020fc4044849f05320524251829d01ea174428083c707961e8429e850f0392157437986f71a860cf42cb821d088a1df4294879e81eb163c24f849105320a2c07a83a1077e1344282858a81eb054c0aa875d07e202240ab854d0a961e0c07680cf0b5624a2044c491051615b414683a102a215342a580890482054c0ab8499052615b41c4815902920554251829d0fae1c5442e878f0e82215c41b85b5089a09741fa8469042e09c4280885903920da41b140898ada124414583a10a7a1264149838902a605240ab84150842106c11b84fb044616d404481090aea1fd43ea83f5090614c41e940898b6a054c0ab80ed02b205240aa87530dfe1e043c680cf042e09c41fa83d312421a7434c85951a7e0d7c21e808901e908de0a98155050105461468499052615b41c4815302aa08dc0a88281821a042c2b9876282a315b4248828b074214f40ac81550e460a040a8857502121bfc1b483610f2213943c4415189f610041128499052615b41c482230b6a106c20a815902920554251829d0d521b5428081510b260d8c39081090dfe07243c8472182b2054c38281c90fb10a0624c82930ada0e2411184fb09220a2c1d0853d0e420a02391c15302aa1f6c08487928447054c0aa82228e4305640aa8575021209d437f877706d2139c3c8457582b2054c382836906c21f6427287d089f7054c0aa81570e420424394428184fe09f4140841b082a054c0a4815509460a7420086a90daa1afc28081510b2213ec3ec81090f2108de2b6849105160a341d0853d09320a4c1c4815902a60524251829d02ae140439182370fae1c5442e874110b621642da825d044a10040e483690aea185c69f833d026604bc11cc08b023203ca11bc15902a6052411b823907e2) (ReplayFast.packedGroup 6 0x10ee401866a88731154031443781220fcc23a807c885f006c64e860c80f311d4239808300fa074403c441b8012004c4eb4415894e16ac28c8ce688030cac2584151873a004c187841107061a242fc8cb703d2054212ac31304a90f4e1cd83d287eb129c3f984b087e70244650807d07e309e40a143d386a6129c188830d08220c4c24e43c38db219aa1bfc41f0d1e0dfa02fcd2300be0f0a1e2cd2300b60f0e22a830e877f17d416b43a799ae1a042f28814855b1b4c15643a5862e1b2a12fc1210189069e188830d08de16ba04ac09504be069a1c4c19f19350e1e0aa815900c10df63278cb486d300a42e743618a22188a13bc4a904ed04de0938137153d0d7e65f838086bb08ec01483438d86076219fc2dd0cf10cf611d880c864708ec10e41d3864e074a16fc327061a0dc4031838700c90a8e11d81d8853716ac2c142978cde0ab2068c8250f82034439c428d956a12cc55c428382ca0a06409862484ff045c033427d892e0ab210bc41f042d09de2d5855284eb107c17f427199ae33141384273802a1a4c337827187020b14156426d889e115c187426b87f21a4c2d84267883e0c02130c261097612cc5524261955612dc56d420383c6080a12ec343064e0c3212bc3390cae0c4212accd70f55094e01383f884a33274655424f896e2b2a11cccb70c8e32d211bc6a502e20642118c41f196108be0b481d68253078c09442278d1e1d1a112c3c509260f0a111c4b71569088611e821c843f08ec3618cb4843b067c40c8820843308ec65a42178476331a093c4bd024d07ae0ed857903f216842ac41d3865a092a0e6c433006107260f1818d847e1084663415f8822057a0c5c34b061a0626289831082fb00a41e6867282bf0c4c18741518166325c0a4c11706f904de25b8ac6826b049c54f41338d1e0e0a093c4b51549047612981ea8113053c044411b801a1eea080c2e7094903e612e82de816f0dac05b40f7801e206a07ac35d02bd03ce25783bb057503c60c58297031103ae23782a281d313540e940e58a1233a2061c509085d0306118829a8177002c17082ac816f125424d836d05720adc25783c08157166c319408f8872122c21b408d852e0a440f6408b87ce0b52044c401044a05f2037ccbd0bf2000a036c5ab0b1901761a98310806b0d4c3d44031893e0a640ac815302920554149849902ae022402e8031021a042c38d86fb0ae21d7c2dc8369006a01b42e8808b04da0e242ce87630de61bbc21f82531a8610f42cb84010a1e0f2c3b0406d806a055402e8031021a05640a9810b0df615c43af83690b720524149849900da01bc11386bf0d5210fc21d87630eb20e241f0857b01c901be02e8031021a042c036803502aa05640a986fb0ae21d7c1b485b90112127c14c814905261264037853d0b560e244d88763087e094c26c844b090603c46a18d110b2e143c1e587610996087c3a583f30ea101be0aa8153093e0a641e384bf0ec101b60aa815302ae1c6c1fa84010eb605443b0403582aa0174018810b021a054c1498499006a094c12787630ea20f842968260806b00c402e810d0216054c0aa84630ba211843ab84ed0e9e09a40ab871b08be1d6c0a88761044a056437d85710ebe0da40e48149097e3382018c15902a6128c14e80310e0a01bc2b8805d09f600d439184010292054c0aa80310ea61104036808d0ba2118c35486bf02b21c143ec822702a600c402e80350e4612fc3ec408d89460a742808153006201b402e84fb006a1c8c20081550ea611040a4808d0d521afc3ec8721097e030a046c05d006a1c8c0a98155006202241498499053a117c20c84610faa1f4427287d9015602341c489b1011e088a046c5ab011902ae0a982d106961f34264898a811b127c24883e901420fba01ac06d02a600c402e8155011a02ac01a845f08c61f540a885d080db054c01884a3053a16e403640ab82a600c40aa875300ba13ec24f829907f60fd41ff87d30faa1f340a885d10ae21c8405583c7079620cc2a785250f821f1c1118257014e087413985a48157054c0ac870502aa1d4c25184990096013c29a87ce811b054c0ac870509460a74037c36900d900d602e815302aa00c43a984410292128c14e86a9089612243758ce30d2a185c69f803500db14043ec403580ba054c0aa80310ea611040ac870509f6022424f8299039200d428783ca806b054c0ac870502aa1d4c14984990ece1f741f085250a4e1f4c3e0821d04aa00d405b403182b2055402e81090dfe15c43c8836902a601b42e885b30062119427d8089093e0a640a482930932167437a808b0712088c21f86a908021c8c03783ca81170a4c24c84d10a8101be28786f31a861bd40a48155087e165c354825707f61de4294878a80db055402e810909460a7403685010f2101b6018815500ba042427d8089093e0a640a9815700de01b439180eb02a21e0407680cf125216ac1e3406d82b2055408486ff0eee01b41b481c90b72119427d81490802022c35486450d7e06dc25b80c2811705541498499087e1e54045838880df00c4037805c811715ec046406f82b2055408486ff06d216e423284fb029213ac276878900de0234045872301d605443c0878d019e0fd405d408b8802022a046c1550526126421f843b0f2a1e2c07283e0811705640aa86ff06d207242dc849f0292)) (q (ReplayFast.packedGroup 6 0xdc09cc4b5190212bc6254057802e000c33485c909fe0a9415f8c7f0642068c33c84dd00ae175c16c83710e9102d625a8a86806f00dc23a8139007602d425782e30912121c04e843703d20e7408d41c594b612bc52840ab94da12bc53b4037890600a41e68475094e12c4249819d001e173c0a585c907f2326c313867109fe1a4c07b85bb04ae086c1c983f705b20adc189805706ce071401b84bd096a0b940558184892704e401d8489896a29ca241c4af08ea04e405a4475827211d404e8483090f12d45b54483827201e6014803b096a29cc6188011000606742e78cb7193601e410d80f6890307a461c447f833a325a23ac139007612d45878a73001a0e6c139c44104e501be0f4806e88e70c84353446d86d2119611d822088830b34164866087d7032c0514139807604e400b800f00ed0b7e10c8a8c80ef12d453d84af04762a2c03b8a8885b72e9c52c81e3047606742ed41398076129c25e84b50272027416f8cc500b6173c1b482cd070a104416d831085bf08ec31f8193033a299209cc4b5097a00ec2538139198a016c2e782cd070a1044188830f062604e42af82df033a016408c8afc85bf0d4c51c42719496026454641398c4e02540ce816703c22bf204aca4901322a2203cc6b50c4e12d425e83f9000619bc2f181a30642058c270881509ba015c0e283eb030a18d4360405f86421622023c39904e100ee2538079095e0cac3f8846500d600ec04f82df00bd00ee253804700f212bc232806b08da1fcc04a832b061e11c43f880130012110401d856d096a28ac09c8c8488db011c21784a700f20cac1878411095e119401285cf0b9218fc307823b0226045c36d8066865b301404f832c88cf04542b3864e88cb0afc236445584760d0a21dc64f03b110de25a8b0e885f12d4614407980f212c2200c017043d0cb60098b0685c712d461942dd897a12d45f8425d802607840b240df801210ba03cc4b5094e0afc171813706a60c44232804700f20c4c6148c070142005c06f8b6b005219e203cc4a704ba0d4c11585a1062201e4189804705ba027c2d784150972320a16ec047094e0c4416e832d059e314216ec411002e0ffc050842d086e0b745a483f519190b7611f85790dc21b8c66b8587102a076416e81e113bd0ffe59f8c7f07eb078419143d3833e078464d437182ee021402242e3808e0b8c04f84b5189630a463f801706e10b8e25a83d305c60cb21e9c4b5097a005c5d983d303c2016c1ecc64f05450f4e25a8b4306e308ec0cf805b044318fc0c94095865602520a8c63f0c81031e11d80c680b700942e74047896a12f402d84a70442011c257832b02a22fc2023c04700b6088425a82e385c631421a7c23b18190b8e60382cf8476004c0f0821c844312d425e809d15f9070625e84b51785016e02d80a51a1104860098220817b07a464d409980260784321405b896a016a04ac36d06e202dc15b80bd024900ee195830f013210cc01d826d0242025209cc45508cd016e02d82bf08ca12f419580471785037611f881680b70d3c28784bd07ea100419c805b16d61abc5cf4077996a0b8c410405b894e0c3c208802500960f341c2868b0ce217ac30082cf025a016c03b807501c203745d9800906ce07040fd83ff02710d3e25e8bf1097a011c2578bc2867f2d14196c4af163d0c9e00a83d2860710ec58942db86a62a6214ac02507f103ee5a2809d1741011e02382bf01f60e6c00b802504e5011e0238017057e03ec01284bd096a07442e48c9515fa02745b58279833e074e11d819281fb0294051405b879a016a061c4b51765011e00b84a7008e0c3c15f80fb079a104402dc0251a65011e2008313057e03ec01284a704f20b6416e82db097a12e416082c50b8e005c02d8d3308221084188834f0186027448e804713d1030e47d8ae9168e2d240e985630185016e00b8294808f129c1fc85cf1a661a4c313841107020c441c9834f03a603f4021804700b605dc06481dd02c90a56096825b0b92180c2f680dd00ea27d40778085008509e618982bf01f6009400b867884af095c167427387f209ca061c3d9018508ae253852281f7119409b80fb08d907460e88b9e81c72dac04e8b0e81bf0b6416e82db140e024465080df00fa09e423a80e3028504f657f809d16b503ee1bd8327094e0d4c07d831100f204f20e8c09d168506e6588809d16d904f62538311002e0dec18984b9096a04f400f833e827b28c420a85ae81f70244193832d094e0d4c18887a9194201e40e881b903a60c0c21984ef052a03ec2be84090816010409e822b030d11b6200846588ca04da21dc09d16dd09f61cc827c878b010c02082d902ee17ba1b0c4e1099a32aa148c19f04bf097c2f78815098610ea12fc4c7098232ac1b084e08133027c187830d08e210cc24a825e80bf0c3402f83710132031414883c488d300a4699422183c20882233c4270495017e032806304c6017a232c4a70b7902d625a8c06807702d405c812500760ada22ac3b508a902560928067012a0322181c303086d0b7e3f9832b061e11c416f446385de092a22fc5870dc50b7e212838b05be092c22ac2ef056d112e1fc880f0d260e0a21cc091061e10e420744478bd21e9a222c029079a09aa220c4b5167d10fe25a8ae88267107c099443d883e32ba0e5c09103960a8203cc4a700f1) (q (ReplayFast.packedGroup 6 0x11463884b717bd12c62428326882f23fc0c54327808a007c63084b717a50c7601085cf0c9e011400f8c150476076c1008bd281fb2f5425b8c62808b03f418b80450b9a19ac31d827481fb0c7407e83271562011400f8c0f0736005420b44a5896e304a24bc0210b9e18fc0cf8641175d0c7624b8045004200541cd831c893b2ebc24dc4b7183d125e00f80fd008a0c9c0108651181d125625b8c5881570054190811901560aba193c2a5094e120c022801501fa007c2498327155d124e0cf801f00422eb40a8c5cf02a111d6253818885530c5c15443f383162c2a1cbc2b106b20f8c1f9411d862e0c7a022c045052204721b0c669102a1ac465b8360823b047402280fd002e0e5c0cf8251175d0e5e1bd8184823b011407e801f002e067c08e8bac85c712dc5d64251804e0b8a0c2c0cb08c50476013817b04a1011623a8317002e107c0228275046219ec34180270036067c65b86690d621754406816302ce1eac2718191037e086c1cb811d0c5e0612244c2a5094e120c60f4485854a129c241447581fa0dec23a80cb08c6307a23ac0fd003e304a20bc35910750e562b6823d011e07d40ed80d90fad03f607e8317083e09d433f85211966330c2d8823b07290a4618b8290872b045406c81da86a7148408a431f84ea17fc33d82d90d0d057e66b8cc502be0aba0c4c79b03110c761fc81df8d2619bc15640fd83be0dec06580fc84bf335c66287ab02bf057c1c141df88ea0d4c00b84b7126a067c11d827904be08741b2863f06420c7c18e81df0ace33142e780db01ae0e141c0810f082e0e542d34463894e0d2c0c582d70946124424f81a7082a0fb21a9c2a508ea129c2418017016a04dc253835308c60c3205ac021016911d623a819f04760d941008bdc88eb0a94253847509070d2c0c5830d066f126425187f1066d11d600f819f04760d941008bd088cb00841fc446386260a4221fc4b715ed0f5e1eb82d48313187c1a68188886f307404f8b0a885f107c653440d96c60284602440196da028461543f79856027c5884371873a0e0a1aec31700890cfe5b780a118590cee5b380a118390a5619d82950ff10bc65b3809d16150b96614809f161d007e00f80c3897a030a171c17b0d750b7e61480a116d501e603c80a1013e2b8216dc31305410b2e25a8b9e858f150c24242c38586028404e8afa85872d5c04f8ade80ef01dc050809f15d10b0625a8b58803f007c25e82ab896a2fba151c09f17d109ce0d7865884af161c10c401f8d5e12d400f84bd17e212bc0e04055802a09ca00fc055003e095c16784b504e331fc0508b9e84d72e4c0508c6c829b05340a780b084af007c0f0801706b900de0e58ca0803f015400f8037038a08ec02f8017033e0c5c0c98cf50c7e335c2e782c3055507160e2809f013a2e3a0e2cb3301422b9a01bc4b500aa016c014803700aa007c02b4059972a027459c4055803e01540f0839b00b212d407bc21718e101661cd8017058e026202ac0f700aa01620d1cb35013a2e4208dc2cb0b61015625a819f002e007c02a809d0476064c25e863f198a173c5aa82cd0b61015600b801f166a0c5c01b841f00a903de00b8029079a03dc25a801f04d631c207bc029017b005c05ac19f04761ba202fc05f013e02745ce405f96820284575405b9686027c63f4059896a074202bcb35013e31aa02ac2ff0cf60b243434045883e33c4021c399103d00ee25a8bdc806f005c1fc866f0d060c5c17e82c11029007e022805f003e0284243401f807600dc022805f06ce06740078057094e01e423f81e90232189c09c811b0abe15942b3805b003e0e8c02c805501620c4c04280ef061e0c342088471199609044a78ab3140a301461783450086109c231407996d20274586405f80ae011401b803b03c601e4050805f03c6143c17880130476087416d407980ae078c05a805f801e06740b386251966086202bc045006e00ec02b8367001e067403c80a1013e2dbc57084af02322dac5b18b6d0642017c055c56900b101e601b842f00af011401d805700f2028404f81c506e2003c0ce823b0f0901e612b8057808a00dc00b8057033a01e4050809f0156078421f4079833a005c03c80ab82ce189465982a280f3078425a80779736027459f4057808a00dc01d81a2808b00dc01d802900ee011403c8057001e04e417185cf03d2189c07b817b1762027c579405794e2027c53a8a3f033e004c05e404580ee00a401b803b00f202ac00782e30b9e189c07b817b00ae027c0228095895e2eda03cc07900ef00a401d809504e2078c03b8139801e04e2138c0950052100209cc19d19350256014803b00ae027c04a8139096a0b9209cc139067e0da209cc6270c9e04e416f84af14f904e604c8271095e290204ac095002e0da40ce8464812b005c02b809f007612d41b486270129015e01b8139005200dc00b80b506d2189c25a8056816b00dc01d80b486e32b8c2578aec86cf29c40508a4e85e30bc452a809d148d0bc6050809f1475068e25a8a870142295a022c03705c6003c15f84a7160e046460485c90006068c27f8cb702c6182c02c805502ee27fc1898085061a0114020836d081a0bc2171c00f180e12bc614809f161e30cc61881e905c50cfe0098a41095e292a172c00f067e078417284af05c63222172c00f18a20b8e0d18c9a84af) (ReplayFast.packedGroup 6 0x96a156c017006e0c8c357819f04f2077431f863719ae331413f8cb70d6232ac26f83930559137e25585270a72163c26f84c309a62f72293c4d317c1149658a809d16e114665d1809d168d144e59d809d172d13fe581809d16bd13ee30180e089ef0a94241c4d30905116622c80c489df2bf404e8b5889db27a404e89de89d7156427482d689cf0f3c699435f879e0d7c35b439582560e52272c247006113862688be489bb13446904489920a062a09fc5a9027e177c37b4473802a0e6c41d446396e6027458b41a78696134c0c582d7095a069c248849f0f7910fe281853886c310fc04e8d1b06c110fe25d8d1b172d10ee1ac8ad0887312ec6124417802211ca1f9c42305fd0e9625d8c82871f009c1d2436189762cea153cc2509762eba12fc50d19d5035e08a80d703b508b629c8533045a0a9a0c5c4d3031509560b1838f09b1058e26984ac823b00dc68d40ab8b1e077429c405f87ce0f740514037803e017c0558037013a2ca4055801f006e027402f843e806f007c01b805f170e007c02f803716ca08ec00b819f04f20d942448b52817702ec04e80a1164d02ee5c1809f15c902ae02f801f023a304c00f811d00be305400f811d00be00dc5b280a118220e6c00a8271181e067c0558a6f175a007c02f803716ca0284608839b002a0294253817b017605440b18a01155e189c12a8438823b0474050805f003e129c1b081e118be0e6c18e825f07b10c7610b8c5a84e3107c18b831c823b017c01b801f06c22e1a02fc05f006e09c40dc805f006e09c403c8017094e105c04e88f1023a0fca20bc05f006e09c403c837b082e118c178441780be00dc13880790523005c08e4271802e017c138839b0876137420b829089bb10ec02f8c308877017c21d8056892f0f9c158448b975e067c0a8443b84e2105c02f84a7096e2ebc496818a84e309c4050805f185209c4050805f1856017c050894f094e062c050801700be307413f8627033e058c0bd8bb081770e6c05d86190cdd0546011815084e3017c01b8b6d00be00dc05280a306f60b7c02f8037121a129c138818b16cd09c600b805f006e0c5c1388664852320ec1a58c1e84e312cc1ee8b70813332dc04c426b89520f9c2aa405f84e209ac01b801700be04740e884b70279017e01b805f052201da138c43b002a00dc0f0832304e212dc5f480a116b510ee1358015073620ec19c84c8882f0e6c154426b8916125c01b84dd094e09ac04e841684d7122c24b803709ba10ec13544dd9726027459b4497847609ac0ef84858b0e07840ec426b806e122c242826a89171214245449392f632b2245c017006e0fd411d819f04f20d941fe84898c7e11e60b985ce88cf175413c443b86f6118a1fecaf9013a2d521d3c02307f1077e00a839b03bd0dce100863085f712dc5944269896e2c3a10dc23b03cf080436241bf801606fa0e5cbb309662ee20dfc2e1003619e20cdc11701890616115841508f20fb20b3c4b718d5050e25b8ad280eb0c4c03a40bd833e0642042c4b7185101d60328067010a045c03a82fb022102d61ee82b0807b009c10f4037806e00f46188057896e2ed201ec017016a00f401383a5007a02d400b8057033e094201ec143016a00f401b8185013e005c05e8317074e189c31f86b5033e066c0b181670326064466f892b15e605fc0f3826907f902f605e8037175d050e05a8037030a027c00b8b0f00ae067c18b86cb074e006c313863f0d6a058c0b381930322337c10d81e704d206fc4958372817b121405ac037002e007c609819f04a22eb201ec037007a30c425b8037176a00f601e8037002e119c24b84850079015e01b8488807b00dc00b801f0926305201bc185006e0804013809f002e173c32784b7017a2d0c0f0823b03a900de0c280b5006e027c57f8bef007a2a9c23a8bdf0916078406589f70476015c1d3843a80af0c4c18c81ca806f061405a803d013e005c1fa8037151e11d40a1805686c3005c1fa41438522032c06f84dd13b60c4c19081431489015e02b8317074e138a13fc317074d00f604f8021025a0d8457f81e1090a2f7c00b8c9b032e08ec09c86cb007a299c189827e86c3005c0108003196e0264233809f090a2be205ac185016a007c5e940b5816a005c04f84e10196007c11d819f01be08740c981e10c6e2a444ec836106260c840a18a42816b007c05a8bd289c718fc13c44e1803e2ca40f0823b043a31820c2c017006e032c00f8185182230ac5d8802709c20e9460e44e1803e118c6084185830a080425b8027002e00dc00f8c7f18ba13841d28c6a89c3007c01b8c5d004e005c23a8ad3025a096c30180e1079213661a582d6830b00dc26c818509c22fa21abc3e306ae0b5a270c31709b906162708037030a2f6a05ac0170169138601b801f179d137613c819f06c218da26cc03717cd133625b8b3e896312dc62e448b8be60604313825c88cf005c18b86e6881f00842e743c388a610c2193c46703b50c7e40281948397299c0a1c1cb0542103c048848b00c601ec1318cfd02850c761e182ae806f005c01b40458cea010a01bc4b1008a0c7419384c107f2006c013831f06260c64266835914ce00dc4fb44cd87f2009c55344cb87f21a4c34186068993107c33a87ca863b0c742588021098f0fe4260c6930d06107c30344bf87c60d5416b44b18962))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc400a8c1b03c20c8c634411f896a2fd207cc11f00ce005c25a80f904362fd208fc017023d06f625b8c66823f019c02b8c1b04362f6207cc4bd1775019e03381bd023e108400b8259002e090421080f903560b1416686790b92025c0dc40f9802e0904210868d0d26183c64a86dd07f2044c2ab85770592067c0ce85b504aa03e208fc24108420dec06583cd0052028c0d580a50d1a183c36e81130aee113425c811e83f7134c2f041bd80ce10840de81fb03fe005412cc39b0f960e5c34941ff896a13ba0fdc4bd00cd06f611f842106f6032c1e6802901460e1469a8d33014a1a340fd81ff0022183c64a86dd022606542ab8577037a168a0edc01107f1019e033805703b62eb20efcc190966304a0edc057094907262a4854503be076a033c24100ce015c00b81c904b20e9c04e8af708f22caa1d3c01700ae0e9c5a98479170d0e9e00b842100ae00dc097821b17ae140c5e984ad04f2134c31f8bcd0d0210ba12ccb2d013a2e2410d8bd4826312ec60c40ab996607dc0ec80ab0aed04be10287ac80cf108402b801507361f2c34686890cd2019c157411f884209040d5881702761a34349812f0262183c64a83f90b52044c0c980110de60964671811e80ab0e6c02a439788820fe2033c313192a183c1208ccb0226064c04b8117032e019c540439589722ee202bc37b00ad09762598aca80af011401e8c31008a00f402b422f92aa062c61041df88be15e2063c4111995011611780c7008a12ec0ef422f818e2f9c0638045043f12cc5f641df896e320a063c21f018e07840ef8cd50b0e08bc12e4297974a02745a4421f818e087c00b821a843f031c25d8045043e1462112c20517f106261e7820504b634cc3018cb301c2043435b40c7818e005c14b8205079e08944038365007a06245ef4297808a00f45fc40c7818e00f409e4189954e2fec26a818884fb2f8c11bc4b317b9089620f823b0b861814660421f896e12cc27f416782ce2f6a0d3c12d0229011600b8044823b31fc25b8be8808b047401e80450476079c5f4416d883e33ca08ec017006e047425685030a1201140658037034e05b411282370732072410f883b004210ea11bc23b03ce2f82112c23b03ce032c2ff84c705b200840218aa9072e0ac453483c9063217ea0b6c23b03ce05b45f081c917c905b611d81e70bfe05b416c804313f107160138021154d047600b84d3023a07120f3c02703cd086e013821a838b023c022803d038a089463c8a25084200f463c823f019607d425f8237072e2a0c0d4819d102108de0658acd028234ba112c41f0996107c26085810b0e08ec06b41c5808a00f40b68c79084208fc00d86cd04b634cc3078cb3072a04520b6c41f02d9063620e84ca82db006c69986cd07920efa02cc23d0d89011600b8059053e0ce4022803d006e346c6438be902da0d3421c416d847e07140f081d90c9e1a040a38c6c80b3011401e8b9c808b00dc0b684ad0a12140c11b809d053e022c19c82d9008a07240c6827d06960e9c02c404585b201141128189052e031e0f080c6844b07cc1528225011e0ff40f0839b03be20b42b58587101108de01b816d095a140c11b83f5039212dc5d043f5846e00dc0b684ad0a1212dc5d24237806e05b425685030a122d845ae81c9873207220b6c16d013a0a7c1f3823709a604741fa418d83c20e6c0c6423782da0a7c19c823682db134c08e8473007a2ea45c9816d098111ce01e8b5a838b0e9c0e2443985222b521d3c14702da1a0a14bcb4d15260e641d38296818f031c0ef43fd967a010c5a643f5807a12ac19c84e906b215640fc83f5099231e41488acc87eb170c59b438f82de076a148c023047a124a0b6c5d50b0e08f41fc81db02da065213fc5d5098109f65828b0104ab108413e40438732194c02141cd8516126414982470399011619c834b008a0e6c2648be517c207940c64045960a2be45808421008908de01e8be9007a134c09e84c917bd00f601b823704aa00f413f823703160d2c239894e846f09fc11b8baf087208dc148827f002e0f74158848b156108de01b8291062e09fc12f82371776108c0cf824110190a9e25d8c7a85230a4413f803d002e30745d7847303be0d641d38ab085230a4413f823717610a0635b80210d8509fe00b83f50079036e140825c807b00f406d809f11e2062c01e80db013e0dec03c843704fe2bca06dc03d006e036c03c8bb1019609fc0d3843684ff005c1c740db89ee00dc06d803d0522005c0cf827f1a360a9a13fcbaf184e009c12086e881b700f414884f705e100f613f803d07fa036a13fc01708f100f606d80cb007a005c01b82790c7e173c13f80210912027c57c8a8f069a2c0c02f82d68913069c5ed4483869a0b5a06dc03d002e11e4161403d81b600f41fec2050bb10d96010812d09f6096a06dc03d0976036a156cb61013a2c1206dc291054a120c1fe403d855a036c1bd803706ca00dc15684ad002e036c148848909be1414289803d18f5137e1bd836506f6144c0478c7d01960804210823f042207d441b448985220ab406d8be3055a036c01b837b06cb069c04e848881b700dc25685030a12005c0cf84790d5e09e411d863f06ca33142e78b0117fe02740d580db16b90ab600b82ad08f3067c13c823b0c7e11e41b24237833e005c18b82370d950d4e010812d06a6) (ReplayFast.packedGroup 6 0x12606685ce80670674356402580660a4c145824500620a641e181cd013e0e341c581f10092021c4ac895f118223c41d18241004a2132043c01102a6055c11d808701a2078c48040878022054c0ab823b03c20342024c2930532073404f81f105160914018838d0022054c0ab894712de23d411d81e501a100ce01981cc808317cc11040338786027c0198037128e230c4b58285001e0c8a019c37d0a0e058a012c15902aa1c4c027878a802300440178917004a0c4c0ac8155108201a445e831b124100460178041117a0094189829905260a2c4868011013e03a4477824703da04640f08106802300bc0088925006600bc02088bd004a0e1c48740418082009601787f1117a032446a80a9121e05dc04388a9004a01220bbc02f0fe205da054c02f0fe222f40ce802f1212032446a802f0fe222f40ac8157010e02a44544025805e006401288a9063a243a0b0c19d0321032601780c9122e1e6c0b040c9805e0044492815902aa0be442080c9055e01a426884a3093213e419942af855e00bc48683970062104419e42af805e05de0ce88bc81930be41be40118022143c14c829303dd02a629d83f480830c4c1e14011805e010448780c9015200441e282af0cde15ac28783bd11de05dc65e43c5805e010448780a9070f0c8449040c9805e0104487815502ae0e4c1d180c911dd02a601780a8808300bc02080a98fe222f2020c02f070e010447780a9072632f428a862508fd041e017815500621de4216890d047e24a2012c02f02b2055c00c8025115214ec48940a9878a00bc02088ef02a6055c48681e5072e0fa40548727020e1ce21f4c1550ef200bc11d890c878b0e1c1cb81530f8605543bd810710450e1e017804111de05de0f2890c82c30fd4484410d82b2055409283b8808300bc486815702aa03241d7891b0726078c020810d02c205940cb800f070e22f2086c15302aa189c3128cc519660e0c16481d9021a1d42020c02f02b2055c0bb80411152060448e43bd893e055424c81570192027c1de43c1840a24fa1cdc00f11890e6647b8119118905e60bc818112750bde1898798805f1fc401782f7128e028400a894e85ef00bc46080a1033a00bc4608293053a069404e802f0532055414988f103da04643b781e900662562017c0a1005d036e0f080da830f32d400486c2805f061c017801f057f07342e083b8841b12e44ce4187805e0afc24f84910532054c145815707d20834076402f85320a7401781cd07360e641f383fd030e127c0ac815700820bda1ccc3c5005e00540e683fd07310e6e1e28015005e00cc4b1439992e212cc4b3428583c223d2019c3fd039900be04e83c5093e12641e0803311ee2404149829903e2056414e815703c6100c1cc88f50a76229c00488fb031e0604386872f02ca00bc64e4033878a0784019410988220d72019c293053207c424c849f078205640aa829d02ae100c1cd839d12de261429d88b902121c7c37e8033031e0a12084c49102b2054c0aa849902ae02a408c8727119e042409284310e75100e0a981550ef61f0c0848107198d0ff627c84d50771073624881cc878b0f1449c43d1879a0f444ce43f5897a244a103c201040e256a1ecc31310190f1625b8996878705640aa8062877f006464e860a8773124424c843106bd0df62488499086a0df21dac1e903020a121d8c29902b20a740ab8187008106b6149829d0359012600b815902ae19e400182d9196e1c64024405d803a0172138c50904e10e9e46088bd04760d4a1cbc2930516090a1bec76d00610dce208823300610d7e149828b06bb090c018431d82b2055c1e24303998a1a0430342cd876a0ee412542c98ff60e0a162c2c5083e108462442c5989e108c62242ad879e33dc070429b85361a1457d429b87460e6c5f5429788160ec2138c4d105350996227840308de092a055c23f015509661328d2284ab0c6417f41df85760ae420184f082eb0cac15c415b8402009c0a580570c5606cc0ba815b02a105f604882b106b201f4650847b07e1057e0d982f2826312dc50f412f8786161207ec4b718e903e62ea81d280cf12dc632405d993a182202bc02706e5015606b81da808f04b41008326802b03e407e804700ae017400a839b04e20154607405d81f203f4023805d00ce00dc178835d09ba0c0a07cc12f00aa017402380f9025f015c023806709aa00dc68081de81f300dc03384d501f103f607e8055008e01740dc40fd80ae011c60a40f99a0212e42924047808e03e40f0839b002a096207cc04703c203e41cd801500ae03f423c831c81fb085c5e640f9808e07841cd801500ce13540af83d8808f019c26880f900ce00dc11d8017095a1424023812e81f3015c02e80f9026212ec07e41319716027459740fd96a6027457b40f9806e346c033405d80ce134407c80fd073201740338037025f12e425a84ad0a0a323a07ec05d002e05f202ec03700ce340402e805703bd017600b805701fa03e45eb823b079e081409783650822107c54f805d179903f607e806700ae00dc680813081fb12dc0338057006e340412a839909ba03f212ac23b06be319207cc067006e3402023c04706f9019e12a80f900ce0a5c02a8462852f095407c8067055a005425a8296855b095407c8067097a0ab41cd81e104b31104225425580ae019c07c8b8d013a)) (q (ReplayFast.packedGroup 6 0x2de05b865c82af0604004816480a70bac029410d873a062a041c451021901f6041807d02ae06440e741cd840a2f220e3c4bd1479055e0ab870e838708ec66c41bb8402057a0d6c18113ed06960cf8a2c834311242dc84d70e2e16620c8c3750571063e5af84b316b103262ab82410191062e0e18c9683130b045a9418389662d7a0bdc3390c3905e600b86a280ff01f41f8807e828b002431e40ed828a03b20bbc3410cb9058618b877105fd035e1948325069200d41eb802e815b08fc21183010cfe1a0c2908cb301ae044c0ec80ad07f10196031883500c90566173802e82af0db41bc807c82ab163c6618cb309a214242d582710b0a104411985170705054e1a2830c81a30d5406840538426014c1694125847a0a1a028c2d70cba0142087c20505590436238836b005d042626a84f880a711dc029410585a60b5c17483e5005d014e15c82bb06d6014a067c4d5019d040613d83a0807f0eac01f82bc81d30a241d0403f875603a415b82d1095e027c050801f007e2f4c5d686af17a900fe17d8101182e2d946098013007e009c081c17b193d040608084b71709040600980eb83c2015a074c39109520af2073c309094e0af2028ccd300a21f92072c3e305ad036634f8bc881ab12dc61a40d1868e00ba067c427061d03361348af2819318fc2b38112817f02fc0f081e9186502fe05f8b44818f031c0f08480818f2c440f18b4a817f078c58740a9833a299a053c45d04b1021e5128a270d5e280a03dca2f03c6281a036c50909a201b2037c47705720dac00840698b96064a008c01103bd014e00882cc80a30044132404f8022062a026c01107650126008883e8073004401c403580220402018c011049900be008824a804b10742fb401189220a4c24c828b005e004421a84e4802300bc029807b00a20094008815902aa0a4c1458125017e26e44c388d1005217243078035013e241412480310482031a01ac1cd005f01a401a805300d200940aa8159024a1dfc01784b9002200840288087013e25e40c48948805f00443bf812d004a05540ac8069024a01ec24f802f0922014c1f7805102a6261c468804900de027c1e88709009e01343f181ad0f7101a63f8806880df014446888eb120a04640244069804a029c04f8011015200a403d8069075a0e4c25c88d1136a01440378904814f01a41c9805300f6127c017849107de014400881530932055c21880a7130e25e44ba83cf06fe107c3a180cd0fd1029e03d801107a200a4028825b19860e041064069802201ec24f802f0922014c1f78069014e014405480bf132211144ce40bf897202a602987b4814f14341c8408780a601441cc804911b901a62488053093200942188069095e007c4c089490d5e2612034c0250946126419a806880a70a4c145835d051600bc03d8299041e055c01281590a76127c24881550526126414e80bf01a210d4218809f078e13e40f8818f019e02a4075808701921da43fe87310fee029c02940c98022081c1e040a981520322068c0d1092200bc24f807b085a0fb426c40d18f3602fc145807b09220a741d0834b037613d205fc4d30922126405f40a981520042067c179116a05ec45640c98022054c0ab81c6815302a406c80d50e4902a6008815302ae1ccc06787b0810f0a6414e818f052607bc0aa8157115e25444ac83b511e101ee01782990516082c012807b093e12bc1e5829304ee139403d8025093e0a6425783cb095200bc145820b0aaa124424c827708660f743d7407b80f60afc040c50b02c501ee1dc802f05320a2c10580250526142c121837d0062020415e8313010e0f742ac807b0afe13e2043c2930516090c018841100a202a41fc8683010e12f417f8932810f0bfc4ba408185260a2c121803106fa00bc14c820b01ce039203dc49f05320f2c2aa406987160af2028c3b100d2027c028810d004901a60048013114d014e47d89010ab62412028c02502b2055c00780091192229429d84b50735009619b884100490126008802104b614840294025804a0f0c461894702b2054c0aa829305160674121823b020a060a012c01700220a4c14e80690096009409681a500a10096012804901d201ec2df88e080f7012401284d5061a0d2c024801100f60f342df88dc80f7012401284d5061e1044034801102b2054c23488dd070a1a3464a807b035e0582034c0490fe205dc017835f08220e9a028c05101a1014e096810f06e6021a028c15902a605540288755009a1c1a028c15902a6055402980510df501260248069108202040ed868302a60554064831904aa067408140c982aa055c4c784170eca04e2040c84102aa020447c898f02320c840d087728103076c34182930516042412a4069809205640aa80c9108201a4463815902aa01a4149828b032222ec084808083230044149828b02120d4a064c15902aa08ec4208069118101260ac8155108201a406480491a0608cc0a98155063206740c140c982b2055442080690022055c463819d01a20334064404982b2055442080690022009c45f8319033a01220bbc5bf1175041e21183528193032437c408182b2054c1fc8cd90d0606bc1808339010103460ac815302aa1edc3a6804f0e050126008815302ae064c39a87b7009218fa064c15502ae1c740278734815300440138029125d021e010812d0dc9) (q (ReplayFast.packedGroup 6 0x27c04e80a5009600dc02b805f08ea01d46148c1f01c6281c03cc0d7098101d602b809f025600dc025809d00be11d40cf80a5095e01cc0438a0503da283c1ac80f680e7037c306807905e2029c313405f956a2a5c06f89ca809700dc02b812b05d6017c04f804b156617fc0278ab080bf04ac109805f006e015c146804b825600e617585e6806f033400980a50072015c09584af022200dc61880c70802008409682070296172464d8139141217ac307819714ea0bac03a817b05a500de0888039025612bc06680a503e6004c0358057006e067c04a81e9192e0e2435e86210c4e188c00c802109fa157c2b28681192a144416f8c99029a02f40c9855719be0d9c0da81b100e608d418082fd0832104c0858313062a02cc0588393073e03bc04482b706c60b64175817f099e281406281a1009502560668013033e054402b809502550446066801300ae04ac2578111033e04340a88bb68223033401c8057025612bc61c814f1769033601c8057025603341fb81b9083e130435e85ff05660bac08840cd80ae04ac066807905ca037c097809f140a0bac1698339035e06cc5d8412f82560b9458689d504260f742598b14819b015c066809d0072107c02b812b098217fc66a82b305ce0bac08880e30c1a278a088c58100d604b423281110336061201cc057032200e402784368073015c0c8822f033e04ac25781ad025e071405e873f0c7e0ce40a2803905a60bac04341c580ae06cc0278bae825f17ac31c8557032608cc1bd804f183e309c259812f184906be3ff80bc835b013c178419180ae08bc0c8801300ae013c0cf810d192e0cec20786268323015c09584af009e308a0c2c009001e270207bc6bd05ae0b4c174818481eb03dc01380f481ef03dc54a801d138d03de011802101ed053e1ce8013083e04cc0b5824882830ba41eb4123896e2ec207dc48f028211f416b40ed81da30bc2118c1c81db107c2108c26817302e429d40c189520f9c25f826b092e156406085ad01d903de00c89e081eb008400d89c881c30bac2ff40a7883e0c0a03dc331056d015e03d86af00ad01ee02b812b095e029c5f8801f025612bc631807b009e31ca03dc12b095e01ec16780fa80f7007c09584af18c601ec640809f168a02fc0d7407b840213042ff858704a60bac0eb800900f5029e09584af003e12dc0c88bd5013a027c5ae8beb014e2f8426085ff05d627e406bc00900360fe2053c12b095e12dc00f804f17a9015e09584af00ae03d45fb40578432015c05384b702560644052813d003e2f4c0f184a70c92193c3238601198a32dc0ab89f705d6084c16983c9070a16c42088bdf08ea0c3c55381c501ae04b41238bf8814f078c02b8bef014e07441ce80f7003e013c63040a78256007c6308129004e0804324864f0c0233142f98a2d04260f2407085b1025a048a02bc0a701ea078c25b805b18fe004c0508057173d048e0d68c7081eb04ac25784b71911029e1518190809716e4053882f10521cf426d8443029e0fec40582631a46048c41e804b007e20c44158461058e03d20d6c01f18c211d456b4125833e04920c8c12b095e007c0c88b0115ee2bf435e804f15f212cc58181ad05ae0b4c20a83c907ba0bac5828afb13a61c442f48164835b06440958afd095e2c042598b03003e2bdc1ac8a8f035a274c0f78164835b007c57b812b00be084a0c8c19103c2007c0d78bd283230784009812b095e07541678bf717de07945f4819117f204ac5f784af17ee017c20f8213035a09220c8c39d0a3a1b1c3648565198a161c0c841e582562fbc0f0801301422d6c10389f705d6084c2f383c907ba2a9c112836483ab013c1678bde835f004c191412b835e04ac04f8037041e082c05081e503aa2d445e2802102f20f4a095c12b03ca083401b801f096e2ef40278bbf049a07540f084c10966161c5e4824b03b1093601b84b7003e2ef40278bbf041a083c105809d16a20084096841f021e2f2412581a70b021302125c233047e04bc5e5420d806e0832123c3cf040a0382122c4b316f9083e0f281af003e00dc5de8247048a083c11d8485098109160d78037178206bc01b801f177a027c0ea81e1014206bc01b8b510d5604ac103819d048a27ba124c44706e1083e10781e4848f091c23a80370491083e01b820f048e11d4124c12b096e2efa123c037003e04ac25b8bbc841f075404e8037003e083c5ba8c410bb208045de420f841e04aa121c00913c9083e10784b7048509160be8a5e848700dc26085d5044309e45e2420f83aa027c01b812b041b12dc5e0420b825600dc25b8a9c840f055c2f9862683e3055c0f7c1450c4d07b613f855683cb00dc09581df896e2eaa0edc41f06e104361ce81e90026067c64b810d0c4e188c2b28c950166042c0c9412f8952129c09741d5806e04ac25b8af4839b07e42e141af896e04aa0c8c2c9016505b610081cc825700dc359812a82bf0c4c0b6412f897e16ac097806c825700dc0958c4b013e2c7c60381e103222dec5e1820103aa193c013801f187e057c1798ac10c9a184c0d7835914f6328450b412b806e007c61f804f188e06445bd841f098216042ea81a7022a2b040958359063d064601b801f187e028404e8c4b163e301c0f081d90b0e013c2608c4680730b4c25382d7062200e4186418b884a00ba0b2c1e302ad) (ReplayFast.packedGroup 6 0x2e41ee80ad020e2a6c54e8aad042604944e48aa9047e0182074c01f05ae0504074410781720f7405080ad02760fe434183dd05ae0ce40a38107177504ee01080f504262d42083c5cf09c6041a056c0b902762a6c55680a1152a0f7404f82d7151e0ce4056413b817202841ee803d05ae0ce4083802116b5041e657842317f502e6050805b030602e402d8107096630045e48aab1772008420786c7024a2ff42c881e30a36131464f41078172016c18b84b30dce2aaa05cc05b09662fe203ec019027501de00f807c80cf12f4033403f865200fa02dc0a100b608ec5ac8aa5020e2fd202dc0a1156a014e5b58c370482041a01cc4b700ee054c01c80530172004c04f805b035a1abc5a241ad8026027c00489df002e2c7c00f81ad097a2ca205cc0090026003c00b8a2b18962a1c59f8091014a007c05c865e814b12f462e40778392029425b81530072057c01380768393072425b8153007202841ff41c9896e054c0e4802715d207841918b9e8393054c25b823b08aa07840f38ae8819f12dc16f4039819e054c01c80530402068e20f823b0da2170c139832682a712dc25d81c8819f12dc25e80cf0072007c20f81a302a6078411d81d1842e07641c9864f05ee0af20a9c1a302a611e40e84153803e002427684bb02a6346c63241a3802a2dec04e8b1f002611e462840cf897a033a071c5370ca9033e01c84b7002a301c071801f019e00746098153140d033e0098132807312dc01c801303b6033c0d182010bb231c201cc4b703b6014c067821b002a311c0d1823b03c2076432785cf0056007401c8c5883b712dc0678c1e83af067435541d5896e2daa01cc0391445073e5938045163907160098cae8387005c0098b1a82d7004c00489da82bf08ec2e781c30c9e0e3a0a1c4bd092903ae5bd80eb163d036e0b9816b01b5043e00e89cc820712f4609405382ae12f402981430012005c00f84b7158e071456040538286002400b80cf0206007c0af8053096e3174625806f1455014e25b841f0012005c000801f039e032c09680a3021e346c5188c5300a631920e7c013003e346c0e7415f8286002400b801f02be0cb4608806f1409057e25b8143019e040c00980e3025a07241e786670cfa16c20a1c0cf0206057c0a1801f002a12dc5638ac1026600740e2c06f139d057e0af81c4839f12ec28c41c5810a033c0818023083e071427384b70393007c68d8c34838b008c1fc8693096e038c0ed801f09ba30ca081c4bd0206005c0098009003e071406580a3092a12dc5118053188d071600f83608207126c127801f0046173c3278d1b09ba040a0afc02302bd026e04d8a3e837700240da41b9896e281a036c5ab0a121344036858508a60f820dac4b7146106be189866c81fb12ec07e4175883e0a520a9c62902a6197a099c13307260af4189823082bf08ec24941538726057a081c2a70406078c0818c748023014c008414d896e311a098c4bd096100c601881748223005c20d40cf897a013c067405f8656054c02f40cf836a002409881b5002e06e426a81af06560c3c067842b022205320dcc1b5001e12dc53f41b5894a12dc23c8c6080cf12ec03341b383c21aaa0d8c01d142106be25b8c3e835b0eb432f41a1803e01ba074c0e909d212b20cdc0190995064600f8d1a831708140108630830f004c1b4417f895e17820bdc16b02e60a0a0b4c017193e05a43184157803e097a037c21305d601bc1694125824a020a09dc23d030d004617582d5016e0f8c0084083828a1a4401b808305ad04961ee83db07aa12bc1d6813b024a00ba088c2ef022105460f08342829f067400786e881d31544114855880af0d1402b40e786b2179c07484f2807f109401f80e6829b007c15c40c78752031a0a5cb31047e2c2208cc119019105161d685070721026e1d7809a827712bc283822d08b61a4204dc2eb013501ee1d5807a825f0eac30a412b833e01a205ec19f0179049617382b506d61972088c2ed005d026e00f82ba80ff01fc04d81cf05121b7a02ec00900b903ce17580f281d30ddc1b780e90a45042e25d8a1881ef315c25d8bca81df315425b8bca81cb2d4425b8b7a81af2a7425b8ac0819b033425b821e819b0e945f340c78852062a062c241069d02fe11e81ba817b060403440b3896627d2058c00f1475029e0078a3c812b2b0c25d8a9c8113077c6034087896e28aa03acbc1096e312a039c41d047a072411e841d0f3a151c09d406383c60492030c23902c901460308063032e0f62024c01f0656334c0ba8049061618a43a282e7069a0d2422c802e8093007c024830700a1017e00f8cd302ea1fcc136840900af0d4401740358282007c16980e5006a00bc68e830a806f0ba41ea82d4803f00dc02b801f00970b8c6094037809e00dc0cf805f0096015c09584af00e6282c4ea8a07021a325c0098a050c46028464a89e3032609443674073806e017c02b807500e62c3a03ac075001200dc02b812b095e0434619860d0c4e173c00e8bb680eb002401b819f00be04ac25780750036037c05f8c9a80eb002401b8057025612bc19f81e90712007403a80a1176101d602b8b4e806f017c025803700ae04ac2578c3118722c440638ab71412055c23a8627184233140ed82070801017e025803700ae029402f81b9156e0fdc50484750012006c2638c2080bf)))) (q (q (ReplayFast.packedGroup 6 0xcc00840ef85f200da01fc3ab007d03b6257806e81d70f340d540e98d0233142e7811b04cd039e28384af02c503960e780151631037650e809f13b10346068810481b314242034031803e1fcc1958031061d035e00b8013163103565628015157503160278036812b108c04a40bf988a01ac60240b5802e02d205ec0130012277205cc01f04ea107c0d740b580122852056c42307e60c4c05640b385b60bfa058c15d015d023e00f8009011d02be00f81d0815b09042ab81490225025e0f08086808306740204095833a046203fc34d0342012403f408f803604ca045c01d0265022600e84ca8107007c15d87df0c2a0d5c0ac407d80520fe2039c0af0225016e19582a0804b016c012806b007201cc004801d096e0634648407385f200dc0da405b8976009602d807317e601f4035802501062aaa012c05b00e601f403582b1079202245fe86771802107411e8711004a1a3404b8bf881132fcc11d8060810700240cd81f1083a078c600867717f901ce041806b096601cc5fa4087833a0a1a041c4b300fa01ac268808304ae1302041c4f917e101f602a807d097600e403582f9006e02c450c8c57003a063203ec05501b1016e17c803700b50116022808a80d701ac0198009047601f423c811c80fb00245f480bd17cd01ae17c80370066021c4f940458cc60a7a01bc045006601f401b80fd008a00cc035807d803e004203dcc9504f22f7a035c03704f90116022803709390116022806b002e01d611d815f00e305cc0b882f280d7011401b814c808b00dc0228015177d01160198167006f068401b8045002a0222022c03700f500f60918c28806f00f401b803305620f2402285b10d1a32540358221007217f42d886930b0e1a3436e841f01de0314403857901ba32ec0fe820108d604fa01ec03300aa01d201bc033006e00f403880ed00f6005c2ff84c105b20fe40b08bb50046088a03dc033176200cc0424071807a01560198044807b00cc01b808f058a022401e805501ae13042c0858701de08fc69481a7196a0784072829f013a0f9c19c8b210a0602b202ac095007a13042c3805501ee34a40f0809d1645015607d821100f605b409687c8807b00cc6278abf180a2f0401184bb189a00f45bc829f013a0ce40e28b1c807b08040834037832200dc02a841f002e00e413084c10b0217541fc81cb047600f40ca40558072036201bc03300722fb434d803380660f7c1588036806700dc05a803280a7067c2ab40338066072c06a80330976072a019c157006600dc15883db06b21af402984a704560404073403380aa00ca029c03705620f6c1ea85e706b21af4175802f025e01fa019c15700a608440fa818f006e179c14b80330476013c10286b7046e20e432586dd047612cc29f84a117e9014e0ab8053024a015625d84b70171014e0928037031e08ec027807117922fcc6008be317f2108c18b8053037e0152038c23b009e1adc327868109661a845fa8bdd17de0c5c1f9403397fa2fcc11d803300c20156535817d13f5014e12a867f0d0614846598054807b01c408a4037809e00dc01e805300fa020c567407d81d200de0278037007a020c02980fc806f013c059815700a600f40418c7d184a049463d81e301422e5c010807d027228a401b8a848167013c01e8053003e027c050815700de05ac5d780eb16a900f6029804f0166300c027803d184102ce05f804f00a602ca074c05304b902fe05f804f00a6042c074823f01422d5401185cf0c9e07640f0809f15cd03a605f80530276013c05080e88277013c0508b988217013c029801701422dda05fc10b017e00e40278053096e31da085c053009e008409d823f013e070c2e7864f0216076209dc04f00a6007c12f8c49007a31e2094c1e11a51042e0f08af881d700842e7864f03161adc0f0823f167903a601c8b5481672af401e8acc81630024085409b947a00144e9400f801e002400989bc80a7055c029405b816627ea029c05300b60f7404182d70672027c285837b002e0cb405680131649020e28583dd010603a202dc0a10136068402d8053002e025204dc05b00a6027c0048013138901ee1228b7a80b7014c02d807b002612ec04f8aee80f7004c004807b0162026c4f540b1806e027c058409b801212cc4f4407b802e2d4202dc05300b601ec04d8037097606ea04dc013001e027c68f407b80a6016c03d8009013600dc50684b3140d026e009800f0136061203dc05300b60024007801301d604a401b813b146900de175803705a601ec068413b896628ca094c09f149903ae029801301d6081408340eb813e2c0a02dc05300b6005c60584b3180d016e075805a820f08f468a864f0ace108c0d3405b842205b40fa80fb018a016a075c01700a5016e09687c680a7014c01c805a80a7016c029810701d60f7404184b7180e00f461840eb81d6014c083805b07ba020c25b8ac1007a2b5a075c10700a60f74041809f0142016c25b802301d600f40b481e11685041e02d84b700a6016c09284bb0173322c01e8c5280a7014c02d80a103aa12dc5d28b9f00c62e82029c0b90a160f7400f84ad00a607e4275405380b6032c0838223096e014a083c05b02b6009c25b805915b902e602d80b904c2035420784b70c9e04a464740b98976016a056c423028e08fc33f8cb303ee07aa02dc15700b6) (q (ReplayFast.packedGroup 6 0x29c0258af314ba04340268051048204245dd4051832618fc2af8567199a332c189841108420d6c5dd404b897a0c8c0f081fe8047005400b809d0142012c11d802300ba0164072811d1876035c09580950522041c53c805101a9016602e80230096005c04e81050476016400981e1043a316a02ec0230096005411d8017013a2f345de8af7083e0172011c04b0476005c04e802315ee0304009805b843a2f4a011c04b002e027417d8015013a008c06b84791881008e11d801303c211e40a881d70d56008c00e8a81032e016c510405981f60274082801f010604cc20f805900bb078405740598072036c0a54017818e016403980a9002e2ddc02a8b80802f02a402c8073002e2dd405f8037083e017c4f280890155005e05480c700b2005402a80bb002e078408c8039171a08fc0bd834280b301641bd805d090e025a02ec05d00b2027c00782790d5e18dc04c8aec80bb0164019809a80b30364092805d018e0a940cf803900b2048c00981e101b6326a02cc07300b212f404840d9824a031c02e807317262e74575803903c22ea420e823d015d0246009800915ca00dc04840d180ba028a063c1d5169d02ae08b8b4e815312f4160409b85962e1a039c115009e01ca04bcb6900662d92018c4d3006101f600f8132808301045e24079809e0012020c04100d1009e02780268083013c020800480e300cc0358bb080c300240308033092e0a7c5d880030672006421e406180c201e45a7406180662ec2022c497000501060228baa80772ec400a8baa805b12cc030400d813600b400689be801f003c073849d00fa003e348831301ce02a428384af075a003c02081030075003e07380a90ada12bc0198071001d010621180aa801f0284019809f015208f40208097001e021a04bc10b018d021e0a8814f038d0106019837b0082037404b89c28083021c57280411485021e0f0812b010e006c52940ab87e602ac33f407d813e02a405083ad095e0af418980b300660fcc34180d1175a01f45a740d180262bca063c0290cb502a605486770066047c5ec40c195ee07845d640a9806612f425b811a80ff12d425c8bf280f7053c531406d88ae116c29c406983822ef2032c2ab17a5018668d8bd6808b067c022404d97ee0b745ea8033009e2fac002804d00c22f1c03280e113f1019616e8bd517ee067c5f880df01ee2d7400184b3092e2ff2030c03305360aa2026c04d013a2d72026cbf705ba2f5406289f901be2fc2022c0f90981009e26080048017067c054400597ba12d45e6803713e212cc5f18baf001206040028be100c2078c119828303f2002c11f8be480170364147806c800b002c0028bbe80172f7402289f1096a2f340058b5501be2f7a005cbdd175e01142598be3092e002a002c02714c200ec4f8819d000a060467c8068804f009c13e8baf009a12bc1dd861500cd01360198bdb02fe00ec4f88af9016e001c026800300320194270403b807603b45e64045806e009a005c9f100060064005807b0b91009e01d8bcc80430084013800380862a74553807f15420c5c5528127153e00dc4e4800b0c2219a41308003008a03d2021caa701822ab40218a8f02422a6a060c677008604bc547812d15460e7403f8aa1026a04da021c137025a2a8c54d80c1152a098414f83e7067201fc5508043025e05fc28184e9039a1562060ca9b0182010c06340c1954a030409740c780fe2a82060c0f31392037c55340438a1e010c54e80ef13922a9409a839304c200240f1816503020a0c31381f90d0203042f98a9481830a7c06080d106721854063413581de2a6c4e48aa5025a2a8c13081e302ca189c3128cc50a5634ac28f81551559010e07789c9025e04b4551800b154a0b84021412f95b212dc554412d806604d2016c02d000e026a095c01302a104965a782c1022d048e578805d16fd047601c8c42823700e4633411796a6045c5a98b5901de27840c0800916b608ec095411996a211cc5a94117809e2d5208ac04f0311044e5e784b517cd043e019806b17b5032604f8afe818f28dc2e28aa6814f004c05340b593a604a44fe40b381f612dc0278c1f01f612dc05980b50012007401c84cb083a30da05ac033185102ce07d804f006e06e2049c0bd00ba02d2048c9e500ba2742028c09108460904028408380260412028c051022e044c0648521032e19fc0594073896e12f45c2404d86ae013404140718d220eb4097832f00e20aea032c23f0842089c12d83430a4201ca02bc01d068500fe66983a9007e0cac02b87e5018e024c03240238056008c564410b80561bc2083c02b0361041625e82fa80e30bd42468405086a051202cc23d00e208f402c816f19b1040e01981428203008c08740fd809e311202ec039013e0172033c141097e1af4017405d80ba12dc25e8c61097a12dc080805d00ce03f460984d300c605fc631410180ba12dc25e80fd18c2317462c819f083a304c11e8063101a318c18986b880bb013c02e84b718d601ac614405d806e12dc02e819f034a3234638801d0201017601b805d146607b4511410180120632068c6bd01a21d143ef407f809e04da03bc34d0342012403f807708f6120a03fc09d00fd03f625e81bc81f712dc08140f780120efa05fc033017d01fe0bb807e816f00cc05b405f802e090a01ac177006900c602f80308023) (ReplayFast.packedGroup 5 0xf241588ac0801f12f40008015038200041bd80070196028c001801f096a01fc68d8bf501d608fc210868d0d261b742c3857703b2163c0ee800f196a0132007c3bb087d000e0598bb3096e00041bd801f007612d45d684b300de2ee402789ed00c20012000c0010166000400c809f0066000c17d80170001000e25e8001803200cc0008bad072a000400c800700662eb404f8af3030e18fc00f8d1b1776014c5da40018032027c11d8001003a000c05380868007000411d809f000e007c00780050026000c01f817908da173c0cf864f0d6e0082009c00f000a08ec04f8007003e004c2368281033e00860408bf8802700c40bc400f800208ec003801f001e11b41fc85cf04b6067c341863f0c9e148435b80ad17f2346c5fd400f813e05e4009800f01921abc026401d8032000411d809f006604ac57b40018476027c0198007000200a4060805a8033001c00c803d003a08ec0118055021e2f040248077004201ea011c113003b00f400384b70436024c06280a480330fac0034017802601d2003c0170142001c00c801d081a008c61e806b01f9007601380170142001c042801c804f015400e8007002e02840984023897a007600b80a1000e007200cc007002e028400c801d85862ec400981e106462fa200cc01d0032001c00b809d0142133401c84b718ba32140158050803b001c0674019802e007c00e80390032004414f8339009e125c00380170142027405e81010b92096c31d8cb30046307463781291665008e0358147185d007603c800700e1006600b80a1019a001e00e802300f200dc00e80170046009c5d9809d15e603bc25989ed1772001c03e8019008900de011804f0046007400280250982161c20f80370096009c00b809d003e125c68d8043033602d2025c01d004e008c00b809d014e004c0048049006e274a00ec023009e02cc0118037002e027400e8023004e00dc20f823b015e009c02584b703c213b200ec4b70072288c59a8c77003a014611f812a8097007c004808a804f008c00b80270166014400a809d014200e4162804a80a3013c011404b806e044401c801500960c0c265864f003a275c0948a1a8097044401c8b1b142631240f0823f00ad009e00b80a10076005404e8af50046078411d81d90b0e009a011c023097a012c002805100ba18fc02c405d802e02743408cc501d202e40bc40598476107c25e8017013a074c02c80b102f101660e981990476065425e817501d2000c32781a303b212e410a826f036e038c10440518186008a025c04b002a008c25e803100d1012e01184bd002a01a425e800b00962ed40d9813c809712f400b800b013a))) (q (ReplayFast.packedGroup 3 0x340ee808d1936177428080d30e6e130c3964021897e003a00ec00f076e019a00dc00f02fe004c35c8019000a0c1401a4019801e007c00880130002000c003808f0982119c4fb4009801e004c03c8013000200745fa801f001e00545e1801917e600444fa8009000e006c0c6401d8032004c0c88bf28033003c00980030a7a005e0128078801f004c0078bd10026003c0008003002a007c00b8bbd00322f6411e84b317ae007402681fb000a107405780c1033e0f6435c401d80c6000a00cc00f0026007c016401780ca004e000837b000e032c0688003000e08040078001002a00e425b8c55187e108411f8807008e) (q (ReplayFast.packedGroup 1 0x2c3568002800b004c007804900320012003c0130a06007c007801101e205040048003000e032c00d80b701fe007415e8021005e0cc403681a90016) (ReplayFast.packedGroup 0 0x30026000400a80408007003c0098003002e004c003804d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20730 : (runProg 6 (evenMask 217) (s20730,get4 s20730 0) p20730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h50 h51 h57 h66 h67 h73 h77 h82 h83 h85 h89 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5368,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1374,(R Z6830 u89 89),Z1374,Z1374⟩,⟨(R u48 Z2261 48),(R Z7632 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3424⟩,⟨⟨(R Z351 u67 67),Z5849,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1631 32),(R Z7004 u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2461 48),(R Z7820 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3668⟩,⟨⟨Z614,Z6222,Z614,Z614⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7224 u83 83),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R (R Z2892 u116 116) u118 118),Z4763⟩,⟨⟨(R u18 Z1005 18),(R Z6582 u118 118),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7362,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3151,Z5127⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5597,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1430 32),(R Z6851 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u13 Z2314 13),(R (R Z7707 u89 89) u118 118),(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3489⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z5934 u118 118),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u96 Z1657 96),(R Z7099 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2484 112),Z3758⟩,⟨⟨Z715,(R Z6274 u118 118),Z715,Z715⟩,⟨Z1943,Z7254,Z1943,Z1943⟩,Z2978,Z4910⟩,⟨⟨(R u21 Z1105 21),Z6652,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2153,(R Z7385 u116 116),Z2153,Z2153⟩,Z3211,Z5183⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5697,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z6907,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R u48 Z2352 48),(R Z7736 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3525⟩,⟨⟨Z497,(R Z6058 u89 89),Z497,Z497⟩,⟨(R u51 Z1771 51),(R Z7131 u116 116),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u51 Z2634 51),Z3832⟩,⟨⟨(R Z772 u77 77),(R Z6444 u83 83),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z2004,(R Z7273 u118 118),Z2004,Z2004⟩,Z3006,Z5007⟩,⟨⟨(R u32 Z1209 32),(R Z6720 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2185,(R Z7590 u83 83),Z2185,Z2185⟩,(R u112 (R u96 Z3310 96) 112),Z5236⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5749,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1558 96),(R Z6963 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R (R Z7782 u116 116) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3617⟩,⟨⟨(R Z538 u9 9),Z6142,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1834,(R Z7177 u89 89),Z1834,Z1834⟩,(R (R Z2757 u50 50) u53 53),Z3871⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),(R Z6532 u89 89),(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨(R u48 Z2039 48),(R Z7331 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3078,Z5070⟩,⟨⟨(R u18 Z1315 18),(R Z6766 u83 83),(R u18 Z1315 18),(R u18 Z1315 18)⟩,⟨Z2231,(R Z7609 u83 83),Z2231,Z2231⟩,Z3341,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5417,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1385,(R (R Z6834 u89 89) u118 118),Z1385,Z1385⟩,⟨(R u112 Z2279 112),(R (R Z7692 u89 89) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3436⟩,⟨⟨Z372,Z5862,Z372,Z372⟩,⟨(R u96 Z1645 96),(R (R Z7022 u116 116) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),(R (R Z7834 u116 116) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3697⟩,⟨⟨(R u13 Z622 13),(R Z6242 u83 83),(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R Z1918 u97 97),(R Z7239 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u113 Z2930 113),Z4778⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z6604,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u73 Z2113 73),Z7367,(R u73 Z2113 73),(R u73 Z2113 73)⟩,Z3155,Z5140⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5623,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1446 96),Z6861,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2332,(R (R Z7712 u89 89) u116 116),Z2332,Z2332⟩,Z3496⟩,⟨⟨Z472,Z5966,Z472,Z472⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7104 u83 83),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2508 113),Z3762⟩,⟨⟨Z723,Z6290,Z723,Z723⟩,⟨Z1955,(R Z7259 u116 116),Z1955,Z1955⟩,Z2988,Z4926⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z6670 u116 116),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2164,(R Z7391 u118 118),Z2164,Z2164⟩,(R Z3236 u55 55),Z5189⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5707,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6911 u116 116),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2362 48),Z7747,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3555⟩,⟨⟨(R Z511 u66 66),(R Z6078 u116 116),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u51 Z1775 51),(R Z7140 u118 118),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2645,Z3849⟩,⟨⟨Z777,(R Z6498 u89 89),Z777,Z777⟩,⟨Z2014,(R Z7282 u116 116),Z2014,Z2014⟩,(R u51 Z3019 51),Z5056⟩,⟨⟨(R u32 Z1221 32),(R Z6735 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R Z7595 u83 83),Z2189,Z2189⟩,Z3321,Z5253⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5782,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1574 32),(R Z6968 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),(R Z7790 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3632⟩,⟨⟨(R u73 Z550 73),Z6160,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨Z1846,(R Z7182 u116 116),Z1846,Z1846⟩,(R u119 Z2827 119),Z3875⟩,⟨⟨(R u51 Z945 51),(R Z6548 u116 116),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u48 Z2050 48),(R Z7346 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3103 u116 116),Z5076⟩,⟨⟨(R u18 Z1327 18),(R Z6773 u116 116),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2236,(R (R Z7613 u83 83) u118 118),Z2236,Z2236⟩,Z3380,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5459,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1410 u83 83) u89 89),Z6839,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2295,(R Z7698 u89 89),Z2295,Z2295⟩,Z3446⟩,⟨⟨Z380,Z5867,Z380,Z380⟩,⟨(R u96 Z1649 96),Z7044,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),(R Z7842 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3704⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z6256,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7243 u89 89) u118 118),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2958,Z4848⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z6622,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2130 u97 97),(R Z7371 u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3163,Z5144⟩⟩,⟨⟨⟨Z152,Z5645,Z152,Z152⟩,⟨(R u96 Z1458 96),(R Z6872 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2343 u77 77),(R (R (R Z7718 u89 89) u116 116) u118 118),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3510⟩,⟨⟨(R Z480 u9 9),Z5992,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1749,(R Z7120 u89 89),Z1749,Z1749⟩,(R (R (R Z2574 u82 82) u116 116) u118 118),Z3810⟩,⟨⟨(R u13 Z737 13),(R Z6416 u83 83),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1968,Z7264,Z1968,Z1968⟩,Z2992,Z4940⟩,⟨⟨(R u21 Z1151 21),(R Z6686 u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2172,(R (R Z7581 u83 83) u89 89),Z2172,Z2172⟩,Z3264,Z5202⟩⟩,⟨⟨⟨Z263,Z5723,Z263,Z263⟩,⟨(R u32 Z1522 32),Z6922,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R (R Z7754 u116 116) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3561⟩,⟨⟨Z519,Z6094,Z519,Z519⟩,⟨Z1796,Z7151,Z1796,Z1796⟩,(R u119 (R u113 Z2718 113) 119),Z3861⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6510 u89 89) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2018,(R Z7322 u83 83),Z2018,Z2018⟩,(R Z3046 u115 115),Z5060⟩,⟨⟨(R u96 Z1236 96),Z6748,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,(R (R Z7599 u83 83) u116 116),Z2209,Z2209⟩,Z3326,Z5260⟩⟩,⟨⟨⟨Z317,Z5809,Z317,Z317⟩,⟨(R u32 Z1578 32),(R Z6985 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),(R (R Z7803 u116 116) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3644⟩,⟨⟨Z567,(R Z6190 u89 89),Z567,Z567⟩,⟨(R Z1865 u116 116),Z7187,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u119 (R Z2835 u115 115) 119),Z3881⟩,⟨⟨(R u51 Z955 51),Z6562,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u112 Z2065 112),(R Z7351 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3109,Z5091⟩,⟨⟨(R Z1356 u89 89),(R Z6810 u83 83),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z7620 u83 83) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3394,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5505,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1420 32),Z6846,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u13 Z2310 13),(R Z7703 u89 89),(R u13 Z2310 13),(R u13 Z2310 13)⟩,Z3456⟩,⟨⟨Z404,Z5872,Z404,Z404⟩,⟨(R u96 Z1653 96),(R Z7062 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2480 112),Z3716⟩,⟨⟨(R u13 Z676 13),Z6264,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1931,Z7248,Z1931,Z1931⟩,(R (R Z2967 u50 50) u57 57),Z4903⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),(R Z6632 u116 116),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨Z2144,Z7376,Z2144,Z2144⟩,Z3182,Z5156⟩⟩,⟨⟨⟨Z184,Z5660,Z184,Z184⟩,⟨(R u13 Z1482 13),(R Z6895 u116 116),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R Z2347 u77 77),(R (R Z7724 u89 89) u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3519⟩,⟨⟨(R u73 Z489 73),Z6018,(R u73 Z489 73),(R u73 Z489 73)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7126 u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u51 (R u49 Z2589 49) 51),Z3828⟩,⟨⟨Z741,(R Z6422 u83 83),Z741,Z741⟩,⟨Z1977,Z7269,Z1977,Z1977⟩,Z2997,Z4980⟩,⟨⟨(R u119 Z1184 119),Z6710,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2180,(R (R Z7586 u83 83) u89 89),Z2180,Z2180⟩,(R u48 (R u32 Z3284 32) 48),Z5216⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5743,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1533 32),(R Z6927 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),(R Z7770 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3613⟩,⟨⟨Z531,(R Z6118 u83 83),Z531,Z531⟩,⟨Z1818,(R Z7160 u116 116),Z1818,Z1818⟩,Z2749,Z3866⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6522 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u119 Z2022 119),(R (R Z7326 u83 83) u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z3051 u115 115),Z5066⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6755,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2225,(R Z7604 u83 83),Z2225,Z2225⟩,Z3333,Z5264⟩⟩,⟨⟨⟨Z336,Z5815,Z336,Z336⟩,⟨(R u96 Z1606 96),Z6992,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),(R Z7811 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3660⟩,⟨⟨Z593,Z6202,Z593,Z593⟩,⟨Z1871,(R Z7219 u83 83),Z1871,Z1871⟩,Z2853,Z4736⟩,⟨⟨(R u18 Z992 18),Z6574,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u112 Z2074 112),Z7355,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3131 u53 53) u57 57),Z5116⟩,⟨⟨Z1360,(R Z6815 u83 83),Z1360,Z1360⟩,⟨(R u48 Z2254 48),(R (R Z7625 u83 83) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3412,Z5345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z5381,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1375,(R Z6831 u89 89),Z1375,Z1375⟩,⟨(R u112 Z2269 112),(R Z7689 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3427⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5852,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1642 32),(R Z7011 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),(R Z7821 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3670⟩,⟨⟨Z616,Z6224,Z616,Z616⟩,⟨Z1899,(R Z7225 u83 83),Z1899,Z1899⟩,(R u113 Z2921 113),Z4769⟩,⟨⟨Z1008,(R Z6584 u118 118),Z1008,Z1008⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7363,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3152,Z5133⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5601,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1431 32),(R Z6857 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u13 Z2315 13),(R Z7709 u89 89),(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3491⟩,⟨⟨(R (R (R u73 Z455 73) u77 77) u89 89),Z5942,(R (R (R u73 Z455 73) u77 77) u89 89),(R (R (R u73 Z455 73) u77 77) u89 89)⟩,⟨(R u96 Z1658 96),(R Z7100 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2485 112),Z3759⟩,⟨⟨(R Z718 u77 77),(R Z6276 u118 118),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1946,Z7255,Z1946,Z1946⟩,Z2979,Z4916⟩,⟨⟨(R u18 Z1114 18),(R (R Z6656 u116 116) u118 118),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2156,(R Z7386 u116 116),Z2156,Z2156⟩,(R Z3233 u55 55),Z5184⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5701,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6908,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2359 48),Z7740,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3540⟩,⟨⟨Z498,Z6062,Z498,Z498⟩,⟨Z1772,Z7135,Z1772,Z1772⟩,(R u51 Z2635 51),Z3842⟩,⟨⟨(R Z773 u77 77),(R Z6446 u83 83),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u119 Z2006 119),(R (R Z7278 u116 116) u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3009,Z5042⟩,⟨⟨(R u32 Z1216 32),Z6722,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2186,(R (R Z7591 u83 83) u116 116),Z2186,Z2186⟩,Z3317,Z5240⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5752,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1559 96),(R Z6964 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R Z7784 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3618⟩,⟨⟨(R u73 Z539 73),Z6144,(R u73 Z539 73),(R u73 Z539 73)⟩,⟨Z1843,Z7178,Z1843,Z1843⟩,(R (R Z2759 u50 50) u53 53),Z3872⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u50 50),Z6534,(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,⟨(R u48 Z2044 48),(R Z7343 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3081,Z5071⟩,⟨⟨(R u18 Z1316 18),(R Z6768 u89 89),(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨Z2232,(R Z7610 u83 83),Z2232,Z2232⟩,Z3372,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5441,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6836 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2285 112),(R Z7695 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3437⟩,⟨⟨Z377,Z5864,Z377,Z377⟩,⟨(R u96 Z1646 96),(R Z7024 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),(R (R Z7835 u116 116) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3699⟩,⟨⟨(R u13 Z628 13),(R Z6244 u83 83),(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7240 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2933 113),Z4779⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z6606 u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u73 Z2116 73),Z7368,(R u73 Z2116 73),(R u73 Z2116 73)⟩,Z3156,Z5141⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5630,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1450 96),(R Z6863 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,(R (R Z7713 u89 89) u118 118),Z2335,Z2335⟩,Z3500⟩,⟨⟨Z475,Z5968,Z475,Z475⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7105 u83 83),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u113 Z2515 113),Z3763⟩,⟨⟨Z724,(R (R Z6405 u83 83) u89 89),Z724,Z724⟩,⟨Z1957,(R Z7260 u118 118),Z1957,Z1957⟩,Z2989,Z4932⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6672 u116 116),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2167,(R (R Z7578 u83 83) u89 89),Z2167,Z2167⟩,(R u119 Z3248 119),Z5191⟩⟩,⟨⟨⟨Z247,Z5712,Z247,Z247⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6914,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R Z7748 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3557⟩,⟨⟨Z512,(R Z6080 u116 116),Z512,Z512⟩,⟨Z1783,(R Z7146 u116 116),Z1783,Z1783⟩,Z2646,Z3854⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6500 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u119 Z2015 119),(R Z7284 u118 118),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3031,Z5057⟩,⟨⟨(R u96 Z1229 96),(R Z6737 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2203,(R Z7596 u83 83),Z2203,Z2203⟩,Z3322,Z5257⟩⟩,⟨⟨⟨Z300,Z5785,Z300,Z300⟩,⟨(R u32 Z1575 32),(R Z6969 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),(R Z7797 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3635⟩,⟨⟨(R u73 Z551 73),Z6162,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨Z1848,(R Z7183 u118 118),Z1848,Z1848⟩,(R u119 Z2828 119),Z3878⟩,⟨⟨(R u51 Z946 51),(R Z6550 u118 118),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u112 Z2058 112),(R (R Z7347 u89 89) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3104 u116 116),Z5083⟩,⟨⟨Z1330,Z6777,Z1330,Z1330⟩,⟨Z2237,(R Z7615 u83 83),Z2237,Z2237⟩,Z3384,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5463,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1412 u83 83) u89 89),Z6840,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u13 Z2304 13),(R (R Z7699 u89 89) u116 116),(R u13 Z2304 13),(R u13 Z2304 13)⟩,Z3447⟩,⟨⟨Z383,Z5868,Z383,Z383⟩,⟨(R u96 Z1650 96),Z7052,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2477 112),Z3706⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z6258,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨Z1924,(R Z7245 u89 89),Z1924,Z1924⟩,Z2959,Z4852⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z6624,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2136,(R Z7372 u118 118),Z2136,Z2136⟩,Z3165,Z5145⟩⟩,⟨⟨⟨Z158,Z5649,Z158,Z158⟩,⟨Z1466,(R Z6873 u116 116),Z1466,Z1466⟩,⟨(R Z2344 u77 77),(R (R Z7720 u89 89) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3514⟩,⟨⟨(R Z484 u9 9),Z5996,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1750,(R Z7121 u89 89),Z1750,Z1750⟩,(R u51 (R u49 Z2577 49) 51),Z3813⟩,⟨⟨(R u13 Z738 13),(R Z6418 u83 83),(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R Z1971 u118 118),Z7265,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2993,Z4946⟩,⟨⟨(R u21 Z1160 21),(R Z6688 u118 118),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2176,(R (R (R Z7582 u83 83) u89 89) u116 116),Z2176,Z2176⟩,(R u48 (R u32 Z3274 32) 48),Z5203⟩⟩,⟨⟨⟨Z267,Z5731,Z267,Z267⟩,⟨(R u32 Z1523 32),Z6923,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R Z7757 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3564⟩,⟨⟨Z520,Z6102,Z520,Z520⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7152 u116 116),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u119 (R u113 Z2719 113) 119),Z3862⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6512 u89 89) u116 116),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u119 Z2019 119),(R Z7323 u83 83),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3047 u115 115),Z5062⟩,⟨⟨(R u96 Z1241 96),(R Z6751 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2212,(R (R Z7600 u83 83) u118 118),Z2212,Z2212⟩,Z3327,Z5261⟩⟩,⟨⟨⟨Z319,Z5811,Z319,Z319⟩,⟨(R u32 Z1579 32),(R (R Z6986 u89 89) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2430 112),(R Z7805 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3654⟩,⟨⟨Z588,(R Z6192 u89 89),Z588,Z588⟩,⟨Z1866,(R (R Z7216 u83 83) u89 89),Z1866,Z1866⟩,(R u119 (R Z2836 u115 115) 119),Z3882⟩,⟨⟨(R u51 Z956 51),Z6568,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u112 Z2067 112),(R Z7352 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3115,Z5093⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z6811 u83 83),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2248 48),(R (R Z7621 u83 83) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3395,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5508,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1424 32),Z6847,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u13 Z2311 13),(R Z7704 u89 89),(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3460⟩,⟨⟨Z405,Z5887,Z405,Z405⟩,⟨(R u96 Z1654 96),(R (R Z7096 u83 83) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2481 112),Z3719⟩,⟨⟨(R u13 Z678 13),Z6266,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1934,Z7249,Z1934,Z1934⟩,(R (R Z2968 u50 50) u57 57),Z4904⟩,⟨⟨(R u21 Z1099 21),(R Z6636 u118 118),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2145,(R Z7377 u116 116),Z2145,Z2145⟩,Z3184,Z5160⟩⟩,⟨⟨⟨Z185,Z5671,Z185,Z185⟩,⟨(R u21 (R u13 Z1483 13) 21),Z6901,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R u48 Z2349 48),Z7733,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3521⟩,⟨⟨(R u73 Z491 73),Z6030,(R u73 Z491 73),(R u73 Z491 73)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7128,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u51 (R u49 Z2590 49) 51),Z3829⟩,⟨⟨Z742,(R (R Z6426 u83 83) u116 116),Z742,Z742⟩,⟨Z1990,Z7270,Z1990,Z1990⟩,Z2998,Z4986⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6712,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2182,(R (R Z7587 u83 83) u89 89),Z2182,Z2182⟩,(R u112 (R u96 Z3300 96) 112),Z5217⟩⟩,⟨⟨⟨Z288,Z5744,Z288,Z288⟩,⟨(R u32 Z1534 32),Z6929,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),(R Z7771 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3614⟩,⟨⟨Z532,Z6132,Z532,Z532⟩,⟨Z1821,(R Z7161 u116 116),Z1821,Z1821⟩,Z2750,Z3868⟩,⟨⟨(R u18 Z894 18),(R Z6526 u89 89),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z2025,(R (R Z7327 u83 83) u118 118),Z2025,Z2025⟩,Z3054,Z5067⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6756,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2226,(R Z7605 u83 83),Z2226,Z2226⟩,Z3335,Z5265⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5816,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1607 96),(R Z6995 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),Z7815,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3661⟩,⟨⟨Z600,(R Z6210 u116 116),Z600,Z600⟩,⟨Z1873,(R Z7220 u83 83),Z1873,Z1873⟩,(R Z2864 u55 55),Z4751⟩,⟨⟨(R u18 Z993 18),Z6576,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z2083,(R Z7356 u116 116),Z2083,Z2083⟩,Z3133,Z5120⟩,⟨⟨Z1363,(R Z6816 u83 83),Z1363,Z1363⟩,⟨(R u48 Z2255 48),(R (R Z7626 u83 83) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3417,Z5357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5389,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1376,(R Z6832 u89 89),Z1376,Z1376⟩,⟨(R u112 Z2273 112),(R Z7690 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3433⟩,⟨⟨Z353,Z5859,Z353,Z353⟩,⟨(R u96 Z1643 96),Z7014,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),(R Z7822 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3675⟩,⟨⟨Z617,Z6226,Z617,Z617⟩,⟨Z1900,(R Z7226 u83 83),Z1900,Z1900⟩,(R u113 Z2924 113),Z4773⟩,⟨⟨Z1014,Z6590,Z1014,Z1014⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7364 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3153,Z5137⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5602,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1432 32),(R Z6858 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2326,(R Z7710 u89 89),Z2326,Z2326⟩,Z3493⟩,⟨⟨Z459,Z5954,Z459,Z459⟩,⟨Z1712,(R (R Z7101 u83 83) u116 116),Z1712,Z1712⟩,(R u112 Z2487 112),Z3760⟩,⟨⟨(R Z720 u77 77),Z6282,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1951,Z7256,Z1951,Z1951⟩,Z2984,Z4921⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6664 u116 116),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2158,(R Z7387 u116 116),Z2158,Z2158⟩,Z3234,Z5185⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5704,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6909,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z7741,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3542⟩,⟨⟨Z501,Z6066,Z501,Z501⟩,⟨(R u51 Z1773 51),Z7138,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u51 Z2637 51),Z3847⟩,⟨⟨(R Z774 u77 77),(R Z6448 u83 83),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2007,(R Z7280 u116 116),Z2007,Z2007⟩,(R u51 Z3016 51),Z5048⟩,⟨⟨(R u32 Z1218 32),Z6731,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2187,(R (R Z7592 u83 83) u118 118),Z2187,Z2187⟩,Z3318,Z5242⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5760,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1561 96),(R (R Z6965 u83 83) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),(R Z7785 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3619⟩,⟨⟨(R u73 Z541 73),(R Z6146 u116 116),(R u73 Z541 73),(R u73 Z541 73)⟩,⟨Z1844,Z7179,Z1844,Z1844⟩,(R u119 Z2821 119),Z3873⟩,⟨⟨(R (R u18 (R Z907 u17 17) 18) u50 50),Z6536,(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,⟨(R u48 Z2047 48),(R Z7344 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3099 u116 116),Z5072⟩,⟨⟨Z1317,Z6769,Z1317,Z1317⟩,⟨Z2233,(R Z7611 u83 83),Z2233,Z2233⟩,Z3375,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5453,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6837 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2286 112),(R Z7696 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3439⟩,⟨⟨Z378,Z5865,Z378,Z378⟩,⟨(R u96 Z1647 96),(R Z7028 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),(R (R Z7836 u116 116) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3701⟩,⟨⟨(R u13 Z634 13),(R Z6250 u89 89),(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7241 u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2936 113),Z4786⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6608 u116 116),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u73 Z2122 73),Z7369,(R u73 Z2122 73),(R u73 Z2122 73)⟩,Z3157,Z5142⟩⟩,⟨⟨⟨Z141,Z5633,Z141,Z141⟩,⟨(R u96 Z1452 96),(R (R Z6869 u116 116) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,(R Z7715 u89 89),Z2338,Z2338⟩,Z3505⟩,⟨⟨Z476,(R Z5978 u83 83),Z476,Z476⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7106 u83 83),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3764⟩,⟨⟨(R u13 Z735 13),(R (R Z6406 u83 83) u89 89),(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1959,Z7262,Z1959,Z1959⟩,Z2990,Z4937⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z6680 u118 118),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2170,(R (R Z7579 u83 83) u89 89),Z2170,Z2170⟩,(R u119 Z3255 119),Z5192⟩⟩,⟨⟨⟨Z261,Z5718,Z261,Z261⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6916,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2364 48),Z7752,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3559⟩,⟨⟨Z517,(R Z6084 u118 118),Z517,Z517⟩,⟨(R u51 Z1785 51),(R Z7147 u118 118),(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2647,Z3859⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6504 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2016,Z7291,Z2016,Z2016⟩,Z3032,Z5058⟩,⟨⟨(R u96 Z1232 96),Z6741,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2204,(R Z7597 u83 83),Z2204,Z2204⟩,Z3323,Z5258⟩⟩,⟨⟨⟨Z308,Z5787,Z308,Z308⟩,⟨(R u32 Z1576 32),(R Z6982 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7798 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3639⟩,⟨⟨(R Z563 u67 67),Z6164,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1857,Z7185,Z1857,Z1857⟩,(R u119 Z2833 119),Z3879⟩,⟨⟨Z953,(R Z6552 u118 118),Z953,Z953⟩,⟨(R u112 Z2061 112),(R (R Z7348 u89 89) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3105,Z5087⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z6807 u83 83) u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2238,(R Z7616 u83 83),Z2238,Z2238⟩,Z3385,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5480,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1414 32),Z6841,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u13 Z2305 13),(R (R Z7700 u89 89) u118 118),(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3449⟩,⟨⟨Z391,Z5870,Z391,Z391⟩,⟨(R u96 Z1651 96),(R Z7055 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2478 112),Z3708⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z6260,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨Z1927,(R Z7246 u89 89),Z1927,Z1927⟩,Z2962,Z4854⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6628,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2138,Z7374,Z2138,Z2138⟩,Z3167,Z5146⟩⟩,⟨⟨⟨Z159,Z5652,Z159,Z159⟩,⟨(R u21 (R u13 Z1474 13) 21),Z6883,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨(R Z2345 u77 77),(R (R Z7721 u89 89) u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3515⟩,⟨⟨(R u73 Z486 73),(R Z6006 u116 116),(R u73 Z486 73),(R u73 Z486 73)⟩,⟨(R Z1759 u97 97),(R (R Z7122 u89 89) u116 116),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u51 (R u49 Z2578 49) 51),Z3816⟩,⟨⟨(R u13 Z739 13),(R Z6419 u83 83),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R Z1974 u118 118),(R Z7266 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2994,Z4957⟩,⟨⟨(R u21 Z1162 21),Z6702,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2177,(R (R (R Z7583 u83 83) u89 89) u118 118),Z2177,Z2177⟩,(R u48 (R u32 Z3280 32) 48),Z5211⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5733,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1531 32),Z6925,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R Z7758 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3577⟩,⟨⟨Z522,Z6106,Z522,Z522⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7153 u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u113 Z2724 113),Z3863⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6514 u89 89) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u119 Z2020 119),(R Z7324 u83 83),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3049 u115 115),Z5064⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6753 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2217,(R Z7602 u83 83),Z2217,Z2217⟩,Z3328,Z5262⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5813,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1580 32),(R (R Z6987 u89 89) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R Z7806 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3656⟩,⟨⟨Z590,Z6194,Z590,Z590⟩,⟨(R Z1869 u116 116),(R Z7217 u83 83),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u119 (R Z2839 u115 115) 119),Z3885⟩,⟨⟨(R Z957 u17 17),Z6570,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u112 Z2071 112),Z7353,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3121,Z5101⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R (R Z6812 u83 83) u116 116),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z7622 u83 83) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3397,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5537,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1425 32),Z6849,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2312,(R Z7705 u89 89),Z2312,Z2312⟩,Z3467⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z5926,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,⟨(R u96 Z1655 96),(R Z7097 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2482 112),Z3724⟩,⟨⟨(R u13 Z680 13),(R Z6270 u116 116),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1936,Z7250,Z1936,Z1936⟩,(R (R Z2970 u50 50) u57 57),Z4906⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),Z6646,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z2146,(R Z7378 u118 118),Z2146,Z2146⟩,(R Z3208 u118 118),Z5164⟩⟩,⟨⟨⟨Z186,Z5679,Z186,Z186⟩,⟨(R u21 Z1484 21),(R Z6904 u83 83),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2350 48),Z7734,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3522⟩,⟨⟨(R u73 Z492 73),Z6038,(R u73 Z492 73),(R u73 Z492 73)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7129,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u51 (R u49 Z2591 49) 51),Z3830⟩,⟨⟨Z743,(R (R Z6428 u83 83) u116 116),Z743,Z743⟩,⟨Z1999,Z7271,Z1999,Z1999⟩,Z2999,Z4989⟩,⟨⟨(R u32 Z1203 32),Z6714,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2183,(R Z7588 u83 83),Z2183,Z2183⟩,(R u112 (R u96 Z3306 96) 112),Z5221⟩⟩,⟨⟨⟨Z289,Z5745,Z289,Z289⟩,⟨(R u32 Z1535 32),(R (R Z6960 u83 83) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2390 112),(R Z7776 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3615⟩,⟨⟨(R Z534 u9 9),Z6134,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1822,(R Z7162 u116 116),Z1822,Z1822⟩,Z2754,Z3869⟩,⟨⟨(R u18 Z900 18),(R Z6528 u89 89),(R u18 Z900 18),(R u18 Z900 18)⟩,⟨(R u48 Z2032 48),(R Z7329 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3075,Z5068⟩,⟨⟨Z1307,Z6757,Z1307,Z1307⟩,⟨Z2229,(R (R Z7606 u83 83) u116 116),Z2229,Z2229⟩,Z3337,Z5266⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5835,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1628 32),(R Z6996 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),Z7817,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3665⟩,⟨⟨Z606,(R Z6212 u116 116),Z606,Z606⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7221 u83 83) u116 116),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2865 u55 55),Z4755⟩,⟨⟨Z999,(R Z6578 u116 116),Z999,Z999⟩,⟨Z2084,Z7360,Z2084,Z2084⟩,Z3134,Z5122⟩,⟨⟨Z1371,(R Z6817 u83 83),Z1371,Z1371⟩,⟨(R u48 Z2259 48),(R Z7630 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3418,Z5360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5414,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1380,(R (R Z6833 u89 89) u116 116),Z1380,Z1380⟩,⟨(R u112 Z2274 112),(R (R Z7691 u89 89) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3434⟩,⟨⟨Z354,Z5860,Z354,Z354⟩,⟨(R u96 Z1644 96),(R Z7016 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),(R Z7826 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3680⟩,⟨⟨(R u13 Z621 13),Z6232,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1911,(R Z7238 u89 89),Z1911,Z1911⟩,(R u113 Z2927 113),Z4775⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z6594,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z2110,(R Z7365 u118 118),Z2110,Z2110⟩,Z3154,Z5138⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5603,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1444 96),Z6860,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,(R Z7711 u89 89),Z2329,Z2329⟩,Z3495⟩,⟨⟨Z471,Z5962,Z471,Z471⟩,⟨Z1723,(R (R Z7102 u83 83) u118 118),Z1723,Z1723⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨(R Z721 u77 77),Z6288,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1954,Z7258,Z1954,Z1954⟩,Z2985,Z4924⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6668 u116 116),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2162,(R Z7389 u118 118),Z2162,Z2162⟩,(R Z3235 u55 55),Z5186⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5706,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),Z6910,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7742 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3553⟩,⟨⟨Z504,Z6070,Z504,Z504⟩,⟨Z1774,(R Z7139 u116 116),Z1774,Z1774⟩,(R u51 Z2638 51),Z3848⟩,⟨⟨Z775,(R Z6494 u89 89),Z775,Z775⟩,⟨(R u119 Z2009 119),(R Z7281 u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u51 Z3017 51),Z5053⟩,⟨⟨(R u32 Z1219 32),Z6732,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2188,(R Z7594 u83 83),Z2188,Z2188⟩,Z3319,Z5247⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5781,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1573 32),(R (R Z6966 u83 83) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),(R Z7786 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3620⟩,⟨⟨(R u73 Z542 73),(R Z6148 u116 116),(R u73 Z542 73),(R u73 Z542 73)⟩,⟨Z1845,Z7180,Z1845,Z1845⟩,(R u119 Z2822 119),Z3874⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u50 50),(R Z6546 u116 116),(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,⟨(R u48 Z2048 48),(R Z7345 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3101,Z5075⟩,⟨⟨(R u18 Z1324 18),Z6770,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2235,(R (R Z7612 u83 83) u116 116),Z2235,Z2235⟩,Z3378,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5455,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1409 u89 89),(R Z6838 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2287 112),(R Z7697 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3445⟩,⟨⟨Z379,Z5866,Z379,Z379⟩,⟨(R u96 Z1648 96),(R Z7040 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R Z7840 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3703⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z6254,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7242 u89 89) u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2946,Z4802⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6610 u118 118),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u73 Z2125 73),Z7370,(R u73 Z2125 73),(R u73 Z2125 73)⟩,Z3158,Z5143⟩⟩,⟨⟨⟨Z146,Z5636,Z146,Z146⟩,⟨(R u96 Z1457 96),(R Z6871 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2342,(R Z7717 u89 89),Z2342,Z2342⟩,Z3509⟩,⟨⟨Z478,(R Z5986 u89 89),Z478,Z478⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7119 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u113 Z2556 113),Z3794⟩,⟨⟨(R u13 Z736 13),(R Z6414 u83 83),(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1963,Z7263,Z1963,Z1963⟩,Z2991,Z4939⟩,⟨⟨Z1148,(R Z6684 u118 118),Z1148,Z1148⟩,⟨Z2171,(R (R Z7580 u83 83) u89 89),Z2171,Z2171⟩,Z3260,Z5196⟩⟩,⟨⟨⟨Z262,Z5720,Z262,Z262⟩,⟨(R u32 Z1520 32),(R Z6921 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2375 112),Z7753,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3560⟩,⟨⟨Z518,Z6090,Z518,Z518⟩,⟨(R Z1787 u33 33),Z7150,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R Z2654 u50 50),Z3860⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6506 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u119 Z2017 119),(R (R Z7321 u83 83) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3035,Z5059⟩,⟨⟨(R u96 Z1235 96),(R Z6742 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2205,(R Z7598 u83 83),Z2205,Z2205⟩,Z3325,Z5259⟩⟩,⟨⟨⟨Z309,Z5788,Z309,Z309⟩,⟨(R u32 Z1577 32),(R Z6983 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2428 112),Z7802,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3641⟩,⟨⟨Z565,Z6170,Z565,Z565⟩,⟨Z1859,Z7186,Z1859,Z1859⟩,(R u119 (R Z2834 u115 115) 119),Z3880⟩,⟨⟨(R u51 Z954 51),Z6558,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u112 Z2064 112),(R Z7350 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3108,Z5089⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z6808 u83 83),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2240,(R (R (R Z7618 u83 83) u116 116) u118 118),Z2240,Z2240⟩,Z3393,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5502,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u32 Z1419 32),(R Z6842 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u13 Z2308 13),(R Z7702 u89 89),(R u13 Z2308 13),(R u13 Z2308 13)⟩,Z3452⟩,⟨⟨Z403,Z5871,Z403,Z403⟩,⟨(R u96 Z1652 96),(R Z7057 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2479 112),Z3715⟩,⟨⟨Z671,Z6262,Z671,Z671⟩,⟨Z1930,(R Z7247 u89 89),Z1930,Z1930⟩,Z2965,Z4875⟩,⟨⟨Z1095,(R Z6630 u116 116),Z1095,Z1095⟩,⟨Z2141,Z7375,Z2141,Z2141⟩,Z3181,Z5147⟩⟩,⟨⟨⟨Z160,Z5658,Z160,Z160⟩,⟨(R u13 Z1476 13),(R Z6888 u83 83),(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R Z2346 u77 77),(R (R Z7722 u89 89) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3517⟩,⟨⟨(R u73 Z488 73),(R Z6008 u116 116),(R u73 Z488 73),(R u73 Z488 73)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7123 u89 89) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u51 (R u49 Z2579 49) 51),Z3823⟩,⟨⟨(R u13 Z740 13),(R Z6420 u83 83),(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R Z1976 u118 118),(R Z7267 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2995,Z4962⟩,⟨⟨(R Z1173 u55 55),Z6708,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2179,(R (R Z7585 u83 83) u89 89),Z2179,Z2179⟩,(R u48 (R u32 Z3283 32) 48),Z5213⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5738,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1532 32),(R Z6926 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),Z7768,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3579⟩,⟨⟨Z529,Z6108,Z529,Z529⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7158 u116 116) u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2748,Z3864⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6516 u89 89) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2021,(R Z7325 u83 83),Z2021,Z2021⟩,(R Z3050 u115 115),Z5065⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6754,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2223,(R Z7603 u83 83),Z2223,Z2223⟩,Z3331,Z5263⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5814,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1582 32),(R Z6989 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z7807 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3658⟩,⟨⟨Z591,Z6198,Z591,Z591⟩,⟨(R Z1870 u116 116),(R Z7218 u83 83),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2852,Z3886⟩,⟨⟨Z989,Z6572,Z989,Z989⟩,⟨(R u112 Z2073 112),Z7354,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3130 u53 53) u57 57),Z5104⟩,⟨⟨(R Z1359 u82 82),(R (R Z6813 u83 83) u118 118),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u48 Z2253 48),(R (R Z7624 u83 83) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3399,Z5340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5583,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1426 32),(R Z6850 u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u13 Z2313 13),(R (R Z7706 u89 89) u116 116),(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3488⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z5930 u116 116),(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,⟨(R u96 Z1656 96),(R Z7098 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2483 112),Z3756⟩,⟨⟨Z697,(R Z6272 u116 116),Z697,Z697⟩,⟨Z1941,(R Z7251 u116 116),Z1941,Z1941⟩,(R (R Z2971 u50 50) u57 57),Z4908⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),Z6648,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨Z2152,(R (R Z7383 u116 116) u118 118),Z2152,Z2152⟩,(R Z3210 u118 118),Z5173⟩⟩,⟨⟨⟨Z187,Z5692,Z187,Z187⟩,⟨(R u13 Z1485 13),(R Z6906 u89 89),(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u48 Z2351 48),(R Z7735 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3524⟩,⟨⟨(R u73 Z495 73),(R Z6050 u83 83),(R u73 Z495 73),(R u73 Z495 73)⟩,⟨Z1765,Z7130,Z1765,Z1765⟩,(R u51 Z2633 51),Z3831⟩,⟨⟨Z749,(R Z6442 u83 83),Z749,Z749⟩,⟨(R Z2002 u55 55),(R Z7272 u116 116),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u51 Z3004 51),Z5001⟩,⟨⟨(R u32 Z1206 32),(R Z6718 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2184,(R Z7589 u83 83),Z2184,Z2184⟩,(R u112 (R u96 Z3309 96) 112),Z5230⟩⟩,⟨⟨⟨Z293,Z5746,Z293,Z293⟩,⟨(R u96 Z1556 96),(R Z6961 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R Z7777 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3616⟩,⟨⟨(R Z536 u9 9),Z6140,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1828,(R Z7175 u83 83),Z1828,Z1828⟩,(R (R Z2756 u50 50) u53 53),Z3870⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R Z6530 u89 89),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u48 Z2038 48),(R Z7330 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3077,Z5069⟩,⟨⟨(R u18 Z1312 18),(R Z6758 u116 116),(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨Z2230,(R (R Z7607 u83 83) u118 118),Z2230,Z2230⟩,Z3339,Z5267⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5837,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1629 32),(R Z7003 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R (R Z7818 u116 116) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3666⟩,⟨⟨Z613,(R Z6214 u118 118),Z613,Z613⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7222 u83 83) u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2866,Z4757⟩,⟨⟨(R u18 Z1004 18),(R Z6580 u116 116),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7361,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3145,Z5126⟩,⟨⟨Z1372,(R Z6829 u89 89),Z1372,Z1372⟩,⟨(R u48 Z2260 48),(R Z7631 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3420,Z5362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20730 ok20730)
