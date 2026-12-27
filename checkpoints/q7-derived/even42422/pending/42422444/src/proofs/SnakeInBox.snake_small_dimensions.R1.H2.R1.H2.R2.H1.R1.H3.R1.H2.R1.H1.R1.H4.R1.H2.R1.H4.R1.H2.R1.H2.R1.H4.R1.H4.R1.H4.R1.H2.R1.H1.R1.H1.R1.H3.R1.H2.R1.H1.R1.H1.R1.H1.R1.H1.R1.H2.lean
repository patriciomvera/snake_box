import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s10465 : Store4 := (node (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370923) (lf 1125977980355788814) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 61028197556239) (lf 107756703334422) (lf 61028197556239) (lf 61028197556239)) (node (lf 2056437) (lf 107756837699634) (lf 2056437) (lf 2056437))) (node (node (lf 10403045515) (lf 10805100582) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412501) (lf 81366410772500) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 1126027458379579414) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980599003) (lf 1099005860212703302) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 76968364261388) (lf 14161191059) (lf 14161191059)) (node (lf 14228750533) (lf 84665750994966) (lf 14228750533) (lf 14228750533)) (node (lf 67626072694811) (lf 4698030116) (lf 67626072694811) (lf 67626072694811)) (lf 3326229)) (node (node (lf 86322065875085) (lf 9076707888363561631756) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416455883) (lf 107756703236118) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960523) (lf 137447141326886) (lf 7449960523) (lf 7449960523)) (lf 3350935))) (node (node (node (lf 319497) (lf 3285391) (lf 319497) (lf 319497)) (node (lf 1433647) (lf 78070023602190) (lf 1433647) (lf 1433647)) (node (lf 114363102478478) (lf 1126007667169984534) (lf 114363102478478) (lf 114363102478478)) (node (lf 2056403) (lf 135247849635890) (lf 2056403) (lf 2056403))) (node (node (lf 1207006484530069517) (lf 74769341005832) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 65424633258007) (lf 909808493555531796) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 882790193923670042) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578889967) (lf 1108019656671526982) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1243039680132481045) (lf 9224065668171392303116) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 114912455598217) (lf 945840589646282774) (lf 114912455598217) (lf 114912455598217)) (node (lf 120410684874907) (lf 4697964582) (lf 120410684874907) (lf 120410684874907)) (lf 3309861)) (node (node (lf 29140078370853) (lf 78067875889166) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860593516682) (lf 130849265991702) (lf 119860593516682) (lf 119860593516682)) (node (lf 7181262891) (lf 107756837699626) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 581647) (lf 3252619) (lf 581647) (lf 581647)) (node (lf 11879702701) (lf 1098956382189174798) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 130849266253846) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 1071972167417741362) (lf 16980549845) (lf 16980549845))) (node (node (lf 918828891648401546) (lf 1044909887320277000) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 67623924883483) (lf 1107966880112623636) (lf 67623924883483) (lf 67623924883483)) (node (lf 134704470204565) (lf 1098962979258679322) (lf 134704470204565) (lf 134704470204565)) (node (lf 3252619) (lf 9224444004624952574026) (lf 3252619) (lf 3252619))) (node (node (lf 3691241495) (lf 945832893065084940) (lf 3691241495) (lf 3691241495)) (node (lf 128107668906121) (lf 1125984577425457174) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980353243) (lf 107756837699622) (lf 16980353243) (lf 16980353243)) (lf 3260715)) (node (node (lf 3154452519) (lf 1098956382188781582) (lf 3154452519) (lf 3154452519)) (node (lf 13758980293) (lf 107756703268886) (lf 13758980293) (lf 13758980293)) (node (lf 13503584176538449985582) (lf 134148203790378) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3277139))) (node (node (node (lf 109961364504713) (lf 10804838422) (lf 109961364504713) (lf 109961364504713)) (node (lf 168229171789875) (lf 8560235084195285319694) (lf 168229171789875) (lf 168229171789875)) (node (lf 1744981) (lf 1126010965704917014) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1098989367538040902) (lf 2056315) (lf 2056315))) (node (node (lf 927837190414786698) (lf 1098953083654291464) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 178126521466949) (lf 1098959680724058132) (lf 178126521466949) (lf 178126521466949)) (node (lf 14564368585) (lf 945840589646479386) (lf 14564368585) (lf 14564368585)) (lf 3293453)) (node (node (lf 1269787) (lf 1071933684510670860) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 111055640756246) (lf 58829979623499) (lf 58829979623499)) (node (lf 2900074) (lf 127550328717350) (lf 2900074) (lf 2900074)) (lf 3227955)) (node (node (lf 57727112241189) (lf 78067876003854) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738501) (lf 127550328487958) (lf 14832738501) (lf 14832738501)) (node (lf 16175194345) (lf 1071967769371164714) (lf 16175194345) (lf 16175194345)) (lf 3162467)))) (node (node (node (node (lf 1196170) (lf 3342691) (lf 1196170) (lf 1196170)) (node (lf 1417261) (lf 78070023536654) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 4698030102) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007251) (lf 127550328717362) (lf 2007251) (lf 2007251))) (node (node (lf 13624270987) (lf 17247551526) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 81366679207956) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 1099009158747635734) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114816731) (lf 1126027458379579462) (lf 17114816731) (lf 17114816731))) (node (node (lf 14161240211) (lf 76970511745036) (lf 14161240211) (lf 14161240211)) (node (lf 5839118407) (lf 882790193923571734) (lf 5839118407) (lf 5839118407)) (node (lf 67626072629275) (lf 111055641034788) (lf 67626072629275) (lf 67626072629275)) (lf 3244315)) (node (node (lf 8117414157133615939732) (lf 9224281840953506480140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119860593524939) (lf 4697931798) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449960491) (lf 1108000964973576230) (lf 7449960491) (lf 7449960491)) (lf 3178821))) (node (node (node (lf 581641) (lf 3178869) (lf 581641) (lf 581641)) (node (lf 25841409253391) (lf 945833992576712718) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448525) (lf 111055641034774) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 1044946171204288562) (lf 2007157) (lf 2007157))) (node (node (lf 1207006484530167821) (lf 74771488489480) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 32439015923739) (lf 945837291111366676) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311307415701) (lf 84667093270554) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105597) (lf 9224317903835385970762) (lf 2105597) (lf 2105597))) (node (node (lf 1243039680132513813) (lf 76970511876108) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 128107668906181) (lf 1044919782924828694) (lf 128107668906181) (lf 128107668906181)) (node (lf 138003407790235) (lf 115454224187430) (lf 138003407790235) (lf 138003407790235)) (lf 3326245)) (node (node (lf 160531650773029) (lf 78068144324622) (lf 160531650773029) (lf 160531650773029)) (node (lf 1679437) (lf 134148203528214) (lf 1679437) (lf 1679437)) (node (lf 16913400012) (lf 111055641034794) (lf 16913400012) (lf 16913400012)) (lf 3293515))) (node (node (node (lf 319511) (lf 3187075) (lf 319511) (lf 319511)) (node (lf 16174686381) (lf 1107963581578133518) (lf 16174686381) (lf 16174686381)) (node (lf 185823237144659) (lf 134148203790358) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 1071964470836248644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828892453707914) (lf 74771488653320) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12684992669) (lf 81368558370836) (lf 12684992669) (lf 12684992669)) (node (lf 9003002018649834406036) (lf 1125984577425555482) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 9224471026222716846154) (lf 3318163) (lf 3318163))) (node (node (lf 5838725143) (lf 882782497476739084) (lf 5838725143) (lf 5838725143)) (node (lf 1044953874766045380) (lf 2550431766) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16980353237) (lf 1126007667169984550) (lf 16980353237) (lf 16980353237)) (lf 3309867)) (node (node (lf 3691323431) (lf 693632410490978318) (lf 3691323431) (lf 3691323431)) (node (lf 13758980237) (lf 4697964566) (lf 13758980237) (lf 13758980237)) (node (lf 139654084813006) (lf 135247849635882) (lf 139654084813006) (lf 139654084813006)) (lf 3293523))) (node (node (node (lf 9597722763) (lf 17247289366) (lf 9597722763) (lf 9597722763)) (node (lf 168229171806259) (lf 9224317870850037137422) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158341) (lf 1098993765584617494) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243499579) (lf 1107996566926999622) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1187857) (lf 639588117598289932) (lf 1187857) (lf 1187857)) (node (lf 116561924391109) (lf 84664811470870) (lf 116561924391109) (lf 116561924391109)) (node (lf 1794139) (lf 882790194058133530) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 1270064576834289691) (lf 1098955282677547020) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1486246156383649867) (lf 115454224138262) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1908841) (lf 130849266253862) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 32438747504683) (lf 945833992576598030) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 130849266024470) (lf 13758931085) (lf 13758931085)) (node (lf 16175194321) (lf 1126010965704917034) (lf 16175194321) (lf 16175194321)) (lf 3195235)))) (node (node (node (node (lf 122889) (lf 3309929) (lf 122889) (lf 122889)) (node (lf 24741897609229) (lf 909805195020812302) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300559) (lf 115454224252950) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056439) (lf 130849266253874) (lf 2056439) (lf 2056439))) (node (node (lf 13624369291) (lf 639585916427550728) (lf 13624369291) (lf 13624369291)) (node (lf 30239992635415) (lf 882786895388655636) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 1108019656671526934) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 1099009158747635782) (lf 2072701) (lf 2072701))) (node (node (lf 115459056894099) (lf 909804095509020684) (lf 115459056894099) (lf 115459056894099)) (node (lf 1646665) (lf 84667093172246) (lf 1646665) (lf 1646665)) (node (lf 121510733439179) (lf 134148203790372) (lf 121510733439179) (lf 121510733439179)) (lf 3178789)) (node (node (lf 17044242358287) (lf 9224317869750525509644) (lf 17044242358287) (lf 17044242358287)) (node (lf 113263389532298) (lf 111055640772630) (lf 113263389532298) (lf 113263389532298)) (node (lf 8255266891) (lf 1126015363751493670) (lf 8255266891) (lf 8255266891)) (lf 3293509))) (node (node (node (lf 188431) (lf 3309941) (lf 188431) (lf 188431)) (node (lf 61026049810471) (lf 882783596988366862) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448521) (lf 115454224416790) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 1126010965704917042) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 95118293049483) (lf 1125974681820774408) (lf 95118293049483) (lf 95118293049483)) (node (lf 67623924949035) (lf 1044916484389912596) (lf 67623924949035) (lf 67623924949035)) (node (lf 134705007206597) (lf 909811792090546202) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105585) (lf 9076843030437243453514) (lf 2105585) (lf 2105585))) (node (node (lf 117108525670547) (lf 76970511974412) (lf 117108525670547) (lf 117108525670547)) (node (lf 119310502109321) (lf 1098962979258581014) (lf 119310502109321) (lf 119310502109321)) (node (lf 14832853205) (lf 4698030118) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 160532187643941) (lf 882783596853772302) (lf 160532187643941) (lf 160532187643941)) (node (lf 42336231399437) (lf 135247849373718) (lf 42336231399437) (lf 42336231399437)) (node (lf 16107798700) (lf 115454224416810) (lf 16107798700) (lf 16107798700)) (lf 3162451))) (node (node (node (lf 581655) (lf 3219847) (lf 581655) (lf 581655)) (node (lf 32439284441139) (lf 1125977980356050958) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505580115) (lf 135247849635862) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684412239320891446) (lf 1098986069003124804) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1171471) (lf 945830694041829384) (lf 1171471) (lf 1171471)) (node (lf 16980091053) (lf 81368558387220) (lf 16980091053) (lf 16980091053)) (node (lf 65426781003847) (lf 84667093303322) (lf 65426781003847) (lf 65426781003847)) (node (lf 3350935) (lf 9224416987425234813010) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 909804095509413900) (lf 5838921751) (lf 5838921751)) (node (lf 1044953874766045320) (lf 107756703219734) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 14832803997) (lf 111055641034790) (lf 14832803997) (lf 14832803997)) (lf 3326251)) (node (node (lf 3691372583) (lf 7231817309306648477710) (lf 3691372583) (lf 3691372583)) (node (lf 14027432133) (lf 111055640805398) (lf 14027432133) (lf 14027432133)) (node (lf 139654084812974) (lf 137447141326890) (lf 139654084812974) (lf 139654084812974)) (lf 3342675))) (node (node (node (lf 10403029131) (lf 10805100566) (lf 10403029131) (lf 10403029131)) (node (lf 29140480991253) (lf 9224416950041839468558) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1126015363751493654) (lf 46734814781461) (lf 46734814781461)) (node (lf 13946306040904549089338) (lf 1126010965704917062) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 79724190736521) (lf 7748272099076415275020) (lf 79724190736521) (lf 79724190736521)) (node (lf 13691846853) (lf 84664945688598) (lf 13691846853) (lf 13691846853)) (node (lf 67626072694859) (lf 1071941381092065306) (lf 67626072694859) (lf 67626072694859)) (lf 3277077)) (node (node (lf 1286173) (lf 1125976880844423180) (lf 1286173) (lf 1286173)) (node (lf 1486246157188956235) (lf 2818883606) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621357445551554600) (lf 134148203790374) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3309875)) (node (node (lf 1342130966160048171) (lf 78070023503886) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14832738445) (lf 134148203560982) (lf 14832738445) (lf 14832738445)) (node (lf 9445818464106941382832) (lf 1126015363751493674) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3228003)))) (node (node (node (node (lf 188425) (lf 3211631) (lf 188425) (lf 188425)) (node (lf 103365905588364) (lf 1125977980355821582) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532717199) (lf 107756837699606) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023635) (lf 134148203790386) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 639585918575034376) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 81368558256148) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 84665751093274) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345000124) (lf 1108016358136594502) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220629) (lf 693631313126834188) (lf 1220629) (lf 1220629)) (node (lf 128107132035269) (lf 909811792090447894) (lf 128107132035269) (lf 128107132035269)) (node (lf 138003407855819) (lf 135247849635876) (lf 138003407855819) (lf 138003407855819)) (lf 3260709)) (node (node (lf 1319069) (lf 78067741671438) (lf 1319069) (lf 1319069)) (node (lf 119860459298954) (lf 115454224154646) (lf 119860459298954) (lf 119860459298954)) (node (lf 8255266859) (lf 4698030122) (lf 8255266859) (lf 8255266859)) (lf 3342661))) (node (node (node (lf 319503) (lf 3211639) (lf 319503) (lf 319503)) (node (lf 61026049810447) (lf 1071934784022298638) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948553) (lf 127550328717334) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 1044950569250865202) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 918820095555379338) (lf 74771488620552) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 67623924949019) (lf 1098959680723664916) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510330671253) (lf 945840589646381082) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 9224416983027188301898) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 909804095509250060) (lf 47832447000599) (lf 47832447000599)) (node (lf 128106595131529) (lf 1107970178647539734) (lf 128106595131529) (lf 128106595131529)) (node (lf 14832853197) (lf 115454224252966) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 160532187676709) (lf 78070023372814) (lf 160532187676709) (lf 160532187676709)) (node (lf 121509793849541) (lf 137447141064726) (lf 121509793849541) (lf 121509793849541)) (node (lf 16913105068) (lf 130849266253866) (lf 16913105068) (lf 16913105068)) (lf 3227987))) (node (node (node (lf 581671) (lf 3244411) (lf 581671) (lf 581671)) (node (lf 168228903354419) (lf 9224281842053018107918) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505596499) (lf 137447141326870) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440393833) (lf 1107993268392083524) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 43433863553039) (lf 909801896486158344) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548465) (lf 81368558485524) (lf 1548465) (lf 1548465)) (node (lf 65426781003799) (lf 84667093368858) (lf 65426781003799) (lf 65426781003799)) (lf 3244301)) (node (node (lf 119307280490633) (lf 1044912086343794700) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663051) (lf 4697915414) (lf 1663051) (lf 1663051)) (node (lf 1153042465383121056) (lf 115454224416806) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3162419)) (node (node (lf 1324087980348211239) (lf 693632412638461966) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027432077) (lf 115454224187414) (lf 14027432077) (lf 14027432077)) (node (lf 1974385) (lf 945866977925742634) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 13624254603) (lf 17247551510) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 693635708220522516) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 1099005860212703254) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114833147) (lf 1126015363751493702) (lf 17114833147) (lf 17114833147))) (node (node (lf 10403094675) (lf 9224011624975863758860) (lf 10403094675) (lf 10403094675)) (node (lf 14228717765) (lf 84665214124054) (lf 14228717765) (lf 14228717765)) (node (lf 50033349713947) (lf 4697931812) (lf 50033349713947) (lf 50033349713947)) (lf 3293461)) (node (node (lf 15944730714125) (lf 9002920912068589207564) (lf 15944730714125) (lf 15944730714125)) (node (lf 1486246157188972619) (lf 3355754518) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255299691) (lf 135247849635878) (lf 8255299691) (lf 8255299691)) (lf 3326259)) (node (node (lf 1342130966965354539) (lf 945833992576614414) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1695823) (lf 135247849406486) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1126030756914511914) (lf 2023669) (lf 2023669)) (lf 3260771)))))
set_option maxRecDepth 524288 in
private def p10465 : Prog := (q (q (ReplayFast.packedGroup 6 0x3c1374289801e0a2215fc0a106890a460078290855f0b3401f82ae81fb0afc02182f6810302ac1e9819d00ea020207bc0f701f90ee604783b888f3052c227446982c204040d8445f88be0672033c16100cd06f60a580e6807b06f419b402f807a00ba15bc013069906f601f82b6809f082405c81e7037a06fc02741fb80260d52032c06503f506560cb8137032907ee0fd8114860b004c1ae41e5800207941f9804b8172012c08a42db80260d22160c30500860b0215dc2db00860aea164c2c905cd0b2e234819c85470a8c01f82be85570a8401f82bc812f05a404b429f853e010415542ad855a00fc1654477827e019c0d883f301860702154c2a9007e0b1a14fc29f00b2010c1554475802a0b92164c04105410aae155803f059101ae03c806a88e70054238c01705bd11be04f846d815611ae04283de85d70054175446983961192233c14b01d1119604e806c84db00441364463802e0b821f6c01705d501fe055807e8453002c00b80150451014602883ec806700040518032850f046c08e82b884db005413640fd81fa055a142c287052e059c14240dd827e0372230c1630339117e05581bf00aa026a04bc0ab07b5013e04b8049809e012222ec1e7017110ee03681c78876071a22bc13f01560fd221ec0170529037e0b480de8857027c21542278012089a112c00b044909e622b83c704f9075e03683dd03ae0f5a133c2790026099a0f4c09f087903760f480dc88b704f41f8428782ca05a41434459827a05941f84457802e1152229c09f08a5115600a826888a702bc0a083f4878f004c13741b381ca03a4075813b078d01761f881e3009704ec07580e68067012c084805d010600ca085c10b03651076008841c8367043405e415182a2069a089c09f0366044a1dec1630779067e0bc8453033e05aa229c17902e9114608380e8889f007c07980e683b704f41e4412d811a076a035c08500d504a6094812d02ad024607880e6810f02d40488086889b049c060444b82c6019a0d6c11d0229017e042805f00de06b40e34449835205ca223c13707d90f7e1ef8098883b003c20e444582820452221c10701c91106087817c8867059c219421581e20392106c0fb0179038610a80e082af08540ab4207815a081a0c7c18f022a0fcc106420b841604521eac0ad07a910fe0508430803300f400c443d814a025a21dc3d1012d10e609a81e0832b02a40ca4081836a020221bc09f086105660ac81f8886b046c0f04433815a0f4a08bc13d022d10c61ec8096877b02341de442f803e03cc07241c5810a0712115c009002608aa0edc0ab03b510b6054809a8473002411c442b814e025a214c11b05d5109e00a82e8884b00241154235801208d2211c01306ad10860098306883f0cac01f82b4883b0014117441b81d6030220cc01505cd074603f81d101310f9605583e4882f02a41e94125824a03020f4c1e90229105604e83d10131085e0548216819f033c05f43ff80260b5a0edc0a703b5088e19f821f802a0b4a10bc09f012d084e0758119018106360cb818c83c3078403342118142025a107c18d02b2075a105c3f30391082608e81de8403027c0fec3df012d06560ea820f032907de1a8801505c107861f9811283bf07b408941c1827e045a098c131018105260128148803b007420641bf83c2077a0dec1e1038106e60fb81be836f07dc0dc41ad841206f20d5c211036d0566109820a80cf08040ac406380ce018a0bec1ad02f9069e0d581a683b7026c04081d183a2076a018c01b007a00c20f9c07d00e201aa0c9c15907a608040fe81f7042207cc10b8193022d07160e2806a842b087c111821f042905260a480e8838b05641ff81c483ff05040ff421b810a01fa10ac015043507fe0ff8116840f059c1e14203842a081a0cec20302b1064e0c9819c882702c41e140db82d2036a045c08b077910460b283c8881f027c05182b6881b00fc001440b8046000a204c03f07f5083e10a820e880f044c1f480968777033c05e41e383c602e20fcc1f902b1036e0ac83bb01b5101600f8002880700940014401880202e20d7c159035e07e2200c1e7039601ba0f2c1f703c9078e0ac81e307ff084c0fc43fd80860fee01080028213028c03740e1821a0534084815701c2053e09c80c0829b05340a780c0877b05641de807c8213043408441fb80b607bc0e1c2110385074610481d083d307a40f741b383e6063c0d9820c83ab07ec0ac41b5836a07521e5c16901be0f2c04041cd836a07320f4c21103d10fe608d83f0839706d40e541af835e071403743f782360f1e08a81ed81720f1c0f641bb842606ea1fac09907d204521f9c1f703e507fe0ff815887e3056408a81ff83fe07c610481f087df03c40b543ed822e0fae04d83e983e607dc0ee43e7814e0f4e0ac83d30135017e02f804a87cb029c04d43e383fe05621f0c09f07ae0f7e03781d707bb084c0e243db87ae0f661e9815887af027c04c43bb877607a21eac15901320f4e0ff83d18412076a1e7c3bf00fd0f3607583c8836306c406f43cb83a607ae0fb81ea879306c406e43b782c60eda0d8c1b103d10f1e10981e28057017c01543c58036000a1e1c159077a02020e7c211039d06c60d883c183fa05621dbc3b7077f05641dec1cf077708440fe421f8026005c10f43b982c602021dbc08d0101) (q (ReplayFast.packedGroup 6 0x7961e680c080f7040c03d41e1838e084c22c41a5819e046422c415184ee0f141234103802e004c162407b8656005415e407780f601da066c1030659032606680c88207004c16340e381c6040c0ab414d834a05aa087c10f026902be057809881230fbc048816d016a0542064c0c902ad039601180e4826703d406480bc820b008c078810d012203040a681050265077e009824283bb003c00b823a83b703cc0aa4137814e04da0a5c0a70295037607580dc828b05140ab41d9847a021413d41c782ca076a0cdc085077905f60be8387081e0d020c6c01704810146083805082fb05f404e809f057105f615f82b28127024c0be414f80260c32086c0f1029e04d2084c0f1021a0852073c1c701ce0422086c0c1017a04340594109841604220b8c26900220b8a094c19b02e104160118129020a08520acc1590319071e08f80a3031d039608280e482e705940b941c382ce0f520e0c0ad03a104e607d83ba8217113c21780f3026a042c0608139029a055a0dec09f010a07f20d4c0e101e205520bac1a902e906ee09180c0810f05ac043816c8363004c15340bf819602fa070c2150122038409a41a381f603020c9c08500dd031e06380bc82e704f40d840b9801e0a0a059c0b9016503de05c80f6825302e409440e1817203820abc0b902ad057e011845082ab008c22140d381fe02241e540b98172034a0a5c09f087504de04e81c6826b03c405e411382d201f2069c221002a086205cc01700260872059c12b025e055a031c0c101a500b60aa80b3005a018c0268002815305e4032c16d02d602d40a981a680b712041a44055820e06ca029c025037901460128466809f005403281fb009e04fc028805b038607640f7809b00aa0702028c05300a101960098065001a09f401180a880cb06141d580130692059c0ff405d83020d82027c0ab05b501260078296808f02bc0a08064807b00f4058804f007a011c024815f023a017400b82ed026a0dec0f0405d802e0b92027c15f0092011c027803d00ba0aa4158813503020abc21a81690545012601e82e3007a013c0af83150906011c185805d014e02e40df82110091011e09b8001022607b408e81e5008e00f4225801705d2041c0088268826f044c08e81e5000207b4023803d08960c44083826e808f04dc089804700ba00f40008111029606141768135041203ac0de80448297005c09bc03d05e5044e027803d055600f402780170905013e089804f007a11c2089c03d009e0c0a040c1690101013e0278113026e00f41bd8476822704dc089803d05c9044e09b8113007a0b4a074c0e9034605ca089c05d030204dc01e8429009e052c09a803d0002064c0f281df0396004407580e50376027c089806f01cf069407341bb85fa09c422581070645052e01e805d035a02ac0dd8181029506ee08d83d7037e064a0d6c18505fd052e0c28324826f005c027404b83ea079c08d804a809f00f417980ab02be0c54027830b02d2111a073c08302dd013e01e82e3007a0bcc0af831500ba0f940ee81e5023601260c08312807b005415b803d0092004c1a4816906a901260af81bb023a01240f08137068d01260dd811d013a012201ec05d009e06140d6803d00ba000419b82cf0711013e02e8001022206ec02380450296039c075804f041204dc0c28181075106ee20f81ad802a0adc0af8013000202a61a4835f015610b4054800d037e04ec09f827d08c20d54228835a82bf061402ec05d02be0bbc02e81ad02bf005402e83aa809307e40f084310376012202ec47d00ba02c6238830280bb01740af80ad02ce11f4058819d04d606fc04c809d05b109ae08e845880bb02c40af816700b9057e0af847d0162047422c82f482bf121423e8001016207b402e815f05f6041c1354273802209ca242c2f308fb0054009834d002a02c408e82db02ce12140f040b188fa02c424380170555121e00a847c890b0154219447d816211f4241c2c5007e0a9a23ec0b1083f004c20f43eb820e0a060088280852b003c14a419383ce07d4000804a8163064c00a80b105de005c0c9430580260c5a0c9c0b1062e0eac058c305032611c40584305802a02c20c9c0b1060a00541f5847d02ce02bc0a081928903005416e4193832605fc17643058162050423e8167002a0c1223ec0b108a700541f6c01705b90fae00b80b0860b0fe41f640b188be02c42298305016211f416b4305860a059c1f5430582820fe4182447f80260c4a1f5c37106920bcc08d80a507d61112229c0b10282114c182847f02ce05fc1b980a9080d11fe229830508fa0b8c1f3817f062911f60a080a9002605fc1af41ff85c607fc1a4447b80260c0a223c3e705c502a60548446860b0c14189445f856e0c0a058c0af01620d9a135c01104d5116e22d839d02d20dd222dc16702ca0daa203c2f302ce0c5a1d5c01306c106b600b831681b3057c22d40b9823a07d40f3819d035a036405c437d815204dc203437b82d20b720f6c11d01ca03a4075813b03d904b60b1812c83db07b40d6437786f60ddc0b2837c86f7059c0b483aa86f30dec0af837883ff117c0ff44538236114a02ec11d00b9071e0e3846485ef003c14d405d80020172167c14b026e039c075820885630b3c01f82b0809f0474050804e8517003c145427f84fe003417342cd861a0104153426f85c6) (ReplayFast.packedGroup 6 0xbc03080ad01360f5c052831a80c302340308234809b031c0268073819a05940398250819b0ed407b8264818f031c0b2828a818f0e7c008829a8093009c0598049018e04e406680d50266041c0ce8433036a02940a5824481ab05e406a40cd834603ec0be811901c60f8c1e881f102061114066803f0789040e1d9838d03d20c62071c459031e01840a740c7809202cc013804d01c604c40bf80eb018e05340b38133015a07e41f383dd02a1038e0598049009a009c081812f0266038c083c26301ee0eba081c11501ab05a4083813f00e21024124404d841a068c07d817d025601940bd80d5078a013400d40e3815a040a024c0b3004e038c086804902ce0594099c38b01ee093a086c10d022a05a4008829d01ee08fa086c10d022b04f40b48106821b05a412e80f70745038e0d1801d0232038c06681610281038e00b81a30232116414a40c7838e005c038825c8167031c05f80b2818b024c22080b7034d022e09a80c5011601e40ae820507e60452045c0130641012e08680f1018202fc071813b0232041408583f10096003c0ec404b83f2022c1ee804a808f0dd4179836d05060d9c0238334825f005c22d40f5802e0dd41b6817906d5031e07a80c681f3003c07c4123801e10f2046c391011a0ce2087c017060903e600b8226805f004c18e401b803600ba05fc0f9025e0302059c0b3017e055a054c0f10151024e1f7810f01250456086811480c704cc09b8135021a03c40318145024504de0c48125026a0434078809300c6054c0d38137016e04a208ac0f10182046408a41b181f602a605480c08297059c0a541ad82ce0efc0a54115822a04bc09d80e283430e9419e846f04b1067e1f180ab082903ce0798030831f044c03d4103833a0f6c0da821b04bd024e081809307dd05f607d8130829702b410d41398272052a015c41b0055009601280e082f304f4208821307e105d6000810501c104960788124811b0234209416b804e088a0a0c3f10282012204cc20f01310596103807508650586007828482a30eb40358260829f004c004822c829b004c18c40418082000a0a5c14b06f2058c1d840dd84ce003c06e40af813a02ba0a5c16706f104e60b4816102ca0dfa09bc0f100c90246078809081d303a415d4129888204d2081c0f102dd03be07781ba81cf047c07340dd801a0b4a069c08507c10206009801700320b5a039c0f7071d00660098017003201e406e80d3020601cc04081690596120a040c2a3026e06b2039c081035a06040a582fc803303740698103003204a403982ac82530be404b8181063d044e09f810782520fc2039c07302d20be2081c01701a6041c09681e50206027c08983c500ad044e0c0825a820f005c069807103c903de03c81c481bb005c1814035810a03b42004019802e08ac069813901ba01c400b803500ae077c00c80f700c30084030802e81bb005c06e410382d201b206ec0d303ca05a423d80730361034e00f8087802e040a01ac017006a07d2027c1cb036a07ca01ac12d00f6013c0698181006a05a404b8017010e08e201ac017001206141198371019e027c08c803481a7013c0968017003e06041cc811306d6029c00481bd01b9013e00b804f025a01ec083814d0302034c04b839481a705a4055813f03da0f9c1d481790892034c0ba414d815604fc0a6814f076e0e4a0a7c1ed076e0e920a6c16901560edc1f3817f074d041e027812d00f6041c0c08369027e0dc404f811b07ee05e40c780eb0299041e0838369027e0dbc0b083f906e1041e0c58106809f005c096801f00f6013c1854087819e021c1dd4139802e0792096c01708f5044e0c2839a80db0674036843080e702741658073086101c60428169033a07140da8071022501b60e5807300d9041e0c083708207004c1854035827e115c08a83e90069037612a8139046d021e08c80dc806b0d9c1b8842b06e5009e00b83fe803f007c0c48017029d007e0438479010e042c00b801f0676021c0818035004e007c01e81508207007c043800f03fa09d2043c017010e0ffa074c03d05a903460788052817300fc2014087810e014c078801703be015c04380b9007e102a05cc421010e014c07581e5010a06040be82870801021e00f810280af005c0ea401f802e007c1ff401981a2015c00c401f802e007a025c29900d608f200fc1d5003e012c22780f303b603940d081e702dd012e0c081d5003e07d423f81e5009601e4043809f0156075a043c111049a02141de80e903b9012e12b846f0705007e0c2808703ea007c0c0844f01e60684085816f02d6020c0bc80b908f6027c100806f014e072c025839681730ea41b88387025a0e92043c1850172021a074c0230096046c0e581b300de041c04f8384810f060404380e904b20e941b783a7070a029c0de40e9804605e408380e8810f06040fa81ef010e03ac07881fb05120a4408d81bf08b9021e0bc8087033d06fe0df800f08560a4a0eec105070102e605c802303ea077401e8002820b008c084810483bb044401181dd021210820eec10504a6066c1b440b981720ef404281dc83fb00f420241fb801e0a320fac189029d07be007828e83cb004c17941d5801e0f1a091c12301c504a608c81e48203030c08b408f82ca06740da81d50406023c1dc8469020204a20f6c09f02360fd20f3c09302d5))) (q (q (ReplayFast.packedGroup 6 0x16405e80ad0089008e00d801d001200f41a8401f80360074004803d02220d440ba81e100d500260048013003e002400a834d00860cac1a480ab0012061c05b835e803f00742118008803b0054004401b80260026004801b060e0024058803d05ae0b3404e806d05c5002600d8463002e00f405882dd05a600e400482c88037006c0b880570037006c16b830300360b8c00e8027008a024400f830b061a0a9c18b805f061e0694212401d830600bc18182d70626029c04d401b802e008c0d180fb0452007400d8031008600b2011c18d002e0b4c00e8111030600e4164804100560b7200ec033003e0b94173801d0302008a00ec04100ca0072019c01f05ca061c0c282e700470784177401f8002007c0d4801f02ea062400081750046038200fc03500660b0c01f82a506020b8416a809d003e0c240e182f0806b00cc01a803b00860624168403b807a0c7400f8038806b00cc01a80e880730af402182e6806b00f414f82c1013a070c07e4033806a00e401e830305c6007c16682d700660c5a01cc307006b004400b822905c20b7c038803d05920b4c04e82dd01560f7c236808301e60902019c099015d007605e807a800b00141a8803d00a9001607d833f000a00d41ab810b003a01aa002c00501220624195803906ad00161ad81a302320d84002835702160364035400586c20d6c19f81a3023203ec0028183089a01ac02082b50692019c230808f0372072c13e8033078900d60c18041067e03ec22682b50146068c08c818706be02d41ac81890361007601d80390656007401a8049027a0d8201dc33f01f6068c0be818103220d840b7834d018e020c05f83488073042c05e806a806f02040c08041007202e401b40398102032401bc081006b0d3401a833e805303fc0148061007600dc0448038806b022c0488351033200d4029806a806b0d240cc805d01220d4401e809f023600d41258055878a0152048c0a5018a0d3406580a50312060402080c5030a027c1af835701260ad408f809081270314052818503120604020835f06ae02cc1ac809305c5032e05280c5067d02960968019004e03141598185003203141a380c5030200641a280a70149031600b80c503020102064c1890831031610f8185031202e41a7836300fa0f4410b82e6817301bc0c2801500cb031408f806505d900e601c807081230df4171405381720ad41b0805301d604740484025804a031e15a809d069902ee020822301a6092a056c027021201aa002c1890009001e1718007015a0172003c09d08d602ec125800700e6020c11783c5006200f407d8350818b008420682a08183021406040098012067a060c009079d02fe00481c0817b002408940bb8012074205bc009082d013e004804e80db002403640b580120562054c00907850296004843e812700240ca407f801201fa048c00903c501f600483e280c700241e04061801201f2028c00907a50106175835c800b03bc0788125000a056c0208093034e02dc05a812902d90106078806302aa0182002c00500c60184011c12501e203bc01180e50122055c0288040800b03c403181250152055400282308057028c01540a1813e064a04dc009086d026600483d8811b00240ce4079801211da039c00d002601c2032c0090871016e00481f8804b00240d7400b80320372004c05b0012009400582e280b7001c012405181960312002c00b000900260048024808303c409080ba804b009404080250026005c203402580b605a4035805b02ce019403c802500820144195832f028e057c13940518312014413f404186ca0d8419983eb0291009603c805b02ce0194088804100e60d4c1998105004901ce02d806500f20104039835101a20caa039c06500b601e4020807300a20344136407380e60ca2025c04b06c101060b38041066600f4201404180820cac028805480830604037804100a20cc203cc079011a00f40018099004601ba04cc03d08160152046c0790222016c0b3808d03020d4c1b08105050102360fb805b013202341ae409980ca016c039c0f102aa059c00a8073050102360788167045e0d841dd80bd030a03041ac835f069a032408c8197015602fc04c80a1056901e602d816700f20d84045c18906ad01e602d806502ce01bc0af801505ce051c177406f80221152031c0f10776018a032c05b02c6019201cc0210071017e03c80d7003211941ee812f03f10016002827c80570214037805f039204640db802a810f05940964073831205d4026840b04d101c622a827c809b0044026406b88ea0d5202ec05d06b90196213835a80c31074112827c80ab09f4026c00d05c5012e00a82ee80930ad4073835c808f004c03882428083046c0118054805f061c18a40278102009c01783fd089a03ac020807b025e011c0438143021d011e1e480868083008c020402f81f2009c09381a301ba060c067804703f20f8c1ee83d1002e077c017806b03c9011e013844d01e20582017c3a1070607a41874027804e00bc0788105004a030408c8017008d00be09780f5004f009c05f802f01e2041409a80c1026201940bb8049018a012c0b3808b05ed012601780f102620414012810b004e02a41dd814f0092005c05683b70341012600b824d03360e12017c02700920ddc059802f02fa01ca017c0c7009a01cc1f180fb07a2) (ReplayFast.packedGroup 4 0x7ac1f9810101bd000e0018079064e00840374005800a0064004833f069202140038351001e004c076834d0156036c031832b0356073c014400f800a0064004834901820cfa003c0010012003c1a4818b067e0d5c00d82b5000e117a00dc001001e002400d804b06ae04c40f080f100d5003e004800e803700240c0800f8082002419f800500320d2402d83dd0142117a004c3ff002607940238005801e00140438008801f003c002c001000900660ef824a8027004c035845f067e0d2403181cf0036092c011808500fe0caa009c1d508be004c00f806a8027004c00f836a8027007400f8255068600640d6839c801f003c00e82828003004c000845e802f013c0464013800211ca006c03700f5000600b8013067e009c0098017000200ac00680710496009419580ab030602ea012c08508120092015c001003a01ca009c0130001009e00b82db0001005e00a8001804e000400b800b80d6007c005400180020fb4013400180560b4c0c18041012e002c00082bc8057005c013c2f305c60b5c00c8087062d002e0058278801300740044005800a0d5a000c00107f5000e000800280470004201401f8002102a00ec0010789006e00084048017003c02640098016048a000c01f003600741b080230002006c00e80370655000600481110002)) (q (ReplayFast.packedGroup 2 0x5c0014005825a0006000816a8007114c00240018002001c01b804b0006008c035400380fa07c40b9811701860012000c0010005001e00080070007000c1a54007801601ec03c80048007002c002800300021062001c0050006004400a8071003a0902001c0050006001c02580790019001e09e814b03a6) (ReplayFast.packedGroup 1 0x5ac0028001000602340e6800700da0024034807700a100260b58001000a000c0368075012a02a2003c00102d6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10465 : (runProg 5 (evenMask 217) (s10465,get4 s10465 0) p10465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h75 h82 h83 h85 h89 h99 h111 h114 h115 h117 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u96 := Z1626
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have good : Claims4 f s10465 := ⟨⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1068 u5 5) u17 17),(R Z7106 u83 83),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1993,(R (R Z7343 u75 75) u89 89),Z1993,Z1993⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R Z7688 u89 89) u99 99),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z6414 u83 83) u99 99),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1317,(R (R Z7175 u75 75) u83 83),Z1317,Z1317⟩,⟨Z2164,(R Z7387 u75 75),Z2164,Z2164⟩,⟨(R u121 Z3137 121),(R Z7784 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z6919 u75 75) u83 83),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7296 u75 75) u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2314,(R (R (R Z7513 u82 82) u89 89) u99 99),Z2314,Z2314⟩,Z3420⟩,⟨⟨Z702,Z7014,Z702,Z702⟩,⟨Z1899,(R (R Z7322 u75 75) u83 83),Z1899,Z1899⟩,⟨(R u49 Z2693 49),(R (R Z7604 u83 83) u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3823,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1148,(R (R Z7119 u89 89) u99 99),Z1148,Z1148⟩,⟨(R (R Z2025 u99 99) u111 111),(R Z7361 u75 75),(R (R Z2025 u99 99) u111 111),(R (R Z2025 u99 99) u111 111)⟩,⟨(R u121 (R u113 Z2936 113) 121),(R (R Z7703 u89 89) u99 99),(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6766 u75 75) u83 83),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1376,(R Z7180 u75 75),Z1376,Z1376⟩,⟨Z2176,(R Z7413 u83 83),Z2176,Z2176⟩,⟨Z3248,(R Z7794 u99 99),Z3248,Z3248⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6945,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1857,(R Z7300 u75 75),Z1857,Z1857⟩,⟨Z2339,(R (R (R Z7569 u83 83) u85 85) u99 99),Z2339,Z2339⟩,Z3495⟩,⟨⟨Z894,(R (R Z7055 u75 75) u83 83),Z894,Z894⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7328 u75 75) u83 83),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2700 49),(R (R Z7643 u85 85) u99 99),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3854,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1229 96),(R Z7142 u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R (R Z7366 u75 75) u99 99),Z2083,Z2083⟩,⟨(R u121 Z2978 121),(R Z7714 u89 89),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z296 u66 66),(R Z6812 u83 83),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1486,(R Z7186 u75 75),Z1486,Z1486⟩,⟨Z2182,(R Z7420 u83 83),Z2182,Z2182⟩,⟨Z3322,Z7814,Z3322,Z3322⟩⟩,⟨⟨(R u3 Z529 3),(R Z6985 u89 89),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1864,(R Z7306 u75 75),Z1864,Z1864⟩,⟨(R u112 Z2377 112),(R (R Z7588 u83 83) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3522⟩,⟨⟨(R u3 Z942 3),(R Z7065 u75 75),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u118 Z1956 118),(R (R Z7333 u75 75) u85 85),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2813 u51 51),(R (R Z7657 u85 85) u99 99),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6242 u75 75) u83 83),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7152,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R Z7376 u75 75),Z2136,Z2136⟩,⟨Z3105,(R Z7773 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R Z349 u67 67),(R Z6853 u99 99),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7262 u99 99),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2279 112),(R Z7437 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3378⟩,⟨⟨Z618,(R Z7005 u99 99),Z618,Z618⟩,⟨Z1879,(R (R Z7312 u75 75) u82 82),Z1879,Z1879⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7599 u83 83) u99 99),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3557⟩,⟨⟨Z993,(R (R Z7082 u82 82) u83 83),Z993,Z993⟩,⟨(R u118 Z1967 118),(R (R Z7337 u75 75) u85 85),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2867 118),(R Z7663 u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3774,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1095,(R (R Z7109 u85 85) u99 99),Z1095,Z1095⟩,⟨Z2006,(R (R (R Z7344 u75 75) u89 89) u99 99),Z2006,Z2006⟩,⟨(R u121 (R u113 Z2927 113) 121),(R (R Z7699 u89 89) u99 99),(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z6416 u83 83) u99 99),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R (R Z7176 u75 75) u85 85),Z1327,Z1327⟩,⟨Z2167,(R Z7392 u75 75),Z2167,Z2167⟩,⟨(R u121 Z3143 121),(R Z7786 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z6923 u75 75) u99 99),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u3 Z1783 3),(R Z7297 u75 75),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2315,(R (R Z7531 u82 82) u99 99),Z2315,Z2315⟩,Z3445⟩,⟨⟨Z720,Z7015,Z720,Z720⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z7323 u75 75) u83 83) u99 99),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2694 49),(R Z7616 u83 83),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3842,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1160,(R Z7121 u89 89),Z1160,Z1160⟩,⟨(R u112 Z2058 112),(R (R Z7362 u75 75) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R Z7706 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6770 u75 75) u99 99),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1483,(R Z7181 u75 75),Z1483,Z1483⟩,⟨Z2177,(R (R Z7414 u83 83) u99 99),Z2177,Z2177⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7802,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6962 u83 83) u99 99),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1858,(R Z7301 u75 75),Z1858,Z1858⟩,⟨Z2341,(R (R Z7571 u83 83) u85 85),Z2341,Z2341⟩,Z3496⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7056 u75 75) u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R (R Z7329 u75 75) u83 83),Z1924,Z1924⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7652 u85 85) u99 99),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3668⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3866,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1242 96),(R Z7143 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7367 u75 75) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R Z7737 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z6820 u85 85) u99 99),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1559 96),(R (R Z7206 u82 82) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2185,(R Z7422 u83 83),Z2185,Z2185⟩,⟨Z3326,Z7816,Z3326,Z3326⟩⟩,⟨⟨(R u3 Z530 3),(R Z6992 u99 99),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R Z1865 u99 99),(R (R (R Z7307 u75 75) u82 82) u83 83),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2386 112),(R Z7596 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3524⟩,⟨⟨(R u3 Z944 3),(R Z7069 u83 83),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u118 Z1960 118),(R (R (R Z7334 u75 75) u85 85) u99 99),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7658 u85 85) u99 99),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6244 u75 75) u83 83),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7157,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R Z7380 u75 75),Z2144,Z2144⟩,⟨Z3121,(R Z7774 u99 99),Z3121,Z3121⟩⟩,⟨⟨Z353,(R Z6892 u99 99),Z353,Z353⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7293 u75 75) u82 82),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2295,(R Z7444 u99 99),Z2295,Z2295⟩,Z3412⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7006 u99 99),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7313 u75 75) u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2628,(R (R Z7601 u83 83) u99 99),Z2628,Z2628⟩,Z3559⟩,⟨⟨Z1044,(R Z7088 u82 82),Z1044,Z1044⟩,⟨(R u118 Z1969 118),(R (R Z7339 u75 75) u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2869 118),(R Z7666 u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3799,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1101,(R Z7110 u85 85),Z1101,Z1101⟩,⟨Z2007,(R (R Z7346 u75 75) u89 89),Z2007,Z2007⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R Z7701 u89 89) u99 99),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R u65 Z238 65),(R Z6735 u83 83),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1374,(R Z7178 u75 75),Z1374,Z1374⟩,⟨Z2170,(R Z7395 u75 75),Z2170,Z2170⟩,⟨Z3158,(R Z7791 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z6924 u75 75),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨Z1818,(R (R Z7298 u75 75) u99 99),Z1818,Z1818⟩,⟨Z2326,(R (R Z7536 u82 82) u99 99),Z2326,Z2326⟩,Z3488⟩,⟨⟨Z735,Z7021,Z735,Z735⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7324 u75 75) u83 83),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u49 Z2698 49),(R Z7617 u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3848,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1161,(R Z7128 u99 99),Z1161,Z1161⟩,⟨(R u112 Z2061 112),(R (R Z7363 u75 75) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7711 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z281,(R Z6778 u75 75),Z281,Z281⟩,⟨Z1484,(R Z7182 u75 75),Z1484,Z1484⟩,⟨Z2179,(R Z7415 u83 83),Z2179,Z2179⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7806,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z492,(R (R Z6983 u89 89) u99 99),Z492,Z492⟩,⟨Z1859,(R Z7304 u75 75),Z1859,Z1859⟩,⟨(R u112 Z2375 112),(R (R (R Z7579 u83 83) u89 89) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3506⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7058 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1931,(R (R Z7330 u75 75) u83 83),Z1931,Z1931⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7653 u85 85) u99 99),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3697⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3868,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1255,(R Z7144 u99 99),Z1255,Z1255⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7368 u75 75) u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7738 u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z300,(R Z6832 u89 89),Z300,Z300⟩,⟨(R u96 Z1560 96),(R (R Z7218 u83 83) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2203,(R (R Z7425 u85 85) u99 99),Z2203,Z2203⟩,⟨Z3328,Z7822,Z3328,Z3328⟩⟩,⟨⟨(R u3 Z532 3),(R Z7001 u99 99),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R Z1869 u99 99),(R (R Z7310 u75 75) u82 82),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u112 Z2387 112),(R (R Z7597 u83 83) u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3525⟩,⟨⟨(R u3 Z953 3),Z7072,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u118 Z1962 118),(R (R Z7335 u75 75) u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7659 u85 85) u99 99),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6258 u75 75) u99 99),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1315,Z7162,Z1315,Z1315⟩,⟨Z2145,(R Z7382 u75 75),Z2145,Z2145⟩,⟨(R Z3131 u57 57),(R Z7775 u99 99),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z380,Z6894,Z380,Z380⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7294 u75 75) u83 83),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2312,(R Z7457 u99 99),Z2312,Z2312⟩,Z3417⟩,⟨⟨Z671,(R Z7008 u99 99),Z671,Z671⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z7320 u75 75) u83 83) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7602 u83 83) u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3560⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z7098 u83 83) u99 99),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u118 Z1970 118),(R (R Z7340 u75 75) u85 85),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2891,(R Z7672 u85 85),Z2891,Z2891⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3820,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z7117 u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2019,(R (R Z7353 u75 75) u99 99),Z2019,Z2019⟩,⟨(R u121 (R u113 Z2933 113) 121),(R (R Z7702 u89 89) u99 99),(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩⟩,⟨⟨Z247,(R Z6739 u99 99),Z247,Z247⟩,⟨Z1375,(R (R Z7179 u75 75) u99 99),Z1375,Z1375⟩,⟨Z2171,(R (R Z7412 u83 83) u89 89),Z2171,Z2171⟩,⟨Z3207,(R Z7792 u99 99),Z3207,Z3207⟩⟩,⟨⟨Z459,(R Z6937 u99 99),Z459,Z459⟩,⟨Z1856,(R Z7299 u75 75),Z1856,Z1856⟩,⟨Z2338,(R (R Z7537 u82 82) u99 99),Z2338,Z2338⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7054 u75 75) u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7325 u75 75) u83 83),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2699 49),(R (R (R Z7634 u85 85) u89 89) u99 99),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3852,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1164,(R Z7141 u99 99),Z1164,Z1164⟩,⟨(R u112 Z2073 112),(R (R Z7364 u75 75) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7712 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z6809 u83 83) u99 99),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1485,(R Z7185 u75 75),Z1485,Z1485⟩,⟨Z2180,(R Z7416 u83 83),Z2180,Z2180⟩,⟨Z3318,Z7807,Z3318,Z3318⟩⟩,⟨⟨Z522,(R Z6984 u89 89),Z522,Z522⟩,⟨Z1860,(R Z7305 u75 75),Z1860,Z1860⟩,⟨(R u112 Z2376 112),(R (R Z7581 u83 83) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3521⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7059 u75 75) u99 99),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1955,(R (R Z7331 u75 75) u83 83),Z1955,Z1955⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7656 u85 85) u99 99),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3701⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3869,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7151,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7369 u75 75) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3054,(R Z7739 u99 99),Z3054,Z3054⟩⟩,⟨⟨Z310,(R Z6848 u99 99),Z310,Z310⟩,⟨(R u96 Z1649 96),(R (R Z7239 u89 89) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2205,(R (R Z7435 u89 89) u99 99),Z2205,Z2205⟩,Z3375⟩,⟨⟨Z606,(R Z7003 u99 99),Z606,Z606⟩,⟨Z1871,(R (R (R Z7311 u75 75) u82 82) u99 99),Z1871,Z1871⟩,⟨(R u112 (R Z2487 u111 111) 112),(R (R Z7598 u83 83) u99 99),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,Z3553⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7073 u99 99),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u118 Z1966 118),(R (R Z7336 u75 75) u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2840,(R Z7660 u85 85),Z2840,Z2840⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6260 u75 75) u99 99),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,(R Z7173 u75 75),Z1316,Z1316⟩,⟨Z2146,(R Z7385 u75 75),Z2146,Z2146⟩,⟨(R u121 Z3132 121),(R Z7781 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z437 65),Z6900,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7295 u75 75) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2313,(R (R (R Z7492 u82 82) u83 83) u99 99),Z2313,Z2313⟩,Z3418⟩,⟨⟨Z676,Z7013,Z676,Z676⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7321 u75 75) u83 83) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),(R (R Z7603 u83 83) u99 99),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3561⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7100 u83 83),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1977,(R (R Z7341 u75 75) u85 85),Z1977,Z1977⟩,⟨(R u121 (R u113 Z2921 113) 121),(R Z7684 u85 85),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3771⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10465 ok10465)
