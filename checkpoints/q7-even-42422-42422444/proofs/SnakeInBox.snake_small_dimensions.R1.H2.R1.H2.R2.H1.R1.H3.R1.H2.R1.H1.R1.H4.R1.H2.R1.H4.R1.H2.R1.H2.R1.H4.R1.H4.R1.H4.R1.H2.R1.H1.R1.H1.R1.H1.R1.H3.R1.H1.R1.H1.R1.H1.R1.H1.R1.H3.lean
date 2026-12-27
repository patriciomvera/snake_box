import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32744 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 954852741401444376) (lf 115456103563300) (lf 1138823)) (node (lf 8855234388183685070992) (lf 6862945483724127797272) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 7382138888) (lf 16174948557) (lf 16174948557)) (node (lf 16443449529) (lf 1107970178647539732) (lf 16443449529) (lf 16443449529))) (node (node (lf 7600770206283894702214) (lf 981877088682983464) (lf 135247849472042) (lf 7600770206283894702214)) (node (lf 34638576115755) (lf 6862999530218191224862) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108004270019068102) (lf 1062957271447273480) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3514795) (lf 1099008059235991572) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 963870386754863158) (lf 8560181070686570725444) (lf 120407194837147)) (node (lf 1564833) (lf 7379517380278345973806) (lf 1564833) (lf 1564833)) (node (lf 778273) (lf 1062926485121449996) (lf 778273) (lf 778273)) (node (lf 3375425) (lf 8560172038198548529174) (lf 3375425) (lf 3375425))) (node (node (lf 89464347826477860678582280) (lf 6346364587667236257808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634004080183119200394) (lf 82472029437974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574827) (lf 891790796242862094) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178869) (lf 9002893898167406329882) (lf 3178869) (lf 3178869)))) (node (node (node (lf 565261) (lf 878304192388087836) (lf 107756703268902) (lf 565261)) (node (lf 93089501971846011145191444) (lf 7527055291976643887128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929206032956583854226) (lf 84664945688584) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204713140411) (lf 3355754516) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 936845490254913678) (lf 927836092177694764) (lf 111058056986666) (lf 936845490254913678)) (node (lf 4094124077) (lf 8043564134837543878696) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 137447141654536) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 9224065673668950442006) (lf 3424537) (lf 3424537))) (node (node (lf 103364831715482) (lf 981891933633462330) (lf 1107994367904038982) (lf 103364831715482)) (node (lf 5704884293) (lf 8043699249423435006004) (lf 5704884293) (lf 5704884293)) (node (lf 1597603) (lf 882782500161093644) (lf 1597603) (lf 1597603)) (node (lf 3260747) (lf 9076843001849941131286) (lf 3260747) (lf 3260747))) (node (node (lf 24741897609229) (lf 6420223621556246741008) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 7382269985) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057856721) (lf 1098956382188945422) (lf 132507057856721) (lf 132507057856721)) (node (lf 3539325) (lf 9224480007033692536858) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13624254603) (lf 837759151492251678) (lf 1098986069003108390) (lf 13624254603)) (node (lf 65424633258007) (lf 7822320290746845429784) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 7382269960) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792886373586534460) (lf 7382319124) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 47832447000599) (lf 927837191689322542) (lf 1044942872669356082) (lf 47832447000599)) (node (lf 12684992669) (lf 7822338313941447966760) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 76969169551372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473695) (lf 882787994900414486) (lf 3473695) (lf 3473695))) (node (node (lf 855771900802187414) (lf 927853684363739212) (lf 1108019656671527022) (lf 855771900802187414)) (node (lf 7896134315035445444742) (lf 8043735291414593568844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 5682272792713718054926) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 84669777608730) (lf 3359067) (lf 3359067))) (node (node (lf 34637770743847) (lf 7527055287578597376016) (lf 34637770743847) (lf 34637770743847)) (node (lf 43435743043599) (lf 882782497342062600) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329169461) (lf 9002902898769591320590) (lf 68727329169461) (lf 68727329169461)) (node (lf 819744752043212816) (lf 115454224187428) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 918820095555379338) (lf 878297596123529256) (lf 1062977062656868390) (lf 918820095555379338)) (node (lf 3825639449) (lf 7379508363183486566428) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 107756703268872) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578889919) (lf 1062957271447273492) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 84628054252200188107210772) (lf 927840490224205876) (lf 1098989367538040882) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 9297969755648862617644) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 76968632811532) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 1062931982679621654) (lf 3391789) (lf 3391789))) (node (node (lf 30239724216359) (lf 981901277938794580) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 78073982926862) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 7748326143371455447054) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309923) (lf 945840589646413850) (lf 3309923) (lf 3309923))) (node (node (lf 3288703017) (lf 6346382606463792283672) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 909805195020582920) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 82466190835732) (lf 17114783975) (lf 17114783975)) (node (lf 756694357796782104) (lf 891820483057057828) (lf 756694357796782104) (lf 756694357796782104))))) (node (node (node (node (lf 1204363) (lf 1080953530968047640) (lf 127550731649060) (lf 1204363)) (node (lf 168229171806259) (lf 7822176175558769311768) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948497) (lf 82465788182536) (lf 16174948497) (lf 16174948497)) (node (lf 135256306548920) (lf 3355738132) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 9346855575561) (lf 783720904101576748) (lf 107759522054186) (lf 9346855575561)) (node (lf 67623924883483) (lf 7896107270340352737310) (lf 67623924883483) (lf 67623924883483)) (node (lf 1108003719927611542) (lf 1062958370958917640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244303) (lf 1126034055449444372) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 1144014371850010678) (lf 1044942873072304196) (lf 8043492070650799079562)) (node (lf 1515697) (lf 7379517383576880857140) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 882782497342308364) (lf 1777873) (lf 1777873)) (node (lf 3506497) (lf 9224254824853300346902) (lf 3506497) (lf 3506497))) (node (node (lf 15570763945) (lf 6862873421732043227152) (lf 15570763945) (lf 15570763945)) (node (lf 59928820162635) (lf 84669777584154) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856700463) (lf 1062927584633077774) (lf 62129856700463) (lf 62129856700463)) (node (lf 3277175) (lf 7748524308352129875994) (lf 3277175) (lf 3277175)))) (node (node (node (lf 10134610055) (lf 954852741669879836) (lf 7382319142) (lf 10134610055)) (node (lf 134153036562613) (lf 7527082313574408159256) (lf 134153036562613) (lf 134153036562613)) (node (lf 51132995625029) (lf 909811792090447880) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372081034555501134042) (lf 115454224154644) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14161240211) (lf 963877534184423468) (lf 1098993765584617514) (lf 14161240211)) (node (lf 4094074909) (lf 7822230227550390878248) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 639588115450806284) (lf 14564270233) (lf 14564270233)) (node (lf 3244315) (lf 882787994900398102) (lf 3244315) (lf 3244315))) (node (node (lf 17044242358287) (lf 1144021520219095098) (lf 1062960570116702282) (lf 17044242358287)) (node (lf 116561655931074) (lf 9371900851529957670964) (lf 116561655931074) (lf 116561655931074)) (node (lf 16577781959) (lf 8707809035685718540300) (lf 16577781959) (lf 16577781959)) (node (lf 3457357) (lf 9076897045045469675542) (lf 3457357) (lf 3457357))) (node (node (lf 59926403915789) (lf 7527028265980833103888) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 135247849472033) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506990739664) (lf 909805195020877838) (lf 132506990739664) (lf 132506990739664)) (node (lf 3473791) (lf 108856349081636) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155085) (lf 918823944785068062) (lf 1044943972181000230) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 6641539521041959993372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134154714497220) (lf 3355754504) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104664527037) (lf 107756703334420) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985504407) (lf 981880387217866798) (lf 1107993268392067122) (lf 100615985504407)) (node (lf 1564735) (lf 7896161319033439420456) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 1098955282677137420) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211559) (lf 1044917583901671446) (lf 3211559) (lf 3211559))) (node (node (lf 270365) (lf 981896879892283468) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 2416189448) (lf 1646665) (lf 1646665)) (node (lf 8255299691) (lf 675618012786769934) (lf 8255299691) (lf 8255299691)) (node (lf 3318163) (lf 882790193923670042) (lf 3318163) (lf 3318163))) (node (node (lf 61026049810447) (lf 7527082309176361648144) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 1062926485121237000) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980549875) (lf 909805197436993550) (lf 16980549875) (lf 16980549875)) (node (lf 900827137522073616) (lf 135247849406500) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 1171471) (lf 878301994170105896) (lf 134148204118054) (lf 1171471)) (node (lf 1515703) (lf 7822320292945868685340) (lf 1515703) (lf 1515703)) (node (lf 65426780905495) (lf 135247849406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114775742) (lf 1126007667169984532) (lf 17114775742) (lf 17114775742))) (node (node (lf 118757994471574) (lf 963877534721294388) (lf 115456103563314) (lf 118757994471574)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 909804095509135372) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 1125982378402332694) (lf 3277107) (lf 3277107))) (node (node (lf 161631833538599) (lf 981902377450422358) (lf 161631833538599) (lf 161631833538599)) (node (lf 1044949476249747652) (lf 78073983516686) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429734148749316948012) (lf 78067876003854) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3309929) (lf 1107970178647670810) (lf 3309929) (lf 3309929))) (node (node (lf 7583703081) (lf 9371648634557661675544) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 1125977980355592200) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 945838390622994452) (lf 16577781943) (lf 16577781943)) (node (lf 783715955561054232) (lf 107759522054180) (lf 783715955561054232) (lf 783715955561054232))))) (node (node (node (node (lf 1597587) (lf 878294296783290396) (lf 1099008059235991588) (lf 1597587)) (node (lf 64325255864371) (lf 6715389545532692463640) (lf 64325255864371) (lf 64325255864371)) (node (lf 1522266157846528083) (lf 882787994900283400) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979483) (lf 115454224138260) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907429036952849055752) (lf 819749701120606252) (lf 909835981346619434) (lf 82209907429036952849055752)) (node (lf 138001394393243) (lf 7527046293573482151976) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 1062960569982205960) (lf 5973401625) (lf 5973401625)) (node (lf 3440913) (lf 693636809342795798) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 918841538850160698) (lf 8560199086184591867974) (lf 1286173)) (node (lf 1614019) (lf 8043618184630142189620) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 76973196263436) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 7748542320551616135190) (lf 3227975) (lf 3227975))) (node (node (lf 1342104577880981547) (lf 7822104113566684741648) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59929625469003) (lf 3355738145) (lf 59929625469003) (lf 59929625469003)) (node (lf 13503521126143666798638) (lf 78068681359374) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3244411) (lf 945840591525789722) (lf 3244411) (lf 3244411)))) (node (node (node (lf 2751602697) (lf 1080953531236483100) (lf 115454224252966) (lf 2751602697)) (node (lf 1499191) (lf 7527091320773662916632) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 2818867208) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 135247849373716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5704458261) (lf 1135001675037114412) (lf 129749754937386) (lf 5704458261)) (node (lf 8389107741) (lf 7527091329569755938856) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 8707502790911056789516) (lf 67626206978131) (lf 67626206978131)) (node (lf 3391773) (lf 1044917583901655062) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614550798350) (lf 954873083104755784) (lf 9224480033421971603530) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 9371846809433940754486) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 197919610052648) (lf 9224434963340837355532) (lf 197919610052648) (lf 197919610052648)) (node (lf 3227987) (lf 84665214205978) (lf 3227987) (lf 3227987))) (node (node (lf 103365905588364) (lf 6641602564839673528336) (lf 103365905588364) (lf 103365905588364)) (node (lf 936861435992506508) (lf 107759522054177) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1085497268139327664) (lf 7305793436785970806798) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 878285499884830736) (lf 129749620146212) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 42334217707533) (lf 981874339568369694) (lf 945866977925742630) (lf 42334217707533)) (node (lf 135252279746710) (lf 7895963154052764991516) (lf 135252279746710) (lf 135252279746710)) (node (lf 65426915254355) (lf 115454224154632) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104597409980) (lf 127550328553492) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6715326495144419672198) (lf 819754099167117364) (lf 1044943972181000242) (lf 6715326495144419672198)) (node (lf 8523341883) (lf 6641611587432091074604) (lf 8523341883) (lf 8523341883)) (node (lf 137453651968154) (lf 7748308127873434304524) (lf 137453651968154) (lf 137453651968154)) (node (lf 3326247) (lf 1107967979624382486) (lf 3326247) (lf 3326247))) (node (node (lf 1319069) (lf 954876381639639118) (lf 1319069) (lf 1319069)) (node (lf 44535120453641) (lf 8657453064) (lf 44535120453641) (lf 44535120453641)) (node (lf 8255266859) (lf 7748308128972945932302) (lf 8255266859) (lf 8255266859)) (node (lf 3473761) (lf 84669777625114) (lf 3473761) (lf 3473761))) (node (node (lf 11812593806) (lf 7379517363785671557136) (lf 11812593806) (lf 11812593806)) (node (lf 114912858300559) (lf 675618010907656200) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664330421) (lf 9224317870850037137422) (lf 139104664330421) (lf 139104664330421)) (node (lf 954870333050617872) (lf 111055640870948) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 43433863667727) (lf 900827139132686376) (lf 1126034055449444390) (lf 43433863667727)) (node (lf 12416524441) (lf 9371864809538799108124) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 111055640870920) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 111058056986644) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1144013272338382900) (lf 1099005860212703282) (lf 1269787)) (node (lf 17114325151) (lf 6715425586424339398702) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 76973196214284) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 945838390623223830) (lf 3424565) (lf 3424565))) (node (node (lf 57727112241189) (lf 1135026963804553306) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 2818842644) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 891790796242845710) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244399) (lf 909811792090644506) (lf 3244399) (lf 3244399))) (node (node (lf 11879702673) (lf 6715326495137909162008) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 2550300680) (lf 7583965257) (lf 7583965257)) (node (lf 16577896681) (lf 84664811470868) (lf 16577896681) (lf 16577896681)) (node (lf 819744752580083736) (lf 1044943972181000228) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 303113) (lf 810737553593761820) (lf 137447141654564) (lf 303113)) (node (lf 29140480991253) (lf 9371720692151699734552) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953392339) (lf 82470754238472) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243499579) (lf 134148203511828) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 114910844559501) (lf 900814494413422636) (lf 1126008766681628714) (lf 114910844559501)) (node (lf 137451571470490) (lf 7379481348182792060968) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384981) (lf 127550731649032) (lf 14564384981) (lf 14564384981)) (node (lf 3211543) (lf 7748326147769501958166) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280076) (lf 954870335869190202) (lf 945864780781600838) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 7896107282434980642868) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1098955282677383180) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 9224281846451064619030) (lf 3424585) (lf 3424585))) (node (node (lf 1417261) (lf 7822122127965194256400) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 107760797122596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946257) (lf 945833992576647182) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391869) (lf 9224434971037418749978) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40134926016521) (lf 774708756708950046) (lf 135247849472038) (lf 40134926016521)) (node (lf 65424767508519) (lf 7379535382582227583000) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 111055640756232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084797) (lf 111055640805396) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5704687637) (lf 819750800632234030) (lf 1126035154961088554) (lf 5704687637)) (node (lf 16980091067) (lf 7527172394363048755240) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 693631310173995020) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522845) (lf 1107967979624366102) (lf 3522845) (lf 3522845))) (node (node (lf 105014032031887) (lf 981894680869027912) (lf 9224480037820018114642) (lf 105014032031887)) (node (lf 127007486189767) (lf 8855355999663247949896) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145129) (lf 891790796242714638) (lf 16175145129) (lf 16175145129)) (node (lf 3391829) (lf 909811792090529818) (lf 3391829) (lf 3391829))) (node (node (lf 129754989961356) (lf 7822194185559232315408) (lf 129754989961356) (lf 129754989961356)) (node (lf 1695823) (lf 76968229961736) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 7748524301755060109326) (lf 16846348531) (lf 16846348531)) (node (lf 878294295977984016) (lf 137447141064740) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 112710479126669) (lf 1144003926154002462) (lf 115456103563302) (lf 112710479126669)) (node (lf 3825655861) (lf 7822194192156302082076) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 134148203528200) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457138711704186634747998) (lf 135247849472020) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 7896026205551489900678) (lf 900818892459933748) (lf 1107994367903711282) (lf 7896026205551489900678)) (node (lf 4228243487) (lf 6862999537914772619308) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 693631311784656908) (lf 8389369947) (lf 8389369947)) (node (lf 3244331) (lf 891795194289405974) (lf 3244331) (lf 3244331))) (node (node (lf 3020234789) (lf 1135020366734786638) (lf 3020234789) (lf 3020234789)) (node (lf 114912455614661) (lf 76974471151628) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250187) (lf 693632410759413774) (lf 16846250187) (lf 16846250187)) (node (lf 3162467) (lf 84665751126042) (lf 3162467) (lf 3162467))) (node (node (lf 3288719405) (lf 9371846788543219826704) (lf 3288719405) (lf 3288719405)) (node (lf 936862535504150670) (lf 78068144259080) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 205617131085910) (lf 1107963581578461198) (lf 205617131085910) (lf 205617131085910)) (node (lf 1134996725959720976) (lf 7382384676) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 113810124972175) (lf 954855490918711336) (lf 115454224252970) (lf 113810124972175)) (node (lf 33539064487979) (lf 7379454321087469649950) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164807) (lf 134148203626504) (lf 135804116164807) (lf 135804116164807)) (node (lf 3350935) (lf 1126015363751493652) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 918834390481076278) (lf 135247849963570) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 7822230230848925761582) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 76969169698828) (lf 6375989279) (lf 6375989279)) (node (lf 3391803) (lf 1098960780235522070) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 1144052854756982908) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 107762944606228) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399415980) (lf 78072707842062) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3457393) (lf 1098962979258777626) (lf 3457393) (lf 3457393))) (node (node (lf 16174686381) (lf 6346436649659320827928) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 108856348934152) (lf 14027448521) (lf 14027448521)) (node (lf 16577798329) (lf 882790193923571732) (lf 16577798329) (lf 16577798329)) (node (lf 900809545872900120) (lf 945866977925742628) (lf 900809545872900120) (lf 900809545872900120)))))) (node (node (node (node (node (lf 1204359) (lf 954870333587488792) (lf 1098993765584617508) (lf 1204359)) (node (lf 32439284441139) (lf 7379454317788934766616) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 134148203380744) (lf 14027432081) (lf 14027432081)) (node (lf 15638143161) (lf 1125984577425457172) (lf 15638143161) (lf 15638143161))) (node (node (lf 7600842263877932630150) (lf 1080956280485314600) (lf 891820483057057834) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 7527082316872943042590) (lf 32439015923739) (lf 32439015923739)) (node (lf 972895731106496662) (lf 107759522054152) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3547567) (lf 134148204118036) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 981884785264377910) (lf 8707755023276515573828) (lf 120409073885339)) (node (lf 1548473) (lf 7822320302841473335342) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 76973196230668) (lf 1056861) (lf 1056861)) (node (lf 3408193) (lf 8707745990788493377558) (lf 3408193) (lf 3408193))) (node (node (lf 12349472937) (lf 6420151563962208682000) (lf 12349472937) (lf 12349472937)) (node (lf 8634058123378647646346) (lf 882787998994300950) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929839) (lf 909805195020779534) (lf 62129856929839) (lf 62129856929839)) (node (lf 3277173) (lf 9076680874462378754074) (lf 3277173) (lf 3277173)))) (node (node (node (lf 303125) (lf 900809546141335580) (lf 108856349114406) (lf 303125)) (node (lf 93091568025198314593337364) (lf 7600842268271616311320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929206034056095482002) (lf 84665214124040) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067032763) (lf 107756703236116) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 936845490254913676) (lf 954857689941966892) (lf 1107996566926999594) (lf 936845490254913676)) (node (lf 4094124061) (lf 6715425583125804515368) (lf 4094124061) (lf 4094124061)) (node (lf 1777877) (lf 639588114242846732) (lf 1777877) (lf 1777877)) (node (lf 3473689) (lf 82465922514966) (lf 3473689) (lf 3473689))) (node (node (lf 846764701413228684) (lf 1080966176089964602) (lf 945866979804856394) (lf 846764701413228684)) (node (lf 117111747322053) (lf 9371864822732938641460) (lf 117111747322053) (lf 117111747322053)) (node (lf 1089999768120737954) (lf 8707754992490189996044) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3293515) (lf 1098960780236013590) (lf 3293515) (lf 3293515))) (node (node (lf 59926403964965) (lf 6641584550441164013584) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 108860308766758) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856689) (lf 1107963581577904142) (lf 132507057856689) (lf 132507057856689)) (node (lf 3359103) (lf 2818883620) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10403045515) (lf 878304192522305566) (lf 1107993268392067110) (lf 10403045515)) (node (lf 34638307581975) (lf 7896107267041817853976) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109380) (lf 134148203511816) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139105067245805) (lf 134148203560980) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 47832447049751) (lf 954858789453594670) (lf 1062957271447273522) (lf 47832447049751)) (node (lf 16980091053) (lf 7896125290236420390952) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 882782497342128140) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490079) (lf 891795194289373206) (lf 3490079) (lf 3490079))) (node (node (lf 855771900802187406) (lf 954875282128011340) (lf 1126035154961088622) (lf 855771900802187406)) (node (lf 8486430125394151096454) (lf 9298113888429124780108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 675618011847245838) (lf 8255283307) (lf 8255283307)) (node (lf 3391835) (lf 1098962979258662938) (lf 3391835) (lf 3391835))) (node (node (lf 25841409253391) (lf 7822203192758487072784) (lf 25841409253391) (lf 25841409253391)) (node (lf 61029271330891) (lf 891789696731021320) (lf 61029271330891) (lf 61029271330891)) (node (lf 204517485223988) (lf 7748542316153569624078) (lf 204517485223988) (lf 204517485223988)) (node (lf 837759150552727568) (lf 127550328487972) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 918828891648401546) (lf 810740302842593320) (lf 127550731649062) (lf 918828891648401546)) (node (lf 3825541145) (lf 7527082315773431414812) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 108856349114376) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114808566) (lf 107759522054164) (lf 17114808566) (lf 17114808566))) (node (node (lf 84628054252200188107210760) (lf 954862087988478004) (lf 1107996566926999602) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 7379517379178834346028) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 76969169682444) (lf 8389369933) (lf 8389369933)) (node (lf 3162419) (lf 82470754402326) (lf 3162419) (lf 3162419))) (node (node (lf 1324087980348211239) (lf 1080980469741125716) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035269) (lf 78073982959630) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 693632415322816526) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342691) (lf 1044919782924959770) (lf 3342691) (lf 3342691))) (node (node (lf 3288702993) (lf 7379400274593406222360) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 1044913185854963720) (lf 5436465229) (lf 5436465229)) (node (lf 17114783959) (lf 82466727706644) (lf 17114783959) (lf 17114783959)) (node (lf 878294296514854936) (lf 945863679390810148) (lf 878294296514854936) (lf 878294296514854936))))) (node (node (node (node (lf 1335435) (lf 1134996726496591896) (lf 1108013059601661988) (lf 1335435)) (node (lf 1482805) (lf 7895963151853741735960) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 82465922400264) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 135255501242552) (lf 107756703219732) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 26939175854089) (lf 878297596391964716) (lf 1098986069003108394) (lf 26939175854089)) (node (lf 94905178124558541550665770) (lf 6641602578033813061672) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 108859033698312) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 693636808403271702) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 900822190994817082) (lf 1062957271581818948) (lf 8043618172539944263818)) (node (lf 1515681) (lf 7527091336166825705524) (lf 1515681) (lf 1515681)) (node (lf 14497218720) (lf 891789696731267084) (lf 14497218720) (lf 14497218720)) (node (lf 3522881) (lf 7748524306153106620438) (lf 3522881) (lf 3522881))) (node (node (lf 127555698294953) (lf 7379382255796850196496) (lf 127555698294953) (lf 127555698294953)) (node (lf 51132458688581) (lf 2550431777) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076637231) (lf 78072707858446) (lf 61030076637231) (lf 61030076637231)) (node (lf 3449251) (lf 9224263834251578359834) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 954870333855924252) (lf 107756703334438) (lf 13355835527)) (node (lf 16376070325) (lf 7600869289869380583448) (lf 16376070325) (lf 16376070325)) (node (lf 51132995624981) (lf 84669777526792) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372081034555501134010) (lf 127550328455188) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 29139004497941) (lf 981879287706239020) (lf 1126015363751493674) (lf 29139004497941)) (node (lf 8389107765) (lf 7896017203845363302440) (lf 8389107765) (lf 8389107765)) (node (lf 1777817) (lf 639588115719241740) (lf 1777817) (lf 1777817)) (node (lf 3293467) (lf 891795194289356822) (lf 3293467) (lf 3293467))) (node (node (lf 34636696838159) (lf 918844286085726280) (lf 9224434997425697816650) (lf 34636696838159)) (node (lf 116561924366530) (lf 9371927873127721943092) (lf 116561924366530) (lf 116561924366530)) (node (lf 1908841) (lf 1062926485256241164) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 9224470997635414523926) (lf 3359055) (lf 3359055))) (node (node (lf 90673421238059478307602444) (lf 7822176171160722800656) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 891820483057057825) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506990739632) (lf 1062927584633176078) (lf 132506990739632) (lf 132506990739632)) (node (lf 3506559) (lf 111055640772644) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1946296333) (lf 927831144039825438) (lf 108859033698342) (lf 1946296333)) (node (lf 93696104730989123407757334) (lf 6346436651858344083484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134154915848388) (lf 107756703236104) (lf 134154915848388) (lf 134154915848388)) (node (lf 139105000128748) (lf 108856349179924) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 118208171548823) (lf 1080959579020197934) (lf 1126007667169984562) (lf 118208171548823)) (node (lf 4228341815) (lf 8043735271623384268840) (lf 4228341815) (lf 4228341815)) (node (lf 137453652033738) (lf 1107962482066096140) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227943) (lf 1062931982679588886) (lf 3227943) (lf 3227943))) (node (node (lf 270361) (lf 1080976071694614604) (lf 270361) (lf 270361)) (node (lf 44535120453701) (lf 10804822024) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960523) (lf 7231799294908138962958) (lf 7449960523) (lf 7449960523)) (node (lf 3375457) (lf 891797393312628762) (lf 3375457) (lf 3375457))) (node (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 76973196017672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549845) (lf 9224281842053018107918) (lf 16980549845) (lf 16980549845)) (node (lf 918823943845543952) (lf 137447141097508) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 25840603766799) (lf 837761900606865448) (lf 135247849963558) (lf 25840603766799)) (node (lf 12416622761) (lf 7822338307344378200092) (lf 12416622761) (lf 12416622761)) (node (lf 103366625961301253300994070) (lf 137447141097480) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056895) (lf 108859033698324) (lf 1056895) (lf 1056895))) (node (node (lf 972878685320454294) (lf 981883685752750132) (lf 1108000964973576242) (lf 972878685320454294)) (node (lf 17114325175) (lf 7822320301741961707564) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 945832893064970252) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 882787994900512790) (lf 3309875) (lf 3309875))) (node (node (lf 1384489) (lf 1080981569252753494) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258756) (lf 1098956383061966862) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429788191944845393964) (lf 78068144439310) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3178861) (lf 1125984577425588250) (lf 3178861) (lf 3178861))) (node (node (lf 7583703057) (lf 6198817661073102192664) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 82464848642056) (lf 5436448841) (lf 5436448841)) (node (lf 16577650871) (lf 82470754238484) (lf 16577650871) (lf 16577650871)) (node (lf 878297595049787416) (lf 1098986069003108388) (lf 878297595049787416) (lf 878297595049787416))))) (node (node (node (node (lf 873787397950750854) (lf 774708756574732316) (lf 1126029657402867748) (lf 873787397950750854)) (node (lf 33538661834789) (lf 7379472332187444281368) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823237144659) (lf 891795194289242120) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979451) (lf 127550328438804) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 97316511015053) (lf 878301994438541356) (lf 945864778902454314) (lf 97316511015053)) (node (lf 138001528610971) (lf 7822194198753371848744) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385289) (lf 111058056986632) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 7231817313704694988822) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 927843788759089210) (lf 8707773038774536716358) (lf 15944730714125)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1125976880844193804) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 909809595483504662) (lf 3293511) (lf 3293511))) (node (node (lf 1342130966160048171) (lf 7895891089861657165840) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 59928551710733) (lf 8657453092) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538449985582) (lf 882783596853936142) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3277179) (lf 9002956948562189631514) (lf 3277179) (lf 3277179)))) (node (node (node (lf 4899086345) (lf 1134996726765027356) (lf 127550328553510) (lf 4899086345)) (node (lf 31339772796967) (lf 7600878297068635340824) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 3355738120) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372076526007534436538) (lf 137447141064724) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 46732801155093) (lf 1144008874291871788) (lf 1126029657402867754) (lf 46732801155093)) (node (lf 12685107381) (lf 7822239234749645635624) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 639588120282644492) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440925) (lf 1062931982679572502) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550765582) (lf 954873085252239432) (lf 1044950569653698642) (lf 86441664369572614550765582)) (node (lf 179225630408775) (lf 7600959380553625829434) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621357445551554600) (lf 1107962482066833420) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3277139) (lf 84665751076890) (lf 3277139) (lf 3277139))) (node (node (lf 129754989985965) (lf 6715389541134645952528) (lf 129754989985965) (lf 129754989985965)) (node (lf 1062963875027697804) (lf 1098986069003108385) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577896691) (lf 7453367389375915655182) (lf 16577896691) (lf 16577896691)) (node (lf 734172510832263184) (lf 7382286372) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 42334217805837) (lf 981891931754414110) (lf 111058056986662) (lf 42334217805837)) (node (lf 1107989974287310998) (lf 6641602571436743295004) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106587159) (lf 127550328455176) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089087) (lf 129749620244500) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 878301994975412276) (lf 1062958370958917682) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 7379481350381815316524) (lf 4228309039) (lf 4228309039)) (node (lf 1126020317460381850) (lf 9076473701182937939980) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522857) (lf 1125982378402299926) (lf 3522857) (lf 3522857))) (node (node (lf 1319065) (lf 963883580894396494) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 108860308766728) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 675618016813301774) (lf 7181262891) (lf 7181262891)) (node (lf 3490145) (lf 1098962979258679322) (lf 3490145) (lf 3490145))) (node (node (lf 104465417232526) (lf 7822257235954015617040) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858267791) (lf 693632409685573640) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135041812513849524) (lf 1044913186258354190) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 963859940119330832) (lf 115454224252964) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 1216014783430656015) (lf 918826693899681832) (lf 107756703334442) (lf 1216014783430656015)) (node (lf 1515689) (lf 8043735265026314502172) (lf 1515689) (lf 1515689)) (node (lf 135804250415315) (lf 115454224252936) (lf 135804250415315) (lf 135804250415315)) (node (lf 3219847) (lf 1062964968028782612) (lf 3219847) (lf 3219847))) (node (node (lf 32437673631771) (lf 837769597188259894) (lf 1099008059235991602) (lf 32437673631771)) (node (lf 9371806279240076607646) (lf 7379508373079091216430) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 1098955282677268492) (lf 8523604055) (lf 8523604055)) (node (lf 3359031) (lf 1044917583901769750) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663433) (lf 1144034163059310682) (lf 26940786663433) (lf 26940786663433)) (node (lf 1486246156383649867) (lf 10804871188) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 132507057627309) (lf 909805195020763150) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260783) (lf 945840589646479386) (lf 3260783) (lf 3260783))) (node (node (lf 16174686383) (lf 6862900447727854010392) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 2818736136) (lf 5436416017) (lf 5436416017)) (node (lf 16577896665) (lf 84664945688596) (lf 16577896665) (lf 16577896665)) (node (lf 878301993096364056) (lf 1062958370958917668) (lf 878301993096364056) (lf 878301993096364056))))) (node (node (node (node (lf 565257) (lf 878300893853155356) (lf 1126034055449444388) (lf 565257)) (node (lf 64324987412517) (lf 6641611576436974796824) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206034056162730178) (lf 1107967979624251400) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13946297033705294348346) (lf 135247849357332) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 792721505079378060) (lf 900827139401121836) (lf 945866977925742634) (lf 792721505079378060)) (node (lf 137451705688218) (lf 7527055300772736909352) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384969) (lf 1108013059601661960) (lf 14564384969) (lf 14564384969)) (node (lf 3277079) (lf 8707556839604143472662) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736230924) (lf 963872585778118714) (lf 9224317901636362715206) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 9371846808334429126708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1107962482066341900) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 9002956946363166375958) (lf 3457353) (lf 3457353))) (node (node (lf 26941055131685) (lf 9371648630159615164432) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 108856349065249) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279995991998988336) (lf 1044913185855193102) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3416479) (lf 1098962979259269146) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 783715955963707422) (lf 945863679390810150) (lf 40134926082057)) (node (lf 34638307680295) (lf 7600896311467144855576) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 115454224138248) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658419804) (lf 115454224187412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 837765199141748782) (lf 891820483057057842) (lf 1237015)) (node (lf 12685058221) (lf 7822320299542938452008) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 76968230027276) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359007) (lf 1125982378402283542) (lf 3359007) (lf 3359007))) (node (node (lf 105014031999119) (lf 1080973872671359048) (lf 9076861061328427384936) (lf 105014031999119)) (node (lf 113812943986823) (lf 9298077857433082495048) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789159081) (lf 945833992576466958) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539285) (lf 945840589646364698) (lf 3539285) (lf 3539285))) (node (node (lf 1433647) (lf 7895981161854204739600) (lf 1433647) (lf 1433647)) (node (lf 61028331806795) (lf 76968364179464) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 8560181040999756775438) (lf 16577880275) (lf 16577880275)) (node (lf 774708755769425936) (lf 3355787300) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 112711552868493) (lf 774711505823563816) (lf 1098993765584617510) (lf 112711552868493)) (node (lf 3825655849) (lf 9297933718055750565916) (lf 3825655849) (lf 3825655849)) (node (lf 52232641470535) (lf 135247849373704) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186634616894) (lf 137447141163028) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7896026205551422750854) (lf 900827139937992756) (lf 1126008766681628722) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 8707556834106585333772) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 909809593067323414) (lf 3260715) (lf 3260715))) (node (node (lf 3557105701) (lf 1144027565989544014) (lf 3557105701) (lf 3557105701)) (node (lf 119310502125765) (lf 76973196189708) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 693632411296284686) (lf 1941613) (lf 1941613)) (node (lf 3195235) (lf 882790193923702810) (lf 3195235) (lf 3195235))) (node (node (lf 3288719401) (lf 7896161305839299887120) (lf 3288719401) (lf 3288719401)) (node (lf 114363102478478) (lf 78068681129992) (lf 114363102478478) (lf 114363102478478)) (node (lf 205617131085878) (lf 1125977980356378638) (lf 205617131085878) (lf 205617131085878)) (node (lf 1144003925214478352) (lf 134148203626532) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 113811198713999) (lf 954870334661230632) (lf 129749620244522) (lf 113811198713999)) (node (lf 67624059232307) (lf 7527028273677414498334) (lf 67624059232307) (lf 67624059232307)) (node (lf 118211661586583) (lf 135247849472008) (lf 118211661586583) (lf 118211661586583)) (node (lf 3416479) (lf 127550731649044) (lf 3416479) (lf 3416479))) (node (node (lf 1270064576834273307) (lf 927841589735833654) (lf 1108019656671526962) (lf 1270064576834273307)) (node (lf 1564861) (lf 7896017207143898185774) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 882782497342275596) (lf 8523603999) (lf 8523603999)) (node (lf 3506491) (lf 1107967979624480790) (lf 3506491) (lf 3506491))) (node (node (lf 26940786647049) (lf 5756068777307456864272) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455051) (lf 111061479538708) (lf 113813212455051) (lf 113813212455051)) (node (lf 1080994218401956012) (lf 1125977980355772430) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3482023) (lf 1107970178647736346) (lf 3482023) (lf 3482023))) (node (node (lf 11879653521) (lf 6420223625954293252120) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 111055640625160) (lf 16174948559) (lf 16174948559)) (node (lf 16577667257) (lf 909811792090447892) (lf 16577667257) (lf 16577667257)) (node (lf 900827138058944536) (lf 1062960569982205988) (lf 900827138058944536) (lf 900827138058944536)))))) (node (node (node (node (node (lf 1335431) (lf 963859940656201752) (lf 1126015363751493668) (lf 1335431)) (node (lf 168228903354419) (lf 7527028270378879615000) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948553) (lf 135247849226248) (lf 16174948553) (lf 16174948553)) (node (lf 135256306680024) (lf 2550431764) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7600842271574514024582) (lf 1134999476013858856) (lf 945863679390810154) (lf 7600842271574514024582)) (node (lf 67623924949035) (lf 8043591150937750011934) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108004270019068054) (lf 1126007667169984520) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3383707) (lf 135247849963540) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 1080963977066709046) (lf 891820485741428804) (lf 120409073901723)) (node (lf 1548465) (lf 9371846805035894243374) (lf 1548465) (lf 1548465)) (node (lf 761889) (lf 1107962482066243596) (lf 761889) (lf 761889)) (node (lf 3440961) (lf 9002893895968383074326) (lf 3440961) (lf 3440961))) (node (node (lf 127555698294953) (lf 6641512492847125954576) (lf 127555698294953) (lf 127555698294953)) (node (lf 8634058124478159274122) (lf 1107967979624341526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574799) (lf 945833992576614414) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211639) (lf 9224254827052323602458) (lf 3211639) (lf 3211639)))) (node (node (node (lf 565269) (lf 918823944650850332) (lf 111055640805414) (lf 565269)) (node (lf 93091568025198314593222676) (lf 6715425574329711493144) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 84665750994952) (lf 1744981) (lf 1744981)) (node (lf 140204578791643) (lf 108856349081620) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10403111059) (lf 954870334929666092) (lf 1126010965704917034) (lf 10403111059)) (node (lf 8389107771) (lf 7379508369780556333096) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 5682236762817187397644) (lf 14564368537) (lf 14564368537)) (node (lf 3490073) (lf 82466190950422) (lf 3490073) (lf 3490073))) (node (node (lf 103364831715468) (lf 1135009371618508858) (lf 9076743951245441122378) (lf 103364831715468)) (node (lf 954875284611965122) (lf 9371873829932193398836) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16577798375) (lf 891789699415851020) (lf 16577798375) (lf 16577798375)) (node (lf 3342667) (lf 1107967979624972310) (lf 3342667) (lf 3342667))) (node (node (lf 59927477723179) (lf 6862945479326081286160) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871693) (lf 127550328455201) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057660081) (lf 1125977980355821582) (lf 132507057660081) (lf 132507057660081)) (node (lf 3383707) (lf 3355754532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624270987) (lf 900809546275553310) (lf 909835981346619430) (lf 13624270987)) (node (lf 65425170161703) (lf 9298059816646293913624) (lf 65425170161703) (lf 65425170161703)) (node (lf 118761551708356) (lf 135247849357320) (lf 118761551708356) (lf 118761551708356)) (node (lf 139105067245757) (lf 135247849406484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1252030385236410391) (lf 954870335063883822) (lf 107759522054194) (lf 1252030385236410391)) (node (lf 16980091037) (lf 8043699242826365239336) (lf 16980091037) (lf 16980091037)) (node (lf 120410684874907) (lf 1062926485121302540) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522847) (lf 909809593067290646) (lf 3522847) (lf 3522847))) (node (node (lf 855771900802154638) (lf 954875284275494988) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486466154191170060422) (lf 76974471086088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 675618011981463566) (lf 7315742795) (lf 7315742795)) (node (lf 3440987) (lf 1125984577425539098) (lf 3440987) (lf 3440987))) (node (node (lf 61026049810471) (lf 6715425569931664982032) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556239) (lf 909804095508938760) (lf 61028197556239) (lf 61028197556239)) (node (lf 204517015191604) (lf 8560199055398266290190) (lf 204517015191604) (lf 204517015191604)) (node (lf 878304191582781456) (lf 7382319140) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 918828892453707914) (lf 878300894658461736) (lf 129749754937382) (lf 918828892453707914)) (node (lf 12416639145) (lf 8043591149838238384156) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 127550328487944) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204511772862) (lf 1098986069003108372) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 84628054252200188107194376) (lf 954870335466537012) (lf 1126010965704917042) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 7527091331768779194412) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 882782497342259212) (lf 6241755165) (lf 6241755165)) (node (lf 3195187) (lf 1098960780235456534) (lf 3195187) (lf 3195187))) (node (node (lf 161631296618535) (lf 1135023665269669972) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906181) (lf 78073983025166) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788193594314408012) (lf 9076491716680959082510) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178857) (lf 1062934181702877210) (lf 3178857) (lf 3178857))) (node (node (lf 7583703085) (lf 7600761203478323494936) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 78072707661832) (lf 5436465225) (lf 5436465225)) (node (lf 17114783927) (lf 882787994900283412) (lf 17114783927) (lf 17114783927)) (node (lf 774708756306296856) (lf 1044942872669356068) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 1597579) (lf 1144003925751349272) (lf 1126027458379579428) (lf 1597579)) (node (lf 31339638579237) (lf 9371702677753190219800) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 82466190835720) (lf 1728595) (lf 1728595)) (node (lf 134155989614776) (lf 108856349065236) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 82209907429036952849072140) (lf 810742501865848876) (lf 1107993268392067114) (lf 82209907429036952849072140)) (node (lf 94905178124558541550665754) (lf 6715389554328785485864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 1107994367903711240) (lf 5973401685) (lf 5973401685)) (node (lf 3375377) (lf 693636808537489430) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 900827140340645946) (lf 1107993268392411204) (lf 8043618171440365453450)) (node (lf 1450145) (lf 7822239241346715402292) (lf 1450145) (lf 1450145)) (node (lf 2900074) (lf 909804095509184524) (lf 2900074) (lf 2900074)) (node (lf 3547567) (lf 8560181045397803286550) (lf 3547567) (lf 3547567))) (node (node (lf 32438747504683) (lf 7526956208386795044880) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710789) (lf 10804838436) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 1098956382188912654) (lf 69826438094895) (lf 69826438094895)) (node (lf 3187075) (lf 9076707896060143026202) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 963859940924637212) (lf 108856349179942) (lf 13355901063)) (node (lf 16376103093) (lf 7822230218754297856024) (lf 16376103093) (lf 16376103093)) (node (lf 64327135158341) (lf 1125984577425457160) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372081034555501002938) (lf 7382286356) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 46731190542357) (lf 981891932693938220) (lf 127550731649066) (lf 46731190542357)) (node (lf 4094009373) (lf 9371756729744811786280) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 639588116256112652) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 909809593067274262) (lf 3326235) (lf 3326235))) (node (node (lf 86440483642843358226989070) (lf 918844288233209928) (lf 1107996566927294538) (lf 86440483642843358226989070)) (node (lf 1630279) (lf 7822320307239519846454) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 9003074034455920082956) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457359) (lf 9224480004834669281302) (lf 3457359) (lf 3457359))) (node (node (lf 130304007577741) (lf 7895963147455695224848) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 945863679390810145) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990543024) (lf 78072707956750) (lf 132506990543024) (lf 132506990543024)) (node (lf 3539327) (lf 115454224154660) (lf 3539327) (lf 3539327)))) (node (node (node (lf 24740957921293) (lf 954852741804097566) (lf 1107994367903711270) (lf 24740957921293)) (node (lf 104465954168982) (lf 7527028272577902870556) (lf 104465954168982) (lf 104465954168982)) (node (lf 1761367) (lf 108856349081608) (lf 1761367) (lf 1761367)) (node (lf 139105000128700) (lf 111055640870932) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 118209782161559) (lf 1135002774548742190) (lf 909835981346619442) (lf 118209782161559)) (node (lf 4228341807) (lf 9371900844932887904296) (lf 4228341807) (lf 4228341807)) (node (lf 120410617757850) (lf 675616912335618060) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260711) (lf 82470754369558) (lf 3260711) (lf 3260711))) (node (node (lf 270353) (lf 1135019267223158860) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 2550407176) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 7305586271203111387150) (lf 7449960491) (lf 7449960491)) (node (lf 3408225) (lf 909811792090546202) (lf 3408225) (lf 3408225))) (node (node (lf 104465417232526) (lf 7896017190651223769104) (lf 104465417232526) (lf 104465417232526)) (node (lf 100949364644900102929432590) (lf 1107962482066030600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549813) (lf 945833994456023054) (lf 16980549813) (lf 16980549813)) (node (lf 927831143100301328) (lf 107756703334436) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 43432789811215) (lf 878304193193394216) (lf 137447141654566) (lf 43432789811215)) (node (lf 12416622745) (lf 8043699236229295472668) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 107756703334408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056893) (lf 1098987168514752532) (lf 1056893) (lf 1056893))) (node (node (lf 972878685320454294) (lf 1080962877555081268) (lf 1126015363751493682) (lf 972878685320454294)) (node (lf 12819226783) (lf 7896107278036934131756) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 1044912086343516172) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 891795194289471510) (lf 3326259) (lf 3326259))) (node (node (lf 26940786663461) (lf 1135024764781297750) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766045380) (lf 2416189460) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 139104396091627) (lf 78068681310222) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244397) (lf 882790193923768346) (lf 3244397) (lf 3244397))) (node (node (lf 11879702701) (lf 6420178589958019465240) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 84664140333064) (lf 7583965261) (lf 7583965261)) (node (lf 140204310192311) (lf 1098960780235292692) (lf 140204310192311) (lf 140204310192311)) (node (lf 810737553325326360) (lf 1107993268392067108) (lf 810737553325326360) (lf 810737553325326360))))) (node (node (node (node (lf 106505) (lf 783715955829489692) (lf 134148204118052) (lf 106505)) (node (lf 33538661834773) (lf 7527046284777389129752) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823505580115) (lf 909809593067159560) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727731871803) (lf 129749620129812) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114908697059469) (lf 837764099630121004) (lf 1062958370958917674) (lf 114908697059469)) (node (lf 104466222637210) (lf 7895981175048344272936) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385241) (lf 1044950569250865160) (lf 5973385241) (lf 5973385241)) (node (lf 3490065) (lf 7305604289999667413014) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 927848738104918074) (lf 9224281872839343685702) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1062926485121548300) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 9002920917566147346454) (lf 3342663) (lf 3342663))) (node (node (lf 1342130966965354539) (lf 9371630615761105649680) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 59929625468997) (lf 107756703219745) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 891790796242894862) (lf 1974385) (lf 1974385)) (node (lf 3342715) (lf 9224317877447106904090) (lf 3342715) (lf 3342715)))) (node (node (node (lf 22541666230281) (lf 1144003926019784732) (lf 129749620244518) (lf 22541666230281)) (node (lf 31339772796951) (lf 7896026202248525037592) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762089264516544363790356) (lf 107756703219720) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072701) (lf 3355787284) (lf 2072701) (lf 2072701))) (node (node (lf 5704491029) (lf 810743601377476654) (lf 135247849963562) (lf 5704491029)) (node (lf 12685107373) (lf 7896026211044618059816) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 9002650696090946486284) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473693) (lf 82470754353174) (lf 3473693) (lf 3473693))) (node (node (lf 87421577519247) (lf 963880282359513160) (lf 9003056058540317540434) (lf 87421577519247)) (node (lf 179226167279687) (lf 8855337977568157040698) (lf 179226167279687) (lf 179226167279687)) (node (lf 197919140020264) (lf 78067741655054) (lf 197919140020264) (lf 197919140020264)) (node (lf 3293523) (lf 882790193923653658) (lf 3293523) (lf 3293523))) (node (node (lf 129754184654988) (lf 7379472327789397770256) (lf 129754184654988) (lf 129754184654988)) (node (lf 1062962225558880396) (lf 1098993765584617505) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846332147) (lf 8707745986390446866446) (lf 16846332147) (lf 16846332147)) (node (lf 734173610343907344) (lf 134148203528228) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 95117487743115) (lf 1080953531370700830) (lf 1126010965704917030) (lf 95117487743115)) (node (lf 135252682399894) (lf 6862963500321660567580) (lf 135252682399894) (lf 135252682399894)) (node (lf 65426915254343) (lf 129749620146184) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827243729007) (lf 7382384660) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7896026205551489900690) (lf 837768497676632116) (lf 108859033698354) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 7527055302971760164908) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 693631310845132812) (lf 6241869909) (lf 6241869909)) (node (lf 3162411) (lf 82466727870486) (lf 3162411) (lf 3162411))) (node (node (lf 1319057) (lf 981897979403911246) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 127550328414216) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 693632410356760590) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 1107970178647638042) (lf 3514795) (lf 3514795))) (node (node (lf 12752117902) (lf 7822320286348798918672) (lf 12752117902) (lf 12752117902)) (node (lf 113813078204559) (lf 78067741605896) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 1062927584767868942) (lf 2023543) (lf 2023543)) (node (lf 981874338628845584) (lf 127550328553508) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 1216014783430770703) (lf 918841537642201128) (lf 108856349179946) (lf 1216014783430770703)) (node (lf 1515673) (lf 9298113862040845713436) (lf 1515673) (lf 1515673)) (node (lf 135804250415303) (lf 127550328553480) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 115456103563284) (lf 3252619) (lf 3252619))) (node (node (lf 50029859676187) (lf 900819991971561526) (lf 1126029657402867762) (lf 50029859676187)) (node (lf 499769) (lf 7527082325669036064814) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 1107962482066227212) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 1062931982679687190) (lf 3424567) (lf 3424567))) (node (node (lf 57727649128487) (lf 1135039058432458864) (lf 57727649128487) (lf 57727649128487)) (node (lf 1486246157188956235) (lf 8657453076) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 139104127393965) (lf 1044913185855143950) (lf 139104127393965) (lf 139104127393965)) (node (lf 3285391) (lf 1062934181702942746) (lf 3285391) (lf 3285391))) (node (node (lf 11879686313) (lf 7379409281792660979736) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 3355607048) (lf 7583965201) (lf 7583965201)) (node (lf 16577896633) (lf 84665214124052) (lf 16577896633) (lf 16577896633)) (node (lf 837759151089598488) (lf 108859033698340) (lf 837759151089598488) (lf 837759151089598488))))) (node (node (node (node (lf 172045) (lf 819744752848519196) (lf 1126035154961088548) (lf 172045)) (node (lf 64324987412501) (lf 6715398552731947221016) (lf 64324987412501) (lf 64324987412501)) (node (lf 8043744303020015894674) (lf 1125982378402168840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13946306040904549089338) (lf 137447141048340) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 936836693155233932) (lf 918828892922937388) (lf 1044946171204288554) (lf 936836693155233932)) (node (lf 1548349) (lf 7600842277067709333544) (lf 1548349) (lf 1548349)) (node (lf 1777879) (lf 1126027458379579400) (lf 1777879) (lf 1777879)) (node (lf 3375385) (lf 693636813369327638) (lf 3375385) (lf 3375385))) (node (node (lf 103914386186381) (lf 963877535123947578) (lf 1044943972583931974) (lf 103914386186381)) (node (lf 5167980613) (lf 7822338320538517733428) (lf 5167980613) (lf 5167980613)) (node (lf 1990851) (lf 1125976880844259340) (lf 1990851) (lf 1990851)) (node (lf 3195211) (lf 9076743922658138800150) (lf 3195211) (lf 3195211))) (node (node (lf 59926672416811) (lf 7822131135164449013776) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 108860308766756) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279995991730552880) (lf 1062927584633110542) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3473789) (lf 1107970178648227866) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9597722763) (lf 810737553727979550) (lf 1044942872669356070) (lf 9597722763)) (node (lf 30239992635415) (lf 7527172385566955733016) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 127550328438792) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792889672658288700) (lf 127550328487956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30238650343447) (lf 900815593925050414) (lf 909834881834975282) (lf 30238650343447)) (node (lf 12685058205) (lf 7896107275837910876200) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961290) (lf 76968364245004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408159) (lf 82466190966806) (lf 3408159) (lf 3408159))) (node (node (lf 7010483411371519295630) (lf 1135017068199903304) (lf 1099005860212752488) (lf 7010483411371519295630)) (node (lf 118210990497927) (lf 7896161336625625464904) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638012073) (lf 78072707710990) (lf 15638012073) (lf 15638012073)) (node (lf 3359063) (lf 1044919782924910618) (lf 3359063) (lf 3359063))) (node (node (lf 26941189349415) (lf 9371720687753653223440) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104534087) (lf 76968632614920) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846315731) (lf 8707754993589701623822) (lf 16846315731) (lf 16846315731)) (node (lf 783715955024183312) (lf 108856349114404) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 112711552966797) (lf 878296496611885096) (lf 1108000964973576230) (lf 112711552966797)) (node (lf 3825655833) (lf 9371720694350722990108) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907539) (lf 137447141064712) (lf 65427317907539) (lf 65427317907539)) (node (lf 115457138711704186097745982) (lf 891820483057057812) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1253401) (lf 918833290969448500) (lf 945866977925742642) (lf 1253401)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 9224065668171392303116) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 945838390623158294) (lf 3309867) (lf 3309867))) (node (node (lf 3557138469) (lf 963886879429279828) (lf 3557138469) (lf 3557138469)) (node (lf 128106595147973) (lf 693632416597884942) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 7305604285601620901902) (lf 68727060930637) (lf 68727060930637)) (node (lf 3228003) (lf 891797393312661530) (lf 3228003) (lf 3228003))) (node (node (lf 3288719377) (lf 9371900831738748370960) (lf 3288719377) (lf 3288719377)) (node (lf 114363102445710) (lf 882783596853706760) (lf 114363102445710) (lf 114363102445710)) (node (lf 205616661053494) (lf 82465788182548) (lf 205616661053494) (lf 205616661053494)) (node (lf 734172511369134104) (lf 135247849472036) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 113811198828687) (lf 963862690173468712) (lf 7382384682) (lf 113811198828687)) (node (lf 33539064422427) (lf 7895963155152276619294) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804116164759) (lf 137447141163016) (lf 135804116164759) (lf 135804116164759)) (node (lf 3449251) (lf 1099005860212703252) (lf 3449251) (lf 3449251))) (node (node (lf 1270064576834289691) (lf 927848737836482614) (lf 7453376426261984362564) (lf 1270064576834289691)) (node (lf 1564857) (lf 8043591159733843034158) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 909804095509151756) (lf 778333) (lf 778333)) (node (lf 3522875) (lf 7305793441184017317910) (lf 3522875) (lf 3522875))) (node (node (lf 57727112224777) (lf 5829855753602429288464) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 115454224113684) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135037413930401964) (lf 78068681326606) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3506545) (lf 7305793443383040573466) (lf 3506545) (lf 3506545))) (node (node (lf 16174686377) (lf 6641584554839210524696) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 115454224007176) (lf 14027448465) (lf 14027448465)) (node (lf 16443580633) (lf 84669777526804) (lf 16443580633) (lf 16443580633)) (node (lf 918823944382414872) (lf 111058056986660) (lf 918823944382414872) (lf 918823944382414872)))))) (node (node (node (node (node (lf 1597575) (lf 981874339165716504) (lf 1062977062656868388) (lf 1597575)) (node (lf 168229171789875) (lf 7600815246673852039192) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027399313) (lf 137447140917256) (lf 14027399313) (lf 14027399313)) (node (lf 135256306679992) (lf 2818867220) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1187857) (lf 1144006675268616232) (lf 1062957271447273514) (lf 1187857)) (node (lf 67623924949019) (lf 7379517371482252951582) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108004270018969750) (lf 1044943972181000200) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211535) (lf 1108019656671526932) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 1135007172595253302) (lf 909834884250943556) (lf 6862900449933387776138)) (node (lf 1548449) (lf 9372026949020989390894) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 76969169731596) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473729) (lf 9076680872263355498518) (lf 3473729) (lf 3473729))) (node (node (lf 15570698409) (lf 6715299469142098378768) (lf 15570698409) (lf 15570698409)) (node (lf 1679437) (lf 1107967980363235350) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 1044913185855160334) (lf 69826572574767) (lf 69826572574767)) (node (lf 3252619) (lf 7453376403172240179226) (lf 3252619) (lf 3252619)))) (node (node (node (lf 565285) (lf 927831143905607708) (lf 115454224187430) (lf 565285)) (node (lf 12617973941) (lf 7379508360984463310872) (lf 12617973941) (lf 12617973941)) (node (lf 48933972369477) (lf 882790193923571720) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578660539) (lf 111055640772628) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14161207443) (lf 963864889196724268) (lf 115456103563306) (lf 14161207443)) (node (lf 4094074925) (lf 7527082322370501181480) (lf 4094074925) (lf 4094074925)) (node (lf 1777865) (lf 639588115316588556) (lf 1777865) (lf 1777865)) (node (lf 3522841) (lf 82466727821334) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 1144016570873266234) (lf 1044946171607187530) (lf 1302559)) (node (lf 112163609419970) (lf 7896161325630509187124) (lf 112163609419970) (lf 112163609419970)) (node (lf 15638257863) (lf 8707773006888699510796) (lf 15638257863) (lf 15638257863)) (node (lf 3391821) (lf 1125982378402889750) (lf 3391821) (lf 3391821))) (node (node (lf 59926403964941) (lf 7379454313390888255504) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 7382286369) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789224625) (lf 891790796242960398) (lf 132506789224625) (lf 132506789224625)) (node (lf 3441023) (lf 107756703236132) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13624369291) (lf 900827138461597726) (lf 945864778902454310) (lf 13624369291)) (node (lf 65424633159703) (lf 9371846792941266337816) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154915848402) (lf 137447141048328) (lf 134154915848402) (lf 134154915848402)) (node (lf 139105067180221) (lf 137447141097492) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1252047979033067543) (lf 963865988708352046) (lf 1098986069003108402) (lf 1252047979033067543)) (node (lf 9298010295745849426076) (lf 9371864816135868874792) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407855771) (lf 76973196083212) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178789) (lf 945838390623125526) (lf 3178789) (lf 3178789))) (node (node (lf 270367) (lf 963882481382768716) (lf 270367) (lf 270367)) (node (lf 8486466157489704943750) (lf 10804690952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 675618012249899022) (lf 7315742763) (lf 7315742763)) (node (lf 3490139) (lf 84665751093274) (lf 3490139) (lf 3490139))) (node (node (lf 61027123585067) (lf 7379508356586416799760) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197523471) (lf 1044912086343319560) (lf 61028197523471) (lf 61028197523471)) (node (lf 1675407238955171892) (lf 8707773007988211138574) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 900809545336029200) (lf 134148203560996) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 918828892453732493) (lf 819747502097350696) (lf 1126029657402867750) (lf 918828892453732493)) (node (lf 12416639129) (lf 9297996768450533867548) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 7382319112) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114808510) (lf 1107993268392067092) (lf 17114808510) (lf 17114808510))) (node (node (lf 101165808427158) (lf 963869287243235380) (lf 1062964968028782642) (lf 101165808427158)) (node (lf 12819292335) (lf 7822239236948668891180) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 891789696731217932) (lf 8389369885) (lf 8389369885)) (node (lf 3227955) (lf 1107967979624415254) (lf 3227955) (lf 3227955))) (node (node (lf 161631833489447) (lf 1144030864524427348) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262142083443769540) (lf 78072707817486) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788193594314407980) (lf 9224065669270903930894) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211625) (lf 84669777657882) (lf 3211625) (lf 3211625))) (node (node (lf 3288670225) (lf 8855139800492854706200) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 1098956382188716040) (lf 7583965263) (lf 7583965263)) (node (lf 16577781975) (lf 891795194289242132) (lf 16577781975) (lf 16577781975)) (node (lf 878296495538143256) (lf 1062957271447273508) (lf 878296495538143256) (lf 878296495538143256))))) (node (node (node (node (lf 1335443) (lf 756694358065217564) (lf 129749754937380) (lf 1335443)) (node (lf 31339638579221) (lf 6641602569237720039448) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 82466727706632) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 111055640756244) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072136) (lf 878300894926897196) (lf 1126007667169984554) (lf 82209907429036952849072136)) (node (lf 94905178124558541550600218) (lf 7379472340983537303592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401673) (lf 1044946171204288520) (lf 5973401673) (lf 5973401673)) (node (lf 3408145) (lf 693636808805924886) (lf 3408145) (lf 3408145))) (node (node (lf 8043618172539877081226) (lf 918836589504331834) (lf 7748542346939895201862) (lf 8043618172539877081226)) (node (lf 855787295642878112) (lf 9371765743541136310324) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1925351) (lf 1062926485121482764) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 9076689879462610255894) (lf 3211591) (lf 3211591))) (node (node (lf 58827026571307) (lf 7600743184681767469072) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 8657354788) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541573166) (lf 1125977980355788814) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3219847) (lf 9224281848650087874586) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677860873) (lf 981891931620196380) (lf 111055640870950) (lf 1677860873)) (node (lf 134153036562613) (lf 7379517368183718068248) (lf 134153036562613) (lf 134153036562613)) (node (lf 46734814781461) (lf 2550431752) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372081034554964132026) (lf 134148203528212) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3556974613) (lf 1080958479508570156) (lf 1126027458379579434) (lf 3556974613)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 7453124193896525578252) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375389) (lf 945838390623109142) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614550798358) (lf 927851485340483656) (lf 1126010965705211978) (lf 86441664369572614550798358)) (node (lf 47834058006599) (lf 7896107283534492270646) (lf 47834058006599) (lf 47834058006599)) (node (lf 197919610052680) (lf 9076861010750892507148) (lf 197919610052680) (lf 197919610052680)) (node (lf 3195219) (lf 84664945770522) (lf 3195219) (lf 3195219))) (node (node (lf 130304812884109) (lf 9371702673355143708688) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697860) (lf 945863682545041476) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506722107568) (lf 1098956382189010958) (lf 132506722107568) (lf 132506722107568)) (node (lf 734170311808974864) (lf 127550328455204) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 42333143965709) (lf 963859941058854942) (lf 1126008766681628710) (lf 42333143965709)) (node (lf 135252682408119) (lf 7822176177757792567324) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106587207) (lf 111055640772616) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105000063164) (lf 115454224252948) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 118209782210711) (lf 1144009973803499566) (lf 945864778902454322) (lf 118209782210711)) (node (lf 4228341791) (lf 9371909852132142661672) (lf 4228341791) (lf 4228341791)) (node (lf 137453652033690) (lf 7305586270103599759372) (lf 137453652033690) (lf 137453652033690)) (node (lf 3309863) (lf 1098960780235423766) (lf 3309863) (lf 3309863))) (node (node (lf 1319071) (lf 1144026466477916236) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 2818842632) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266891) (lf 7453160223793056235534) (lf 8255266891) (lf 8255266891)) (node (lf 3440993) (lf 945840589646381082) (lf 3440993) (lf 3440993))) (node (node (lf 12752126127) (lf 9371756716550672252944) (lf 12752126127) (lf 12752126127)) (node (lf 114912858300615) (lf 78066667864072) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443416757) (lf 9002956941965119864846) (lf 16443416757) (lf 16443416757)) (node (lf 954852740864573456) (lf 108856349179940) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 43433863553039) (lf 900812295390167080) (lf 1108019656671526950) (lf 43433863553039)) (node (lf 1515701) (lf 9298077833243826683932) (lf 1515701) (lf 1515701)) (node (lf 103367511432038939215052822) (lf 108856349179912) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056881) (lf 1107994367903711252) (lf 1056881) (lf 1056881))) (node (node (lf 118759605141657) (lf 1135006073083625524) (lf 1062977062656868402) (lf 118759605141657)) (node (lf 17114325167) (lf 9371846803936382615596) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 1062926485121433612) (lf 6376087583) (lf 6376087583)) (node (lf 3391797) (lf 909809593067388950) (lf 3391797) (lf 3391797))) (node (node (lf 22542605918217) (lf 1144031964036055126) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 10804822036) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 882783596853886990) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211631) (lf 891797393312727066) (lf 3211631) (lf 3211631))) (node (node (lf 11879702697) (lf 6641539518842936737816) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 2416082952) (lf 5436448785) (lf 5436448785)) (node (lf 9372058511608756486326) (lf 1107967979624251412) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 878300893584719896) (lf 945864778902454308) (lf 878300893584719896) (lf 878300893584719896))))) (node (node (node (node (lf 172041) (lf 878297595318222876) (lf 135247849963556) (lf 172041)) (node (lf 64325524299827) (lf 7822194189957278826520) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505596499) (lf 1044917583901540360) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243630651) (lf 7382269972) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 114910844559503) (lf 878304193461829676) (lf 108859033698346) (lf 114910844559503)) (node (lf 137451705696443) (lf 9371720700947792756776) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 1062977062656868360) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 7453178242589612261398) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280084) (lf 954865386523361338) (lf 8707809067571555745862) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 7822320306140008218676) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 76973196328972) (lf 1990891) (lf 1990891)) (node (lf 3375433) (lf 9076707893861119770646) (lf 3375433) (lf 3375433))) (node (node (lf 1342130966965370923) (lf 6641530507245635469328) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 59928551661581) (lf 107762944606244) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 909805195020812302) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375485) (lf 1044919783328120858) (lf 3375485) (lf 3375485)))) (node (node (node (lf 40133852274697) (lf 756694358199435294) (lf 7382384678) (lf 40133852274697)) (node (lf 31339772698647) (lf 9371765728147973521432) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 108856349065224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727732084845) (lf 107756703268884) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46732801187861) (lf 878300895061114926) (lf 137447141654570) (lf 46732801187861)) (node (lf 12685107357) (lf 7379535391378320605224) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 675616911396077580) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 1098960780235407382) (lf 3490077) (lf 3490077))) (node (node (lf 105014032031895) (lf 963880284506996808) (lf 1108000964973805650) (lf 105014032031895)) (node (lf 179226167328839) (lf 9371846811632964010042) (lf 179226167328839) (lf 179226167328839)) (node (lf 16175145161) (lf 78068144308238) (lf 16175145161) (lf 16175145161)) (node (lf 3375445) (lf 891797393312612378) (lf 3375445) (lf 3375445))) (node (node (lf 1062952877965025420) (lf 7527046280379342618640) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062963875027648652) (lf 76967156219912) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16443662547) (lf 882783599672721422) (lf 16443662547) (lf 16443662547)) (node (lf 756694357259911184) (lf 135247849373732) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 95118293082253) (lf 1134996726899245086) (lf 1062964968028782630) (lf 95118293082253)) (node (lf 1515577) (lf 7379472334386467536924) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 7382286344) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975227967) (lf 134148203626516) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 7896026202252887867526) (lf 878304193998700596) (lf 1098987168514752562) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 7822203208151649861676) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 693631311247785996) (lf 6241869901) (lf 6241869901)) (node (lf 3195179) (lf 882787994900447254) (lf 3195179) (lf 3195179))) (node (node (lf 29140078370853) (lf 1080977171206242382) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135164195684672269221896) (lf 88520081440780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 693632410490978318) (lf 15906726091) (lf 15906726091)) (node (lf 3539297) (lf 1125984577425555482) (lf 3539297) (lf 3539297))) (node (node (lf 1450033) (lf 7896107262643771342864) (lf 1450033) (lf 1450033)) (node (lf 114363102478534) (lf 78067875823624) (lf 114363102478534) (lf 114363102478534)) (node (lf 69826975031351) (lf 1098956382189502478) (lf 69826975031351) (lf 69826975031351)) (node (lf 1080953530431176720) (lf 129749620244516) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 96217938927759) (lf 927833893154439208) (lf 111055640870954) (lf 96217938927759)) (node (lf 1531963) (lf 6715371534432717832222) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 7382384648) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 1098993765584617492) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 900827140072210486) (lf 134148204118066) (lf 50031738724379)) (node (lf 1056825) (lf 7600869301964008489006) (lf 1056825) (lf 1056825)) (node (lf 8523604047) (lf 1125976880844144652) (lf 8523604047) (lf 8523604047)) (node (lf 3359035) (lf 82470754467862) (lf 3359035) (lf 3359035))) (node (node (lf 31338833174537) (lf 1144046257687216240) (lf 31338833174537) (lf 31338833174537)) (node (lf 1486246157188972619) (lf 107756703195156) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1135039063399416012) (lf 1062927584633061390) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3375473) (lf 84669777723418) (lf 3375473) (lf 3375473))) (node (node (lf 11879686289) (lf 7600770210677578252312) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 107756703088648) (lf 14027448525) (lf 14027448525)) (node (lf 16577798361) (lf 84665750994964) (lf 16577798361) (lf 16577798361)) (node (lf 878304192119652376) (lf 1098987168514752548) (lf 878304192119652376) (lf 878304192119652376))))) (node (node (node (node (lf 303117) (lf 837759151358033948) (lf 3355787302) (lf 303117)) (node (lf 64324987297813) (lf 7379481339386699038744) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 84664811470856) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204713140443) (lf 2818883604) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7674638256168252850316) (lf 918841537910636588) (lf 1062960569982205994) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 7822203205952626606120) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 134148204118024) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 9076491721079005593622) (lf 3408153) (lf 3408153))) (node (node (lf 87971467575436) (lf 981886984287633466) (lf 1062958371093446726) (lf 87971467575436)) (node (lf 5704851525) (lf 7896125296833490157620) (lf 5704851525) (lf 5704851525)) (node (lf 1990819) (lf 8707745985290935238668) (lf 1990819) (lf 1990819)) (node (lf 3244363) (lf 9224317875248083648534) (lf 3244363) (lf 3244363))) (node (node (lf 33538124898341) (lf 6346436645261274316816) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082829) (lf 127550328438817) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279994892218925104) (lf 78072707891214) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3506557) (lf 1125984577426145306) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10403029131) (lf 819744752982736926) (lf 107759522054182) (lf 10403029131)) (node (lf 65424633258023) (lf 7600959361861928157208) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 129749620129800) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672121417788) (lf 129749620178964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47830836387863) (lf 918829992434565166) (lf 945863679390810162) (lf 47830836387863)) (node (lf 16980091061) (lf 9371846801737359360040) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 76968632680460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440927) (lf 82466727837718) (lf 3440927) (lf 3440927))) (node (node (lf 720663361889681550) (lf 1144024267454660680) (lf 1126029657402884204) (lf 720663361889681550)) (node (lf 8486466157489772093634) (lf 9371900862525073948744) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080992019110232232) (lf 1098956382188765198) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424599) (lf 1062934181702828058) (lf 3424599) (lf 3424599))) (node (node (lf 61026184060971) (lf 7379481334988652527632) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197556295) (lf 76969169485832) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 891790798927478798) (lf 2007157) (lf 2007157)) (node (lf 810737552788455440) (lf 111055640805412) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 774704907479523466) (lf 783718705078321192) (lf 1126015363751493670) (lf 774704907479523466)) (node (lf 3825639465) (lf 6862999529118679597084) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003847) (lf 3355787272) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711701987074490430) (lf 945863679390810132) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 13745439023113) (lf 918841538447507508) (lf 111058056986674) (lf 13745439023113)) (node (lf 12819325111) (lf 7822230229749414133804) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 76968364376076) (lf 8389369941) (lf 8389369941)) (node (lf 3326251) (lf 1044917583901704214) (lf 3326251) (lf 3326251))) (node (node (lf 1315079681447624741) (lf 963886881576763476) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107132035271) (lf 78073982910478) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 7453178238191565750286) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260771) (lf 909811792090578970) (lf 3260771) (lf 3260771))) (node (node (lf 7583703087) (lf 5829873772398985314328) (lf 7583703087) (lf 7583703087)) (node (lf 113813011087502) (lf 891790796242665480) (lf 113813011087502) (lf 113813011087502)) (node (lf 1684415537855774774) (lf 82465922400276) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 734173610880778264) (lf 137447141163044) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 6420178585566483398790) (lf 963877533915988008) (lf 134148203626538) (lf 6420178585566483398790)) (node (lf 67624059232299) (lf 7379481342685233922078) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804116066455) (lf 1044942872669356040) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 129749754937364) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 954863187500105782) (lf 7748524331441874059332) (lf 102815008792731)) (node (lf 1564849) (lf 9371756733043346669614) (lf 1564849) (lf 1564849)) (node (lf 1056863) (lf 1044912086343532556) (lf 1056863) (lf 1056863)) (node (lf 3350935) (lf 7748515298953851863062) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999369) (lf 6198790635077291409424) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043708269824413548682) (lf 134148203487252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399170220) (lf 882783596853903374) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3539313) (lf 7748515301152875118618) (lf 3539313) (lf 3539313))) (node (node (lf 16174686353) (lf 6715371531134182948888) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 127550328307720) (lf 14027432137) (lf 14027432137)) (node (lf 16443580601) (lf 1098962979258581012) (lf 16443580601) (lf 16443580601)) (node (lf 927831143637172248) (lf 1126010965704917028) (lf 927831143637172248) (lf 927831143637172248)))))))
set_option maxRecDepth 524288 in
private def p32744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b433e83f913e2018466191e1065527c61fc8b7893df2d5c00c8015002e021c51191f700d22dca33ec9e5145628ec33e8a3293bf277c4f889f30cfa27ba5b9c1f503a52d5e00c80150036005c04391d72406288c8fb8009061602ec019802f00d229fc4fb83f916ae0c045b98cc323d22dea5b9c08714460024030806901760c2c90191d70032005400d801723ee00bc0198a7f13ee47545abc3f903ea005c00d801516e6330c5ab830f056a2dee08591f123fd2dce1fc81f500c22dcc0858b7986f20f6a5b9c3870332005c00d8277056a2dcc8bc830f16f20e8c5bd4a7f80de01b453f4a238cf6288a8f4c2df198247a411e8cbca3e348048f0c4a10a15288e901830b002e005400c91f1010e041c8f082b503ea2dbc187422185de0b84173822093ef27dc0358a228e071c0c17c51578a1a455c0c9423585de0b8417382350441481e2cb8590a40b07bc0e952038222005c00c8df0a3ff0fe4901850aa3d327c40358a1ca3a3107420f85bd09a129161888328861702ec034814f23a20c2a51cd1e905f11a1618482fd039919ee17f8182861747fc176830b029e00cc01780310cf6280c4fd806f140e0fe4253850a8cf747fc17d8227240908d64f18a47147228bc33582a3022a1abc35886850cf61bdc38182f9046a0a343078613148a17343265205a3fe0bc417482e305fe0c2c019802f0116053400b8019031608861108a46a4070d6c1ec5201862a0de4030832b19850cee189833b002519f612c867ca3ff053c05d8069028947f615e8226a3f708f471851f9807e017a8fbc00923c147d63418756844319ac5178a27044228e28f8c03f1975478602f8cba8617053c05d80690616474617e8144a333466434c51c98a0e1ac43cd874c8617053c073413d89aa47c2090d1c90229044605d8033005e00c403480f1025204448f082fd06060c2c09e91d10242277a8f8c4e923e108861658220a3e7054402e8122a3e312342078507086a1d4e3a687398f361ce2340c6810ea6141a8f0c031005e00cc07881290222475c8f089f513d6277c8f78305031714f40c551ef82a204828f6c2590bae47ae17c86e123d31c043d1c7a50f45479e1bc84cca3cb1e3c34c51e181e202ec034813f829e04fa7ffd005096e3ffa110c29f04b2080c17c91e104411bbe3cd86eea3c7089417c91e18dde1e6c38151df894e182a354c7870d5147761439072a3a30c2c05d91d0a3b715542be40e78176039a8ecc53d0c19475e05d91ce8cfb0aa433e51d585fe0bec8e9c1b3075a382a359c11b044a1acc378c78b0de147461388a788cfb080c165867d044104460888017003238128e7c15301cd04f60a7813ca39b15542914a7994f2472e25480e8a3931adc17c86810e11471e16f829494ff29fc07689eca36b46d434c46db8eea1b6a5b9cb73061d45e62a9837322f206528e2c547032903b60a984a901d9430e0a980ec96eb0c44291476b8e3e1cc2344c0750d961e1c344465f8cd613cc32f473d8f4a1bda33ac6890cea1b2c0b2433f86260cfa370c66b0cbd1b5e3cd86b08cef19bc2ce827d85f21de43bd870682230444094802f006219dc11e827c8d3719b433785668cef005c71a427d818a1a6c33b86cd02cd06ae3c3879083230c441ae833e822300c40e181ab022209f40c846d58f4a1cf2338c777046f1e9439541638f1a1daa088c031005e04a40e18163047a005c00a8cc10ce203dc0d58031005e04a40e18163048608dc11e808b0221140e0e186d70325044600b8015029a044408d86b10cf61c0c5ba82f882230444043801b0032139427385030daa3f442a9819322f20dd236ac04100c20e8c1d290c28ce306ac01881c303231b5c0c845038a8e064c36a86710ed615aa0d5c031005e04a40e18163048608dc11e808b029a005c00a82ad0356046c358867b0e060be400b8b74835704a401780310386058c11b8243055a006400a814d0116140c17c87030cf61b840d58547238746840b251c18eb6143233ec6ef0de219ec33e87030d660be4281811a82c7058c06286cd0eea1a6a389c7490e2546fe0e181968cf319e436f51bd8aa60ddc8bc81968da319e436851bb8da20cdc33c87148d0f1e3c34346738ce605a28dcc45f236f0cdc20b870f8e1e46d63c7872e8e3f1e1c38f51b38a9a457a8d8c31507460caa8d7c23f08be467a8d6c207233a10528d5c7490e6946968d2850ca35317048d3c50d082a46963af87338eea1cca8d1c2832305468628686c90f1e1d6a8cfc4170412467639a87490dd5466e0e58168a3331e3c372519782e2059a8cac23f230714348c182088ce71b2433986e50411464e11f8208a3231d7c286518fa31646368c1850ca317086c1035189a2aa1c7a8c3c21d230b143410391838ebe46063ba86e8a2ff00f4041517d870e45d28b9c03d22e545c68b88376a2f714341df876122ee0dda8bcc6dd22ef1d243915175a2e20dd236bc6d70ce61b240b251738056004a8a9c1c522a6452a8a3c54d228d45c68ad871ea2df0cdc8b6d1610e3945ae1418208a2d300a40095167807a004a8b2c50d066e458e3ad91618f1e1c3a8afc50d22ae065a8aec7870db1456e33a91598eba14328a3d1470a1a455e36c91558f0e1d728a9c16922a31b5c8a7c78f0d9145361df8336a29707148a4c54d032d451e0e28196a28b0fc40f4852d0b39) (ReplayFast.packedGroup 6 0x5348bc46f78cde27ba088c02d022119f61ff867c81470554051409d82aa027204dc155013502860aa80a0864f0c44193409f82aa027a08fc151023d048e0a8812287030c541c04145829e05120a0c14f02810cae188832a883f0c5c20f441d862e107220dc31708351b662a983748d9319bc8a2432586220c921a2c31306890d06189834086870c4c1a14421862e1082211c31708450e1618a838481df054c07740e982a603a21bfc31506fd0e0e18a83828287053c0a1436b82aa0daa363c2c123e51a6631a86308a6b0be428391f50e15057e0af85351fa2008c7264535a46a3ff20afc69902be3f5c0118e5282bf057c7e980231c9d057e0af85350346455a29acb91172614343b0875d0e921e1c39187350db2064c0cb819d034a08d4122823905f21c0438587a50e1a1bdc3ab828d096e105c20a837508ba114426e83890a0d057e0e081c31fb2068c286875b0ec21d743ac878f0e921e1c3c686c90ece1e1439187350db21b1c0ca919702c2057c01380230032394414f8535082e12cc25b828d0dfa1c343d685310bb219bc32e453588ba117c22885350a620fc41ab87170f4a1cac37b83cd051a48ee25b8376a32f465c0b3816f18e948e61a48332a46f1c0417c5235847e056a919c2f90e1a1c2a918c171243d1ba610481970db71b6c3744699847e056c34c9000a45f04d4040522d805600ca34cc50d0eb61e3c364823f232a1a640c681688d3346541418277047e14343ae87870db21d843a487350e461d6c3c7869902b6064c0dd81c31af23d0491684ad0ebe3ad423180c7082602c470b522d882e0ddc23183b920463ad290bceab1e6e1d7e0528135068d056e286875b0ebe1e3c3ba86c90dd2059c0ad8204a2ab153c2a88543213d408e02192168ee314348aa877083ab072c0e4902283a3074417f81d4a433152490c522b88c24592914d16d06ed1a2e3a4868a8f131dd43c447938eea1e4a913c1a3032945ee2a5917aa44b15048c85223897a196c3a387550f5548863c38770a2b7153c25d83768f2318748ad87908b27152432a87870ee2164a8b4c0a522d11b7e36f861d0dfe1e528d2d1a5082d487e8d08166a43b1454009521b847a460a90cc6550b25485e014813501091dbe3c7876ea42b46ec0b447638ec61432909c28922bd484628983269677070c8ab4b3996762ba42af8b38a41f0524056826301c9483601b81e3009a2dca905c66f03d214b42cf520983ee027a1b5c40903fe02821b4c3690a120daa902c2c50c9d480e1ff850a8b3b19bc2ce520182a6032c0a251f9880e027a8fbc5d10c9904960a88124a3e30ac431f45058a0a13f405f91d1025e47a635d869ca3c3126c1fc850aa3af0c6c1f58398a3ab051c1f180710d27141c3498132a3a7124c18d8356a3a3124405f80e082370524156804d0235392e10d821f1c95472e020837e81d7127c075403f815200fa533c0ad09c2299a8c4c77d0d2b1d5434a517983d60fd40464b5789ce2d5c35b86408d8b139c1588641022e1ade3cf87550d6d1a0e34186c494bb09f42cf499b94ba266c02989bc94bb013c0288a5ca2c7052407286b1022d299e0a58a6696f7029401fc03f00251c1617c80e30e0a1a863c586a096f31c1417c4b738296039404886a10f161a42379c7a50de51a963aa86a4819b03348614b578562046a53fc507011a19fc3a846938d761d2a33fc67f0d2529e63bb86bb8f4a1aea533c0e50d62046a52dc78f0f0929561439182947f104c8ce820480ab015400946978d061a5a51dd1630a191ace0a486b2844b0894377869e94671d642864a078a1a46241b946b18d621e6c34f47798cfe1de238dc77b0e351b4e34186d293eb011c00949ef83d60fd42cf47998f361e62353c6830d4d0d1e021810e861745743984235a34205a2110c23d0ce5044623d803281db02a4021801281cf07d40c1408b81160a941508a5a811729541578a6680670c4c1a34031a392046a017c033005e00c418580ed0116039c139822081cf054405d827104ce04440738aaf01862af424f80e8822309c40a880bb14f1039e0a88110811703b41858033005e00c404580e7044327ac0368a07046a280a0c5c03f00c5022e0768151061600cc017808b029a01a400b801b0032039c0c589f500d601b450f8a3f03de088415e830f13de0b9c51780c3093a290a511c2bd23dd27be3fd81510a160fdc1938e0a8443088490247538a0e1d4c21c43018a0e0c0432d49ed8a0e1b84180c7a30e95062e0178033061603b4073830103de062a180c0bb144608d625383f902a2142a073c15101cd074e8e884cc822302ec8e540ed81da044400b801b002a00646f88cbb010e00fc8fc806106120c0c8e9410b80de01b44f640ed817600cc0178031021603b48e78a0281db042c1858111017600bc018808700d2005c00a801901da27ac035806d13f632ec00c8017017603b44f58a071be20fe40e9830105ce27fc061850b0936282a0e9d1f9025707b40e9410b86160444019802f011605340348017002a00648eb810b13ea01ac0958a1f240a0bec11a410b821627bc515c2fb044d288e53f89f693e70c441fc91ff0a160de4250832a93e310142d849df8482091c67c467d86460ec2085d20323ae0c2c017808b029a021c03480170036005400c8a23001200445ab89ef06020b84173810b13be)) (q (ReplayFast.packedGroup 6 0x18b232bcf3d1d621d7c6ba4599838a45648ae81930a1a46ac8e0876f0ac2491c2c843898c1e118c22681c5238214348ac914f0ede45dc8ae8193032e06740d283890a4e0d7432b833f24ba0ee4927438988ba11441c4866f0b2e16642b08b9f17560dd21c4c58f0bae05a20afc4b302be3fd422f850d2356105c22f91c122c20cdc1e08d790a1a46ac3c18f41077245648ae8a5b095a1e9475a82470bb9057e259840d2382453c0af802b005a35e492d8eb482bf14348bb838902bd12ce206860f03464704286915922c2296c8d5915d0eb2064c0ca81c5038206f425980190d0e07543c1852b19160cd419b834907ca0ef405c85690ad6167415287770f461cf432e828d047e177a343c1a3003212cc8ac915d0326071422f8c8a8967068c8ac915d032607140e184b30056159e00c8be4896714348bb840d03aa0e26293835d06860ee405c837283ab068c8ac915d032607140afc55b06de183c0af417f82fe07547d9925707123ea451d914c871300ac0168d691d4630bc1e281c923821a1c017807283ab068c1c491c122b245848ae819303aa1e143cd41d588be118c82581d51d8600a46c0438980561dd48ac801922ba2f5c0e4819282ff1a647d9817f1f52117c1df91c10a1a45848bb878706610d5e1fb832682ff1a647d9871b065a0c64286817f1f5e149c8e9417f9f6614348bb84b3235645643ac915d23821dbc3ab8b8f1716165c2b389f707120d5c0ce81a506e60dd41dd84af02fd12ce25983c306ed27de297849308251c6e1968b8f17160c64226845108c6117475186571f5e470428691590eae1dbc8bb915d0eb20d5c1c846578a4e492a1abc5970712159c0ce81a506ad0e461b9837507720f1425684b71ad21e94797435787220d5a2b3c1c70cae163a1c4c597032a064c2b38569059a06fc27182a506af0e240bfc5350e9a1c6c297853102fe0d5a34cc699238245843cd89f70f0b45343c249f788be1e1234cc6990a1e497c4fb4331877e0cc234cc69913ed474e1ae83430772474a4fbc1a322b245740c987590a1a45dc3cd89f723ab0dcc2c4856893ef14348d591d48d33068c188845f08a2118c22e92610a22145428691590d5645dc8ae875903261a64931904b1d8607546c0878b13ee40b2931d1c10eae498c3cd469983461a62931c527070e0064629859724220d24297526188be1e1492fc463089a068c019879b077214348ac917722ba0ddc0ca8193095a12dc13b81c924be49843af80191815498600c8c20a4bf00645eb525d805600b46a14bab895e2eac0b45179805a45e211bc45f08a2118c22e8237005600b46a5525b838649661238168a4af117c2318fa9005a3a8a92ac23f0dd1494e5cc8b95246d493e286917706ee12dc92752518d860be2927d1c10a1a1a1c8a7917700ea05a41bb82d5047e091c259828d025e3df636186fa82ef070c0b4416787220e245d5816902ce07040bb85349757091411c8534846f36c45d58efd0e1208dc1e68377095a12dc3af8f7ca49b00645ee524b86ba0d12924c4250f1d491e1b88416a48b0e345035243948a490624c850aa47f1274304523d84ee1d7a8e9d17723560dcc1c391d30649488e906920f985e006c7d3520d804e482e00c8c4aa413086c10251f9849e099c06951f58692109452251f3804a37c234cc699095a0dd28f8c1c3032547b61a683348d3306542b582770d31475e1c38425065547561c391d306551e3e3c7850ca2df0f048b783728e1f1c3c20951d3884a104a149c2910525474610280b30825472e10e820485270a4c1875199858a04928cbce17002e31028bccc0900363aa28b6cfcd22d300947045145885a10c47054feb9fd610bc70c4f4b9fc200947064e25889a2e8e1dc8032972712dc1a18345077211341bb876b0f052e4625b87830ed61b625bdc2c30ca12d5e218821d147d299e8e08a5b0bb927de7a58ba3096e0a0c1ba837701fa065c1c882d923a927be34087aa8f4b408c3af81bb04ee065a3cdc7751f651e3e8d584128f1b45b41b9478b808645a23c3c373069202e61c38326816302e405882052332031a3c0c3130f011e160118e248f0712dc20b4781805a2dea3bdc3c1066d1dd60118e2c8edb0b5c8f64031829200c2090c14902411d9e1f9920c8ecb05245ab46b385521aca3b0c49514cd1b160a486c48217042c4fb475d892a483a3aac3eb23a51d260a591d08e8f13748eb470d8cda47c208cc1490231045e0a48116822b052408a465b8cd6196a32ec66b0cb91966335865881230534048408d829a02322cfc66f0b3d03960a580e481c3052c07040e38296038a31ec66d0c79190633686408c7719b431d463f8cda18fa2cdc66f0b351ae638686b88dff1d543a346c38eaa1b0a376c6ff0dd91ab637f86ac8d571d24355472d8ef61cb2394c77b0e511cfe3c5873e8e331e2c38c46f58f161bd23a1c79b0e851c9e3cd87268df31e6c37c47418f4a1d023adc7750f051d663c3876c8eaf1e3c3b347518f1a1e023a7c78d0ec914363b0850c8a0f1d5c283474d8ea2141a3a5c74f0a0d1cd63a685068e131d2c28342f98e120be2383c70705f11cae33684ed0c22136491147238622459a097c147025d04c60a38130825b051c096408f829a023a099c14702651c5e1f8920a8e170554904415382aa47e2075c15301d51c0618a91ca8dfb) (ReplayFast.packedGroup 6 0xefc1b9520b804a377a904c28324a9470e0e291c2a3ab1e64381458f8b1e064a8d1c017198d45ae8b590c4a3270b8c14a516b804a39528b3ce55002e31da8a6c4c7015211427d4c2b305293d2e12082089e9316c41828650807f0c5c01f40ed862e03b267dc141010919c61e686710b392e6e624801b20552e5e11f8204971b10042d84a39885a38ba4fbc393071a33ea3d2cec1085a3b3a3c2c4a521851dae0fc85ac8eb31e24366471b9e9200946f9462f9b6e009469e456588be0cd2257ca390cb90dde5f2815f802e34f205cc0b90006482c2b2815f22b214348e0915d0e3e4884389914f095e0ddc38d81930b1e0f143178d7100523ea492c8eaa8c5f18bc92c925c8e3707140e48fa90c5f00ac6b444af9f5a07148a641518e361c9205cc4af0aca456438f80b9241605441b983bf1e9505462b284af0a1a1c4c8ac871f01724914905838d02a20ddc7f0458f86e615842c844af8aca46448c091c1229e4564910871f22ba02e4922920b0ab617542c78193032e069c13b862f06e61b641df83c5095a35c46738fa9095e02a4053916b13ed12be391851b095d18be2b08591077e3ea40b4823f1f9d163e2b2850d0e26456438f80b9248a482c0e28fa90ed60dda0a8c0a9014e468a05cd245241615948ac91c122ba1c7c3ac9221229e296c05c815106e61b64256858f032e09dc3178585241e1e94228844d08f6177c123823f1d4d163e0e2920e82a302e42b291c1229e4564910915d248a0c5c905838d1f4e2e5c3c281c5032615842c883b9078a05447f28527232649647544151871a0e4c8e087570a5e0d241a1851522cd02e62b291c1229e456438f920b171a02e41b9858f07721a1c7d78169047e3f5205cc56522b245745c68193034e48842b085910772054405c47a58152029c92c89f682a31a1c1c3920b0ab60544676920b0ab60e1c0a891c10eae1e942984151973605448bfc35b24112e6e9088342817315948ac9221171a45740c985610b220f14922920b1ad21dac05c4b8d8aca45643ac871f248a16f490581bb038a07246b48b8d0ed602e41b986d923aa0ee425681a70842337c21d917f012a142a05ccb8d0726337c3918b9b017210ec9044787a2b2143438f8786a48b482c0af8fad2416057c2b281c52382453c8a652178a4e0d0a8a6c169047e3f4a257c5bd084218c4319843f095e19421bbc3bf06ee12b4228844d2299482e2b29159034645740c981c50b3148261ac850aa3a7456438f83bf0a1a1e1e3898786a32711ec088834507f2464a8b5cf371f9e09048b5516799ca459c6b751a39e6a3aa439e8fcca3270d141b0850aa2f345e400d80171c1545e661a802517dd3cf62de841f08e2142a5e7c2bf0ca12ec6134860897570d7c1a14b9d96da3f8a5cdc5bd001e2e66522832b083e2e5624d920284ab2404128c25505fa09423c3c78706652e46141919296db006c61d47858152029c79a8ea90f0a3f324fbce8b1d4e08fc8d147a582f22ee23c2c24723451dae05480a70ed63cba3bac24123051dae7518fa50e7b09048d145658aca465a34dc43f1489195e62180171c31194e61780171c0918b611f8c0e8b3300640118bf08acb00642b2456b84e618222b2c02318010c360118dea860f008c5e74151861a0c1c0a881550366019a259c35d064d12be17d866882c7058c519445d887e0caa228c5bd0845109e00d8bd48787024c02f43bb834e338a1c8ce0d002e30da1c4c3fb0b5909161bb876b082907562cb8532833b009c0ce41a58ed60dda0cec0231cb905ce34586dc82cf0904904415f82ce057c0b981d50c1e08dc0e2858f07122e448e0850d22b21dbc52d917722ba1d641ba83730326065c256819d034a09dc317866f0b0a177c11f824504720a3439e9253246e00945b6438988c611340e2850d22b21dd48bb915d22f20dd41b98197095a12dc1dc83c504ee00cc293865682cf05cc0af81d5046e16641c68b9517320714228845d02ce30d211bcfe9004a385a0eac17302be183c0d191c10a1a456452d917722ba1d640c981950d3607140e081bd04ee0e241ba856b095a12dc31a82a50c5a194c0ea85df047e08e4146873d004e2ec491b41d582e614348bb838906e645643ac81a30ad20f9c1ba84af077245740ca8277032607140e1869b02be1034226845f004e08dc88281d50a4e00ca1c4c1a302e645648ae8193038a00640af838d190505ce0af860f02e63ecc5c58b8f1f4e0e3492291c10a1a45641e183bb14b645dc8d5915d0eb20e441ba8ea3095e118c2098427085a1a043cf83890b0a17621c4c5690aca069431e417382be068c0b9850d22b245dc8ae8759032647541c6920a82ff0a7c29a4173804e40fa0afc17f0966057c1c481730b321dd23c1c1f1039d1dd60e291c10a1a453c8bb8373077e49643ba41738712071422f846302e61dd6286915922ee45741b98375032e0f1425684b704ee485c6b8458f8b2e470428691590ede45dc8ae87590b1e0dd40cb85650ca612b413b86350c5905ce22f8b9d1736117422881c5186e059e8e091592386453c8ae8173032606940b3471b8cf2064a34cc35906850e261c481c5238214348ac876f14b645dc8d5915d0eb21e0c0cb82770b320dcc1ba83b9078a12b431785970b0a177c123925d0cae1a1e293835d068518be2b2858f0c6a194c316c62f0a2e))) (q (q (ReplayFast.packedGroup 6 0x11129a7d1ef00bd4d3623d8344a697010452f850b079e0e029a4c1f903fe018a9a3c2bb03652c4624c844a950b0acc1144a818a9a1d8a532c035138d297e1cf850a9493297c5328a4901ee2a12532c0f914c9297e52f8b1101ea2a029a2c2b723dd4d0e31182b90c994d06141918ea67b4cf46e4854d1b2d4cfe1418206a67b152c2a98d9ea6774b8428553398a12112a99bc4e30d0135766af8d63077e357299acd491a8e0a0c6a0533380c20b040315331877e371a997c2ed02894cb62a0850ca65736b410d8dd6a6530bbc33353278ca2471c31541af835e06b418751b5896e0a0c8d640c7a36a031a992c1c51b314c5e016836108ee0d126e7c4a30c0934ee69d93171b9d34ee2168d3aa5b3130c95092d9070911fe23f802d06894c8e1b891a6a64312d42a791a6a63f0a142a8918e9a7710cc69d4427804e109a98bc42d085e34fa198c54b06611dc62a087708edb19ac3b64439892a10e252ec14d14b94b460a692d08603051c18041d58a82075236fc5510dbd1c1e1658706a617096c985478d80821e32962c14d25890ca618883288e070a7c381458f8a8a163a3b3c4970ecd1d961588764a6230fdc98b530f83d64c42981c1df261d4a6e130929aa5330abc94c46c58cda1b12966c3f52605062627392cc830f06241848186a4f3029c93c52a18ab24a82386c4e70e194bae17492eaa5d30b04974414f808a053a98ec2f10cc94c6e1788144a3b3129c8ec40d984ea03625d8c49d17614a4e2049292a63309d48e752b985ca4ae2387c56508be1c3a98bc3f9064d4c561e381cb24294c4e17f830904994c461fa808d23124c0a383c29f04b21c1a987c5890b3937166dd8dd3077e3712986c309060a089a985c2db092203042eb81612613038c12586f30d391ce61cd832707f20e0221cc0ad01ca10e439c869e94bb07ac1fa8a5c94cb03cc532530780820e0a8abc54d22ad4c162dd847908454c0e0f5859aa60319542ef52ff8aae01041d28382a5fb1d0435746b58d6a024297dc4d90c2a1302968c26325a14be625a917486e7117c1b9475789f61d5a97bc5e30cd14b4601a81e725a2039297ac0490121094e05d8252a5e748dc37982488e971d2c978c73f08d9482633f8706a1bf0714904478d874649d41c192bf13e60c9a198c3bf148a0cac1a483870f1a0cc27f5d1451fd52e9697390de96ab12940774b4d974a2d540b88b4c974b05bc0be8ba4a5df07242a68590a5db040409152eb819e0502974c05d02491106220850aa44f151c91352e7868a0fe401952e58576089a971c2c303da06c2970c38307ee0e1296fc3fb0b5d4b760da889ca5b715342864329948a0ffc19452d987ee16f42289241084128ce2a08a3296eb14945ba52d7859e0a3c7be8130a473149c1ae853ea33f48e419341638a82058a5abc461047a2d5a0aac461047a467a0a7c155029e00ac1ea8080a5ab045c09786bb0d5d4b4e07092d18d422de2967c4fb05ba04c2966c2b10c794aee1fe92ba8373049408341b5836a0c140dc520f8a96483a965c1eb07ea1672964c313062a0fec1eb52c780d60b6409952c587de13743a552c389721052960c4a109320d128fbc2bf23ed4afe02283d50701437e1b683449b4f369c86f83c5078e433286fd0df0782435295ec2f1028536a632785d29b4f36b46d383bf1b514aee0f8807b013d4ae63138664a56f0bbc334472585d61992194c50b093612641944245896a0912356c6ad0e494ad60228557070215e41ce85aea56710142d750d185ae14d2860d0d1069e4302958c47f01ad4abe1fb83daa55b17bc24e860ca557130c22852a9856e040c8f752a783ea0ad418752a587f607cc2d74533869a14cc19987698e261da2951c4010b5d498e2a89262a543130c1c1529f858247ba5d8c5eb17614a7624e860aa3b309cc8ec529b81561244070470385960964381529989ce014c2b181190d6e18fa2f6c2eb0bda199292bc3a124ad4a5e16185750c9d4a56255827501dd4a4e0ff80a2a523126c25480d6a51f1ac407040d98956183206ac0d500060362946c3ad064d4a2e032806103ee028214dcef1085a3baa14cc285051237da116c29905f60a6a115c22d060608aa92ed25d0b3946161429184a5130f541c25287910a220c2af885aa50b10c48d3430189f60b74180475785ba19720ead1c10eae0752941c7a30cb94a0605484c7021102e62a280b8a4ff1064266527d8a36147c31481050c5549ee08c86fd0d6b19fc35a522f82f20592903c043245d1dc63b892068dd30a14374515f850a457a93cc47b084549de8d0919a966f011c262838282e7065c0b98074966b01040094b33966a2ccc2c28b36a4eb01041d18380a4e700dc5b95271825e1a0c2834373847e48520a8c55302a20dca937c70f066d1b7e36f8196a4db1064221526b83960592934c883110e161c42f5267919e161446552658f321cd237bc6f723121bf2931c285230546360e281688bb7176c3c49190840b4634102526186f2132a92fc319004e45e22c0c5810a19455e0e29156a4bb1de43d4525b8aae01041d28380a38715348e152578aae0e0292ac2690c15494e0f985aca49f0bb40a1456986b629120b1c59702c615a22c7c3c50392163a925c5bd098e02a42105159869214fa2c7d15922ba1c7c910858ea48f0b9c922c267049d48460f880a2a41f) (ReplayFast.packedGroup 6 0x44561428f32a0bf050c17d91eea0b70bf4515505585d2035c09f4f8989ee19ac0f5858523d52e860a081430052035a5adc6210cc927d612c8203044527a6193844493cf279c7c39115221d279e4f3911b09763e224f3c4b7096a3e2a4f2c31513e925ee1b884d70e6a1d0c26043cd865e0f32385c149029627944f4814d12f62df438589e713c216145ad81a11741414682087eb8fd641440094989930626040c68988a0a31f940c687e88fd71f9c0c687eaa0831fd43fb80129fff0b040d84ff985ce4d625dac1f703611bfe37f863c9767103c25f4847908a211c00948439082210c0094bad80ae1c2a5bfc05902452df6204941c96ef2ddc5d68b7d08662ed25bbcb7f16ee10c45d94b7f885a10bc5bf40cd84ce033252dc2d90261177652d845f047e177230ed2190caa187279dc3630a7d3ce67fc8f451e7612d479c4ff99ffe12ec25c8ff89e9f41b47a884bb20a53d367a6905f1e9e12ec8284f4da08212e425a8f4ca08341547ab479386f213423b9cf5102523b3230ec61d0f261dca81dc0ad0ecd28e651c903b208210c47114a39a0b628e4714505b886610bc82d54298912121424d8342a84f0a7ca115425881216baa11c25f246d508618291eea83f01e409f541d83fe027a5ccc5b700062e62a0dc5b70841506617381f3061d505e2bd8577282b0b0c326541389324ceaa08c94d25ba157c4a5540f8c0212ac06b80d3281b0ba4127540b845a0a5c1718108a8130acc113540791b2238419788e69f473e8c0118e1ea80b06a444c540387460c9a810d0890396408282cc1c303924162a00c8cb1112157c4665389885a4e2283ec1c3039641f2616c28518594eb68f481308edb13cc3b6443989c210e252ec66f14b90c063358300a7474e8c9d652d98ab24b62194c32906551d963368764a7b3151c9ec53a38a8a4e8a9bfc02126fd4c0e1f39302a743011c9d0536f808e4dba98bc527262d11fe294847ea43b0c540158045243908d60e2854d04694ffe1368228a7fb094445c5173862645ca0dbc1f5058606da9fdc2b505294f763218628a43b48749e45131896e44c29e4c3d500564f22916c3d5245945669ee9158a3b7190c8ed53f98c8615e28acd161229e0ccc8ac8164a7ef0a0c8a353f5838a385a9d0c55927414dbe2ac936ea7e708940724f379e6e029475540c5828e052c06253f1804a396a9f7c0251c694fb60128e40a76b1aec099461ba3021e4c10393b50c354fae25b90a4864312dc19091a6a22b12e488a51758c8615da190c32122e94fa60128de0a7cf0bfc33446df8caa1b7a9f2c5530a9e3ba23cac7950c392e8e5d19218a2b305ac8ac53e384de089a9f0c265049d4f7e1788668a78f15349e353dd8b2a1642339c2830ce54f6e32185d2a1bf153486f4673847e19ca9d6d3ad213d419e833854920c944fe8528549214144ae895854f0a9644fa895d12b0a9244a29ecc5510aa644aa9ebc28721654f560e48196a7a308f49e853d38b1a18729e8c28527314f3e14291bc88df1b542375055896e4152789d3cf0a9e152478953cf9e32152c79353cd8a9a154c78953b984824ee29e5c2871e954f261a1814f00654f1e8e0914f278d1a9e35387aca78f071492c53c5850a311a9e1d2db082d4f062ac8384a77f3aec0528f44a77b1b8409986838d061eb20a7c14f172a4afa374c1c30dd10dd625d8374a7770a147ab534b8ab24d2a9dcce9f047a3d529dac63527694ede14182871f954ed610585d2a2a70a0c11e9152a76708747fb45c58dc61d442e253b18cce17ba72cc2471cb14ebe02f83b6a75b153489453ab82520a0c0e4854d02e54ea610e8204a74f0eac28541938346064a9c4c4331c751cee2a293888d731ae439d41958a8e06529b9c3d30a151b6626492fe8d5b1b6435680fc84134dcc10453a585fe06ca9d1c54b0aa642c29d0c4c907054b6e8d592da9b7736fc2cb8dbaa2970a0c8a553898a8e4e229cfc2e703994e768d0919b847a466a339c1c30ce54e6e1439098a73307143394195834606529cbc47506894e562668632a727009c85e539184d218329c7c2e302814e3604886970a0d48a60118de48ef70f04914877a9d174e3405480a71d154e3679d80a51d5d3aa675480a51e694e2e394874ca683154c9a053898a82428219ac71306694e1e013937aa70b008466a5381803e4e029c1cce526ff007c9bf53818046330a879c21f21e54dfe00e8e0aa6fb347c0128cc499c3338400e8e06a6f700840128cbaa6eb10bc9ba5369885e10b4740479f885e4da237fc6ff0f3d4de635387a08eff086466446d38d9206060c086d30efd4dde10d82191c854dd62168e42984f309c79a537381fa1aac375533f843a4cfa9b8c0271fa508860e18220a6df13241c2536d804e46a60118e48a11f12b48d44f85a11e3e1414190caa2174db4843854d22154db62a085472111309e00c8c26a33b467420b536b8a8e4d029b4c42d1cf906561418194a6cf37740528df0a6cb0a8c3b05363869a30f27a0ceb5014a3d029b0cfd502f23e922a1c5430a8215248094543a01e150c80c535f850e150c8c747958dda1e525fdc02300322fea9aec0171bb92ff60118bfca6b7005c61d53558032009c9aa535983e20c3a9abc01926ab008c5fb535380322faa926c2ed028135be218878e866b118419a4427884e49346b753518932)) (q (ReplayFast.packedGroup 6 0x3122a61c86710b621ac101818d1c69530642f81571111388e3008e23297f100c28554af847a08fc6f754a990ce00ec47a4e238bea17fc30085bf001e001428a827304de09a413a8257060652a4193834313d2120406b94af0fe21fb43fc87fd100220143ff831b065e388c77e823d217552be28a800506860c9c00780d7295e52d4a5dcbeb11b152d675594bd00762fe40118c36a95f14540028343064e501c5f594af295a049402b94b5297252eca5ec867018221f2a5dc03b02ae51ec0128c34a973228419788a697d723d4437893512620304a4f80b317d651eaa5bc8990166055ca3d54b5a96e0cbc43b94b5114152de43e88a7296b00ec0ab8c08950f12247868eab150d3c367868901017a213aa59c00f000a034428a8343064e1fc43fc87fd100220143ff87df06360cbc0618efc9e1b02fc060883e9d573bf4786835518252a1e2448a8710de24d4a4f8eab02de304a5f5c16f17d552c61018de2a95f52c41978877128252bc4a854b190fa25744a394af80760c6c21c54ad904620b41978826a95702cc05588289cbb497c72e54a98c02529e203850aa94b01240d881250fca014c3ee54a38612528617e81cea93f3b0c768845f1d8d52763f081610fd1388e7d38e23043240aa9b2c7ed26ca2352a4dc89100ae2072151c2a3055a0aa456c4ac3959213745614683825e1a0c32d54998cde07a491b549789ea13ec4b7524581a60b7c92254959fba006463d548f803231e2a25c00f001608b4170944aa91708f445c51cfa9163ae2722c51f001e523a634cc691f92420472282191f460944773823d01be23448e787f0a0b74c3482d81cea927099c175824ea923240419788f49b473e8c002800b118202140e58da2a11b423400d8c68a91f128424d841ea91b3f240118e44a48f003c00280d3248e036aa45c0271e0d522601b803511b2218ca43c53d030d14ee29d8186a90b0fbc271808d0c7e1e643474baf83860714987413d881e2ebc09e5483816e02cc3ee54818016146c1cf838128ff0ff4030546fa8de2232a3ec00f000a002c48f80f5108551ee7028e0b17de384c1aa817910dd415682a8142a0233f5c808821d1c2951e6493858d117551de98e82f108fa050279fcf3f19a951d670a81a71975446e88d94749fd73fac7f1900308663842a3acfdf276e3d12a35c00b036a0ad4a354e038046380a35bc6b7022d51ce83e8daca8e3156c0d4839325b951b625d946ca8df228c05b8812a8db0a2448f546b80c207dc0d95389a0fe087c71a5085a71242142188e36a6eb014c687508ba6ea422a6ffcdff04323de2878c6dd0d5603ea696c00b0656019468f8d2d0866331273ec2b5036139467288219043e43c2728ce7d043639429b4c2710305039605980e4a1e70b0c2b881f90365398673093691ce53a06740821921e53a06729821b1d0151a672d821b1d11519e0f681cea8cb4e7c464546384362352540c2070dda2a0279fc0491e7e336c0d38f30a7d74fac8554f619ebe12d47b054618d6e0622a05c00f00160acca054d1d9a1234741418cdc9a130a241428cd899cb33940d18d09071a3432672cce5071a33a2a2fcd150506343a859c90f129e184c859945f0352069c7e550b3a8ba42cc809545f99ee068c689545d9a6234541428d0e9e7f336c79f545b80d620527cacf951ec1336e66d81a903423d9266dccdb0346335aa2cc8a300a6250aa2bc943015a1ff284fc04d009e2272843c51b036a15dc0fc81b092f713ac1f1897a9fcf3f9c0d0909f071e421a7f3cfe7071e3fea859c1a121655156419856310493ea61718fa8a8a7306c00c8eb8a8a3314c64d823f18e9513e0f5808ea39f09b48e7468982521a221abc43b26e6142c4f98356a877034c06d84a528755136014813501a54d36016934ca897042415b8296a3a3152493b472f8dca1cbc8e85449858a47ba63ccc791866310c10e8bee98f3512463c821f17e9512610d82191805511e1fb8363064d511619383f72485510e2688422a7b310fc7fc53c9862e16f48e6515589321202895d3d922aa44ac2a290a49f2b3e541428f7282e7070c0b948fd91f623f400951bb8ab24f227fcc329083d05968dd8164925b24ac4968522965f2cbc7fc5419965e5062a09cb2f28254cee597933a97332cbc5cc5241965e49029d3cb2f274d4dce5979372a6972cbc9a552d9965e4b6252fcb2f14bd06be59781ae88832cbc220478d965e1e325cacb2f17290ca65978328a54f2cbc953517f965e45fa921cb2f24853cf65978f3c85272cbc1495203965e480a8f0cb2f23c127ce59789f2a3ff2cbc8ff450b965e142a187cb2f061d51061ac839b064d50fe0fc92b2a87b19ac16b8b78a877099c07741918a4e064219cc339064d50e623c914ca74716f420d473b8e764e8a91dc3a10aae15da8f4c5570af945460e1888896df02ac5204b4ba3d204b25a3c66b0a6929662db841e93f7152c91d49a19532268401b89fa82ef05dc8df49e194a627840598a58965f2cbc5a3802316952cbe00c801716dd19d61d0832680e719d40394a8986ba2912543ca89165e02fc5434a89818202f45444177a2a205daa1bc1830a7d50d601d8990a86707141df8150a56300b49585431a83a430aa17c045010950b6305929d2857128c20f541d893e129420f535983f6028a8f5cd831b160efc6c0511b8512) (ReplayFast.packedGroup 6 0x3c002800b0fe21fb43f087ff09ee13ac40688070cca4ae430f860f2082202c10182cb053e388c31e93610f4205ec91942a380721fe2018c27304ea00c43f0826f0fda0a8c3ff87af07d205fc3fe82690fe217d42ff860107320f8e64d8e22873300e490187f886db38140bc8e1282ff09d43d782730fc209bc3f682690fe217fc2df800b04ae0c0c18482fd070e05fc2e58801294a0db43f2806302ae0494a418cba86db003c002800b036643cc2ad864310120a5c820820305960a7c7118a5d02fa4d820bfc7af03ce053412b83030612202c33682ab09c605fc3f281b30362156c02486410f3a1e8433f9233011a0b4c03486850fd105fe1c3800b0a3606640ab80510ac6018c2be8cee80630a8c2fa85ff0c0216fc139826f04d20c0c18486ff0732219c43188770f6e0fa40bf81b110b60a9c901887300a200c42e5888506da158c6808d15047e34ba018c86310f2049424a80b309ba203c5ac803082ff09cc1cc887705461edc1f486ff0c0205fc901887282ff012413987b704de218c1348867029617fc30085bf0016095c181830905fa0e1c03181b306da172c32190f310f20a5c441849509ba21ac33781eb02fd0db62ad83870a3615dc1b68884873331cc37f82a30bfe18042df800b0a3609bc134825706060c2417e80350f821efc3e6867d0092480c3e5806307c606cc2ad89f10b961f642bb836d8556138c202864106da1e7418c8729073127c63df814b0a3e174c3e7864321e6125426e82970fae1f0c33781e902ff0b2c0bf467d8f7e147c0d887bb02ae4d8410187c3052a0a5c9b789f10f960ffc33e93db076527c63dd838723b627c43eb8561200e05e47d84c738dfe0a8c2ee4bf1913a42cc4a649f7920623ac101891e8e5f05c461c45dd8bea17fc300827304de09a412b8303061217742e5872f10ce218c43c8c9b01662fd2397ce2313ee326c39788ff01662ffc0b88bee93ef388c46887bf11c244ec47183e903ce316c5f88495048202b407188190d46049433f92f48bbb16fc28f800b0a36174c2ee843f0a160ffc20283810aee06cc031812518e6388c7ea913b11ba313c4fb8c549fab326c47c87c1120e2074482909f015615743b24c738a3615dc431888510e6220c42d880f0aba3f9ca6545dd884a002c28d844506460e042ee886710c621dc4398c9b18be31cc63885532645326e397823f29363112397cc2f04322fc22eec4451c461cbc2ee8c5b189a30bc5f88c510902086422f88e68e5f001428a86990a151bfe15185f50bfe1804002851504e609bc13483430dfe1a6c39788f510de1a7c64d94510bba05c4619472f8e5e00ec61dc0370f6d1cbe28a80050686326c2ee8fd518f631bc639947b08be120443e45dda2761774a4d821910ce05c45ff45dd97de30dc6228c3b047e117c2ee872ea27723444319451047e05c46224c9b8a2a00141a18c49189a30bc5f882190902501a37fc515000a0d0c15185f50bfe09cc13782690dfe326c89d88670f6e00dc830945118da0864a4d8bf098db31b41a68c6ea937086411f8c0499372344431869f13ea41849b18c9b18a54d8e0b88c4b069a313289dc69f13ea418410c8bff21df05c45f85061986e4d8c61a46ff8bfe09cc137826911ea21bc46c869f0dfe242c1018e23a8f630ca37fc26f11b209cc43785ff0c020c0c18482fd052a0a5c37f85cb0c8624c40d994b68dff183c07888d90b7e147c2e9893d088a0aac20684c71272136437f84be98d70a1c1418c6a8ddf21dc437832f10f91a7e01a803b0f8d0a8e2fa85ff0c0209cc13482751c46529c34d82a30ff21fc43f0869f0b961bbc28549f59faa4304a3d46ef9016146c204840310121ff42bb855d0a5a44ec877823f20c11a7ea5387f91002142c204840310121ff4296831b207a31fc0b78fe48547145400286010bfe388ca5383430bea16fc28f800f04e609bc134827504ae0c0c18482fd054606640d981b100ae496c024805b29920a5ca6685cb083e108424384d1017603c49b294ab299e038434f86d70dde045440f949b053e27d208ac2a90229533e24a849712614d9643188d91032238c01d9364a99b146c2bb84090a15532e0558764a993146c32194250aed0a8e71186010bfe529c34d8515000a0d0c2fa851f0a3609cc137826906060bf4a6182a3052a131c92585cb0cd218a2151c2fd060609a413782730bfe17d43008e23294e145400283430d36530c28f851b0546131c92585cb0c61530e14b94c311a2218c46a88d900764f14a3d8c5d02e2326e11f8c9a98bb3e8c1428c5ca987530c433886f10d6080ca63d0c118da31bc1a68c74a1834304a62c35306aa42ea7eacc331f9e0d4c7ea54c3a9862254479890b02ae00ec6198c45047e30baa61d4c3295200ec101889902ae4d82a61d3c502ae2244101947b989205c463a53c598624f1461942a38c02529c139826f04d20c0c8f782a310462064407881d103e204c01d820302ae30ca151c14b0c0217fc71194a704e609bc134827504ae0a8ca3d80ab015a234443188e111aa236444688e303c20b2c24b83e50b9623bc33684e70a6951ee34d947b2986218c46a88d900762fb45f9828317e9530e007800529865304342807701a2531c0ab886710d6531441b54c79122225441c94c5840602f40798e90a987530c0ab8891112a22640b082030076)))) (q (q (q (ReplayFast.packedGroup 6 0x2d6e1728b5a9a470fd4a274d0ba04e348c84a81a91a15409e7f98ce7034e3ef2691c1a30342348a072c26101c930ee0598c3a9a3f02fc0714c3b87e60984939457f870e158c18d857f064a347a5cccd8520b2409a51dc1cb038a3692382c43b0a15180e92091b08acb28ec2b245f9887e2e62122c3fd26b106ae25a8553050a091420a873122ba06ac9e981968bbb19ac248814b05ba02fc38243e38436239a018c5f904e609a413a80310fe213f4a5483e289fb129c1fc850a87c709bc134803118762342018c5f907c600c428a827304de09d427e850b07fa0fe41fd853f054631e447685dd0a5a23622eecc532946058445a42a38d3e0a8c3d744fd87c600c428f800f000a09a413a85fb093a129c251860301ae291420f85dd17d60e6427e80df23f709048fd4beb8d0a388a2fcc3e3001e001413482750bf22fac99593611c46142c2fd849d0d0a035c3205069a0d2086c81b5451861216ba9b0c26904de23445f58c3aa65717e4301850a98f731e4468462d98f618b460d532383d2078445752f59182255c2c3895aa5e7369c1019478a573146c005838512aa27dc6d35051801e0014005905098f71a141238c7aa4db23ec0b088c0a27752743f84beb8bf22fac2854f15839e020a5f5cf1507c600c428f800f000a1454139826904ea17ec24e84a70946180c01980d7148a107c27e803b17d513f61cc87f1100213f451c500b853e0aac4924f158bf20f8c13782750fda00ec46c8f01894e142a2fcc3e304de09d478085f90fda522401d87bf080e2362780c2730a120f8c01880050016146c28a826f1876238478a834311b23c04204840311da14fc1c0832711ba14b463f8c87191e0c6ca03837111c649b44754f0184de30ec13488d107c60c2417e8f009e2b09bc61d826911a20f8c18482fd080e3c060e787bf11c2001400588b5010605840378bd68bf309d4134827307c63c54018830905fa073c78085f90732080c7ea900b22764ae43f487f90b1200e440484090f5d4ae601d869f117a10242c4893aa2771ffc01d892ea0173e8c7ea854d0732001400584070106402c859c7e9006a1ef2805c1c9200f35a48c78d8c9fab418c0be8fb28bf309d413983e306120bf40e782691e2a3c04002800b0a3617e433490070692101c1ff835f01060e047ea867d0fb61ef42c680191f653f5601a87ff1faa1fa2803c0050016146c28a853f06861024200869f01060e043ff87e90f5e3f5603791ea9e2b1fc4a548035080e1f02780d49d02c200ec01a88bd080e1ef2756c1c5117131666248c59043630ba639cf151d5a086c77743e384e60f8c1378863187700c463c46058f6e001443b87e110ce003c00580d1106e020405e806d17a10f8e13982750fc2052c137886304d2219c018825706060c2417e83e318e627c443b86050baa17e461d840707fe10143db8873110607ac3378ec90bc621f4a5e84911e0221ac10182cb053e4bca780c295052e189c078860f12f62202764c8830f6e21dc002800b110e16140e7885f010601bc9958d7898771f844f888770296219c28f800f000a14541a1886f092e00dc3db84090806220c43983270cde4304101886b052a0a5c078860f12f622043138105098e17bc06884828c0b09cc13a87e118e627c443b83e304d2219c018851506120bf430281cf0cd2217c443858d1d9214fc437840918753b2642f8877000a002c28d840707fe0d7c3db8083070201bc6d38d8b047e3762639c3e30a151806776845f1de10f8e13982750fc2003c002851504d2127425384a30c06035ca5e886f068a2914a5a834f06a63c020bdcefb1d72086c794403184e609d4300803102f61f841f1850b13e30ff41fc85ff8f6e17d601b886e87c709cc13a817b0fc200c4300850b07c20ff41f183f9092e21ba1f1c17b04e61edc137886304ea1f84018851b04ae0c0c18483fb07ee220c0f5817f036606c42bb80490b962dcc059887882ff21cc44187b70016146c031885b0af601442b08bc882f700c42fa85ff0c0209bc134827504ae0c0c184817f0a160f841fe83f907f605ec34f83e30d3e388c3e088f5120a079c24b852d187a055c10c889116e601240d84685848208f462d46418c82305a2eec5dd28a219066048171181517761cc84fd1d4613fe0be8ec889fb05bc320417f91a21fb428583fd07f20fec34f88d911da14b4a28417b80620fdc1fe83e104ea05fc3fe40318bea180428f80050a2a09cc13782fd0062142c0bd887709ee13c4275888710fa2204332861f0ba610642408699088905ee30080310a16140427f84fd0bea16fc28f80050a2a09bc134825705fa05ec46888e109ee13c427588f111ce23ac33292b90c3e183c46a85d311de0b2c15284190c7a12043d083432466101c0f387be82f70bf412b827504d209bc13985bf0bfe17d4018817b0c02142c34289f109ee17724f8c3e311f517762ff826904e617d401886010a160bf412b827504de16fc0bd868513e2101c2ee49f1806213ac278826904e617fc2fa86010a160bf412b827504de16fc0bd8685000a14541a183e30a3e240c48489010cca120430f86ff8832174a342c03b006a0e6433e84f709d61a1420394a9127e24e410192b912151a163e087db0faa080c95c87c28cfb24bc20387cc8c8305e411f900a87334d840b7817d206505ee28084ff09fa) (ReplayFast.packedGroup 6 0x2a9455c8abf054e13741f7866b21a117861f980371e86418434e86a30d421bcc33f80910bc22a5c0288ac68bc3097424a814b0cd60b5ca1e92c50492084c553422f95262b245598acd14122aec4d58aa90182052c12e8f43054e1a84a1e40d98b5216bc0fe81ff03e60c242f485e70bc21754307864301b2183425184a7045e28b45648ab3159a282455d8a9f135613cc06082d31e861a9c32d4a2d8946129c50d830528c231e45938a2d161a2ca49858af89437286ca1a89d4943700e401a8a408ea30d34608422f8b5215bc2d781fd03fe07cc0fc85e90a52179c2f085d50ea208ba4d0c16f02e231923d2c0d513d6268450a87a5173126864d08a9d15422a6c1b88c14942b07140e58d46934b267c7ea8c56933f05bc0b88c989337035451c85c9140226940bc89a113d6070c4cd47518612190c30684a32686129c06c830505fe51843a8499b9a76352a3a8d3a3064a0a549d083d7147217247f5818b024a29b43a881c51402536452581a123451d463a88c7915fa266c50d8af115f62bcc57b840f0cd60304a684751a9b22682117c5a90ade16bc18486430c1a128c253848b01b207f40ff81f303f217a42f385e1045d170e3a885c2845f0c94321855b06120c142ea822f133e492ca248067270d26264d0803b007226224cfc32514721724528899f038a3fac57a8afb15fe2b4457981a10cd613cc9c5499f96ee28044d28179133e26824d2d13d1cf610c4899499f933e26940c68a949403320c6008433193d267e4d2818d142a2a3c01b899e934b2adc500803713492946a478fea8b93421484590a88b67282c55e89ad207629422b6c5c90b6616e42b645b38b9215b42d98b250b5d2d067278e57085a392250cc31b1c92399472f821b2289285e7f58e5102fa31e250aca111432285450b8a130cd613cc16b84dd07d627b2525ca8b152e2a3454a8a4b13f22a4c5a0848d0cbe1a9ca6a4cf39c2239dc10d8e4e8cbf0b5c32f4ce9a94611b2595c1571fd51dfe679877f1a312c96182864c961f2c3c68646b3809a1aca587cd27034633a24cdc067155a2c8c5958b0f15fe2c944cd816106e233f22e4d4510c0e17242b6c5230ada16a209ec3eb063602cc09e4acb8cd60b449419426958b2b1426b84dd15952b1656284d515814e2e1f58b770e8e13749c5546184de17341144f8185ba196a507d4611f01278650789e0a41f13f41c0519f8a12120a8bbc4010a151c4e1df871322ee483c1c3919ea9eb0e6c28544418ab249d4a0191b107f21102631cc63063230c47d18c65030e0da40b894f3869a21ba9edc5b527b553c60e58770a7bb16d42aa93dca83710fca0d411b83c6046aa77c061253e018a37fc5b70c461bfa4f0d29513c1279692589e5274153b61ac850aa9d70fe4203808097e7008c5f954e987a20e02a73c3450686511c9214b718802490a391c0290e452d3e5a7801716e14a460168515068a4b9c948850aa9cb15448c254e380ce15f4a70c18b28910f0e201857a807b00f41e154df8aa6460a9c3d38729be2fdc00a8cc2a9bf007400b8bc0a13712e425d909aa9bb0e4c8b7460380661a643015289808a4a22a6dc41f0e074b9c960850a8df30a7c10187030df20a32a6cca3902de3faaa6bc1e1054e0be2a6ac25d01820382a69c2e1254d5346278849102960f9419787090daa11aa358c0ab05524a6c3588116a99b0fdc28554cb894e18225cbc35d0a4e11e42dd8345067e000c54483570845171610e85c5172d532617d8305039952de2dd841f08e6142a4f2c39b0e09107626294b713ca5324191833d083953261cd8705148952de1cd851f084645fc92143a5a4b60e9433a9311065652d6250850aa94b07ec04d54a38e7e1e9aa09c109156a04329dec305061208a2971c02d06854b3ea098420a5974b9c285528f85e2050253bc4f314ed47ee06481449f2707f4132830e8d6b02b4270928f022d046e08d804d0d6917662ec878924491c5e12d816104950f361f283cc83031c5c01c852d030119c627d80710b1a4ef21f3c3e70ce13e0627382b102313dfe16a84f902653d0e01b825d092e038a684d4af23f6377a66ec2ef0cc9335e66b8d0919b929e62bb92e30af524869678a792595214e18b83110892214c7bf8f810862239410e8f6c90a7214c18883170892248421988e5043a3cca6fcc2df254d24867a1885386220c5c224885312423e4c2178dff11c9248610f843311c9214e1888317089237e47bf8f81043e10c4472482f802200340838317062a3ce44908853105e03cc88acf45222a3cc25b9c3f3092e00dc13080ab16e5527602780ab176d462696591891a450bde348867f0d421d3417b80e2a93709cc187547b815602b447243ed8cd6161c1f689eca89f052427392650e194f4e249831b0ea54d8629b91de96ff0b145bf436586ca29129acc5cb0c194cae2fb850aa12b17f42854f3f859e04c266dc56f0b592b7e2e58608941f2d0450780ad15bd2d0605b80ab142d29ce66d8f3e94db2d045398a6b09aa29b2539c4d709ba29ca5a0c4e109ca136c5a04dc1817a09740714d39881e13a43a5475589f21a4a38cd2c50e321d5255ac2e30289296669c8db1085e10cc6dc8a591b8129f625582750c1129de2eb865a93d727ac53b8a0b018627fa53bc0bd017e2ad24f5ca7d13d6030453b43cd89e20f32813c5e3247d)) (q (ReplayFast.packedGroup 6 0x15bc5c681fd295114ce0a58251293e14cc44888b911a2242415381d905b60984059866b25a514ce2b680b311e222d42eb81611e0e3c842998f0e8adb52bc6f1453584a224fc49888d911ea1fe449a80b30182175c6f7452f84a2147c005851b0a2a16a42b786430702132c2978939125a24c447a892f0ff224d41b8840f01823c42297c00b0a3616a42b78381000a14541a28a450a5e200440288070ffa1ffc1b8831b065e43f2297c251000a14541a290f30c92190c2d782ff03fa530a033c56d00ce16ba129c3e50cd613dc297422581b241841aa834f1fe1039624a80e481b330d47f281791f4d019e2d9875301b21bcc2e6827505fe075c182830903f207cc0ff929d0c16181c24585bf0bce19a403385350d66097c1128a1f14262904521898b148e0b6c15384f30cd648cc38b8a3d07de13742834225844a177450d422584a608944c089b484a7097c59f8b0315d62cf433582db2616535c59686a504a6038a4c0c0e50d4208945768aef09e619ac962871715d1089612f82a702ae0892359c6690bce2c5c5138b19138e2c6c27980350cd604940248717162a0fbc26e938c8a6b16fc29a8a1b0d66299451346b384be1774509898b13c6055c05b84e10d65177612f8035016627644df89b50cd60b6c153815723c514d62df85351316271c2ee89b48a6b14d43a38b17144e298413182ad009a1d823a3c15717de1d1c53480b313c51d1e05b8b6e8a6b284c56d8aef15a6278452b866b05b60aa4968406781b20bfc184860b0cd2181c2df848b0ea609d40ff85cd03f24a742d986f30a6a00e43a389810b5215bc321806712fe26344f08986931b01440ab804d188a3104623865514e1261e5ff90ef17dd260638b85b301b209d42e686f30ea60c2494e81f903fe182c24586070b7e14d418289a3007253844bf47478b66036413a85cd0de61d4c184929d03f207fc305848b0c0e16fc29a803907e60bfc33485e7060a075c3a38a4513021c5c58e8a29163e2c8c131866b09e6268c04886910cfe1a843a694491a3e135454181011641261692f8c7e930300e40ff81f9130225fc38b8066930301244c0856f076d260656e804d14c51d1e01c81f903fe0e1c3a3806712fe01440278a5292ff2ee45e3817117751d1e182812503fe07e4a248387031514d617f866903f207fc2f381f3060a075c29a803b0e8e17744e789cb139a19ac279897f015a265c09280490e2e0c944e483eb063614bc61a81a318c125fe33587270e2e27223a3c9b9136226ec4de80b30cd613cc3938717136d1c9e1f584dd27a51a8e33582db16f1177613182a702ae08944e193f301562664a248c31031a274c5ad80ff13ba26742ee89da844b02cc11280e48a6b07fc0f981f903ae0bfc4c98985132226044c1825f054e16a4334856f132a263433584f305b60fac26e85348bcf05340a589851302055c5cf8b4902f22e2a2d9c7530e52036437985cd04ea1a8c2d7830903fe4a7430385b3029a052c4bf45b38b7e07fc0fc830503ae0bfc3b489870b660e1c1f585e90b52156c33485e70e4e2ab4545866b09e6014429747278d3a1c9a2f3c97f0bce13cc4d7469d80a21a72393c4dd07d62a5c4fc866b09e602cc9e9469d89ba0fac61d8747141a1c9c33584f30e6917a654a8a0b155617a44d645b383ae0c140fc81ff130e1da434e8a9514162aac4d68261187616cc4d1c04902491a760ff81f303f20c140eb82ff0ed216a42b78aa71536281454889a90cd2098405982a707e600dc61d8ac70ece1a742ee8049149a2b149768a7a895f19ac25749879412261c38b8ac0930f26ac5548a93070e01445b98a4f29c204923b4c493092e28223a9c0d928a24d82394c1fd0b5d1a8e3518ab90e2f15bc2d446a381b21bcc55d85cd09ba1a8c2d746f38b96373a2e6c26f0b9a181a13ac4ab04ea182a353c27303091a8e17f81d7061207e40f981ff03fa4a74305936115322a3c55e848b09562a944d38a0304c20a9c0a683ef0d3a19a455f469d8cd60b6c279853481b316bc06c8b250bc317cc285452f89ba124c3a687290e8d08be117852f14361a8c2f0869d14811a8e5738b2d161a055c830469d8bc22cfc59e930b16051786830936318a6058456b815715f114be2f0869d0d4600d4297906126c6314c63f816106362b540ab8af48a5f00d424a852f15e62b4c58280b3054e19ac16b92d08a5f098c16981612612312c6298c4d018214bc3b491ec8d47098c0a586a3136a26fc4e389d913ae0a9c16980c1287a1bd438b46a3807641849b18c5318fe058418d89c08d3b1a744d989c513a2055c01d90608d3b125401a869d16122b8c5808b3101660a9c16d866b25a11a76830936318fe0c6c585815715c917862f08a1d144a28c44c38a11146a28bc51b82db04be13741f5814d054e12345a345e18bc226044c28983131626340ab816106363e9a2f0c25b029a17845138a1f1486291c5098a3d05a6123433582a709ba0fbc29a45e1807241849b18c5318fe058418d8a20845f08bc2f089f9141a27fc4fe8a0b140a280c4bf82a70cd60b5c12c848d09ba0fac0a685348bc312542f385e1151a2ac45518aaf0bd3014461d45e7892a052c4d189a9135e269c05984dd07d60c6c33587528bc3097424a814b0bce0fcc2f080c1159e2a545618aab0cd60b5c15385348bcf097424a814b151e) (ReplayFast.packedGroup 6 0x3c142178f1a8bf717ec6f484331dfd1a760be8e508cbf3adc753821d1bb917ee218842d1bc9035606a80d7014a050a2f4c5d70cbd15c62b88ae105422c4a2b8c2af05560a9456c451d87e61cd21e4c32f07ca0f2228cc32f1d55144e22f8de888730fcc1344317829a05244cc42738b8202dc362426989e61c5a09ec13d04d2137c2708a6e84d304f453584e7168504f626e84e309ca29d2008c3eb07de2752006c077249d001e008813d0a1612ac25386f3057e128c003831506221bc42b8800d00c614648cc87530d4e09cc13485f30a26156c7a44273862e0c4434e82730e4e16fc43288751fd6086450c426984d2181c2df872710ca1ee43f1881104c210e2289c4a7094612ac006806323321a9c3a98519093a122c15c83170622147428985f30bf619345bb86210bde0b7c187872703ae219443a85e910b91a7639388650f7221a43f1881104b210e601b84388bd31ee434e85e88e4f0c4418982250e4e4d8c63f4727807200ec3d84519801a018c188831323321464353c8db113621c43e48747006a1fea340c14d0d0116c62e584428a33146435382248ae307e42b885b08d4f1464353815711ca0c6c46f46a7914a0c6c44f451990f60c6c43a432182fa4d8a139c3110626531a003c0070a15094e0bc8c30827b07fca12401183fa1a9a003c6f3093a128c25584a704a609cc28c813d12661fec48680b30e4e1fec49b80070022035c3d288f6827b146413982530de612ac251849d062e0c4418a87290e4e0c843e885b10ade15c4321879f09961f145a681570fce22a444f813d11591f4619080070022035c0fc81f30f3e1f140ab88930fce222c45480c1016605846ef47c58022001c06b887f10da1f8c43480b30f4b0304a58432186220c4c112906106421f8a3cfc31106262294324887a8e4f1c9c379451984e6094c39486f309560afc3f784a711b61274188831310ca00ec83085190e4f12740038011281e094228cc7ef10ca00ec474800700220c4418980d711a603049b18c1684e7094c15f86f30022129c25584a3093a0c5c00383110c0e3d2413982690ade035c28c88db11d223943f788df11a6219418d80c129b2304228cc311062631e428c90c106421fcc10187f68a330c5c1888933142e21c2190c3110626430401d886d040621a2129c2bf0de6004425384ab094612740038311001a14642f985fb1e9215bc12985e501ae1c9c19088db11d223943f788df1036234ca3d831b01823792393c5710ade4664a71934928490c86008800701ae094c964800d1e9215c42b7831706220c5403283210c9a1ca4330861f061e04349498c7903e62e8403f875329b21e944cd4321862e0c5417d864709960c82129c00d1e9215c42b78011062e0c4418a82530c9a132c1628065021a14bc39392930ea63fac2e481a103363474410890d0fee235c5b987c48ea720ac4998803128a239443d87d100765272190c00d0022043418b831106260504417875314920c843cf85c926ee257c83a846120f10c8618b8311062a31cc9f287eb1bca0c8467947eb8432087c77c479f86221e7c10c821f004a431a3cfc31706220c4c72e946919e60a64230891c8ea7214c385c01f1971094e18b83150a3a146431984cd01e2144c956848b0626191ca0c872907ae15c40038727001a156c18b83110b5e07fc9a493130106466405d870b04a61d4c2e4895f1056200c4a288e509ca1ac23a9c2a1000e004400687eb031a218440b88b7118a097c35a4727862e0c44452888f10ba536463c470b8e162d3a129c897121a2444494891512321f1402882528e2f19ac4f646f380ce0afe15f94608de315bc1d746b392621924451467191e2238441e8223116917fea608157107222cc450822385b219c2033c067006214bc87980050a2a088c2ff850b093a128c25584a70fda1f943f08345148a19243fc45ff8a1600c429790f3001e001424e84a3094e1a8c43188790bfe02cc2f9940f16b6094443594bd2962219a351c005094e128c522849d0a2a0d1411789311146238c324c157044908be00284a70946291424e8515068a003c28f841f006208bc303940f04a2192401d94ba8c9309444c38e230c8202cc34288d0845f037400284a709462914007851f093a107c2f285f301ae285c3028a390c82234411e8e228447019c018852f0a3e003c0028515044608bc2ee850b0946129c2f9841f068a29142ff860518f2238c46c8feb26c631fc3cf8c948c0b291401d94d9126117fe522800f0a3e107c879885b10c621e44378feb0b9202cc0d18a191cc215bc43945e78d3e261a2eec49d0a15173605580ad11c516ce06e85ff0c0908be11785338956142a117c067006214bc3f687e10b5e07fc117860d18f2129c151452f83fa0612117c5e1044743cc018851f001e001413a86f3253a182c3039361285a122ca0785bf04a214bc1dc92a50a6a088c40287f1101a1f943f484f30bae07640028515068a291487985950b5e16a40ff81fd0ade08ba111c251000a14541a28a4521e6052c11188ff1146257447189671186030415385d703b2527c3b681c51dcd088e0a58251000a14541a290f30a6625bc453890111ce231c153825d016607643518d090de2088a299c14b04a243cc2ca85330182224445c88d112120a9c0ec82db04c202cc33584f305f21c9c35288f901ca))) (q (q (ReplayFast.packedGroup 6 0x1754007860f07ae142c9558379094617cc19388ad0cd63e043d181e103b61ee42e494d91472071450047b9922e509c47145b5810e001400588d30b6a01fc1fe85e1010e001400588d30a2a16a42da807f07fa05ac007865111b613f41eb850b0a7e4aac3dc84ab0946034c2fd8641126200ec40048db87fa235e995800691a7021c462c515000a22de27e83448e13259c2e584468b6b14542d480870b6a05aca4b8147057e00c42ea800b0a36183c1ef870907060f74311920f0a120ff429f860d26b222b433582dd1f0200443d587a30d86078496385870fad22b6193894f127e259c452c31b11251c26a4b8147010e14542d482bf0a3e17bc2ea800f0016146c30783790c660b7c14a80f102121a0c47888cf12ee097c16c866f025e1b0ca6b88b30ce315d402e81b48b6b001428a83fb000e14dc0f4c34507b9021e28a85a9057e00c428f85ef0baa003c002800b0a36183c01985b50c660e1415c82df052a093407880bb01a612ac28588a5010a021c3388147292e1a0c4ad88cf1b4e0b64038812f0d761b0c0f4888704be1c2487988b30bfe2d7ca6b470984be256c467807105b2200c38482131af107a616f830f03ae37e47c988b310060a9c5b481e91af1021e0058005010a146c28a82df049a02ec1878385006621444278859109620f4274883b010e369c16d858d106e37e47c981fb107221543da82a7029a01bc7c4820d1af12296002800b165e02040e84087909621641f081d7000a002c042883b05b6163432d87a90cfe1de404387b500de023c6bc86c982de362a043c1ff010e1b2442a45b58a2a00142d482bf0a3e17bc2ea800f0016183c31185b505920bfc1738085114a210c4278859109620f441d84f30cb616343d48779115220dc0ed8acb169e2d9c0e18ba6915300c40c2852b0a724c0c42a48a58062060ca4b8147057e2294493895b11e2221c46781db00e222a4a1386bb1e7e03c40799449106922a65af8b6316c22da40ab9156914b051c3358f810f561e8c36188a903c201c42c688ad1af2362c6d688d510d6084c0b681e9841a48da0f0c8b510be22940f481e1119643cc44448ad80e2163479f8d9f050636b2454c91311c221dc46081db284d229645d942710bd1c264ad814712ee526435d813300d201c40e888ce8b6b145428f85b50bdd0e56081839488df123c19783e508de1c2244fc849129e1a0ea4b82dd0d0515fe44f889711c623bc40c88d90afe223244fd4011136161c457489b8ac2158c4ba48979d024042447c51b0afa259c4a788b3106a23c44bc80b70ac63982324c883127622bc32488ec90074bd4933858d0b1225da38bc005001e034c0188b548447375465983971b6d021e04383fd080e19f4422893f044622f22dac031049a001400784388b531454002800f0a3e17bc018851b0c560b7c1268439a52a034a1f7c88712ce22cc59588f08793124c247895c856b4fec15a8103210e06bca354395856e0a521c5c4e309ca20ca13ac9431092200c4a740118baa09d4118832b001e16d420f87f30c1e1c5c2f2801084d351f407b80f310a100460028515068a0fbc1ca843912ba21344a1801112ce123c27a8f8104d20c043d485a907f60e2c39683c912a110e618d8493085221244a387cb129e051c21c4395a2660d3488c426987d60c6c4ae87cf109a258c4b3848f029a13d47c082690f520e543bc92cc8e2f442c8848fe9246240fa1f7c92b12621f1c4228935127e13740a683ef09ea123438b4275800a003c06d82750be6142c44b8031001e001406d852f07f64c6444748978656102c417925f190520be0c39319054627c43f0457f80a615fa13ac18704ea20ba449c225112605f40b7903c912721d463f482f800a003c06d832b105e21bc43988790f6e27ac3f0831b006e3042417c00f000a036c417488f800a003c06d94b30b663c34415488b8cba1d5c279884e90ff16bc284860a90f70bbc170862a90eb4d8c830487185c604140a1486d85a60b5c58348698b1201bc69e486582c216246c5485d85be093a429c2f1010920be151882b17d63c343f8482b85461902410d3dd0c8615542da862b27b61f4413784c9052629140d687fa9037040c3634817948a4e1a408c07102651b165eb8c57078e31321b6c9870d8a0db2406c831295a208c40a88270b1214b488e480389260c02061c127089a3c3406187f08ff714241d847f783f216ba28ec14d091e14723f9d3db04de4b943e847ef8aaa190c2da81f905260c3c31586610fce14242d0860a8fcf42542d74367894e0d9a3f1c463048e2402085c10b131e25f403889828fa31f449ed86430aaa16d431582b327c51f468ed85550c8615e4200850b0bfa17cc9f385ae8bd3175c67485e88f9307941f8859e81b300ec06c8c7f02e2312a19fc52908f20cfa3cac7951e951f1665381a71aed1ee61d0867509420caa30ec5490c391ec63bf821d043632ea392c5e50e491e9623c83cf0a52142c27e84a3068a000ca5b41d5869207523cfc5bb08451d4e13687848e8f482c76046d38a5a1b4a28bc4a306c90dfe0f782e7039d011e2628047166e0dfc28b83cf08424904211473589462a222c8c3c724d6072c36592210b211ca61ae94e68e4f190c19391db287e15da379c081249a020a362c16f02fa38aa353d003043a3f4a289cde70a2637ba2fdc5fb1bda) (ReplayFast.packedGroup 6 0x18ac319891b05f60bfc256850b0516229c87981b3036225ac92d858707a251cc81b428b8542063414590790df646e4361881082bb094448080310c1216d42df896f001e4aac16e866b292e147c28d80bd1d4e3b54778834b084a172c2e7862b0c5225b44738277095a13242088e910e621aa48ae801f0046057407d91c50ec90d2e75f800f25563bc476a8ea7028e25743f984951dea068c2a388a723821d8c2b281b522c219e41a49403066e47c477583e508521a4a14dc34b04a2240425184ab094e25744028935148a02f4775829b069a3be42fe8ef28697003c00285a884ab25bc0438011001e001412a834b0b5312ac069434b89160b7433581470a3e003c1288901094612ac253841f12ba201449a8a45017a3bac7778ed51de20c6c214834b0aa645bc3aa8a0684ab16a40e882548b6b430c40242558b5225bc1808087292e004430788c70b6a0b746c88d7d038a1d5c3d586c3026602ec12382548b6b021c2d488c7065a01c41ef89528b530c04008850b12de001400594eb126a13741dc808108061024193894712d60c742c290c489bb001400594eb126a254c19b83f707fa1c54193894700fe1b4418e81bb248e3bac92c902a88af001428a8456860300441804457868a12a41f6430185ae0b6670d801718890b5e00c8023180904261068213095d021e008860f109e2164043884d0212094441f82d70bae29dc3d386a106020b6422b87df1e1a124412e94d501c63b4475c816f043220dc41e826b2811115e0088859010e2134084830105b2213c3078251107e0b5c53b87ad0bae19ac3a9883d08ae094441f8259170a3b4475c821324663b9c0de819b02da20ec41c883704e2534a22bc84f04a220fc2eb823d1f6e10e610c8d0885b309dc427860f04a220fc16b8a770f56175c33584f3001e2ea477d90811e1a1f7c25283ed21b2118422b82d9229a4aac228850b1ef6438c256862307c21ab499b88568603213c307885900220424128883f05ae29dc3d685d7010e2134335851f001e0014005851b0c56210c1808f0d0fbe1d4c41e829f04b2080c5d490391fba48cc0eb816d26d220da1f6c0050a2a4b2a180c00f001600144218251107e3bec101883d0ba208aa084c087109a004428f800f000a146c06d80d304ce129442e8adf0c55021e42c884f0022147c00780050a36109420f8109010e18cc428840f05b2491412842d9909e003c00280db107e175c875905d047a3c72084c859109e004428f800f000a146c31588570062217406d883f0bae04242df85c1150a20f2084c4250a3e0424a0485d2821343ec83782511e5208f441f408790b2003c002884f0022021c2eb883f08720942043c2bf107a003c00580050c46210c008808701b620fc1018efb1e1a4c643ef40878c1e216442784f3001e002c002862310860b4432d87a90ef21eac15f883d00621234335801104a2093c05d924701a60bec17f883b14fa12ac32183010366212c41c88a90b1a063441b85ff1f89004628f800f000a002c28a860f0baa17bc01885a9057e021c008884f10b220f4279866b0212107c426848d05b2188c42184fd05a2291432d87a70f561a8418084ab0bee17cc06987df1fd628e498980e502de061441b4301a99a142c42483e107fa137434087b485b3123442c84f30a3e146c307863310a20ae416f829509aa103c12680f1097e02ec97887448213021c2d484a30b96533427e850b064e4ce2008c0870a2a00c428f85ef0baa148400780050c1e0044173824d0176034c25582d902120c0428580b70e2e259c0e980f10d050c062ea85150a3e17bc01885a90022001400782e7049a034c25582d9021202ec28d860f0c661e7c15c829501e21a0c38442d987c2142a084c5150a3e17bc018801105ce093405d81470b52175428d860f021218cc15c8295283203c4341896f12e625dc24684d50cde34e2084c00f0a3e109420f8515000a17bc018801105ce093406984ab0176525c0a380870b5217543078623299a142c1fd80b7099a03c4341889f12de249c4bb84dd091a0b3c3379270816f0f440e84011a92e021c28a85a9057e00c428f85ef0baa003c002800b0c1e004417d829d058a0ae412680bb01a612ac27e850b299a0d141f083fd00fe0f7c95589e90602249c478883512ce0b3c07984e1016e4b52008d4970b521454018851f0bde1754007800b0c1e00441f6862305be0a54126830f01e2042405d81d70d06233c44382d91f2607ec09789770fb61b0403583f50cfe0234024919887db004428a85a9010e525c01885d50a3e003c002800b0a3618cc27e83450b6a142ca6683fb07fa0c9c03f83df255616c41f681870be21944073857a86031a0c180891701e620a2180c7b906020f2624683c912691ee627084dd10490fb6a4b814710d6221c43e885f10de21e44418873059e123c26e83ec8b6b001428a84fd068a00c428f85ef001e146c284848b095617dc25185f307ae034c003841f148a19441bc93130ab615ec0c281b1110e21bc43c8873009219ac9c54011810e16a400883fb11ad00460028515010e147c2f780310b6a02ec12682df09fa0d14164931302d616a4a4b8147057e1754307853f0f7214241fb83fd0c1a4d641938643002222b40d9866b1f0219243d1858703c11ee600285150a36147c31984fd068a05aca4b8147057e)) (q (ReplayFast.packedGroup 6 0x246c480820311ce003c005812d02da3a3a096c0871236147c08480310022198412689010406239c15f851b0c620954007800b025a47f40838e9d038a416c463412d895a3a347618ecd229a13242a68ec71d8a105c1df81a4821300c4043891b001e002c1288901021204b410188e7025e0a0c0ae816da3fa041a097cfa3047e3b9a096c087002204bc30f8109123625b4152866d04aa12b412889010062213c16781470a363bec76a8ea71d7e3bb411c812d01e203cc416820b03c21aec91b81d7033605b4453887d0d8e0b040d981850a7215da105c1c3256e231a0f0cefb04a22404427851f001e35247bf91b909ba142ca158ef0825b12b4167860f1d220a3426486fb1dde1b0c2a9877b02590426128810881eb02f407a412f84a2240448d884f001e002c4b4810f025e078407c93b883c30944480891b109e003c0058969021e04bc07c815d9d1a08fc74f412f9236213c007800b12d2043c07c8f7b1d22091c7a34087810e00440ae81099e1a03d698c8804810f213c00882e50c4e25a407a84ef0c4225b426c860f010e3b54752812f0b7e0422097c96d025e0574480412f9dca3a9476a8fa305aa08fc0978ee71dc61af42f887991dbe18ec0b8859714661d3c2984087909e0044172862712d203d4310896d02ba078448085bf010e082a07ac0f101ea0a5415b882c84170b5427784d90c1e04bc35e86bf0f321d0c37a863d0c76130417a80b904910786008884f02ba240404381e10456239a0f0cea703b31fac6f1415d8bca0942043c2d50c4e25a4310896d09b2003c28f842305ca051c30780870466057411588e70556076410d85c11d5e3ad496d841283b319b431e8f230f42071491988c703ae073a0aec4ef12da136413b85bf02ba239c159829501e204bc10386bd0dce1e648ae863d0c760abc8e2415d8b7e25b43368147055618f401887970f421aec919813303ae06f4034830f2992231a043c00f0a3e189c211862104ee3a8c76380311d9a15340ae8087041649242e9415d9d463b3c54283e28213086c47380311509021e10386eb0dce46ac8ae8413244e10943f98eca8023147c007851b00220c040ae8109010e0944480823f048200c40ec88e7057e18ac3148277150a12b42e7841f1d8e467410341d984a22404120823f0871021e0f08087021225bc16e830102ba525c008800f000a183c7d1823f1202094405d80d304ce2174127891b05f60764473829f051e03c407991ef105907661338a2b049d0426180815d010e525c008851f001e001428d860f07da0d2c12880bb248e034c133885d049e18ac16482fb05fe115c2148a7d057e190c0d984bd0ba2042445d88b5053e0a3c07880f323de2052084c0bb0212235444682a1051e03c407991ef1031042605d8fa30212084c44a828f01e203cc8f78812821308343358147054e0764084923703964ed22e8cfbd08be3f0225ec0bb292e249c45988f1054e0a3c07880f323de20d2147c12f1efa0a3a214c011069610a41284411804e3cc21a5c15d06020fb47d1823f010e004428f800f000a146c06d80310822128c3048adf0b9e18ac4688255086e0d2c8a69431268a030c3f8881d0156378221bc45f08c63b62208c51f001e107c1a5845f08c6095476c434b86963b721f6c15d0602021ca4b80110a3e003c0f082510822174416e85d70bfe0fb42df86810c46190c2e58423120623fc246840f09aa12f439b843701664c643f844bd8c1e1e8c3a0865d097a12fc86f80b920ad1a0612885d10bae17fc10583ed0b7e00c428f851b0c1e18a42e989070946430c95480c30fe220740c49379253517fe2eb8031281223422e8c2510062147c0078909047e090421c88f1150a173c20f8255293d10e621c8ea2882300440f0825102ba147c28d862b057e10444848927040623c2208c3010022078428d851f04aa18ac15f8087001e175c1f685cb083e4c6412888ff11a2030c3f880b30a250fb601882510a3e003c53e86092996030c2518a45083e17ec47f41e182ba021ca4b80110a3e003c002851b0c1e02ec92380db01a6099c42e824f0c560b2417d82ff07da190c0d984110ba20afc0f088d48ba310440a3820b03c222ec44a81d9054e1744257825f030621aa2e8c8bb28f2161c4898389124507863358147050604bc35d86c30f5619742e8818303c117460c6858d0b0e22841c488ae8823249c467818d11650fb6008800f000a29f4069429b8536086410d8e6c85374ecc706415d8602021ca4b81470022003c002815d05360fb492380db01a608c4133885d049e0bec17f84108853147c002800f085116d61d383268b533eec0118e34885350ec20f44118a36147c315845f001e183c2558a7d057e2b7c321841f21ce06cc83c8fd32062068c2a388b3112a222444681c5037a2b2c90f43ed88d20f9675380231bc50a6e0ae80870022001428a829b07ca0d1427e803287cb0944776834ba632030a14dc0110a3e003c002851b248e036c069826710ba093c31582fb05fe115c83a8fcf069629f432190d30366068c444415d86020044007800502ba0a6c92380d3118e115c1a5d075205a071486a429b84a2240412a828b9dda091c8164255800a14541a284a707d90576043896f05ba0c04a4b80110a3e003c002851b0c1e0954955829b02ba02ec92380db01a6231c133885d049e) (q (ReplayFast.packedGroup 6 0x4b9c04b8095030606d42d946238022001428a92e705e217fc31d86228a3b2264278851c8c7b204ca568d0a8c77146c0e781d128ce07bc01e85790b65188e018801105e20014284800b01ab020c06a931a8c0325b4458846b127917fe289801105e20014284800b07f610242978083263600c42f280d581de03522d2c51f0a36145444c892d10464a6449e44c1801610241fd80050106100420283270a360e0428a92e70a3e4d240fc85a503fa169c25e85b30ba22264496892f098222f22e8c039112608949b1897f18c626946438c9718a6323c0d48397286516ce43e885b10ee11ac437453190f22214407827310c514be0f981ce8a33020c98d4513a7be004227fc0510ac24c3a271c0ff0c611376457855d11611306028806f19ca32c225ec7d30f761f343e3846b865e342a234c00f000a035c3e987c10f6e1ebc060820a88b31ecc50787d8879723e44a5890f0796237222bc925121e207c94c889488a323bc46e888d2532206221cc8fb12ae244c47083cb8cde0a9616586f883c307ac0b0825b00721b4a0c2c67f0e5a1de404683cb07264b32085c23b241103ee0b79188810f062427386b68023021c07d81850022094421c9452802300c40c28515000a07849738087002219842f2845108b2042c22b82a5069707bc0e742a587fa0fe41fb83e1001e0014005851b0c1e10a41ef92e12742187c3138577054a215442488571086157477a8e9b05063b82152c4bd06960a9423488ba854b13d40a3933500d622f445f88cd091e0a94235434b92460d2c46544bd89ea051c3e587c70fb21f0c24782a50fae11ae271866f0aba499431f4457842610a422b884b1182118c3e6846980d6119e6a38d45038a354a22bc2130852115c22a846383f6060a22ac455107601bc3da44578016146c6a68d451aa60cbc1df8a151a9e22f41ff838088ab01c403687bc821706140f080870a2a001497380110bca114433084590a2a4c64085840708060ff429f8327041621bc28c887682170014005851b08aa53ac1fc83ff03a20e0423184670216115c01a90b30f9a16243eb44579816304c22b8c14821744ec0858d4488cf3b3475a816f1831118e0e888370f6e220c43b885f0b1201b46a944558a2a14fc41587e10f6e21bc22a803707ee305c60983270ea11166005851b07f61004204840504260e0498c843708aa0a8c6058c13182a306422bc3bf24d911562d987e0886f00c421b4451802217940c2808708734c6406144378a7214ba214c005001601fc1fe8084830b0014008800f03090fb602883e3807225fa180c58900de372217ac80d101d0a2e284800b0a361ce422240fb8022003c00285d501f6036ca4980d281f7175428a800503c24b9c1f080870022147c007825105ea10348a692ab08a2107c256861f0c4e03ec061846908ce116418083e305163dbc41f88f301e620721f1c60f048220fc48388f30cda2074079944f1eba02e47c34301a3de0c0c3c240fb8baa0f84307830107c63e8c7618ec51d1a2e0475f845508ca154c05c850d05061aac492944f01f50f8e11f8ed51d4e3bbc05c8ef507c60e9c0138eea87c73b5428d857d0332455c77b43618a360fdc1fd857686030944002800b107e23cc18088fb256e0ff445c87c100fe0d2e0359334860320fc1678301266a01c41b04301907e13d4002800b00d253ac09988f50d7e123c197873f08d50bd62ea82510a2a00140f092e7010e0044005851b051e0a3441f82f50602117c21b834b11f60f8c04080850806102404a8a791a1606d444843e39a9a070c1b0c06d11721f0417781cd83e207321a5c251000a002c95b83fd117201fc0e18d4c86030a3c128800500163b74785830111ea0cbc47d92b707fa22e403f81c31aa10c0641f8005001653ac20383f90602354217ac83f0a2a00140f092e7010e002c3f1846921263fbc01390ff05ea0c9ca75840707f236e4180c7c100da23ea17ac39b074e443c05c911683c314cc0f042ab869e21ba147d49f051e4134230905c851f118c2349046851b08fc123860084cf0d141b092ca84933c7411f8ef084270014005824883c30784109932b010e030c007800501b608e42854249839e07440f880808473147c00780050a2a129c25183650bfa0d1420f8513045617ec47187eb0cbd084e04381e10186003c00280db0a3e084c28585f30946129c20f8a450bf6061c1058878842700c4061800f000a036c28f851523be50b430583450946527c52281870416084c43790c1181d084e0c3820b10ce1f84437862d047e2a1c1a78f0684171904109820a8187030c78687de83c300c40f0421382de13fa106c83b017e1fa2105c6411d4605e475841e180220bac0be41a5948a172449888e310f208949bb89f4810f00440078005010e061606d82eb01a6099c0bec5e5049d05b64d08c3102f23f0a096c12d02f205f46b4412f83860724831412d9aea05bc6c34109821204b46be41098386072481b40f5825e3e8a043c84f002200c40848661049a240407a8086825f41f46c8412d838a36b2043c03100220424330824d1202213c043891b059e04b476a8ea71d7e3bdc0e288c7039e519c0f781f103e6229c43e87d312d6068c0cf825b02e22972096c10900620044330824d1202021c48d884f0406239c09680f323fa20b2096c10900620044330824d010e) (ReplayFast.packedGroup 6 0x19bc07281f703c210e46d3867103120f240a683cb12f60dc418088c7091a230a1e4c7c104061f0a0c4c8e70f7e2374471848d029a25ea072c515000a4b9c28985ff0116188428f82bf0a36002c30f92e1012e0e2c1ef8011257a03c417881d100620b1418781d7001e108c30780e503f6521c0f084390312156c32885f107921efca0388b500de36ea0c4c60f0bfe022c31085150a3e0afc018801105e20b1418781d70a36002c30f92e1000a4b9c04b83df257a03c4007842303a24ae407281fb08720784a43838b0a120f840c4852b0c1a1f441e488e7280e238c207911688731f340a68438879329140e8800f1b4e114c10189010f8223d445c83c911fd114e522800f0f86246c45d890b122e0f26037832f14b10e2e1ef8957120a248c47682031b4d0626337859f0eee1de43a0838b0312238a1c5c4d507920e2c0a6850117661f4a1c5c43909d61d320c4c7cf122e23fc0a6870681cb00c417882c5061e080404c8124812f145428f851300620044178808b058a0c3c0eb800f0c3e108c15f86210bfe001497383e10016183c0348097289203c409a81e1024a4c64024838b0ca217c40c483f707fe01741d4808303de11a4324814d011a1a4433f86a107da0db41518e2308a6501c35980e5043208943fc4453991632242cb8c868313025c03481d70a2a001497383e10016018c195946703ea0da40418469105e053404783cb0d1a19fc34b874107da082c0c48e2313ee13a426b84bf08c2114c5a9850687db220c433886b10c619bc383438b8a360eac0d794e283c300c428485cb26b216c4328944706c60e9c20541898656251c49a88a512b9044e1a7816f2091022e00882f10116035495e81130312025408f418980160624031811e8313001400583f701060526a1081ce8227004494f80d58a3e146c08084e28117145428980310bfe175400882f1000a4b9c284800f0016183c045816b01aa06240899467036a0124030840707fa025429f880d263618340a480bb0b7e07844b68975129a256449e866f071611ba089c60f002217fc28a808b031203540b5800b00ca044c1fc83fd0a7e0fb41f1909f08b3014c3e543e382d6145429f844f08ae2ce41f187ca88af226c26e444f9a0233bc0b78bc887db002c03287b3102620941f688228227183c00885ff0a2a022c0c4800b00ca035400292e70a360e0408984070c46113c3d98813104e20cc6858051055e2c3c1e08682889f146c00583810c46019402986410a36002c1c0862300a60194227856302b233ba227c51b00160e0431180650c1e1eec45788a108ae15743138d2706e222aa029d09f00a61eea089c60f001e004428a80310bfe022c0c4800525ce035400580650c0218f4284816b0a7e18342df81e1064e0bc41b680ef02262e842d2914d112627a4a2b831b28b107861788509141e03c40778ba0831303540b580310a2a0014973850907c2002c1fb83ff080614fc30685bf03c24c8c02f84bd0c7a180433684e703121e743cc867f089e013404880ef0545113e453851d1141078628a816b0a7e0bc4002800b28ce06d4041880d00924af40788a0f08b225d44ac893d120e23342c481e081ab00c417880050a12002c28d80d4811700c42ff801105e21424002800b0a36022c06ac3610aee15e4201946701a9022e005808b0c4e145401885ff00220bc400292e70a12183c22783f707fe100c31d80d488df13c42374601836a18044ac444f801e147c21180310a2a001497383e1001651ac03286a90cc21f2c4a58947129a20944a492dd0cde157c84f84e91a1634a4227944e8cc300c400580650d52146c970800f0a3e108c28a800525ce198435683df00d201f435b88131066078c44d8051055e521235bd09f0d6e22bc45881eb0aba0ac4a4246b783c6226c1568d2b1a1e3404a4281c511991ab6018800b00ca1aa428d92e10816521c43b880f10b622041b8909f161d1aa628a800525ce101c1fe863f294a16ca330c7d70fb21ecc3ea87bb0aba014c5879299096e34a2045c5150bfe0044178800525ce002c28d860f0116101c1fc83ff241e15dc030862308ae1edc1a5866088af146c2bb81b508ae204c4138d0b1136014422844578a3615dc0da909f08ae190645889591a16226c22844578a3615dc0da845700d2074495e80f12532228403788888c47146c2bb800b00c206d43e5894b1282253441292dd0abe427c6858451961e0efc695408b8a3e146c31885ff0a2a001497380110016183c31183f707fa0d8403081b50c8201a403e845101161f2c4a5894d121e209445f92dd0abe427c0c68d0e8117002c03081b50cc21aa4409808b1066014434146a9836a427c22b88b1124a226ca2f8a7288af06d484f838b05621a0c457889508ae1574a2f468383c6226ca424661836a1f5c3de87d90f861ecc3dd818d0aba4dd2228c0110c46145400292e70a26147c28d86310c8201f41b0800b07fa0fdc03081b50bfe183c07881350b4a11443304457915e204c84f927a88a3183c0058061036a115c01881872632060c2f881d7277a114444b8c7928021a0444d818d169e0f2a340c7bb006e1f92330c3fd07ee145429f882f02fd190695e84c907bd188e28980310bfe1754008851b0c46100c2bb863f263602ec231888310fa21cc43b886f101e19bc278838b029211ba31fc515000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe04045851525ce00440c184c1097e43cc03184470a0216cc34f8053089e2ef45e28bc117862eec5dc8bcb03460e34a1944c1829211ac202838b0306054420083270a36002c1fd838101161424290851f001e130431586290526112c0e944c1800a10242028401064e0fec28a92e7001643cc3288bcf00c60a7416284470b66014c31e82630d3e1d8499c8c7911c512fe0a4840907f6022c0f0801088d707cc26041518022022c0a483fb081205440f0c51f0a3618ac17181e082a300c40a486430b42142430641498a2a00c40a4840702a2118c29f41b78a36002c1c08327036e18f411b84470b9a39fc7389471198d111e23587fe82a3111c0458011029215741fe8803080e00c428a800525ce142428f860b0c1a17bc0a8864505d20c3c0fb809903f60ad42d94447811600440a4855d07fa200c20184070062147c28d85150c5618a42bb88710c7e0da60b583018a7e0ad64d284e31f6605e480441498022022c01885090a3e002c28d8515029214ac305860d0bde0ba412680c902a20c041b4862b0c5207841ca82b507f2018402983e3030e13543f0436986020044045850900620524295860d0a2a147c30585ef05d2093400292e726b21914223813527420f7c1b4444781160044290851f001e002c28d8143232618cca7481d286d30cac1b4840a862f331c354946e86030044045850900620524295860d02a2145428f860b0bde0ba412680c9000a4b9c00583f707fe061c0f082bf26b21914522830f060207b4338808305ea12fc2e687f90f5e1f8401c88748603291429581870016192410081d1026a4d3ca2485b30c7a0db429685cd0ff1078628f80050016146c3158629020a21c48c98083060a073a0a8c51b09ce0c049fc41498022022c0188515000a4b9c28483e10a3e002c28d860f03c20fdc1ff8151075605241808579057e190c32386090c1a17542f7853f05d20d2c18788030106075c18b86830fb61f5c22387cc8d071ab4a568683009a345a356cc8b1a4a02246df4683a80e52b402687b0862f0c5c3dd43018a3e146c2ba862b0c520b8c08293fa82a307841ff83f7070e022c0188515000a4b9c0058301073e052402f819907ce1234a33853f1006020c0a8448d8a3e146c95381f50c560b0c18741519ba6449c856911d078204bc0a843e785f64e920a4c3f701160044002800b07de0524041905e8293004404583ef05da0522180c1e107fe0fdc008808b0062145400292e70a12147c0da84bd06020f9c176834b0a7e16cc305860d0bde1404126863d0192013415188b3115e22842c28c9887cf004428a800525ce022c0f083f707fe0c040da84bd0016020c18b804d0c7a0fbc09182fb02850c5e40188b3114e22bc4508899111213cc0f594b900de0f9a180c1b506020d2c4018d250d521232180c1b50a2a14fc2d98ced178e05bc67f41e18022022c01885090a3e145430781e10bde182c30484e7062e06d4280805306021a0c354ccf11a22068c69546838a2a001497381b500a60c04685851f0bde0f84311880307f219ec341897712d61f5c49d894b120a21b4418866b09e605342478a7709ca27ba341c561129e161c45f467b9a5e34046878d15047e3ab2311c00b0a36074432c806907022c3c1df87cd12ae25042b086f68603145428f85ef1166229c45788910bae34cc31185850cb22282029c30100a62272330c0e5197d140628f851b07de048c32282b70c550c5e002800b0a2a018c03082c107de06cc17f81f503da050c29f83f901050786018808b0a1200440058515062e07841fc80e70a7e183427381b500c20b041f791ee89cf146c8ba41e18022022c174831728ce0014005851b0106050c8a683ef00c206d42bb864703c20cac9c3444789ee14021f7c51f0a36040407f8632862f00c400882e9049a022c290851f001e0014005851b0af6139c1c08317010604d40e78305238e18ac31986510b96074a18bc4e7081600441748143229a022c0e8880300620934064824f0baa14241f0851f0a361454307948704020c3c149829d0c560afc16286450c1a111c79d83ef0cc24c8c33d8c7904be42cca6c82db062e1f3c4b18f8912a119ee47388ed09e61402330cec910c5139e00882e90a2a001497384e707be4e840a144e7802200c4174824d01920fe428d857b049e022c28f851507a204d427385f10a7e060c182932689cf0fe428d857b0016018c0c384dd0546139c61e8bc728e2325a26ec3fd09ba1f8232cc07d03a1190649f893b0c77161c45e4623916622bc2c388888bff43e480b91211d0a158e10c94068abb0bb43c1451d828a144e17e867a86970bb41a54501a4ba1962045c5130bca022a274c2a309c6139c1df8c4d190e05c461b44e7991e1cbc62744e39882267c62b44dd87ee13564f8817e88d720143fc846b0fc912fe0e8836d0f6e220c42f886910ed11be007800b08dd1236a5c889888df187c310810c88b3204c44680ab0fc9114e441856110b50f2e22b889680a70c040298812812f371c6da838f1961022e00882f1001e002c045861f0c42025c0868ba1071700c428480ee86030c04026845886031ecc02888248313009469040e5a8ea06840d18cc4812f146c005808b0c3e4b84007851f0846145415f8621006217fc00882f1000a4b9c30782c5061e075c04b81d1257a0f7c07892b90716) (ReplayFast.packedGroup 6 0x74c1178f9c83a70afc0e9422fa0d6448479290b5226e0a0c0aa41d38a2a147c2f784ab02a2129c2518a450716497c73141b7a1f23bdc87487e3206d05f6008803d251e147c28d938f0c66022c2858521001e128c0e941159fba009c86440e191f622e42c6890880cf146c28f8011007a4a3c9c78633027e022c2858521001e001428a92c12376074a01ec08b0a1600440028515007a019c07080d50ce24e8406083d681c3022c28584a70116142c25180050a2a0d1401e808b0022038409a83dc81c300c4033817d25ca022c28580050a2a0d1401e80f10022147c163813900f2093407380e10bde4cac2f981150fda238c1178862822b0e2c0db836d297a1f82070c067006200140088515068a0b1c073813901c2181c29f86690da103860338031000a05f401e80110a2a0d14163807901ce04e4126806925ca022c28580f10a3e17f43f985d308d206d423782c3009214d418783f303ae023434786910dae1a84070838b06da045440740e18fda238c40c886329121d72033c01100ce04d4045803d01c20f720dbc38b18f20db434f880f09c2138a070c08b0a16001428a80c080cf022c28580050a2a019c060c4a70689019e045850b094e00c40088067058e04e4126800b007a01e402f80f10116142c28f851502fa03042f7932b09460f5c2f9846f030e29149d0822b076e156c13986a30a6103060be800b00ce00f400882c700f2017c09c914d0116142c2458031001e50342518a4505ea04341488293044e075c049805304720edc08d855b0fe619a430385350a56168c06083f10b3e1df435280e109aa20b4453804d0fa5038612e8151071633cc68480e10fc63882049c00b00be024c0db811b02a20e2c6848cc085eb022c285803d0022019c163807909462914018940d02fa002c02f83b9229a12b426483b100a6024c0db82f513be046e40e889111ea23fc3e083f3015a138401b811a85eb33448dc8cce858f00f4045800f00160f64264941284731f743f2804d0f5d06de0498cd3179a037c665417d811614ca033c08b0a16129c0334093900a1fc42ff828e810f05340be406780220fbc22380d5007a001428a834501260afc00882f10116148404381b700cd021e00882f100620c3c0458087030e06de995866882fb052c3d740c192d6202406082388127022c1ee408780f201f4100403d81e2022c28580310022001428a860f00664dbc0be8069027204d412684ab094e128c52281b7010e0c3c0eb86d30cd24cac2f9822b030e00f407f80d5024a001c02480930c9210e423486fd09d2053433f83ec807b022c28584ab0062128c008817d027206dc043830f0cd217cc11584a726561b4c522936f0a3611bc01e86830ff615f2043c1b70116142c25384a3148a12ac008817d027200c409a824d26de1454002803301e2002c182844708de021c97282c7075e06d409e806100ee060c29c853f05ea17341b687e1297a138a29cc305006205f40458087002204e43b582c7800a002c0d780a31e29021e045850b0946004422381b708de0a4404382c70fe608aa223c2c501a9021e9b7808b0a16129c2518a45075e0a4414e81b709561454002803301e2002c307846f00ca0b1c30084470c7a08ac2df8a0f010e02b4a2c41b78116142c25384a3148a12ac008817d027200c409a824d26de14540028033229a147c00583ef0bde49f415f86e7060a0b0c32282b90c8e181c1d780650b6614e40e78803036d16ce28a80050066002c03284470b66028c131860500a631e49b246e78116142c25384a3148a00c428d830f0da600f43fd86e70c8615ec2d186068dcf1b4c15f84a3094e12ac32885fd0d051b4e002800b03ee07b40414683830e14540028033007a16cc22386830c791b4628f851b21e607e4149862a8bff0a34669823d1a3505f6045850b095600442ff931b05e200c4007800502fa035a35ec1cb03923e8a359c21b1c2d17fe28a800500664534045850b002214841f785ff0be612ac2fb84a70946061c11581a50d66019c1b581e08d67061c0e88515000a00cc40182f50b9a0db4716855f1a7917361c585cd0fd917fe359801107de4dbc8a6808b0a1600c428f851b281a1adc0a28ab505f60bfc176862b095617fc04586ad8946142a2ffc50b0d6e089c2538515000a00cc0058a450bfe14d440190f3086e1f9c37880a10d5a01940298c69179a07144c446b7800a003c35846b380220fbc9b7914d0116142c018851f0a36175435981050c56503428584ab0baa14540028033001e035c0a282bf09460bfc176815107161adc4018e2d1bd61f8c73a46b78a16128c1c584a7148a003c00280d7001643cc3f386f1014233cc356806500a61f8c65b46b38baa003c002800b021a504c42e86b18956035a0bbc1d10e76200c7168e411a7a395411f81768beb0a8c3db85f50fc11a7601d82250d3a1fb21ccd0c1073221ba356cfa31472245c451818d11851a7e4008879006a1f3a341c5cd06d918fe74190f70ac7086480a455f8386217a139c7ed10021f74139880a89c71f8443e88630d62203a26ac0c11da215b40bd85cd1031130628a800500660a3c14680c11e1e3ae477d85630ad912fe40487e50abe202a235c45310e50e2ea4194ab1001054647388d102930a34147408b806200140a48409080a0e2c235815108020c9c28d800b07f6)) (q (ReplayFast.packedGroup 6 0x10049a88419006218a407385e3023714fc305410b8116002c025805f00c2012406c80c121e60b0c2ba8b7b0366075c0fa85cb01cb145429f822f06da1f84433888310de1edc3b4825d07e249ca045c00b0096017c03082bf0216004428f851b1f5218ac95e85dd07560fdc36993468097012c15f80110116012c7d4851f0a3602ae148862a81230fec20083808097012c06c80110156024408d822f04e61fcc33080e51c7e06a470342738a2a00c424e82728237024405580d90022145424c811b006209cea1b860c8237004424c850b012202ac04580d90a3e146c28a80310b96060c29f929d0bc618ac31486ff051649fa048c08b01b2004404884990a161004193844b0022146c00584990a1610041fd838124fe147c2e586310c520b8c97b409180960664008822f01221fcc330849d22ee014a048c0910096066406080d90236097411782c70156147c28d827305f60bf417182f1030618ac328856f00a61ec49b2427381160014005814303e6142c1fd852f010507ce24e80108157022c002801100160bfc0a180ab03e6020c0c0c3fb0bb902ae04583052326004417f81410612012c0cc80d90a3e146c05592f70c5619442e588168157146c0db857b0022147c28d849d204e48fc285863308fa0e74266404b81160364008804b036a02ac0c082ff03f2050c369849d015b142c1fb836109ce0e2a025c09101b222643dd88130d0209cc115804b015a173c451427390261164025c04b176d06de008851b0c861fcc8ed8579093245da0c0c51f0a3606d40d88e7d05f6191c14d862a8123022c06c80870182183c3f887f90f5e1f7404887e5036a156c05587ed04b20aa40c081b11cfa0c0c32387f50306202c16587e10cda1c340f391d48303075c0fa81ed03f21f8489d8181101102ae15d930d036102463fc87af07e61f74043804d015606dc3f082a304b602420dbc26b261a060a055c7af0fba01340cc87ed07320a8c3f080ab024300c40c140ab860a07bc8c990510fea080c683408b81b2030400880f100621274285810b01561fc43d787dd0fda096415481b70332078c026839905461f8421b8183030e07bc40483050a561fa433782d30242297411784bf0b96022a0dbc0ab01b2042c008849d0fca06dc0da927d0c860e2a055c0d90216004424e80c1015606dc93e82730716172c11782f4871700c428a860d071643cc073853e87172264446868118f10bd632185f1036a061c2f3885a84e7004424e803101e203043048adf0c86492ca6781b5090a22444468813114602ec12e82a90d6906de14880108217004401882bf044e49f417d92f68157127428583e10062021c05588d911a220643df81d304ba0134048cb45012102ae01880f105ea02ac411804d0f8d02ae24e850b0332014c1fb8401054e09841f0808704e6125c0558037009a042c0db8c9b104e20c411d823f0bc63e2441a40ab854e03c43d987d70f9a02ac33782c7079204143ea84db09d6472408b42f5854e09841c58273073200ec01b87b70f66060c05581d705e90e660858bb904322eda1c5c2a704c223d441187c70156078c17acb59058e32f411d8120858f330470481a11c6909ce3f887c1103a23440558766836f3e8c61781a11775042e6198c5f03422efa048c2ad03c601340488bbb02162efa06cc0d90a36002c00891e10936142c1ff8381080a06dc0308063058207841f381b30da6050c97b83ee83c300c4008851f0a36139c0d7923f204e0b8c09b847d272906de01880110936142c1ff8405036e139c3068363270d06de01881b70022036428d800b23c2126c28583ff0702101428f8515036a09cc18282c703c2194428085cb00a60bd440181d1026a464c31984cd08fa0444305852b062e188c6854317914222bc2c288b285eb06d418b42c784e60bfc14dd2f7002109ce008827305230bc497b4273836a004424d850b07fe10148f080050016033c0f08083100608e402983ef058a048a11cc1b51966344435491511a0506de008851b0a3e00c415f822705f60acc97b862a81b303641828309044e002c008849b0a160ffc06c91e105fe05143698063080a146c2bd800501060d2c0a08309060a145486192f707de49f402986510b96492ca1485f1036e08be1c585cd103106de1b6866110b506260288ce5089d0366008849b0a160ffc20291e10a3e0014005851b019e020c09f931b028a2ad41f7880305f618cc03084c70362467c02983590312331a067c2ed039d030600880cf012717ac128408ba67216d43284067800a14541e983428023022c285851f001e50ac008403d8536435c7258fce80231454045850b000a030400880d9007a00c4045850b00ce024c00781b683a700ec01b886308c61efa0dbc2f1095617945d040d9802200c4045850b00ce024c28f85150bde032425384a30bee17cc522822b030e05f446c88e310c61fb451c8feb06da03640b8842f086644d20bec1870456291463c8399053605f4498869d10f105f67f594d91ca20d4c4374093801e0014a0686b080cf0044045850b007a4e3c28d851f251e18ac0a082fb05fe0ba43198067001e05f495584ad036e507c8f38515251e147c2f7800b0956129c25182bf23de53bc0d88053012506de28a928f0a3e050417485ef05da0bfc09f850b000a002c28d86f307022dfc66d8803036e) (ReplayFast.packedGroup 6 0x172091cbd9038a2f5a045cd6b038a35a202ec01100ba43cc091851501164784096c53f021300c407340fb9b4207146c640f5821203d2045c1230a56017416190f300960014005808103a202b409688031af2362c6d6808b07ce06cc5bd830903ea17c41278dd9047e1f0448280fb10cd022e025800b000a02040e880ad00ba43cc09688031b5a35e4091852b013201242ad86431bae086c115808a825b017487980110a1604b4205857507ce4bda096c05d0a1643cc1ff80310022409c97b84e707cd048e0c3805d02460bf41f386430c19048e091805d21e6012ca33812b00960014005807f0022478428582b507ee0a6c0e6812d0d7a1ef401c88bc839b0c9c4c2803126b206c442a87d7129624ec4bb896309f621d43358493065a1c620d8c52d0c7624fa091c05d058643cc04c80490f6e06c40f68123036506c644183f503d6012c41b860f10be01ac046868d0f461aec0d886210c3e21ac44084ef01f2296a0d8d2690eae221a0d6cd871ba607146cd412380ba43cc025883701320124008855b035a190c091885f28ce05de17e860c8247220c3db806b261e162443b8061a3c209ca02ec0990016142c02e840100c20b04091412b8016001404081d1056a05dc096810b17aa05c45eb41238a1602640058401269206cc2d0851b07f60e04008851f006221fc30685e30fe61fbc93f862880bb142c04c80490096004428f80050016146c28a860f02460f9c0d8805d01de0fdc040812b00624bdc315848d10064fec29f80f1056a1834442880f0b7e283a0d8c09902460f9c008800b00c24bdc0c2c51f0a3618a41ca862a8247146c9d3857681df2e5400840d987ee0f74066c4750a15026600880cd01323ffc17f92f6813306d404c85750a3e146c314881b0c5503360f980cd013206d42ba850b073a036473e830901dd036602580110a3e003c005851b0c6218ac08384cd01de03a417e847d0cd103360f98099036a15d490185730096004428f800f000a146c28a803101ce14fc306860b299a1fcc2f585e3068603443148419090502660da809921e607e48438e7d1ffe0bec18194672526146c28f862b0c62012c0088005001601fc066838106c2142c1ee84750cd10336025800b001e041c008927f0fe6409a056c45510961f3403588c0813300442ee81b509ce146c2bb82c303624ef40fa81d705fe012c0028a790016036403f855b033200441f0850901324fec0918185039a078411b80ad0f6a1ef43eb87bf028e0b3c35e866f04f902b602584550ab600440a680ad059e01ac40a88b511962304154825f23c2297429688bc815b012c008860f10aa20f4425866f23c202b415280cd107d08de148814d046e215441d883d0cde1af4166827d84be0a7c13e859a85231ed407987b2846f03cca2d41e190821f0c03588ba839b06d428d85770586048c17f93fb01b229e40e681e1194e35b46b58283103e1f0c027890e83c34ef40fa83090a2a0784096816f0a7e362c81391e1100507865ed8bd917ce0a0ca3141cd9aae2f4c0b78d54830b20dc3db885f10e6220c431886b101e01ac14f80f309ca013c93d417788aa1af446040c19bae37246cf93411af1026628483e1036a139c28d8577058606c49de81f50612075c0258a7901b20044307809902ee4784401818523c20014005807f056a0d8c0608bb1039a1154470926d20d107363648be4830b200c41b87b710ee217c4438873110613ec3ab8071030a1ea20bbc5150a7e1832085c12d17c503067f4802119e10266025800f0016188430f810e8097146c02580c101322df404e84030216047e0da80d90aed042e28d804b0022030404c809d08062df42bd829100960304008810b0596026408f8005013a142428a84070686131c2418137039a2df406581010a36002c2018381064e49f44018239057e16c411782371ce251c473f411f8a36002c04e840307022df409f800d02864af4266927f01960bec17e880308fa047c113822f1bfa390472a828302ed0266060810b0096002c0f9850b08060264032810120bd026628d800b0596012c0f9850b08060e0420480c1013204fc0a181e107cd026602582cb0a2a001400881f30a16101c1a180990216131c241813705760b0c018830e85770aec00842cb8182012c00883fd0a160b2c09f82e388ee0f72165c04b01820ff408584c907b5042e025801102160a2e1fe85dc8217042c008828b05770a4493e428b80220a4428d810b0096147c319828b0a160aec04c82c780620a4a15dc04b01820b8c0e684091006101c20183270a3603642bd937f047105de0bb8e848517012c060851b0a3e18cc17181cd0a12027408583ef0182004428d851f0c660b8c900849b0a12490c55a847700160e1494580110932126c284844d070e1bc41d78821100608ac1178d3d1ce23904735855322dd042e060851f0a36050c95e82e30c6502ae89d80aa81cb381c2e4937711c503661618bb481ab0b1c5a088a28183004424e804b0a16101c2018095064e4e1a055d0511f45012e008804b0196004424f80e881171efc37b88ec80bf178c243404b8096004402f829107dd017e02594490096004428f851b01aa4d14055404b81b20304008851f0016012c024806100be022c085828b0ba6039420085dc81cb09cc0eb81f501c90a2e008851f0a36145424c850b0752))) (q (q (ReplayFast.packedGroup 6 0x16c00580ef00c20a2c03140fb800a003c068883d11a2238c3f680bd0bf50186307801100b6013407780fb00c2074403492bb00a64784193851b04560604588822f093e142c0cd83fb016e238c2bd8d2d11ba3394a37419b8f621dfc10f8ce2830308ac0298327197e33046648cc71976330c2a687b1232222343df88d9103223743ad82ad0346066c18d94850b8d04f635e8ca9038a32aa030c011009a016c09e8061093a142c1fe83fb040101860c08060830b068c8ab413d8242012c002800b009a091403f80ef01f6016c029801123c20c9c28f851b0c1e0bfc182830903fa4ef42bd849d0c12409c32882390a16175431583e1052a03c494085a50886223c09e857f04e903ee077801100b6146c07d80310306409c21b82ff060a06142bd865083cb07bca508182831f3f140e18fb282a706a40d090b0825f20e403587ba81f7004402691e10a2a00c424e860d0a160fec29f40ef802201341fb85dc809b016c02580110a3e0014005851b009a0744109808105f621ec32885dd00bb10241e1404d80b6012c002800b010a017407880ef025e03ec444883b118222e43de814705aa13e41f481e302621b0435d867f011a013440a8153052622d41538259246e2dac5b2821b16bd054e45c883b001e001406887e9031e02f40d08d4681f703bc02e936f0096016c30780fb04ee002c002808503fe022a07dc00b000a0214045815301f603d4078800f020e09cc12b82bd045209ac14980ab01a2119c0f2823d017a3e8c0c6883884af2354470883d04ae2232149c2bd27fd04be077805d26de03c4005804b000a021402d8011001e1454307812f021e12b4148834301320aec149808a857722e415d88ba85271454002829106864cf4139829323d645c46c142938522003c002823d08ce034424f850b08060c9c01381f983f236da139c83f112223ec479825789f20a840c692d6825f00c409741ff81f607960058005010a03d499e918e831f35a46b6808b2916350a0a9c0f5043603ea097c0ef00ba03c4005804b000a021402d8a85052607ec0ff812f02a603ec045821b11da2384468886510c5022e0458d7881f703ec6eb4153911220ec46088b9116a217c465814705aa13e412c82a729321aec098412f9ada03d4a6088b481df01749b7800b0096001404280110a2a02b40778233013103be02581f701de080c13940ef809607dc056805d00160014042805b025e20ec46088bb05aa063c0f2815301de095c12c8a850181079602d888903ca0dac465418f80962304056936f0022001428a83c7078a0a441a191b32121054e44482a704e503be025883b09f2051c008860f095e03bc467412f809607dc056805d26de004400285150d7a04bc0a9884b031e20dc0b090530782412c119c2910685063e02580ad03f60b1a0a9c04b03ee017402d807111420b1c35e80ad03f64ef443b80c102c2055c7d9412f82a6210202ec00b00960014042812f00ba0dac056415380e2244a02ec12f00ba002c0258005010a016c008800f0a2a054c6b680f51ab63644444883b117603e40d181a1119236ac656925b013249fc2668343080a3cf20a9c05d0016012c002808500b6063c0a982cb111220ec46088b909f2080c45a82331ab203cc511881484670b540a382a10506355c6aa8b5d026208cc0cd925085970b2c14181c51aad0b2e6b580231a6d054e45d89130b16401c0e28da1231e35aa097c05d025e054a0c7cd631b3e35e46eb82830436081c44a88bb2302063c8c842bb840608ac45a41538016012c00280850022147c28d8031204e18ac40186351ac636b46cf8d791bae0a0c0a9412f80ba012c0088515015a0a440978031093a409c30682f30a7e07ec187427384560302097c3050022012c056829104e5026e35e812f21590176025805b0022017404d82cb0576002c0028085268a01945be80ad00a632b465a8ca7195632949a08cae8597017400885dd08020aee40180ef85ca4bda04dc0110016146c1c083850c4e12748bb880280bb002c0258005010a004402e809b093a142c201839d015a37546b18dad1b3e35e49b58dd68137017428a800501de0d0c005804b010a004404c809b055302b4152c4030bb9030645a88e100e220f204dc0c11ac50176002800b0096021402d851b01360174328857b268a01945be82a482a7462c10d85c30dc50176005804b000a021428d838101360a5417e8a8505ca09dc008851f0c52133493f934500ba11f491f409b80b6002c28d830505720adc2be80650472026c029405d81d60172077c05b00960aa418282b701de054a154c0110096016c14a82ff093647bc901815280bb08bc02e415380160014042806502a60a9605680531965017672a8e2d1c8237ac1108d3c80b7004402e805b0523126ca53425f847e090476641f7907e23ec03888b88133369c07a88c080b7026402e805b03a202542ee801080b7026402e805b064e07dc02580050a2a0a441b580a104be042429f83fd06860a9445e88cb10be0894296889302262612152c6bd056a0a6e43b8071106d0a46025801104fb10a42ee425f80b60c9c02b81f7000a14541b580a107fa52041a1862f046e22f446091eb0212217c29f810b02f221d211bc515000a0d0c09181cd03e60d3c6bf81f9838a364a0f9cd81038a36520e6c93b0b1224ba02ec011093a) (ReplayFast.packedGroup 6 0x2361209042809717bc8cf85dc8023004424e804a80cf01641db405b9126044c112404d850643c40cb404b809a016c0258011089a0014005851b0a2a0234085809700ce06dc1c091db0a161024202806306860c9c1118d0b02fe069c7f38b0f089e0f0443b41a79282212403687ca82ff342c28d800b0702077c0d481a702fe3efa111c839114201b43dd41df8a36002c1c08d0b19ca2c3c1e08940836f45dc03341898a560ad2033c067012f042c0348097011a013402d800b0a1606dc1fe83fb07ee018c0e8885f111222fc46587bd0ac20144227417f8a8a5372085c097011a013402d801103be478428581b70a2a0fec29f817f03a2217c46588bd0a5a042a0bfc3f7064e14541fd853f07fa002c03183d126e605fc42d88990ba21eea0bfc5150a7e002c0318d0b0312088c441886f0f6e21cc0bf835300a21bda111c327089e3f9c1114189864e145429f800b00c611ac11181890ac21f5a111c3270a3e146c28a892d0ba21f2a0efc1df00cf025c046804d00b6012c00880050016145428581b700ce0ffc201853f010204ac0e8885e80cf001400585150446021404094eb00ce084c04a853f05de08dc42d8317056908de193851b00160e0411b887712ae25042b082579fce113a11bc5150a7e0c9c11b88731296253c2c282b4846f342c28a853f046e114c2b08ce512760e5c44942379fce1142111c51b00160e04002851503a2222446088bf11961584139869906860a4409741df812e0234026805b00960014005851b0a1606dc204840508020204193838103a204ba0d8c031253906563e281a1034632c2097c00b00c6217c44488bf03121ef204bc50b0016012c0dd8005012e0214097808b011a013402d8515036e065420083ff080614fc1a1812b10b621dc441824504b2162452f8cb2832b002c28d8381032a018c2038409064e08dc3174195811606ec0ef80190245025e09781bb011a013402d804b00221134007800b0a3614548f0850b036e10a41fe83fb07ee018c29f832701ea022c0d6809725b24cec12b83cf2742120425685e3032a06c4934412f8446070c0c786bd009a016c025850b036e41940d18839025e01c41fe88a08447063c35e806903760234026805b0096002c28581b704460ff41fb8063025e054c11c42239f46063c35e81bb0a2a02b414d8407081205c429f90ac8123063c0e1906520a6412c0d183c11141023604881bb009a016c0258011089a003c005851b0a1606dc21480f50446023496c933b095a1324149808b032a160c14a91a51b310a560e293c31b0906566ea8d9f1b9a06546b14293801e002c96c80f503760134008844d0d7a063c149801f004e08e422090888527070c82c8f5120ca065620b830b0329063e35e818e811b012c04881bb0a1610a4026805b036e0044005808d23c20ff41fb8063064e025c09786bd0d52054c80781a71f89025e0dd808b03be04f4122889d012e0e4c1cb8db2848b06840d48d9c811b088c02580910376142c214804d00b606dc008800b011a0d2414883ff015a018c04581df027a1624450867d00a225020efcdd51b9251c411c408d8446012c04881bb0a1610a4026805b036e004422680050a2a0d0c122808d04e6158415381bb015a01c42018848811b0044226804b00b60134048850b036e088c12281bb011a02b435e84031282158485881c320c90236008844d0096016c02680910a1606dc1118245037610a40468403128215846c48d9d038a3752046c04b012206ec285842901160044026805b036e088c22682450526077c2ca83e108161f341da8049011a1a543be8187125e077c0dd852b0be21f242ce81a30b0e17646d142938a2a00141a18a450d360a4c8aa42458a2a00141a1873b037610a441c8899114201c42c48dc91baa36fc12284030f760a546db8a450d3610943c78dcc852b0d3c1a69188848b0c9c44e838d1b6d088e02580910376142c214804d00b606dc00880050016145414a82ad057614ec1fd8409064e0d0c05680630116091444e88a1012e088c8f5813d038a51c46cb424584b2250412287cc857706ec214800b10aa22bc4a582bb23c20ff41938063048a1f5a15dc0050a2a255c038808b04b20d0c1af8186855b06ec21480050a2a4abc20083ff0806255c4578343015a0a9e12c808a852b013402d81b70a1602440258011001e0014005851525b2095ca66829484af06ec214800b0a360e048f083fd07f60c9c0318855115e1f5c4a5806b00a204f41114091809a016c008800f0016146c0f2825725b2142c0db82a70122232a153c50b0016222415388c123c253341fe8327117e1ef4031856100a24df2153c50b000a002c28d851507720e0414ac3ff06861204149c5f1030d095e02d81e51112013402580050a2a142c0db842904ae101c201840907fa22fc46588c106861584139c2730526447c1e2911285270f1c1e0912884eb403c7fd83bf1fe509ce12c8d7684af10a444480050a2a095c95783ff118202b41a182591af235cc1df8d7084b309646ca81a31b79096612c81a31b3e0efc6cb4259a662375212bc7bd1112002c03188bf048a0c9c1b18186848b0144672937c840322343f280b3114507fe0a3814b0fbd039611580e51c6901360088bb10099066e470858d116906061d5806281df08742b1406189f604ca026c011009a)) (q (ReplayFast.packedGroup 6 0x6d40d494b8853300440028515001e147c20f8703056210f41158299280d0cde008845314be14c415681b52809055e10f8363002208b4005851b07060bd429d8561066e15d448f89690b0215fc1449079203e117c84085730022147c28a89730bde185c309823112e24a5c15f88ab11d6055c90f4573802208b42ba891f043e146c00585728aff00441168575123e160410f851b00160e0c1b18f590aee22ac94b89710c2615cc4b94575802208b41b1821f05ea146c00583830aea15fc2c181bb2652249c3088925252e22542c58f330342068c0138cd91eea0eb47b6458b8aa2484a2c1c57f043e0bd42ba8363002208b445d8583097240c40e290e88b0715fc008822d1176087c17a85751e8e07147bb457f843e0bd42ba851b00160e0c1b185810c3218542bb857f0ae715cc99d457f802225e494b88b28aef00440d081a3055a4bfc298457586c63d6425c90788ae7087c17a80110cc6199c17d82fd05d60bc425384a30be612ac1148a45053203ea2b0c51b001623141c245578a2a22da29dc21f0016146c9708363002208b4007853b066e487406685568a77146c005821f070a47849709243089a0bd41dc8363002208b429d8f590aa2459229dc53b123e0a248db90788a7712e49b890be866f087c17a8363002208b47b782b1219e12e448f42f58a3e003c005851b259e108a10fc363002208b428f800f043e0cdc17a85630a76510c2b08f6f28da41d22b0c51f001e108424c8011260a4dcc2abc66301ea074446788c90c3222ea17ac33700220bd42688572866f087c008851f001e14eca2191e109a2155c21084990a160fdc1939393043e147c00780110a76510c8f084d10842126428583f7064e155c22683b906c60cdc388871f22b6009c7b6453b86c60bd42ba821f077214ec8b842f58022134c1168f710ac20bd448f4573802208b428f800f205e43342b09279260a3bbc12890e3048e23ca10fc563043e009c2ab456186c63dc414490768a7715442a79076874f244c4ad861312b1087e10f8363002208b47b690bd0aee41ca10fc011043e3f442688560843f15fc008821f09a600642ab421f86c6004428f800f1ff210fc11585630aae108c29d821f0ae623ac470861506e223bc46e864b074e49022b1c01109a10a662c0836327120a242b182988b03004488d8fba8aff0d8c008822d184a317c638857789a251b22bac4b509763dca10fc53b06c60044116821f20fe51b46ff457386c60044116891f11aa12ec2b1c21f1ef115861b18011045a003c7b890770512247c17a941b1c9a08ac870821f11a9156e1158011045a0ac401e88d48aaf0d8c008822d1e663eeca368fd08a770d8c008822d1bee51b471a436380220d8c7ef4539a0aa034a298c5310a724f5c7b24539850a0a0c7cc4531a0f643d41448f748a0738ec0118fc08a034864712930083db4e442f741b383da073c17d81b289f300b423d94ed068113ae202867489cf155c91d94150af5138e2ab941689c30f4428544d589aa072c0e4902489ab360c0e28d96864b0c9426a44dd8cea16aa26dcb9903964c9226cc40901050c9621d835b06491356a20850a899b06cc99981b484df1444305830304de36a2014c029240d132632a879485630ac483a939b1eb90ac615884c90512436a158cf6f050a3e2a08ccc8d01be39ba07bc2b109b203dc97d92fd02311326143828321310f5e23894f507ae0d6419343d788e2142a19cc33907ad131e1af850a8467011401582330de512fe1d483268943068c281448186b229120a7c559288200ac022928907aa4afc0a784c924ea120424dc6f30146484417f8cfa8927432c32a90c4891b004429393c8890b0114a7444838d72045a240c02d07aa0e6c1a0847788ee142a23ac43f0fe5099e293826688df4d5c61a4459a4be304400b8de488ab007400f801517dd114e1ce850a88a33e14225c44b05120a147b6444ba3ba3d6a224c2850441110e123844324b1111e60280191c35110e3ac85de887338040128f82885f087c353424598be2f6c0e18c48832b065465582451ad5107690192e283eb07d4a4d441789761e42205c54723810fd62a8823f0dd10b960e582e487e3032c0a043ef893e142a1f6c86110be004a098c4f9026101563f0805513f10fa624b849115790f9e021808487af0c5459a437d878a07248de433980060e8c8d8940306fa1c0419c92c129d90df6001878d0a1e0df430143c9802e2ee21cac3951c190f0e8d894b528050ed670283b1803a337a1d7c0030616142a1d5c01718650e661ad847106890e5e00b8c38872b00746734393802e311a1c5c017183d0dae0118bf486c7008c72d430f8046389a185c35b272d0bde345858085eb0bd487684bb21b90bd625b84b921c90b96344919a859f452c36d933e859708f411a42c78046399a046c23d01190aee0118e3683f30aec0fc8d7e857740840e181c9207d078e0f1805129090ab668e8cd71a0e0a1c68942a7a6221a6214dc14b05ed0a560a68f8881cb1124072409987be0262112c3fb09b90576112815c808f02a4023429389e617a2148c4950d6909ce21885c484b3153c97c4237a98a31b2112c0bb2771064e2a38192844702a420e41df8922347a030c2dd00c106de17491fa834f15349ea4197814a51320bfc4a12405044e05280d28217000c04bc5270e51) (q (ReplayFast.packedGroup 6 0x12f41cf839d08a60aa225ec0110a3e003c267941d0a15114e0cc80050a2a00cc005851b07020e7c201839d07fe135425e43ef87de127c229839f080606d43e1889509ab01bc0ca41f78ac6004429d81f70bc6198a1b1c4d51b9107de008822d001e002c0028363108607440fb453b83a20044116800f0a3e108c48f8379054a10f645d81c50a750d8e09f8011045a158c48f806d043e0de495e89271226147c002851501960324019891b0bde23cc4f385d7087a0d8c8989138887b35941e08f8c86c751b425c9124843f147c007813f0196108a036c011045a087c036843d03a20d8c48988bb28f2158c48f8f4f0a7642dc85084bb1ecd14ee008822d0386358c6e4946d1bb50d8e10f8363044110f6008800f000a4af406983718bda03421b1c0f300220dc47d1843d050e42946d28a3b06c510f67af8d590d7a0d8a1b8c0f300220a0c1428f8f1eae359c0e28363878a2302110c0f3002210f414182851f3d07de008822d122622eca3c80711ac637246ed946d1b3d01b610f8011045a003c002800b044201b482081f709a2247a149c29311e507de007800b002208b409f80051086244c0fb88bb00e20d8c6d28d590976365a1b1c011045a244c007800b027e001442181f7117601c425683710a7623cc05e836328da353a29dc011045a244c007800b027e001442188bb00e2147c21182510bda4c14a3c8d5d28da37221b8c913117601c40088d8f038a376a0fbc4ad001e002c008822d027e001442194c9077623cc05e81f706c703cc0078e9702ba35041e093051d2907de13491ef103d01b6110813f043e03cc008800f06c612b427181f7077601b47d1823d11f620fc07c8f5f1ab23dac1e08619056224249828cdc80db003c28f84ad0846108424c80f300220a0c1428f8f1ace3d5c11e88fb107e0dc403688f9297e1f020fbc4e3095a04fc0798011001e156c14182851f1e359c7ab823d038607dc460853b04a1156e271800f0a3e12b4211813f01e600447d1823d0ab60a1c30c8d5903ee17b446785738d7a3d9a2adc4e301e63e8c11e84ad027e004400790a51b4a3dac0fb80f904a2212c29dd30507820ac2271c0f30022138c14182871dd1138e07980111d1e0a147504363827e087c1b193350ac6255442881d100e22322269c0111e4e0a147714363843e0044268836288970a1c6ac443d81e600447b38287216d083610688c687774c4c9cf4363844204fc10f80f30022147c007842312aa201c42880bd1206094498985ed260a4e7c4b988c900e216346ae82831b3d088610f813f054a004426980f3045a003c002800b06c6247c421837904420eec25d84b91e2211246e143bb877612dc6e881291e3d0eee6e581291e310886008822d09a6247c1bc82a501e60eec75082211acd0eee1dd8d6108923a621ddc4b51d2e08846af437980220d9c7b08f6a86cf426c00893ea86c7004426980f3066e0d8c14390a521563ba46d284b7025221421b1c337054a004426980f31f2a3dac7478f5f1ab212d411e895510a2240c038931328c90cde079801105060a14701911a854b004426980f3045a3d347d1891f05064eea10fc0110016146c1c2821f099d05560088dbf1bb637346a98d9f1b160a140aa4299900602b45f2421f8a36002c1c0821f29ea297c9c3425586da2ffc5fc94f317ed087e28f800f093a50aa0bfd49111f5055e28a80051c8a0d0c28d800b070a03cc008822d001e242c820891302ae08ac2ad88d5065e246c20c8473122e09440598d0911e5055e28f800f087a127420f40f381e603d412a81570022133c10f817f09c2003c28f942a82ff0954007851f02ae004407981bb099e107c10f851b243a08b4002800b0702020c14c817f0806242c489891b0a160cbc21e855a840308040dd818d20a2245c05988d484ab087c0ab80f30a3612742858255090a03d212ac1bb000a002c1bc82a5010603d2079c21f002208b4005851b01e6095419b8381093a114c52f83ba866f004411680f304aa22ec10f80b70bb90956008822d01e622ec0ab821f0a3e003c19b8254863f50ac2854255802208b40798363124e095410f800b0a360e04489831f07fe112c1b38537124616148b5444b87460e841ddc1b5112a112c7dd83bb1fad112e225907b0352341a225c1a30342345218fc0f3002208b4489800b043e146c1c0891b04aa242c1978fcf0896291448b831f2175112e251802729ea42ea1b1c011045a03cc99488ba855306d444a40f3843e002c28d82a901e60a641c040f3855203cc0ab821f06c6004428f800f0f26133c20f844b119e184c46684a30b96142c32583fb09c5112e0088157043e003c28f8337899e107c05b86ac855300440ab858106c6147c267800f08323fe419b40f3802214ec07985e319b903ce005821f0a36055c29d83630a3e0044267800f08323fe42258573070251dc002942f10760aa47ac8d9101e602b440a809d8806016404e42a986c6147c0ab8011099e003c29d84191ff2112c00285730016087c28d838128ee50bc14482a91ab515ce00884cf08321e4c99491e1117e230c18d88bc8a77055c00884cf043e147c007800b0a36107c14c83810a7615861fc94b48a770a642c08363064e0cde013844a85330044002851502ae133c007851f083e1c0c1588581043e0de40bf829908a6297c19b8531055a) (ReplayFast.packedGroup 6 0x103417a841f095a1e4c2b08327017e410448d8843121e02dc485849109ea0fac134831d1e123a4c7608d4b170615440e1804d0ce6087a134c0f7063a3b5a10fc4e50e9502fe035806d001e147c0d8841f0ac2004417a8793064e001402790550016114410f80bf10920c7442340bf802201b403582f50f260c9c22880f709c6013c05f87fd063a1fe210fc00f00d601b428f81b1083e158400882f50f260c9c2288947063a24d208dc0f300220a0c08d40b7801e001400580b7208106c603681b100d603e41ee41f7894617cc2fd891683c3128c27e85f70be6291411581b782fa03ea061cf0d018620120d8c0050aae01b207bc04f001e001429c806b00da03dc1e7847681ef01b407b91e100d614540db83fb01f214fc23e81b0836f0f7403640f7800a013c00780f701a2144c0a140f780da478403580f70a120fec07c847d036e09940c182ff27c106de28a853f24a903de03682e30a1501ae0e8806a816f246c05f884280d701b403583da80eb410448580370f8501ae03a806d0ac6004400783df00d64c14331407580ea01b41fc83f7064e0fec1fe856301e60044116851f001e0f7c0359279260a094405b80f702ba23cc45c811b83ee04f205bc06d07f60f7c007856300d64c1428f927904a201d41fe80f3002208b47d181b709c6046c11e8f6b016e240a0dbc8bb03c2249c49185871b3d046e7d1806d077203cc00882870442138c1728da480d701d4027806d07fa0fe42b180f3002208b408d837900d6247c40389390faa00dc635411b854a01d403683f907ee0c9c1fd83fd0ac6004411680f7055210f207bc56301e6004411682831246247c136890e80eb013c03683f907f614240078515027e050c17e82ff05d20f7c0c192b10235013e036800f01ee04fc0db80cb25220f7c07b92bd0a3e01b409f80cb0a2a06dc2f7924f024e013c10f82930a660ee4008800b0a360fec97084ad00ea3d447ab813d1eaa1af436f4075802208b40e188bb119601d446782f70441087e07b92bd0a3e04fc0658515036e17bc927804f01e63e8c6ac8f69047e15cc45c40f7809e01b410f81d101ee3cc413483f907ee0c9c0138f5a84d3002c28d84bd267612942548a4508223d6a07bc21f009e01b407980110a3e003c14982ad027a07dc41d80f7283a0bd4285879307f20c9c45f8269117903de008911b06de002c28d80f9097a0e0c2bb88c9111213bc94b86c7119a205400f80f6855b004411688bb03861af47a84293809e03cc008822d1ace355c14283371175087e0278011045a074414988bb055a087c6ab8337838a358a10fc1d1002208b4149821f00d90ab6008822d00da0a4c0e8804f1ab2087e0f083fd043d0a4e036804f0022087c1fc83f7064e1144208806d0022087c1fc83f7064e0a4c22842a980220c9c228829300d7158c6ac837910a2232403587d48527009c88d41f7850a070c6b3413d81e600449dd8fa2816f03cc008851f001e0a1430c86151e620de44bc842123ee07dc478404f802208b402780f3050602dc0368563123e087c1fe83fb12460fe41fb8327121e04f4136c7c30022074445d81e103f20d8c1c7838d09762ebc6c7413d80da02dc007813f036e032c94883de816f03cc027828300da0044116851f001e09b4206941d05ea142c3c983fb07f202dc193890f1246242c45d81f90636245c20c891b091e0a4c95e813d0b0e249a149c0f3009e0a0c008822d00da147c007826d283a142c1fc82f50f260c9c05b88bb03f20ff40f08027011509b603680050a2a03e4285849f095207a209ec0f3009e0a0c008822d257a04fc0db892701760a4a027c06d009e04f42b18367043e0044116891f07f20fdc49c8327129209a618e8450843f001428a850b07b2127c2548344827b013c079801101f204f428584a509522914228801b18d504f602780f9097a3e8c008822d123e074445d813d097228ec85b413d89b6429a07cc0110016146c26792e0809f01b40798011045a147c007941d0a160fec1fc83f7064e03e425684d1016e04f449188bb009e087c0c78d6a843f08641548e410a92161c3c8413d81e6004410f93b6809f01b405b83f707fa004411687c3121e235445d8a23103e5204027813d1a21087e008833681f301b428f800f283a142c1fb8011045a002c28d92e10842087c134839d055a03e48fb8a2304da4b941b0881f1026515429840f991aa20f407c88ea873b03cc008822d276e3f2c7df84bb123d0ab60798011045a08641548287123e12ec71c42a98022391a0fbc2191be901b615481f701e6004403682ad05060a1c852839d1b490ab603682a903ee0ab46ac8f5f073b0f141104337804e1142156c33703ed01b600882a909a207dc4aa806d066e0de2036c01105521344036895503ee03cc28f800f0842108c1568f6b1ace3d5c0e181d111810ab6008800f000a002c30c861512b625642f691f711fa080c470406d92aa0aa40fb806d01e60a0c07c8379043e212a154c1f700da03cc008800b0a360e041c282a9097a0e7c1ce81b5055a14c445081a9276e29ca1f7c44b1b490aa628d800b070a01b425e851b00160e040fb8011000a14541cf8401073a0ffc1a182b103a20aa40da81f7111208841e38194855306d40fb8221078e16240ca88ae83ef01b4008822d0016146c48981f707020e140e888bb07de))))) (q (q (q (ReplayFast.packedGroup 6 0x3c28d921d00f64c6462681e50be903ce2568fa30772004426580eb205a413c9e7904481d711c49b940cd80fa003400780cd068d036e06588bd012622e498c87e901b612749b940db9d86313405e8037107601e43de40d38022034a065c0930bba0fec1fb83d307fa0c9c06d81e52632032c2fa80be81b722f445c87bd017e4c6401b87e881a70bf41818296819b004403e944a8197145445c88f50fe21f040f2803710ce14fc43a8c86817f31bc11e8c12801b02fc00c800d01e60044064d3b7222902fe00680f3002231ac6168c2280db220c443858510ed01ae0cd88f0809f001400583fb09b1012627a814702661afc35d86a1246e08543a4400d809e0044116800f000a002c28a806b1236032c024891300660034331892700da036404288f301b6175c75c8f251e1e16141df832f004e248c78b890b1e0e101492b925280db0044116800d0cc6249c035891b00da175c018940d11e501b6093800d0022198c024822d1226013c07980bf027603247ce9143202e42d42a880270a1a463c88686ab228201b407e84b9226d032649394790b0a14bc49140bf801a0044331822d0092244c0658f2502820bb4a3c400d8baa00441168049122601ac02780690a3e003c002800b0a2a018449385ef01b20ba409e80c9208202fc006837f0a5e1f0c075886a817f0044116804f00920184493806b1236244c2788069000a002c45d808328f20b6c37087a90e5a0f3448584071e01018600880050016199c9948852809301ac02780110a3e003c002851500c201242f793290cce13f417883450852142c25584a3083e0782024c011045a01ac48d806111e6198c49385d709e619ac027806909fa242c24780cd09c2142c2b180bf07c20ff41fd83f7123e22ec3e18923121e01240a681eb09ae29fa066c011045a23cc065806b01e6147c00780050956128c06b841f02ba3cb40668f1c817f01ac008822d0a3e003c2b19443054a03dc48f406180c20ba405f8031049d02fe008822d00d6246c002800b001e018409e80c920821244027807d11760ba4333892705b613cc03c87c303ba032c03485d509fa242c1f98037011e1a3414d87a30daa196c236840d096202fa030c23101960044116806b1236013c03480f30a3e003c002800b108613d40ab8667124e0b7403086c30f5606242ea86e10062093406984ab09c2158ca2182a5123e4e641bc4189801e00148fc825082af0044116806b1236003c0058005108613d4065804f00d2147c16482fb05fa0bfc17582e70266249c45d84290d761b0c3d5815704a2034c25e8423123e12ac027801109c24dcc152837913ce03dc0e2845f11163e4425d912282af249c335891b09ea051c00885d50dc2161c49192df086e17c443582290c9a076c46a900b2845032e008822d00d603cc05d80cb047a23cc09e9319016d04f617480f98062093206cc005001602141738212819702ec035804f0a3e003c002800b0a36032c06c842301f20e0437984030a1612f40ab40f980d6003c28f80bb0196036420f804f0946138206cc04f00d60044116891b001e146c90e828f01f2142c25185f3094e245c5228a3881970044035851f001e510c152406b802208b403588bb0a2a4ca4493849d0a16036448980cb0812101c49181e50b0a0c0443540cb802208b406c891300d622ec9948927009e01a4007800500161bcc04087c302760d2c065852f10d64104075c923006a16140c4918881b3127428583e1002208b403588bb2652249c335804f00d2003c002800b09c247841fe83fb07ee1964268890b0f86248c4878843123e135c27d80d90fea012437e868d0d7600c403080bb01d50126487851b0092014453c81b3112903660a68497006e141c34b8d2280d7013c0dd806b25d609f2035c1bb009e004411680d90fea127c03580dd07e2142c178813c81bb10a4285406b802208b406c87f511e606ec02780f3000a002c11e816100d621ac065827108c601fa06cc011045a23cc16981bb009e03cc007800501ba052c12e80d901a204ec33389270cd61274285811b027a134411f8161123e21ac27680f708fa0de479c81c5037a1b843d69233053a067c0fa889481ef004407b948d038a450c25d8f9c81ef428c0e2912c81b3004411688f301e6003c002800b01b202f411e824110864a3c07b813d0a1612642398329027f410c0138fb6827b004411689270376013c08d84d1123e3d3ca3c858712260fec491411b800a002c28d848507a2100c04140f7a51e013c28f800f0a361454152921d0096122206cc0f300d63e8c7668a811d4603cc10c8dde80d703cc008806b038a3ba47528549231e3b9406c806d004e3b5a06cc0111dd23a3c1168edd019b12e405fc4cf123d01b628f800f27b101ae1868eb4809f0044116800f000a002c02780f7027e0334820884300d623cc05e81d11176119c35e81b10ee501ae0668011045a03dc1dd88bb04a201b405f91e1121601ac005851b01b20e0c193890f099e10640fc831b122d033605f844d01ee01ac03683b901e60044271821f0506046c09e823d242a0ac41e780cd03a24ff210fc0f709c602fc226806b00da03cc0088fa3047a087c0e8822103964c5445c82b104a20f3c066421f81e600441f741b183863b8a05fc0f700d6013c03680f3002208b428f800f000a002c82a81ff0362) (ReplayFast.packedGroup 6 0xf8c698945d1a1e3404112855101be060c08980d105fe17ac9f0406381fa018a08ecbc919020e3c64840fd89fa03f424e850b07ee0fec018800d0a361454182811d05820b140c1857b01ba14fc27e929507fa061c2fa822518aa30fc0b88c9680c7001427e929501fa127428583fd07ee0feca22803100920034008851f001e002c28a8125044e018c084853f0c1618342f5847d01a2111409b85d3035e193a07ec4fd252a00c4024800d0022147c00780050016146c28a83450226035c07f8101281a179421185d501fa0dbc970850b0bee128c2f98a45024e05f4114864d030e239c46c88d511de23ac471886311e206944fa8281081e1caa093c4fd001a012494a800502260404005851b01fa4b8428584a3148a00c400780d7281a17cc2fb851f084603fc0cb8515068a0b0415e94c902fa02f207ec4fd252a01240068005032e14541a283de80b70d541a7911d00b649a207cc5150a7e21bc32082b481bf049c09a81731961036e16f8296817b238c46a88b5111a06342e440b7832e0f72049c2b519324424155911c80ff0bfc182829680fb0044159829680f7390c83f82191f8d01d60b68fa2809313f498c80310092118c03a40798bee094406184a30bfa291411580fb0bf605ec4ae88ff0bae259a03ac0310092145404980110a3e060c17f9313276200c4024818305fe00441828297262607f40eb81870a56039c06d80790126199403a930d006d01d6002800f001601ec07b80bf00ea03dc0438203053e01f4340818d1f4641e484087e31da901f649f89351276161c3b6407b810e22e447a87f111e624243e0890507e60984166829f0b0e19da01bc8d111b21fb43df803701ed01e6049851f0092145400880db006210dc047818301ce0fdc1fe82ff060a4c4c9d880110a3615ec327800b00c6037409280530cf634aa024c079009202dc049807b0062023c12682e7085101ee02480b700f6003203cc04901c602dc006800f00f20d1c03dc13901f101e604980b70092094498980e300f2001428a83450022132c93084e1064e17dc2f9813b045631e4431887511b101e60028515068a0034007800b0bea0ff403c80a30a16041c08e80310bee128c2f9822702fa23640e987ec809302dc03480050a2a024c1a2800d01e201f41fe80790186012410587e110ce20dc1f480bd00f6023c0f0850a80f7024c43e886f0a2a00141a2807b011e052203dcf2106a63c3a024c093016e01f403c80c303fe01ec1fe8069000a14541a2800d01e20044995807f0266023c066828f22760924146825d09222e1c7878ee71df63cb475c845b04760a140b7886f10be20dc1a881bd0d26012428284b1085646b2066c87d100a00ec49a408f8a3e003c18f407f8186304c605913b1816303400680f101ee306c43388b9120220fc232826303824eb40ef407d816e001404983b90022147c00585150bea01f429f808f00fe030c0dd9329019a303c6068c1d0bde12b460c82850c3a306a047c3fb001a004428f85150272199c07e407d8bea02dc034800501260034008851f00161454234807d00fe04e49d885f5010e004407b931d10ce22e447a89090fe2388c0ed826307e619ac16d808f0d2a0be414e829711e64f1413c89a101bd01f605b80930022147c28a932900fa4a942f780c301ee04f460b40b783a202da07ec50b0bde17f407b822b18f503a62fa882b181a302c2af8bd0816f02dc1fd8146816f00140a085f50a2a024c1a280110a7e03a401881470a120fdc3058327029a055c071824d05d2083405b824503f2317407e8c6282af147c28a85ef2636030a0a6c5f51056304ca798c10828f001428a809303d1050628a800501260d141fe83dc8127024c2ee40fd83862f540138bdc81d300445f18c5318ea32746328449182d024e04983fd288a142407485f524be11ba06ec51b0af6115ca08409381260034008800f0016127428583f707fa0424031803103060bfc1828145052e06e2065c20120a2230c05988b4817f22f43f480370f79024e04980fd0062032c0dd8069288a0034008800b0a364c6424e85e30a164dcc06e83fb07ee0ff409c80bf030e060c07385f1060a15ec03182290c9a0a5c5f883cb0f7e15c4477845711aa23c4446861303c502fe28a853f0bea04ec09e80bf241a30ba05fc5150a7e04ec0dd8161017e21bc934834d190504f647a88670a5a241209dc01118a631d464e8c65182e4f4464c40fd81fa1772099d4a90fe103de31680f7189103ce1b6886b10ce03cc06f40fd8a120f4c24340f78c5a1a1460540f3a95e39642b640df81e63e8c0088c5d050a3b4c06f8e3281e73afc62480df1c41032e07988bd01964c643f480fd006203da07ec8bd001e0014005851507da00ec24e850b07f6232c29f852d18a503de008818305fe0c140fd82970f7a22ec01b8c5d1891038e06982df049902f616a80bd16963702065c44d0772032c0b2921501e622f498c87e9051600ec24b814b04b601a40068011000a002c03f87bd02720fcc0f3808f0d221a5435080e3047a090c63e8c5f16a20be414e827f052e22ea079c0cb089a0ee428a807b01e648540b2816b26320a8c24e850b07f614fc711823d041503ce06684ad00f6032c22683b9001a00447d1931901b617d46248c5d237a313c26291b718a1036e0f781208197032c06d80cd01e6)) (q (ReplayFast.packedGroup 6 0xb84a25807d020601e2029c00d002203fc082940b00f100de002800f0a16127401e803110ba035c25180bd1e02145401d8343156a030c01b85f5019a04cc050828f03e244ec98684c0807b003c00580590a3600ec1c280b30062147c0028515007a521c0c1818701ce0d0c0f781fb01060264285849d094617f41b285f7084601ec047403d8a16003c006800b00b2043c08680b3000e147c24e842300ce00c48fe84a70946291428a800500760d0c24e80110a3e174c0318077263a094429a8093007a31e40bf8053069e0234863409384a2291428a800500760d0c47187ed02a2501c08c85fa80ef1454002803b094e0d0c25185f702fa0db405188d480cf003c28f849d08461454002803b094e0d0c251800d0016043c01880110ebe035c392940d03a217cc2fb822b00c605f403582b480b302cc0188007001a177402c81010a16129c25180670d6e50342f985f70456061c03c4067801a0164080850b0946129c059800701264cbc03b905b069617d40334093800e02cc2ee8059001a0404285800b0076146c00884a3017a132c1c084a7148a00c404984370306039c0fd8579275d024e25184a7148a00ec0028515006600c4008807904564c3497285f30bfa4a8c98e8251100603e40558093056a08dca5e84d310d501e628f85d3045e019c0318e2f02de3862033c51f0ba608bc60140598bba003400281130062016412680c30016003c083803b0022146c10980850a16199c25384a3017a132c03c8381030e02740744059801a0014005800f020e00ec17f805907ce0bbc01d80050016020402b800d0bba044c00380110a36142c25384a3017a2914265807907024ad40334059801a00142ee81130166004402c82eb0a16030c25180bd0cc6129c2518a45002217cc0fb8f2b1dca0a1477c4059800a177401d85150066074417f82fb0016003c0068107016600c4003803b0a3e146c05d80ad175a027c02c82270afa03042d688030c7e1ab42e940bb80760bfc05980bb1b5e36b43f38802817700ec28d82ff095a0034002800b01760e04262850b094e1274089807902aa4a8c40140bb85e600ec17f82c9095a001c00680f10022003c002800b0176367c6c58ddb1b7e372414283a7077a210c49381310d861eac37085d5235e09446e68113083202f205dc03b000e004440184370b5e14dc05085f517d22f7c5f083bf074d02de01d8d79011635cc6b883bf118102ce35680b70b7e001c00680f1002202f411580d511de1fb4471849509be037c73c8e291c76393c31b8639050a39cc46a80cb01b6206408b86af0daa02ec059825d047a0a4205dc03b11c200c45d880e310ba239c05d85d509e211b206dc22b001a004407f82b701b603ea065c22b11de238c26f800d01e20c6406584350906206206fc5bf0456001c47780df11c600ec005842d01e618dc0728e531c6a392492b8551065639341c392f881cb16fc115800711de02f406f88e3085a03cc31b803b001603942e48e3f0656495c1c382591c7103ce11580111cd238cc52291d910c605bc60340e5a63e037e0088e071c3a539470440d5817a02dc00380d501ca037c70540e58436392406fcf01148903562df8cf3063210b40728965004e004470e8551211e004470e803b0016146c1c28961096a383a05bc5bf04561ab405b8801015e238a065c0310a36291419584a725d2183429b8578816f16fc35680bd045610cc218842f016e02f628f800f0bba107a05bc50b0076001428a84a7093a0d0c522940721fd02ce46889070b8223fa051c02300223f6c80d82851f8d023e0088e431c5e3a2469f83f51d0d015e1608057176901ee11580bd019601ea031c22b0076001428a803310c61bbc01e4053807605fca03865f03b21fac6844049804e405a003cf01252a012484a8006806f1454002803b068603dc0bf8c12800f02dc15f800f0092172c029808f024a00443278031000a182c94e8187000e503c03180a304a200dc2fa80f711fe02cc3f840b78bc20122051c51b00b2015c2bd408f8092178415f80490b9608bc2858063801e00ec28f8005093a17f4a07841f030e0db4128887d0fc2130443340538092172c15f8031001a003c002800b058a0ae4083850b093a12ac2f985fd045e503ca06818706da03cc3f04049857e00ec00680110a3e003c005851b0c9a192c17d8305058a0ae4161810d0a16129c24e84ab0946107c522822f09960e0492d856f01aa01242fb8665039e200c05e86b31d05012628a800500760d0c0c380a301f900ee00680050a2a012427e9295016e037c27e929500c600ec15f80310022146c1fd83f707fa023c2bd80530c96193c2e58305045e060c2fa8bb681bf13f494a806300760afc01880490022145487982c3252e193419385cb045e037c28583fd021214fc2fa860b08fe095206fc049001e001424e85f3281d00ee27e92950092003400285150076037c1b080b681fb17d412a40df89fa4a54024800d000a14540da808f016f142c24e8345016d023e031800b07ee51fa01dc03b06c2037a01dc06309fa4a540188049001a03c400780050a2a142c245849d09460d1408980d7011e50342fb85f3030e05f411588d90fda2234477881911c6218c117826300760abc26f916281bf018c27e9295006201241dc800d0022003c00283fb07ee0ff40c5805301ba) (ReplayFast.packedGroup 6 0x74429781390101003e0c380350052001c284803b001a00440078005001600dc02582b507da1edc43b888303a200f49948069010204e44358887019e519c16883092626216c861886709fe0a843f0887304ba0ffc14a85f504be31da025c187006a00ec008800f000a002c02583ed265201b2025c037030e00a400385090076004428f80050a2a04ac03a820b00aa033c01e932906124c4c861804f07fe0d0c2fa813b1c4604f4305860d047a012c6178c5d0d360c84599404f807601540e880cf0da6001c0089329062e0c1401e800d000a002c28d85150702062c2bd804f0c9e1a6406e8bf1089e01440d082750f990156014803b000a002c28c8802809f002c01d851b070200d40068011031615ec09780cf007a4ca418283170c9e013a01bc187006a001c01d800d0022003c005851b080e100c1c0832700ee018404a807f00ba00dc401806d062e157401e8107240a013e06e825717e100de003851b030e00d4203800b0076100c1c08077012a01fc02e8327011d00d6003803b000a002c28d81bb006a013c0308083012a046c4018407080601fc193805d006e01540c3808c80ab00d4003800b037600ec0028083009e021a01bc035000e002c0dd803b000a020c203804f00c2200c28a8368806b06ec01480070076004401a80f500ae0164018805b00c6063c0328407006e02b40b78ab51f4641b4142805480cb015c014803b00ca021428e80ac80cb001c28a853f081217d201bc029000e00ec005851b080e0ffc0568381028a144c01b406380b201ea02dc0070076001428a8baa80b3015c01d81bb0052004435e846700b2200c98d86630cce0bac2f180c280b31af401d80070016146c202840107020c9c031405780524c6202ac03b122601bc3e140358376001c01d803500aa101c02b80ad0032022a02bc00700aa101c0dd803500ae00a401d931b100601f202ac035030e00a400380590806015202cc515000a00ec1a181bb006a015c0c380290016146c1c0832700b207e498d805b01f1015e0c38029000e10142048055a63217d201ac24500ae00c6014801117ca315c6338ca108923062014c00b0076146c003803108020e0400684090052001494a8405064e14541a181d1006a01542fa80571182217c27485a10b4e133409740578d7a048a02ac035007600340038031081200a4005851b08020e0428a8005080a0d0c0e8809900e207f40c1826504d6034c070806b04064bcc4894035806210dc01d800d000e00c4204802903a2002c28d84010702001494a84050a2a0d0c2fa8be51916324c01a83c10f9900de01a87b680634a54003850907c200ec0068521001e0014005851b00e200dc20384030702021c0499023100601940cc805700fe061c15a80f900ee01544078873110621dc44384970296139433784f705b600c430585d513d9019601d80710126200c0069023006e021c005851b000e100c1c08515000a101c1a1801100ba02240329205030e0ad494380771baa02448584093806e4a5401d800f000a07442ae80d901a1022600380370a360174043800b0076100c1c08407064e0224047c2b5011b21cc42d846b1fce1aa2044c037030e021e0038515080e14fc042c1fb024101fe00384030a36047a01bc071252a001c1f0803b001a0044005851b010e00a40e88803006e01f4295807f07fe0d7c1c08099010a0ddc0568035026e1f343db87bd0fb61ebc3eb930303b613dc16d82630eee19dc3d1829d0cba0a5c13d87c2806b00ec01a88c110be42cc64583c1192500d601d806f0ffe21dc01a8c570386319a042c03b001a00a40e88071100600dc03e853d00ff1454096407d83a200ec00780050016061c15a87b710ee0fb4037807b8ace022a01bc03b001a00a40e88071100601ec03e81d100222f9462b8c7718ce328401881c3050a060c01b88ba80e3004433382f100e101f601d800d00520744401815f0076003401481d1100601ec94a80070a120044005851500fa01fc20e803103060c1401b808503020e7c3278091216e425c85083c1074d021603e818f0022146c0428579057e19342e581250f3608bc0e18e40810b074411c815301121eea03fc18f03a2003428d818b0af6007c11c407d83a2001c006851b017e1ef41ff8089031615ec11c407b8076003401481d1252a001c008851b00f617d403c83ff031615ec0ca80ad026e199c40186a902a602240c787bc80f700ec006802903a201ec09b8071053101ee0e8803b0022199c4018be518ae310463b8c6719420a140e188bb298201f445a40798fca1eec01a885a80e34a540068011001e00141b8811280b3145429f803b00ee07e402c8957125e21dc296809b0359016603b85150a7e001401d834300ce01e44378837069a01c402c407983a21454002803b068601e442281cd00e2362c0b880b680f30d34296805900e2215203bc1d10a2a14fc002803b0686230446588bd10be14b4033cdc500ce449c1e0911c80cf0f1c1e2911080c71454002803b06860d8c02c812303f20efc1a7892e80b307cc6df4053836a1af42c88d0b1111001e2998006807b00dc01d82e1019e084a003c031007a001c0c18037802201fa003c03d016600c4003803b001a001400585151e020d0c285849d094602f4522805300b2044c04280e3006e17cc2fb8a85036d0166029800d0022))) (q (q (ReplayFast.packedGroup 6 0x30e201bc3971c1d0056044800f00b2497c00a8e0b1c2e152c01b8e1b047e14ac1b6921e806f385c295800b006e0db40ea8e14802b003c00a917880f70f14a784015802e022403d800f002a12dc02a80a5001e30c462082cb1811005600a809a80f7003c02dd35b1c210166007809300f60164706936700b6385a02cc00f0126022403d805924be03347f0805b1fd1016602c8f3700fe3d0202cc4b7002a026404e8059077e1c7439091610e660ccc8fa8414813b14ac05e900f010640540778431236a3f1204dc0170a5602846208c3f0a96020c9428c42813314ac1ca8ff51fe6152c04192851fed01ee049925f0112003c04c8e0d1c16385c230807a813308f4007809908c23fd400782351f7902660588a3f082602bc06340938112003c7088fef004a3f8c0498e8b20021c4c36e914b0a05024e0078e11004a3f8c7f78089047a400438986cf02d20714281408f87563822044c00f1c12003c1d5408780464d4a041c5550105021611e815a80fb010c009400f801e0064011807d1801004e189802b002501de293807680fb023c8e1407786ba2e4a033c01906d5016e25b917a80b30efc4fd404f8b7a00b423d841f0a7250ec04e8b5480972e5c027843f0876014c2858401096501067208021878a0b9200ac54500ed003e00c8bf2801b0f1c0e58058801716e4294804a8013002c051809b0ab2130c00a9306800f16f4261855900124a841c2800708364784522400b801a003c02085090136002c01083c31fc50086005809b16d9003e005809b001a15640428b9c801b002c04d80b280170034005800f274200561d19178801b002c00793a107464dbc1dc86d9062a00540068063004e442c9159228801b4e841d186d9004e0aec00c8bdd001a320200ac00b001e4e841d186d926de0c5400a83d500c6497c882910321763bf42a0823d2382453c8c69082802b002c00793a107461b6400a8021004e07e488591a923821d8c8a7867902d208f404440218016003c00a93a107461b640138d9320e602ec88591a0802b002c00793a107461b6400a802700c2021a00ad3a10746067498b934a801f002c05b8559001e005404c8f34802b02dc8f9800f8016156404c80b700b5002e18a807d0042003c061800b26de0ee4031809f00ce005400e8c0908c208f49fa921480cf33c40498ccc801f008403e80b70ab20304061800f194e33540e1936f27420ee41d08ce319de0dcc67a85b900ce33b43b88cf0801f003c01093a126de0fdc19683dc801f01f405b800e818701f4670402180fa033c010808b07290086067807d01864dbc1ea8ce700423f82067c07d0182002c9b793a107720e8422a8ca719e233bca7894f50a2e33b2005c07d016e002a060c07d0181033692f8ea8818702dc03e93851e69024e0e2823d08c2485203ec0b7012601f49d083a1003e00645de8bc9030a2f2a05dced72336422205bc09b22f202dc2ac8098816f02ec04d80b70506030a065ceb322a6403a061d147017903069bd9382817f437c75c40bb8136156405f80bb01323f3205fc09b013d02f622a8cf08177026c8b440b781363382059c45519d502b60bc91c28157329c00e8d348147026c050c455079232ea04fc45519c50106020855909c2297c1c0409d85fa050a044cf030112352a04dc08d0ab24d5404cd27526220f0a04ac01f0046328a049c027270102461e394f0800f0e6c1d084c3012200240034091a4824aaa047c15922ad023600c8023003e2eda045c3d50056053c8bf83408113070c0c94087a10636c4880910302e2151c250400d83460032042c3a324ea4c1c4f9832681070eb4393408188a2465203fc3bf0a961e1a03ec0230e1501ee1df926f084a0cc203bc077234d01e600b8df280ef10948be832a80eb11e41cc92ca80e310ec0f6406f8056025a036c4d126090016002872280d7001419c4069800a45ca033c00516e900fe002803e80cb00140764063800a1e2a030c0050f01017e002833a80270014009405d800a148a02dc027184d01663b7915880ab0154028405784b2475c99040558032008c5f64053a4721cd42b54051871637c2027c4811e7900c601880348097001418891cc807b164c3654029805600a41a2403b805a11ec05394da80730cd499640378a52000c1a282a7248500d62fc845d07325334019403188e210fc240850a805303ac1a140119852005c6fd400f803a37c2006c5471675002e6f8801d19a9001e1db83b30876156499d4005800e00ec0068011000a002c28d8515001e015c01b80390a7e3cec20383ff070200a40e8803d2652020409c80cf28ce0c140c5857b0c9e03745f8811d00f23f9c695844f00d900a6005803b0a36001c00780370a2a00e429f83ff0702101c02b805b006a00a42848011000a217c04190b3013200c440180550cc6017c39280ad02ae2f4201cc037001e14ac0f28085006a232c014803b001a03c400880050016144c3de8083028a199c41d80ad100624844674037801e015c02d8035000e00ec0068011000a002c28d8595080a102420085a10b4e00dc19383812256230404180bf013200c43628039025e062c444816b00a6065201cc00b0999003e01a800700760014005851b0a2a061c0078405081210041a18327070200dc46087bd10be22f4041803910ea019a01bc007081200ec00680050016) (ReplayFast.packedGroup 6 0x940018031002200a401a8027000e03248ca4035800e0202008c03f004a000c018804b0082004486f80348083123400780550172032a01fc003013600a6000852706ba00a2018c001005602ec1ea84c7242d000e0019167000600c42a68097038a00fc77991c1229e48bc607403f800600c404b93c7292900c62d48003800200ac032802500060114018803f0082001c0238f25228608f4931404784be01c2020c003004a00c401f800f0082405c022825f00ce183c023801117123e5c02c8f9a808f003c3078b910dca47940628ffd202a0164804403f9c82005c6334031804a00c4007803e808310fc019403f80aa454c05f4033948a15a4a764031800601140128033006200fc0238040807f00fc7474045800200ac02283d5288201ac24d40478062011c84e90af1ec60a1c0494047806208fc3ba921f02e20322019c0250006003c0238fc90002022c11f80331db63b942a5806c8067003c000808b1f7e152c01940478002022c23a873b291a003c0238e3d002e3192023c23f04a6487a012c00100560194001804720d640a47a8825f05060094000808b29be414a023c00300f23a3475e8ed1050615340468ecf0b6e10fc0238ec5010a3b4c25d861b08ba1c841c38088811b0a0c8c78ea2810b11d405c8eca80f33e8c042854d0e7a01e4610400380060f94001916b011a017400193c70229023600193ef20e501765cd8003800200ac001805d1dc63b34792806500cf08fc74e926305063c9c8ca806727990176000802b00ca0172036d3a91bc10176001805d1d3e3b449fb8ee680bb1d1c11f8235016d000e02e800280b3154c02c4025a4c641b2001c0010056019401080470006097c012806c80e3498c8ca82831f3d00960078fe9003600946158283232a154c738406d9ea2414c14194de80cf000402283d509864f0202ec0010056026c032805c80a7454c9e88fa0808f014c023405d80ba04fc02fd153087101769e3854d0e7a1c6a029c50f000200ac02283d507021bcc201850b08e2129c1a0404780020f54119922c80833da485c823d14a9001e2a98006807f00c476d8ed51dce3ba41438655082d00ce1208763040a1bb49bb8e0723963f1a018c54b000d007e0008069270d001e01f913f0a9a44ba000c099000e000419283a30129001e04c8007003e00041928033008e00241d183a10a8600c475c9017273a3f72018c00900623a9c75d80411d6900c60048543048e49dc05e4001800200dc00fc00f000f001c04c801f064a0e8c1da401f800e00047d540078132001c01883250746007c023c32528821e94051833f064652da00fc01f1a0900c6000830e800f02642ea805d008e0f5c192838707460e84003803300ce014c2ea803100bd019e00f8d0280bf017c8c08067206633e481a81a902c5019e0338ed31d1a3b2c9af8ece80bf4894833919080670c941eb9441014e00cc2888705083d00ce01680a700664d341bd805e806300c421f869b06b609ba033c5d502ce02c47a94007800e4aaa02ec00117f5013e2a8915e80930a240d34041847e474201fc551227d00ee11e91d0806b497c883402180924432001d3ed21110006189803b0b7a0084294847900024e1c0258075006a000c02e8ff9260a1894038400180760084a1c84790b7a026403a80010006107c21d850b06b20ea419f83fd29dd0086010802380462fd400c8e088047008c1d540218076013c010803f0046005c604403fa6a63772010c021007b0234050402180760264055803f00aa00f40108446807f492c8a6803f0876142c19e84be807b02ac02a803d0043008c00b8c41004230ba01ec03d0ce6010201ece2d1c3e0f149d5403b86de00f4036842706de00f4036806701a214a42dd803b08b2026c22492228137497c057406d88f214a4054806d0006026c96540a98a5211e401a8b970b7602a420f843b03da05dc3334099a6aa45e201ec03d06de02cc213803d014e11ec1b78099007a4e1c03080552446034406080af0ce6033a057c0af18c10306013801b188a19cc618403d807a02ae055830717a902ae00c80171a69025604a80aa816f4fa476b40979892005c710408598b6005c7184053812e17e40294067a4be02da01ec03d07ca019c0428087a6ba3022042c36f1e26008c91a8dee80cf021c751403d819a02140338fd91fbe3f741e281cb007a4962033c067010b021406080c3273a4062061c23d0892030c00b8c308187474470b408581860212066c0cd1f4a033403340d1a6da45b2066c6532446033400c8023180d0336011801f00322edc16b854f0482033402a803f0bf2316410240cd82520a1c06640cf858e3fb2066c4bb0411031e14291468167029c23d80998132144421180b31ff1030e2a9854b0a9e42da060c54b0a9e406204cc11123fe4d32029c0530a2e02640c840bb88e2099a05bcc85002e39a2059c357087613e2027c47b014e453402740b1a0de4f2c83840af802e38da029c3d700a501d62948074814b0e8427340a38a520eba025c10b0095027e95984dc813b0e848f4409b8a520c2a044c54f06e9011e111804680a72e5c044809b00a502262fc808881370d745b884b28133014c1c483090c11024e25d84c881131a1c21f848107b5016611f82052306299c2ed921f042e084416884f302ea12ba00ac00f001200547fe8fbf015a)) (q (ReplayFast.packedGroup 5 0x3602d8027004a00740108051001a001400b8e07003200b400d400d98622fbc0068bd4804f02640128003004200940138057006d009e01580050035003625c8549009207240064025800a0e4200ec005003a008c04c80210722000c00381ab084a00ca00fc37d015500760028037003a008c0558021007a194c1c880610076021a00ec31500c6008c0108653010e006c9e8802b1f79006e04c803d00d60e42008cc2f17aa30e461f807b1879003636e804d235602d496140058132465c002800d00fe3efa006c011001900666ee91531c0900462a691d2801b00dc002c007001a00447d98fd9001200640049019050a46443b1921b0e6619e475a91bf1af2385c00e8cf1074646c4002845d084a3d0496190008023004400d8e05074a0ec200dc0111c0a00447d2800d000e006c7dc84410761006e2a6828524c646448c08207042a083c2a687630cf23ec45c78b8b2292071c0df8b790dea007466f83a3280611741a48fad0aca00e41254011801a004401e83a3280646c422e8349084a17c400f4011800e002400d900d0012004200dc08f018e001a006c007001a3ecc0128fd8801b194c003801b004600341d2803c801b00242a68657018e387480982cf043a102c102801d047a08fc67b8ebb277e40740028525001a35ea00dc08f000e006c7d980259c2e03bc0048019230a406200dc01b074a0ed400480a509d6027c3fb83050c9a027200dc0250a9a023c0138e051f5a3ed47d88faf230e102c6b792850b2e09dc141876f08c212b4797801b1d461d7c6b44027804a15340478009004e00a470e900d200a404c167928501222d5c8c38f45095a35ec91e8eba805300a41b691c280530a142a69186804f0714027901a804b153404780251c0a3ed48c3828505063ee44f28f2e804b00240638011201900861c98e1c803f016c38782d880370f1c9774019803240642a68fca803315442a48fc4802302b462340079862005c70340038002016c00c8bfd000300440008003014e001a008c003014e007a003c0050079000e0018007172e0262003c0030a5200040158479068a01d42538ba480070044003800300520452008c0070022000c0148eeb0036303a008c00722ce00fc000802b0006149c0108247038a496436586cd24421e242808021007e000401580030a4e001c008802927e2124c86590c5038a496422186cb089a48845d14021800600a402e401180960342003c003004a001c0088ee71e4a0714010804f1e59008602591ce8023001c0128003000200ac008802700ca00a40298020804f0044025800100560084032804b00bd0046014908c800f00040158065007e) (q (ReplayFast.packedGroup 3 0x194a000c00f232e00140008023013200240098025001a001c00a80030016005c02a8283096e0062005c00306de2fbc0088c2f00163114139803d0106310a00bc03d002e02ac329806106da0f140e48087005e01ca00ac00706ba00545ea858f187e4a3401e401586ba00f400b80ab251a163c70a4009801a194c00480368027008c00380990a9a004c012802b001a022c02a8003006e01dc1418015228e30ba00ac03d003601a2009c09900860094006801d185e01bc61e801500250076012800d00de01f400dc0170ca60054709400d800a0034000c00107210036011800d003a015479c8027276e00dc00cc01f000d) (ReplayFast.packedGroup 0 0x10b32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32744 : (runProg 6 (evenMask 217) (s32744,get4 s32744 0) p32744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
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
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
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
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h74 h82 h83 h85 h89 h110 h111 h114 h119 h124
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have good : Claims4 f s32744 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4094,(R (R Z7548 u82 82) u119 119),(R u65 Z24 65)⟩,⟨Z1250,Z4941,Z1250,Z1250⟩,⟨(R u112 Z2070 112),(R (R (R Z6760 u68 68) u74 74) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u124 Z3094 124),(R Z7200 u74 74),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z348,Z4294,(R (R Z7641 u85 85) u89 89),Z348⟩,⟨Z1477,Z5236,Z1477,Z1477⟩,⟨(R Z2236 u111 111),(R Z6843 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3337,(R Z7284 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z648,Z4490,Z7735,Z648⟩,⟨(R u96 Z1646 96),Z5522,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2460 48),(R Z6966 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3614,Z7356,Z3614,Z3614⟩⟩,⟨⟨Z1014,Z4736,Z1014,Z1014⟩,⟨Z1920,(R Z6243 u83 83),Z1920,Z1920⟩,⟨Z2789,(R Z7098 u83 83),Z2789,Z2789⟩,⟨Z3842,Z7450,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4148,(R (R Z7568 u83 83) u85 85),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1328,Z4970,Z1328,Z1328⟩,⟨Z2134,(R (R Z6780 u68 68) u83 83),Z2134,Z2134⟩,⟨Z3135,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3135,Z3135⟩⟩,⟨⟨(R Z404 u68 68),Z4338,(R (R Z7663 u85 85) u119 119),(R Z404 u68 68)⟩,⟨(R u32 Z1521 32),Z5335,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),(R (R Z6880 u68 68) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3434,Z7306,Z3434,Z3434⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4536,(R Z7792 u119 119),(R (R Z720 u74 74) u110 110)⟩,⟨(R u2 Z1730 2),Z5620,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u113 Z2520 113),(R Z6997 u119 119),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3666,Z7386,Z3666,Z3666⟩⟩,⟨⟨Z1101,Z4785,Z1101,Z1101⟩,⟨Z1956,(R (R Z6385 u82 82) u119 119),Z1956,Z1956⟩,⟨Z2878,(R Z7115 u85 85),Z2878,Z2878⟩,⟨Z3879,Z7488,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4210,(R Z7594 u83 83),(R u65 Z227 65)⟩,⟨Z1376,Z5014,Z1376,Z1376⟩,⟨Z2176,(R (R (R Z6802 u68 68) u82 82) u119 119),Z2176,Z2176⟩,⟨Z3184,(R (R (R Z7234 u74 74) u85 85) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z522,Z4390,(R Z7691 u89 89),Z522⟩,⟨(R u96 Z1559 96),Z5383,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,(R (R Z6906 u74 74) u89 89),Z2319,Z2319⟩,⟨Z3464,(R Z7322 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R Z773 u111 111),Z4590,(R Z7849 u119 119),(R Z773 u111 111)⟩,⟨Z1813,Z5797,Z1813,Z1813⟩,⟨(R u49 Z2682 49),Z7053,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,(R (R Z7407 u82 82) u119 119),Z3733,Z3733⟩⟩,⟨⟨Z1159,Z4817,Z1159,Z1159⟩,⟨Z1990,(R Z6721 u68 68),Z1990,Z1990⟩,⟨Z2965,Z7142,Z2965,Z2965⟩,⟨Z4002,(R (R Z7505 u82 82) u85 85),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4260,(R Z7618 u83 83),(R Z295 u66 66)⟩,⟨(R u32 Z1425 32),Z5117,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,(R (R Z6819 u68 68) u85 85),Z2204,Z2204⟩,⟨Z3250,(R Z7252 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z588,Z4438,(R Z7709 u89 89),Z588⟩,⟨(R u96 Z1600 96),Z5441,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),(R (R Z6947 u82 82) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3528,(R Z7338 u85 85),Z3528,Z3528⟩⟩,⟨⟨Z941,Z4654,Z941,Z941⟩,⟨Z1852,(R Z6119 u83 83),Z1852,Z1852⟩,⟨Z2750,Z7075,Z2750,Z2750⟩,⟨Z3773,(R Z7427 u85 85),Z3773,Z3773⟩⟩,⟨⟨(R u32 Z1212 32),Z4906,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2030,(R Z6740 u68 68),Z2030,Z2030⟩,⟨(R u124 Z3030 124),(R (R Z7176 u74 74) u85 85),(R u124 Z3030 124),(R u124 Z3030 124)⟩,⟨Z4058,(R Z7522 u82 82),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4106,(R (R Z7553 u82 82) u119 119),(R u65 Z28 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4945,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),(R (R Z6765 u68 68) u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R Z7204 u74 74) u82 82) u89 89),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z354,Z4314,(R (R Z7648 u85 85) u119 119),Z354⟩,⟨Z1486,Z5271,Z1486,Z1486⟩,⟨(R Z2241 u111 111),(R Z6851 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3385,(R Z7291 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z666,Z4510,(R Z7755 u119 119),Z666⟩,⟨(R u96 Z1652 96),Z5588,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R Z6972 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3618,Z7361,Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z4740,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z1927,(R Z6333 u119 119),Z1927,Z1927⟩,⟨Z2797,(R Z7102 u83 83),Z2797,Z2797⟩,⟨Z3855,Z7454,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R (R (R Z7574 u83 83) u85 85) u119 119),(R u65 Z125 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4982,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2141,(R Z6785 u68 68),Z2141,Z2141⟩,⟨Z3152,(R (R Z7220 u74 74) u83 83),Z3152,Z3152⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R Z7670 u85 85),(R u65 Z450 65)⟩,⟨(R u32 Z1531 32),Z5345,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R Z6888 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3445,(R Z7310 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z735,Z4552,(R Z7808 u119 119),Z735⟩,⟨(R (R Z1762 u66 66) u114 114),Z5637,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2615 113),Z7017,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3675,Z7395,Z3675,Z3675⟩⟩,⟨⟨Z1114,Z4790,Z1114,Z1114⟩,⟨Z1963,(R Z6525 u89 89),Z1963,Z1963⟩,⟨(R (R Z2887 u119 119) u128 128),(R Z7120 u89 89),(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩,⟨Z3884,(R (R Z7492 u82 82) u83 83),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z247,Z4218,(R Z7599 u83 83),Z247⟩,⟨Z1383,Z5060,Z1383,Z1383⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R (R Z6807 u68 68) u83 83) u89 89),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3202,(R (R Z7238 u74 74) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z544,Z4402,(R Z7695 u89 89),Z544⟩,⟨Z1572,Z5397,Z1572,Z1572⟩,⟨Z2341,(R Z6914 u74 74),Z2341,Z2341⟩,⟨Z3500,(R Z7326 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4602,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,(R (R Z5973 u68 68) u82 82),Z1818,Z1818⟩,⟨(R u49 Z2692 49),(R Z7057 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3756,(R Z7413 u83 83),Z3756,Z3756⟩⟩,⟨⟨Z1164,Z4829,Z1164,Z1164⟩,⟨Z1998,(R Z6726 u68 68),Z1998,Z1998⟩,⟨(R u124 Z2973 124),(R Z7148 u119 119),(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4012,(R (R Z7510 u82 82) u85 85),Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z300,Z4268,(R (R Z7627 u83 83) u119 119),Z300⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5150,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2209,(R (R Z6827 u68 68) u85 85),Z2209,Z2209⟩,⟨(R (R (R Z3262 u111 111) u119 119) u128 128),(R Z7256 u74 74),(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R (R Z3262 u111 111) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4448,(R (R Z7714 u89 89) u119 119),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1604 96),Z5464,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),(R Z6951 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,(R Z7342 u85 85),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4674,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1867 u68 68),(R Z6155 u119 119),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2757 u50 50),(R (R Z7082 u82 82) u83 83),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3799,(R Z7432 u85 85),Z3799,Z3799⟩⟩,⟨⟨(R u32 Z1219 32),Z4920,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),(R Z6747 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u124 Z3034 124),(R Z7181 u74 74),(R u124 Z3034 124),(R u124 Z3034 124)⟩,⟨Z4066,(R (R Z7527 u82 82) u119 119),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R Z7558 u82 82),(R u65 Z32 65)⟩,⟨Z1311,Z4954,Z1311,Z1311⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6769 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3108,(R (R Z7208 u74 74) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z379,Z4322,(R Z7652 u85 85),Z379⟩,⟨Z1502,Z5318,Z1502,Z1502⟩,⟨(R u48 Z2249 48),(R Z6858 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3394,(R Z7296 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z671,Z4520,Z7770,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6978 u85 85) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3645,Z7370,Z3645,Z3645⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4744,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1932,(R (R Z6357 u82 82) u89 89),Z1932,Z1932⟩,⟨(R Z2810 u51 51),(R (R Z7107 u85 85) u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3869,(R Z7470 u119 119),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4174,(R (R Z7581 u83 83) u89 89),(R u2 Z153 2)⟩,⟨Z1360,Z4993,Z1360,Z1360⟩,⟨Z2146,(R (R (R Z6794 u68 68) u82 82) u85 85),Z2146,Z2146⟩,⟨Z3156,(R (R Z7225 u74 74) u83 83),Z3156,Z3156⟩⟩,⟨⟨(R u2 Z474 2),Z4362,(R (R Z7678 u85 85) u119 119),(R u2 Z474 2)⟩,⟨(R u32 Z1535 32),Z5354,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2301,Z6896,Z2301,Z2301⟩,⟨Z3452,(R Z7314 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z748,Z4562,Z7817,Z748⟩,⟨(R (R Z1787 u3 3) u33 33),Z5671,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u60 60),Z7030,(R (R (R Z2650 u50 50) u51 51) u60 60),(R (R (R Z2650 u50 50) u51 51) u60 60)⟩,⟨Z3701,(R (R Z7399 u82 82) u85 85),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4800,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1972 u110 110),(R Z6553 u119 119),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2892 u128 128),Z7128,(R Z2892 u128 128),(R Z2892 u128 128)⟩,⟨Z3976,(R (R Z7496 u82 82) u83 83),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z263,Z4234,(R Z7605 u83 83),Z263⟩,⟨(R (R Z1410 u83 83) u89 89),Z5082,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2192,(R (R Z6811 u68 68) u83 83),Z2192,Z2192⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7242 u74 74) u89 89),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z559,Z4422,(R Z7699 u89 89),Z559⟩,⟨(R u32 Z1576 32),Z5418,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6925,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3506,(R Z7330 u83 83),Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4622,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1825,(R (R Z5987 u68 68) u89 89),Z1825,Z1825⟩,⟨(R u49 Z2699 49),Z7061,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3761,(R (R Z7419 u83 83) u119 119),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4839,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2007,(R Z6732 u68 68),Z2007,Z2007⟩,⟨Z2991,Z7157,Z2991,Z2991⟩,⟨Z4024,(R (R Z7514 u82 82) u89 89),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z320,Z4276,(R Z7631 u83 83),Z320⟩,⟨(R u96 Z1456 96),Z5164,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,(R (R Z6831 u68 68) u89 89),Z2217,Z2217⟩,⟨Z3318,(R (R Z7268 u74 74) u119 119),Z3318,Z3318⟩⟩,⟨⟨Z618,Z4466,(R Z7720 u89 89),Z618⟩,⟨(R u96 Z1608 96),Z5509,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),(R (R Z6955 u82 82) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3566,(R Z7346 u89 89),Z3566,Z3566⟩⟩,⟨⟨Z993,Z4702,Z993,Z993⟩,⟨Z1873,(R (R Z6185 u74 74) u85 85),Z1873,Z1873⟩,⟨Z2775,(R Z7086 u82 82),Z2775,Z2775⟩,⟨Z3821,(R Z7436 u89 89),Z3821,Z3821⟩⟩,⟨⟨(R u96 Z1235 96),Z4925,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),(R (R (R Z6751 u68 68) u74 74) u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u124 Z3080 124),(R (R Z7188 u74 74) u82 82),(R u124 Z3080 124),(R u124 Z3080 124)⟩,⟨Z4074,(R Z7533 u82 82),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4138,(R (R Z7563 u82 82) u119 119),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1315,Z4965,Z1315,Z1315⟩,⟨Z2110,(R (R Z6775 u68 68) u119 119),Z2110,Z2110⟩,⟨Z3121,(R (R Z7212 u74 74) u82 82),Z3121,Z3121⟩⟩,⟨⟨Z395,Z4330,(R Z7659 u85 85),Z395⟩,⟨(R (R Z1517 u85 85) u89 89),Z5330,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6870 u68 68) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3424,Z7300,Z3424,Z3424⟩⟩,⟨⟨Z695,Z4528,(R Z7778 u119 119),Z695⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z6989 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,Z7376,Z3654,Z3654⟩⟩,⟨⟨Z1095,Z4761,Z1095,Z1095⟩,⟨Z1950,(R Z6363 u82 82),Z1950,Z1950⟩,⟨Z2843,(R Z7111 u85 85),Z2843,Z2843⟩,⟨Z3874,Z7482,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z160,Z4194,(R (R Z7586 u83 83) u89 89),Z160⟩,⟨Z1369,Z5002,Z1369,Z1369⟩,⟨Z2162,(R (R Z6798 u68 68) u82 82),Z2162,Z2162⟩,⟨Z3165,(R (R Z7230 u74 74) u85 85),Z3165,Z3165⟩⟩,⟨⟨(R u2 Z479 2),Z4374,(R Z7687 u85 85),(R u2 Z479 2)⟩,⟨(R u96 Z1549 96),Z5373,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,(R Z6902 u74 74),Z2314,Z2314⟩,⟨Z3458,(R Z7318 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z764,Z4570,Z7832,Z764⟩,⟨Z1797,Z5757,Z1797,Z1797⟩,⟨(R u124 Z2672 124),(R Z7044 u74 74),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3708,(R Z7403 u82 82),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4806,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1977,(R (R Z6717 u68 68) u82 82),Z1977,Z1977⟩,⟨(R u113 Z2930 113),Z7138,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3988,(R (R Z7500 u82 82) u83 83),Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z288,Z4250,(R (R Z7614 u83 83) u119 119),Z288⟩,⟨(R u32 Z1414 32),Z5095,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2199,(R (R Z6815 u68 68) u83 83),Z2199,Z2199⟩,⟨Z3232,(R (R Z7246 u74 74) u89 89),Z3232,Z3232⟩⟩,⟨⟨Z563,Z4430,(R Z7703 u89 89),Z563⟩,⟨(R u32 Z1580 32),Z5432,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z6935 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3521,(R Z7334 u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u2 Z895 2),Z4642,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1845,(R Z6035 u74 74),Z1845,Z1845⟩,⟨(R u113 Z2724 113),(R Z7070 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3765,(R (R Z7423 u85 85) u89 89),Z3765,Z3765⟩⟩,⟨⟨(R u32 Z1203 32),Z4867,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2025 u111 111),(R (R Z6736 u68 68) u85 85),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u60 60),(R Z7168 u119 119),(R (R (R Z3020 u51 51) u57 57) u60 60),(R (R (R Z3020 u51 51) u57 57) u60 60)⟩,⟨Z4042,(R (R (R Z7518 u82 82) u89 89) u119 119),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z335,Z4286,(R (R Z7636 u85 85) u89 89),Z335⟩,⟨Z1471,Z5198,Z1471,Z1471⟩,⟨Z2229,(R (R Z6836 u68 68) u89 89),Z2229,Z2229⟩,⟨Z3328,(R Z7277 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z634,Z4478,(R (R Z7728 u89 89) u119 119),Z634⟩,⟨(R u32 Z1642 32),Z5514,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3591,(R Z7350 u89 89),Z3591,Z3591⟩⟩,⟨⟨Z999,Z4730,Z999,Z999⟩,⟨Z1899,(R Z6194 u74 74),Z1899,Z1899⟩,⟨(R Z2782 u114 114),(R (R Z7091 u82 82) u119 119),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3829,(R Z7441 u89 89),Z3829,Z3829⟩⟩,⟨⟨(R u96 Z1242 96),Z4937,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R (R Z6755 u68 68) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u124 Z3087 124),(R Z7192 u74 74),(R u124 Z3087 124),(R u124 Z3087 124)⟩,⟨Z4082,(R Z7539 u82 82),Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R Z7549 u82 82),(R u65 Z25 65)⟩,⟨Z1255,Z4942,Z1255,Z1255⟩,⟨(R u112 Z2071 112),(R (R Z6761 u68 68) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u124 Z3098 124),(R Z7201 u74 74),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z349,Z4298,(R Z7643 u85 85),Z349⟩,⟨Z1483,Z5238,Z1483,Z1483⟩,⟨(R Z2237 u111 111),(R (R Z6844 u68 68) u119 119),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3339,(R (R Z7287 u74 74) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z654,Z4494,Z7736,Z654⟩,⟨(R u96 Z1648 96),Z5544,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),(R (R Z6967 u83 83) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3615,Z7357,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z4737,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z1922,Z6255,Z1922,Z1922⟩,⟨Z2791,(R Z7099 u83 83),Z2791,Z2791⟩,⟨Z3847,Z7451,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4150,(R (R Z7569 u83 83) u85 85),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1330,Z4971,Z1330,Z1330⟩,⟨Z2135,(R (R Z6781 u68 68) u85 85),Z2135,Z2135⟩,⟨Z3141,(R (R Z7217 u74 74) u83 83),Z3141,Z3141⟩⟩,⟨⟨(R Z405 u68 68),Z4342,(R Z7665 u85 85),(R Z405 u68 68)⟩,⟨(R u32 Z1522 32),Z5340,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z6884 u74 74),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3436,(R (R Z7307 u82 82) u83 83),Z3436,Z3436⟩⟩,⟨⟨(R Z721 u110 110),Z4538,(R Z7799 u119 119),(R Z721 u110 110)⟩,⟨Z1749,Z5624,Z1749,Z1749⟩,⟨(R (R u113 Z2521 113) u114 114),Z7004,(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3668,(R Z7392 u119 119),Z3668,Z3668⟩⟩,⟨⟨Z1102,Z4786,Z1102,Z1102⟩,⟨Z1957,(R Z6415 u83 83),Z1957,Z1957⟩,⟨Z2879,(R Z7116 u85 85),Z2879,Z2879⟩,⟨Z3880,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4212,(R Z7595 u83 83),(R u65 Z231 65)⟩,⟨Z1377,Z5015,Z1377,Z1377⟩,⟨(R Z2183 u110 110),(R (R Z6803 u68 68) u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3189,(R (R Z7235 u74 74) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z531,Z4394,(R Z7692 u89 89),Z531⟩,⟨(R u96 Z1560 96),Z5384,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,(R Z6907 u74 74),Z2338,Z2338⟩,⟨Z3465,(R Z7323 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R Z774 u111 111),Z4594,(R Z7851 u119 119),(R Z774 u111 111)⟩,⟨Z1814,Z5800,Z1814,Z1814⟩,⟨(R u49 Z2686 49),(R Z7054 u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3735,(R Z7408 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z1160,Z4819,Z1160,Z1160⟩,⟨Z1991,(R Z6722 u68 68),Z1991,Z1991⟩,⟨(R (R (R Z2968 u50 50) u57 57) u60 60),Z7145,(R (R (R Z2968 u50 50) u57 57) u60 60),(R (R (R Z2968 u50 50) u57 57) u60 60)⟩,⟨Z4006,(R (R Z7506 u82 82) u85 85),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4262,(R (R Z7619 u83 83) u119 119),(R Z296 u66 66)⟩,⟨(R u32 Z1430 32),Z5118,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,(R (R Z6820 u68 68) u85 85),Z2205,Z2205⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R Z7253 u74 74) u119 119),(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z590,Z4442,(R Z7710 u89 89),Z590⟩,⟨(R u96 Z1601 96),Z5444,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3553,(R (R Z7339 u85 85) u119 119),Z3553,Z3553⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4658,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1856,(R Z6123 u85 85),Z1856,Z1856⟩,⟨Z2754,(R Z7078 u119 119),Z2754,Z2754⟩,⟨Z3774,(R Z7428 u85 85),Z3774,Z3774⟩⟩,⟨⟨(R u32 Z1215 32),Z4911,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),(R Z6742 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u124 Z3031 124),(R (R Z7177 u74 74) u89 89),(R u124 Z3031 124),(R u124 Z3031 124)⟩,⟨Z4060,(R Z7524 u82 82),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4114,(R Z7555 u82 82),(R u65 Z29 65)⟩,⟨Z1307,Z4946,Z1307,Z1307⟩,⟨Z2079,(R (R Z6766 u68 68) u83 83),Z2079,Z2079⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7205 u74 74) u82 82),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z359,Z4316,(R Z7649 u85 85),Z359⟩,⟨Z1488,Z5314,Z1488,Z1488⟩,⟨Z2242,(R (R Z6852 u68 68) u119 119),Z2242,Z2242⟩,⟨Z3388,(R Z7293 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z668,Z4514,(R Z7759 u119 119),Z668⟩,⟨(R u96 Z1653 96),Z5589,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z6973 u85 85),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,⟨Z3619,Z7363,Z3619,Z3619⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4741,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1929,(R (R Z6349 u82 82) u83 83),Z1929,Z1929⟩,⟨Z2803,(R (R Z7103 u83 83) u119 119),Z2803,Z2803⟩,⟨Z3861,Z7460,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,(R (R Z7578 u83 83) u89 89),(R u65 Z127 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4983,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2143,(R (R Z6789 u68 68) u119 119),Z2143,Z2143⟩,⟨Z3153,(R (R Z7221 u74 74) u83 83),Z3153,Z3153⟩⟩,⟨⟨Z471,Z4350,(R Z7672 u85 85),Z471⟩,⟨(R u32 Z1532 32),Z5346,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6889 u85 85),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3447,(R Z7311 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z741,Z4554,Z7811,Z741⟩,⟨(R (R Z1763 u66 66) u114 114),Z5646,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2628,(R Z7027 u119 119),Z2628,Z2628⟩,⟨Z3680,Z7396,Z3680,Z3680⟩⟩,⟨⟨Z1121,Z4792,Z1121,Z1121⟩,⟨Z1966,Z6533,Z1966,Z1966⟩,⟨(R (R Z2888 u119 119) u128 128),(R Z7123 u89 89),(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩,⟨Z3885,(R (R Z7493 u82 82) u83 83),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4222,(R (R Z7601 u83 83) u119 119),(R u2 Z258 2)⟩,⟨Z1385,Z5073,Z1385,Z1385⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z6808 u68 68) u83 83),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7239 u74 74) u89 89),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z545,Z4406,(R Z7696 u89 89),Z545⟩,⟨(R u32 Z1573 32),Z5398,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6915 u74 74),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3501,(R Z7327 u83 83),Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4606,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1819,(R (R Z5974 u68 68) u82 82),Z1819,Z1819⟩,⟨(R u49 Z2693 49),Z7058,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3758,(R Z7414 u83 83),Z3758,Z3758⟩⟩,⟨⟨Z1167,Z4831,Z1167,Z1167⟩,⟨Z2001,(R (R Z6727 u68 68) u119 119),Z2001,Z2001⟩,⟨(R u124 Z2984 124),Z7151,(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4014,(R (R Z7511 u82 82) u85 85),Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z308,Z4270,(R (R Z7628 u83 83) u119 119),Z308⟩,⟨(R u96 Z1450 96),Z5158,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2211,(R (R Z6828 u68 68) u85 85),Z2211,Z2211⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7261 u74 74) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z614 u74 74),Z4450,(R Z7716 u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1605 96),Z5466,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),(R Z6952 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,(R Z7343 u89 89),Z3560,Z3560⟩⟩,⟨⟨Z989,Z4678,Z989,Z989⟩,⟨(R Z1868 u68 68),Z6159,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2759 u50 50),(R (R Z7083 u82 82) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3810,(R Z7433 u85 85),Z3810,Z3810⟩⟩,⟨⟨(R u32 Z1221 32),Z4921,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),(R (R Z6748 u68 68) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u124 Z3035 124),(R (R Z7184 u74 74) u119 119),(R u124 Z3035 124),(R u124 Z3035 124)⟩,⟨Z4068,(R Z7528 u82 82),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4130,(R Z7560 u82 82),(R (R u65 Z34 65) u66 66)⟩,⟨Z1312,Z4956,Z1312,Z1312⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6770 u68 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R (R Z7209 u74 74) u82 82),Z3109,Z3109⟩⟩,⟨⟨Z382,Z4324,(R Z7653 u85 85),Z382⟩,⟨Z1508,Z5320,Z1508,Z1508⟩,⟨(R u48 Z2253 48),(R (R Z6859 u68 68) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3395,Z7297,Z3395,Z3395⟩⟩,⟨⟨Z676,Z4522,Z7771,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6981 u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3649,(R Z7373 u119 119),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4745,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1934,(R (R Z6359 u82 82) u89 89),Z1934,Z1934⟩,⟨(R Z2813 u51 51),(R Z7108 u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3870,Z7471,Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4182,(R (R Z7582 u83 83) u89 89),(R u2 Z154 2)⟩,⟨Z1362,Z4994,Z1362,Z1362⟩,⟨Z2156,(R (R (R Z6795 u68 68) u82 82) u89 89),Z2156,Z2156⟩,⟨Z3157,(R (R Z7226 u74 74) u83 83),Z3157,Z3157⟩⟩,⟨⟨Z475,Z4366,(R Z7681 u85 85),Z475⟩,⟨(R u96 Z1546 96),Z5356,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,(R Z6897 u119 119),Z2306,Z2306⟩,⟨Z3454,(R Z7315 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z749,Z4564,(R Z7819 u119 119),Z749⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5709,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7032 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3703,(R (R Z7400 u82 82) u89 89),Z3703,Z3703⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4801,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z1974 u110 110),Z6557,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2921 113),Z7129,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3978,(R (R (R Z7497 u82 82) u83 83) u119 119),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z267,Z4236,(R (R Z7608 u83 83) u119 119),Z267⟩,⟨(R Z1411 u83 83),Z5089,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2193,(R (R Z6812 u68 68) u83 83),Z2193,Z2193⟩,⟨Z3211,(R (R Z7243 u74 74) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z560,Z4424,(R Z7700 u89 89),Z560⟩,⟨(R u32 Z1577 32),Z5421,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2347 u111 111),Z6930,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3515,(R Z7331 u83 83),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4626,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,(R Z5995 u68 68),Z1828,Z1828⟩,⟨(R u49 Z2700 49),(R Z7064 u119 119),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3762,(R Z7420 u83 83),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4852,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2010,(R Z6733 u68 68),Z2010,Z2010⟩,⟨(R Z2997 u114 114),(R Z7159 u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4026,(R (R Z7515 u82 82) u89 89),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4278,(R (R Z7633 u85 85) u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u124 (R u96 Z1457 96) 124),Z5173,(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨Z2218,(R (R Z6832 u68 68) u89 89),Z2218,Z2218⟩,⟨Z3320,(R Z7273 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z621,Z4470,(R Z7724 u89 89),Z621⟩,⟨Z1624,Z5511,Z1624,Z1624⟩,⟨(R u48 Z2407 48),(R Z6956 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3572,(R Z7347 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z995,Z4706,Z995,Z995⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6186 u74 74) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2776,(R Z7087 u82 82),Z2776,Z2776⟩,⟨Z3822,(R Z7437 u89 89),Z3822,Z3822⟩⟩,⟨⟨(R u96 Z1236 96),Z4926,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R (R (R Z6752 u68 68) u74 74) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u124 Z3081 124),(R (R Z7189 u74 74) u83 83),(R u124 Z3081 124),(R u124 Z3081 124)⟩,⟨Z4076,(R Z7534 u82 82),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4140,(R Z7565 u82 82),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1316,Z4966,Z1316,Z1316⟩,⟨Z2130,(R Z6777 u68 68),Z2130,Z2130⟩,⟨(R Z3130 u57 57),(R (R Z7213 u74 74) u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z400 u68 68),Z4332,(R Z7660 u85 85),(R Z400 u68 68)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5331,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6872 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3427,Z7302,Z3427,Z3427⟩⟩,⟨⟨Z697,Z4530,Z7781,Z697⟩,⟨Z1723,Z5616,Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R Z6990 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3656,Z7380,Z3656,Z3656⟩⟩,⟨⟨Z1096,Z4767,Z1096,Z1096⟩,⟨Z1951,(R Z6365 u82 82),Z1951,Z1951⟩,⟨Z2864,(R Z7112 u85 85),Z2864,Z2864⟩,⟨Z3875,(R Z7483 u119 119),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,Z4198,(R Z7590 u83 83),Z161⟩,⟨Z1371,Z5004,Z1371,Z1371⟩,⟨Z2164,(R (R Z6799 u68 68) u82 82),Z2164,Z2164⟩,⟨Z3179,(R (R Z7231 u74 74) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z512,Z4378,(R Z7688 u89 89),Z512⟩,⟨(R u96 Z1556 96),Z5375,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,(R (R Z6903 u74 74) u82 82),Z2315,Z2315⟩,⟨Z3460,(R Z7319 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z767,Z4574,Z7835,Z767⟩,⟨Z1798,Z5759,Z1798,Z1798⟩,⟨Z2673,(R Z7046 u74 74),Z2673,Z2673⟩,⟨Z3715,(R Z7404 u82 82),Z3715,Z3715⟩⟩,⟨⟨Z1148,Z4807,Z1148,Z1148⟩,⟨Z1980,(R (R Z6718 u68 68) u83 83),Z1980,Z1980⟩,⟨(R u113 Z2933 113),Z7139,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3990,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z289,Z4254,(R Z7615 u83 83),Z289⟩,⟨(R u32 Z1418 32),Z5100,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2200,(R (R Z6816 u68 68) u83 83),Z2200,Z2200⟩,⟨Z3234,(R (R Z7247 u74 74) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z564,Z4432,(R Z7704 u89 89),Z564⟩,⟨(R u32 Z1581 32),Z5433,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6941,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3522,(R Z7335 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u2 Z897 2),Z4646,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1846,(R Z6085 u119 119),Z1846,Z1846⟩,⟨Z2734,(R Z7071 u89 89),Z2734,Z2734⟩,⟨Z3767,(R Z7424 u85 85),Z3767,Z3767⟩⟩,⟨⟨(R u32 Z1206 32),Z4883,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z6737 u68 68) u89 89),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u60 60),(R Z7169 u119 119),(R (R (R Z3021 u51 51) u57 57) u60 60),(R (R (R Z3021 u51 51) u57 57) u60 60)⟩,⟨Z4046,(R (R Z7519 u82 82) u89 89),Z4046,Z4046⟩⟩⟩,⟨⟨⟨Z336,Z4288,(R (R Z7638 u85 85) u89 89),Z336⟩,⟨Z1473,Z5199,Z1473,Z1473⟩,⟨Z2230,(R (R Z6837 u68 68) u89 89),Z2230,Z2230⟩,⟨Z3331,(R (R Z7279 u74 74) u119 119),Z3331,Z3331⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4482,(R Z7730 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),Z5515,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R Z6961 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3595,(R Z7351 u89 89),Z3595,Z3595⟩⟩,⟨⟨Z1001,Z4733,Z1001,Z1001⟩,⟨Z1901,(R Z6202 u74 74),Z1901,Z1901⟩,⟨(R Z2783 u114 114),(R Z7094 u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3830,(R Z7442 u89 89),Z3830,Z3830⟩⟩,⟨⟨(R u96 Z1244 96),Z4938,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R (R Z6756 u68 68) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u124 Z3088 124),(R Z7194 u74 74),(R u124 Z3088 124),(R u124 Z3088 124)⟩,⟨Z4084,(R Z7541 u82 82),Z4084,Z4084⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R Z7551 u82 82),(R u65 Z26 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4943,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R (R Z6762 u68 68) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z352,Z4306,(R Z7645 u85 85),Z352⟩,⟨Z1484,Z5242,Z1484,Z1484⟩,⟨(R Z2238 u111 111),(R Z6847 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3341,(R (R Z7288 u74 74) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z660,Z4498,(R Z7737 u119 119),Z660⟩,⟨(R u96 Z1649 96),Z5550,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2464 48),(R Z6969 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3616,Z7359,Z3616,Z3616⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4738,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1923,Z6285,Z1923,Z1923⟩,⟨Z2795,(R Z7100 u83 83),Z2795,Z2795⟩,⟨Z3852,Z7452,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4154,(R (R Z7570 u83 83) u85 85),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1333,Z4979,Z1333,Z1333⟩,⟨Z2136,(R (R Z6782 u68 68) u89 89),Z2136,Z2136⟩,⟨Z3145,(R (R Z7218 u74 74) u83 83),Z3145,Z3145⟩⟩,⟨⟨(R u65 Z443 65),Z4344,(R Z7666 u85 85),(R u65 Z443 65)⟩,⟨(R u32 Z1523 32),Z5342,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),Z6886,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3437,(R (R Z7308 u82 82) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4546,Z7801,(R (R Z723 u74 74) u110 110)⟩,⟨(R Z1759 u114 114),Z5631,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2603 113),(R Z7005 u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3670,(R Z7393 u119 119),Z3670,Z3670⟩⟩,⟨⟨Z1104,Z4788,Z1104,Z1104⟩,⟨Z1960,(R Z6425 u83 83),Z1960,Z1960⟩,⟨Z2882,(R Z7117 u85 85),Z2882,Z2882⟩,⟨Z3881,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4214,(R Z7597 u83 83),(R u65 Z233 65)⟩,⟨Z1378,Z5019,Z1378,Z1378⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z6804 u68 68) u82 82),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3191,(R (R Z7236 u74 74) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4396,(R (R Z7693 u89 89) u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z5385,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2339,(R Z6912 u74 74),Z2339,Z2339⟩,⟨Z3467,(R Z7324 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R Z775 u111 111),Z4596,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1815,(R Z5955 u68 68),Z1815,Z1815⟩,⟨(R u49 Z2687 49),(R Z7055 u83 83),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3737,(R Z7410 u82 82),Z3737,Z3737⟩⟩,⟨⟨Z1161,Z4826,Z1161,Z1161⟩,⟨Z1993,(R Z6723 u68 68),Z1993,Z1993⟩,⟨(R (R (R Z2970 u50 50) u57 57) u60 60),Z7146,(R (R (R Z2970 u50 50) u57 57) u60 60),(R (R (R Z2970 u50 50) u57 57) u60 60)⟩,⟨Z4008,(R (R (R Z7508 u82 82) u85 85) u119 119),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4264,(R (R Z7623 u83 83) u119 119),(R Z298 u66 66)⟩,⟨(R u96 Z1444 96),Z5122,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2206,(R (R Z6823 u68 68) u85 85),Z2206,Z2206⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7254 u74 74),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z591,Z4444,(R Z7711 u89 89),Z591⟩,⟨(R u96 Z1602 96),Z5445,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),(R Z6949 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3555,(R Z7340 u85 85),Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4666,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1858,(R Z6127 u89 89),Z1858,Z1858⟩,⟨(R Z2755 u50 50),Z7080,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3793,(R Z7429 u85 85),Z3793,Z3793⟩⟩,⟨⟨(R u32 Z1216 32),Z4913,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),(R (R Z6744 u68 68) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u124 Z3032 124),(R Z7178 u74 74),(R u124 Z3032 124),(R u124 Z3032 124)⟩,⟨Z4062,(R Z7525 u82 82),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4118,(R Z7556 u82 82),(R u65 Z30 65)⟩,⟨Z1309,Z4951,Z1309,Z1309⟩,⟨Z2083,(R (R Z6767 u68 68) u85 85),Z2083,Z2083⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7206 u74 74) u82 82),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z377,Z4318,(R Z7650 u85 85),Z377⟩,⟨Z1489,Z5315,Z1489,Z1489⟩,⟨(R u48 Z2243 48),(R Z6854 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3392,(R Z7294 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z669,Z4516,(R Z7764 u119 119),Z669⟩,⟨(R u96 Z1655 96),Z5591,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6974 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3620,Z7364,Z3620,Z3620⟩⟩,⟨⟨Z1044,Z4742,Z1044,Z1044⟩,⟨Z1930,(R (R Z6350 u82 82) u83 83),Z1930,Z1930⟩,⟨Z2807,(R Z7104 u83 83),Z2807,Z2807⟩,⟨Z3866,Z7466,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4166,(R (R Z7579 u83 83) u89 89),(R u65 Z129 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4984,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2144,(R Z6792 u68 68),Z2144,Z2144⟩,⟨Z3154,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3154,Z3154⟩⟩,⟨⟨Z472,Z4352,(R (R Z7674 u85 85) u119 119),Z472⟩,⟨(R u32 Z1533 32),Z5351,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z6890 u89 89),Z2295,Z2295⟩,⟨Z3449,(R Z7312 u82 82),Z3449,Z3449⟩⟩,⟨⟨Z745,Z4556,(R Z7813 u119 119),Z745⟩,⟨Z1765,Z5665,Z1765,Z1765⟩,⟨Z2647,Z7028,Z2647,Z2647⟩,⟨Z3684,Z7397,Z3684,Z3684⟩⟩,⟨⟨Z1137,Z4793,Z1137,Z1137⟩,⟨Z1969,Z6541,Z1969,Z1969⟩,⟨(R (R Z2890 u119 119) u128 128),(R (R Z7124 u89 89) u119 119),(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩,⟨Z3886,(R (R Z7494 u82 82) u83 83),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z261,Z4226,(R Z7603 u83 83),Z261⟩,⟨(R (R Z1407 u83 83) u89 89),Z5079,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2189,(R (R Z6809 u68 68) u83 83),Z2189,Z2189⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7240 u74 74) u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z548,Z4414,(R Z7697 u89 89),Z548⟩,⟨(R u32 Z1574 32),Z5402,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6918 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3503,(R (R Z7328 u83 83) u119 119),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4614,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,(R (R Z5977 u68 68) u83 83),Z1821,Z1821⟩,⟨(R u49 Z2694 49),Z7059,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3759,(R Z7415 u83 83),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4832,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2002,(R Z6729 u68 68),Z2002,Z2002⟩,⟨(R u124 Z2985 124),(R Z7154 u119 119),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4018,(R (R Z7512 u82 82) u89 89),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z309,Z4272,(R (R Z7629 u83 83) u119 119),Z309⟩,⟨(R u96 Z1451 96),Z5160,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2212,(R (R Z6829 u68 68) u89 89),Z2212,Z2212⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7262 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z616 u68 68),Z4454,(R Z7717 u89 89),(R Z616 u68 68)⟩,⟨(R u96 Z1606 96),Z5467,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R Z6953 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,(R Z7344 u89 89),Z3561,Z3561⟩⟩,⟨⟨Z990,Z4686,Z990,Z990⟩,⟨(R Z1870 u68 68),(R (R Z6177 u74 74) u82 82),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2762,(R (R Z7084 u82 82) u89 89),Z2762,Z2762⟩,⟨Z3813,(R Z7434 u89 89),Z3813,Z3813⟩⟩,⟨⟨(R u96 Z1229 96),Z4923,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R (R Z6749 u68 68) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3044,(R Z7185 u74 74),Z3044,Z3044⟩,⟨Z4070,(R Z7529 u82 82),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4134,(R (R Z7561 u82 82) u119 119),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1313,Z4957,Z1313,Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6771 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R (R Z7210 u74 74) u82 82),Z3115,Z3115⟩⟩,⟨⟨Z383,Z4326,(R Z7655 u85 85),Z383⟩,⟨(R (R Z1513 u85 85) u89 89),Z5321,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6863 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3397,Z7298,Z3397,Z3397⟩⟩,⟨⟨Z692,Z4524,Z7775,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6987 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,Z7374,Z3651,Z3651⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4750,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1941,(R Z6361 u82 82),Z1941,Z1941⟩,⟨Z2840,(R Z7109 u85 85),Z2840,Z2840⟩,⟨Z3872,Z7473,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z158,Z4186,(R (R Z7583 u83 83) u89 89),Z158⟩,⟨Z1363,Z4996,Z1363,Z1363⟩,⟨Z2158,(R (R Z6796 u68 68) u82 82),Z2158,Z2158⟩,⟨Z3158,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u2 Z477 2),Z4370,(R (R Z7683 u85 85) u119 119),(R u2 Z477 2)⟩,⟨(R u96 Z1547 96),Z5357,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,Z6898,Z2312,Z2312⟩,⟨Z3455,(R (R Z7316 u82 82) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z761,Z4566,Z7820,Z761⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5713,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u60 60),(R (R Z7039 u74 74) u82 82),(R (R (R Z2652 u50 50) u51 51) u60 60),(R (R (R Z2652 u50 50) u51 51) u60 60)⟩,⟨Z3704,(R Z7401 u82 82),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4803,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z1975 u110 110),Z6641,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2924 113),Z7132,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3982,(R (R Z7498 u82 82) u83 83),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z276,Z4238,(R Z7611 u83 83),Z276⟩,⟨(R (R Z1412 u83 83) u89 89),Z5091,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2197,(R (R Z6813 u68 68) u83 83),Z2197,Z2197⟩,⟨Z3222,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3222,Z3222⟩⟩,⟨⟨Z561,Z4426,(R (R Z7701 u89 89) u119 119),Z561⟩,⟨(R u32 Z1578 32),Z5422,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z6932 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3517,(R (R Z7332 u85 85) u89 89),Z3517,Z3517⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4630,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,(R Z6005 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2712 113),(R Z7068 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3763,(R Z7421 u83 83),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4861,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2016,(R (R Z6734 u68 68) u82 82),Z2016,Z2016⟩,⟨Z2999,(R Z7163 u119 119),Z2999,Z2999⟩,⟨Z4030,(R (R Z7516 u82 82) u89 89),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4280,(R (R Z7634 u85 85) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5176,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨Z2223,(R (R Z6833 u68 68) u89 89),Z2223,Z2223⟩,⟨Z3322,(R (R Z7274 u74 74) u119 119),Z3322,Z3322⟩⟩,⟨⟨Z622,Z4474,(R Z7726 u89 89),Z622⟩,⟨(R u32 Z1632 32),Z5512,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R Z6957 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3575,(R Z7348 u89 89),Z3575,Z3575⟩⟩,⟨⟨Z996,Z4714,Z996,Z996⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6191 u74 74) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2780,(R Z7089 u82 82),Z2780,Z2780⟩,⟨Z3823,(R Z7439 u89 89),Z3823,Z3823⟩⟩,⟨⟨(R u96 Z1238 96),Z4927,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 Z3082 124),(R (R Z7190 u74 74) u85 85),(R u124 Z3082 124),(R u124 Z3082 124)⟩,⟨Z4078,(R (R Z7535 u82 82) u119 119),Z4078,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4142,(R Z7566 u82 82),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1317,Z4967,Z1317,Z1317⟩,⟨Z2131,(R Z6778 u68 68),Z2131,Z2131⟩,⟨(R Z3131 u57 57),(R (R Z7214 u74 74) u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z401 u68 68),Z4334,(R Z7661 u85 85),(R Z401 u68 68)⟩,⟨Z1519,Z5332,Z1519,Z1519⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z6873 u68 68),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3432,(R Z7303 u119 119),Z3432,Z3432⟩⟩,⟨⟨Z705,Z4532,(R Z7783 u119 119),Z705⟩,⟨(R u2 Z1725 2),Z5618,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u113 Z2518 113),(R Z6991 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3663,Z7381,Z3663,Z3663⟩⟩,⟨⟨Z1099,Z4777,Z1099,Z1099⟩,⟨Z1953,(R Z6367 u82 82),Z1953,Z1953⟩,⟨Z2865,(R Z7113 u85 85),Z2865,Z2865⟩,⟨Z3877,(R Z7484 u119 119),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4202,(R Z7591 u83 83),(R u65 Z221 65)⟩,⟨Z1374,Z5012,Z1374,Z1374⟩,⟨Z2165,(R (R Z6800 u68 68) u82 82),Z2165,Z2165⟩,⟨Z3181,(R (R Z7232 u74 74) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z518,Z4382,(R Z7689 u89 89),Z518⟩,⟨(R u96 Z1557 96),Z5376,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2316,(R (R Z6904 u74 74) u83 83),Z2316,Z2316⟩,⟨Z3462,(R (R Z7320 u83 83) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z771,Z4582,(R Z7837 u119 119),Z771⟩,⟨Z1800,Z5768,Z1800,Z1800⟩,⟨(R u124 Z2674 124),(R (R Z7049 u74 74) u119 119),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3716,(R Z7405 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z1149,Z4812,Z1149,Z1149⟩,⟨Z1988,(R (R Z6719 u68 68) u85 85),Z1988,Z1988⟩,⟨(R u113 Z2936 113),Z7140,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3994,(R (R Z7503 u82 82) u85 85),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z293,Z4256,(R Z7616 u83 83),Z293⟩,⟨(R u32 Z1419 32),Z5101,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2201,(R (R Z6817 u68 68) u83 83),Z2201,Z2201⟩,⟨Z3235,(R Z7248 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z565,Z4434,(R Z7705 u89 89),Z565⟩,⟨(R u32 Z1582 32),Z5434,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6945,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3524,(R Z7336 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u2 Z900 2),Z4650,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1847,Z6111,Z1847,Z1847⟩,⟨Z2748,Z7073,Z2748,Z2748⟩,⟨Z3769,(R Z7425 u85 85),Z3769,Z3769⟩⟩,⟨⟨(R u32 Z1209 32),Z4888,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6738 u68 68),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R Z7174 u74 74) u82 82),(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R (R Z3023 u51 51) u57 57) u60 60)⟩,⟨Z4050,(R (R Z7520 u82 82) u89 89),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z346,Z4290,(R (R (R Z7639 u85 85) u89 89) u119 119),Z346⟩,⟨Z1474,Z5202,Z1474,Z1474⟩,⟨Z2231,(R (R Z6838 u68 68) u89 89),Z2231,Z2231⟩,⟨Z3333,(R Z7280 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4484,Z7733,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z5516,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),(R Z6963 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3596,Z7353,Z3596,Z3596⟩⟩,⟨⟨Z1005,Z4734,Z1005,Z1005⟩,⟨Z1911,(R Z6205 u74 74),Z1911,Z1911⟩,⟨(R Z2785 u114 114),(R (R Z7096 u83 83) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3831,Z7444,Z3831,Z3831⟩⟩,⟨⟨(R u96 Z1245 96),Z4939,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R (R Z6757 u68 68) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u124 Z3092 124),(R (R Z7198 u74 74) u119 119),(R u124 Z3092 124),(R u124 Z3092 124)⟩,⟨Z4086,(R (R Z7542 u82 82) u119 119),Z4086,Z4086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R Z7552 u82 82),(R u65 Z27 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4944,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),(R (R Z6763 u68 68) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7203 u74 74) u82 82) u85 85),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z353,Z4310,(R Z7647 u85 85),Z353⟩,⟨Z1485,Z5248,Z1485,Z1485⟩,⟨(R Z2240 u111 111),(R Z6850 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3384,(R Z7290 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z665,Z4506,(R Z7744 u119 119),Z665⟩,⟨(R u96 Z1650 96),Z5583,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R (R Z6971 u85 85) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3617,Z7360,Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z4739,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z1924,Z6287,Z1924,Z1924⟩,⟨Z2796,(R Z7101 u83 83),Z2796,Z2796⟩,⟨Z3854,Z7453,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4158,(R (R Z7571 u83 83) u85 85),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4981,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2138,(R Z6783 u68 68),Z2138,Z2138⟩,⟨Z3147,(R (R Z7219 u74 74) u83 83),Z3147,Z3147⟩⟩,⟨⟨(R u65 Z447 65),Z4346,(R (R Z7669 u85 85) u119 119),(R u65 Z447 65)⟩,⟨(R u32 Z1530 32),Z5343,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6887 u82 82),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3439,(R (R Z7309 u82 82) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z724,Z4550,(R Z7804 u119 119),Z724⟩,⟨(R (R Z1761 u66 66) u114 114),Z5632,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2604 113),Z7011,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3672,(R Z7394 u119 119),Z3672,Z3672⟩⟩,⟨⟨Z1105,Z4789,Z1105,Z1105⟩,⟨Z1962,(R (R Z6433 u83 83) u119 119),Z1962,Z1962⟩,⟨Z2885,(R Z7119 u89 89),Z2885,Z2885⟩,⟨Z3883,(R (R Z7491 u82 82) u83 83),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4216,(R Z7598 u83 83),(R u65 Z238 65)⟩,⟨Z1380,Z5020,Z1380,Z1380⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6805 u68 68) u82 82),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3193,(R (R Z7237 u74 74) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4398,(R Z7694 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨Z1570,Z5389,Z1570,Z1570⟩,⟨Z2340,(R (R Z6913 u74 74) u119 119),Z2340,Z2340⟩,⟨Z3488,(R Z7325 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4598,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1817,(R (R Z5962 u68 68) u74 74),Z1817,Z1817⟩,⟨(R u49 Z2688 49),(R Z7056 u85 85),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3739,(R (R Z7412 u83 83) u89 89),Z3739,Z3739⟩⟩,⟨⟨Z1163,Z4828,Z1163,Z1163⟩,⟨Z1996,(R Z6725 u68 68),Z1996,Z1996⟩,⟨(R (R Z2971 u50 50) u57 57),Z7147,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4010,(R (R Z7509 u82 82) u85 85),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4266,(R Z7626 u83 83),(R Z299 u66 66)⟩,⟨(R u96 Z1445 96),Z5146,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,(R (R (R Z6825 u68 68) u85 85) u119 119),Z2208,Z2208⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z7255 u74 74),(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4446,(R Z7713 u89 89),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1603 96),Z5447,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R Z6950 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3557,(R Z7341 u85 85),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4670,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1865,(R Z6153 u119 119),Z1865,Z1865⟩,⟨(R Z2756 u50 50),Z7081,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3794,(R (R Z7430 u85 85) u119 119),Z3794,Z3794⟩⟩,⟨⟨(R u32 Z1218 32),Z4917,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),(R Z6745 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u124 Z3033 124),(R Z7179 u74 74),(R u124 Z3033 124),(R u124 Z3033 124)⟩,⟨Z4064,(R Z7526 u82 82),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R (R Z7557 u82 82) u119 119),(R u65 Z31 65)⟩,⟨Z1310,Z4953,Z1310,Z1310⟩,⟨Z2084,(R (R Z6768 u68 68) u89 89),Z2084,Z2084⟩,⟨Z3105,(R (R Z7207 u74 74) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z378,Z4320,(R Z7651 u85 85),Z378⟩,⟨Z1490,Z5317,Z1490,Z1490⟩,⟨(R u48 Z2247 48),(R Z6857 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3393,(R Z7295 u85 85),Z3393,Z3393⟩⟩,⟨⟨Z670,Z4518,Z7769,Z670⟩,⟨(R (R u96 Z1658 96) u128 128),Z5597,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6977 u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,Z7368,Z3644,Z3644⟩⟩,⟨⟨Z1046,Z4743,Z1046,Z1046⟩,⟨Z1931,(R (R Z6351 u82 82) u83 83),Z1931,Z1931⟩,⟨(R Z2809 u51 51),(R Z7106 u83 83),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3868,Z7467,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4172,(R (R Z7580 u83 83) u89 89),(R u2 Z152 2)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4992,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2145,(R (R (R Z6793 u68 68) u82 82) u83 83),Z2145,Z2145⟩,⟨Z3155,(R (R Z7224 u74 74) u83 83),Z3155,Z3155⟩⟩,⟨⟨(R u2 Z473 2),Z4354,(R Z7677 u85 85),(R u2 Z473 2)⟩,⟨(R u32 Z1534 32),Z5353,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,Z6893,Z2300,Z2300⟩,⟨Z3451,(R Z7313 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z747,Z4558,(R Z7814 u119 119),Z747⟩,⟨Z1770,Z5666,Z1770,Z1770⟩,⟨(R (R (R Z2649 u50 50) u51 51) u60 60),Z7029,(R (R (R Z2649 u50 50) u51 51) u60 60),(R (R (R Z2649 u50 50) u51 51) u60 60)⟩,⟨Z3699,(R (R Z7398 u82 82) u83 83),Z3699,Z3699⟩⟩,⟨⟨Z1141,Z4798,Z1141,Z1141⟩,⟨(R Z1971 u110 110),Z6543,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2891 u119 119) u128 128),(R Z7125 u89 89),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩,⟨Z3974,(R (R Z7495 u82 82) u83 83),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z262,Z4230,(R Z7604 u83 83),Z262⟩,⟨(R (R Z1408 u83 83) u89 89),Z5081,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2191,(R (R Z6810 u68 68) u83 83),Z2191,Z2191⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7241 u74 74) u89 89),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z557,Z4418,(R Z7698 u89 89),Z557⟩,⟨(R u32 Z1575 32),Z5407,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6923,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3505,(R Z7329 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4618,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,(R (R Z5981 u68 68) u85 85),Z1822,Z1822⟩,⟨(R u49 Z2698 49),Z7060,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3760,(R Z7416 u83 83),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4837,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2004,(R (R Z6731 u68 68) u74 74),Z2004,Z2004⟩,⟨(R u124 Z2988 124),Z7155,(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4022,(R (R Z7513 u82 82) u89 89),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z310,Z4274,(R Z7630 u83 83),Z310⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5163,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2214,(R (R Z6830 u68 68) u89 89),Z2214,Z2214⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7263 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4462,(R Z7718 u89 89),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1607 96),Z5472,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),(R Z6954 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3564,(R Z7345 u89 89),Z3564,Z3564⟩⟩,⟨⟨Z992,Z4690,Z992,Z992⟩,⟨Z1871,(R (R Z6178 u74 74) u82 82),Z1871,Z1871⟩,⟨Z2774,(R Z7085 u82 82),Z2774,Z2774⟩,⟨Z3820,(R Z7435 u89 89),Z3820,Z3820⟩⟩,⟨⟨(R u96 Z1232 96),Z4924,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R (R (R Z6750 u68 68) u74 74) u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3051,(R Z7186 u74 74),Z3051,Z3051⟩,⟨Z4072,(R Z7532 u82 82),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4136,(R (R Z7562 u82 82) u119 119),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1314,Z4959,Z1314,Z1314⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6773 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3120,(R (R (R Z7211 u74 74) u82 82) u119 119),Z3120,Z3120⟩⟩,⟨⟨Z389,Z4328,(R (R Z7656 u85 85) u119 119),Z389⟩,⟨(R (R Z1514 u85 85) u89 89),Z5326,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6869 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3399,Z7299,Z3399,Z3399⟩⟩,⟨⟨Z694,Z4526,Z7777,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5610,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6988 u89 89) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3652,Z7375,Z3652,Z3652⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4755,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1943,(R Z6362 u82 82),Z1943,Z1943⟩,⟨Z2841,(R Z7110 u85 85),Z2841,Z2841⟩,⟨Z3873,(R Z7475 u119 119),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z159,Z4190,(R (R (R Z7584 u83 83) u89 89) u119 119),Z159⟩,⟨Z1368,Z5001,Z1368,Z1368⟩,⟨Z2159,(R (R Z6797 u68 68) u82 82),Z2159,Z2159⟩,⟨Z3163,(R (R Z7228 u74 74) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z478,Z4372,(R (R Z7684 u85 85) u119 119),Z478⟩,⟨(R u96 Z1548 96),Z5363,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,(R Z6901 u74 74),Z2313,Z2313⟩,⟨Z3456,(R Z7317 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z762,Z4568,(R Z7828 u119 119),Z762⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5716,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u124 Z2671 124),(R (R Z7041 u74 74) u85 85),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3707,(R Z7402 u82 82),Z3707,Z3707⟩⟩,⟨⟨(R Z1145 u85 85),Z4804,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1976 u110 110),(R (R Z6714 u68 68) u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2927 113),(R Z7133 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3986,(R (R Z7499 u82 82) u83 83),Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z287,Z4246,(R Z7613 u83 83),Z287⟩,⟨Z1413,Z5092,Z1413,Z1413⟩,⟨Z2198,(R (R (R Z6814 u68 68) u83 83) u119 119),Z2198,Z2198⟩,⟨Z3229,(R (R Z7245 u74 74) u89 89),Z3229,Z3229⟩⟩,⟨⟨Z562,Z4428,(R Z7702 u89 89),Z562⟩,⟨(R u32 Z1579 32),Z5424,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R Z6934 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3519,(R Z7333 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z894,Z4634,Z894,Z894⟩,⟨Z1840,(R Z6034 u74 74),Z1840,Z1840⟩,⟨(R u113 Z2713 113),(R Z7069 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3764,(R Z7422 u83 83),Z3764,Z3764⟩⟩,⟨⟨Z1201,Z4862,Z1201,Z1201⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z6735 u68 68) u83 83),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3018,(R Z7167 u119 119),Z3018,Z3018⟩,⟨Z4034,(R (R Z7517 u82 82) u89 89),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z334,Z4282,(R (R Z7635 u85 85) u89 89),Z334⟩,⟨Z1466,Z5196,Z1466,Z1466⟩,⟨Z2224,(R (R (R Z6835 u68 68) u89 89) u119 119),Z2224,Z2224⟩,⟨Z3324,(R Z7275 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z628,Z4476,(R (R Z7727 u89 89) u119 119),Z628⟩,⟨(R u32 Z1638 32),Z5513,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2409 48),(R Z6958 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3589,(R (R Z7349 u89 89) u119 119),Z3589,Z3589⟩⟩,⟨⟨Z997,Z4718,Z997,Z997⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6193 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2781 u114 114),(R Z7090 u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3826,(R (R Z7440 u89 89) u119 119),Z3826,Z3826⟩⟩,⟨⟨(R u96 Z1241 96),Z4929,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R (R Z6754 u68 68) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u124 Z3086 124),(R (R Z7191 u74 74) u89 89),(R u124 Z3086 124),(R u124 Z3086 124)⟩,⟨Z4080,(R Z7536 u82 82),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4146,(R (R (R Z7567 u83 83) u85 85) u89 89),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1327,Z4969,Z1327,Z1327⟩,⟨Z2133,(R (R Z6779 u68 68) u82 82),Z2133,Z2133⟩,⟨Z3134,(R (R (R Z7215 u74 74) u83 83) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z403,Z4336,(R Z7662 u85 85),Z403⟩,⟨(R u32 Z1520 32),Z5333,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),(R (R Z6878 u68 68) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3433,Z7305,Z3433,Z3433⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4534,(R Z7787 u119 119),(R (R Z719 u74 74) u110 110)⟩,⟨(R u2 Z1727 2),Z5619,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u113 Z2519 113),Z6996,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3665,Z7382,Z3665,Z3665⟩⟩,⟨⟨Z1100,Z4784,Z1100,Z1100⟩,⟨Z1954,(R Z6377 u82 82),Z1954,Z1954⟩,⟨Z2866,(R (R Z7114 u85 85) u119 119),Z2866,Z2866⟩,⟨Z3878,(R Z7485 u119 119),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4206,(R (R Z7593 u83 83) u119 119),(R u65 Z225 65)⟩,⟨Z1375,Z5013,Z1375,Z1375⟩,⟨Z2170,(R (R Z6801 u68 68) u82 82),Z2170,Z2170⟩,⟨Z3182,(R (R Z7233 u74 74) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z519,Z4386,(R Z7690 u89 89),Z519⟩,⟨(R u96 Z1558 96),Z5381,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,(R (R Z6905 u74 74) u85 85),Z2318,Z2318⟩,⟨Z3463,(R (R Z7321 u83 83) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R Z772 u111 111),Z4586,(R Z7845 u119 119),(R Z772 u111 111)⟩,⟨Z1812,Z5773,Z1812,Z1812⟩,⟨(R Z2677 u114 114),(R Z7050 u74 74),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3719,(R Z7406 u82 82),Z3719,Z3719⟩⟩,⟨⟨Z1152,Z4816,Z1152,Z1152⟩,⟨Z1989,(R (R Z6720 u68 68) u89 89),Z1989,Z1989⟩,⟨Z2946,(R Z7141 u119 119),Z2946,Z2946⟩,⟨Z3998,(R (R Z7504 u82 82) u85 85),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4258,(R Z7617 u83 83),(R Z294 u66 66)⟩,⟨(R u32 Z1424 32),Z5116,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2203,(R (R (R Z6818 u68 68) u85 85) u89 89),Z2203,Z2203⟩,⟨Z3236,(R Z7250 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z567,Z4436,(R (R Z7708 u89 89) u119 119),Z567⟩,⟨(R u96 Z1599 96),Z5436,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R (R Z6946 u82 82) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3525,(R Z7337 u85 85),Z3525,Z3525⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4652,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1850,(R Z6115 u82 82),Z1850,Z1850⟩,⟨Z2749,Z7074,Z2749,Z2749⟩,⟨Z3771,(R Z7426 u85 85),Z3771,Z3771⟩⟩,⟨⟨(R u32 Z1210 32),Z4904,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6739 u68 68),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7175 u74 74) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4054,(R (R Z7521 u82 82) u89 89),Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z347,Z4292,(R (R Z7640 u85 85) u89 89),Z347⟩,⟨Z1475,Z5225,Z1475,Z1475⟩,⟨Z2235,(R Z6842 u68 68),Z2235,Z2235⟩,⟨Z3335,(R (R Z7283 u74 74) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z647,Z4486,Z7734,Z647⟩,⟨(R u96 Z1645 96),Z5520,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2459 48),(R Z6965 u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3613,Z7355,Z3613,Z3613⟩⟩,⟨⟨Z1009,Z4735,Z1009,Z1009⟩,⟨Z1919,(R Z6221 u74 74),Z1919,Z1919⟩,⟨(R Z2786 u114 114),(R Z7097 u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3832,Z7446,Z3832,Z3832⟩⟩,⟨⟨(R u96 Z1247 96),Z4940,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R (R Z6758 u68 68) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u124 Z3093 124),(R Z7199 u74 74),(R u124 Z3093 124),(R u124 Z3093 124)⟩,⟨Z4090,(R Z7545 u82 82),Z4090,Z4090⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32744 ok32744)
