import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 909811795043631130) (lf 57349)) (node (lf 7315234853) (lf 1144016570873266234) (lf 7315234853) (lf 7315234853)) (node (lf 181425459019851) (lf 9372026966613175435342) (lf 181425459019851) (lf 181425459019851)) (node (lf 16175112393) (lf 747672312853348360) (lf 16175112393) (lf 16175112393))) (node (node (lf 113809185431691) (lf 3211639) (lf 1062940779444273190) (lf 113809185431691)) (node (lf 16443154597) (lf 6862900447727854010392) (lf 16443154597) (lf 16443154597)) (node (lf 14027432137) (lf 15838748780) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 11140481062) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12416393367) (lf 981874339165716504) (lf 1126010965705277514) (lf 12416393367)) (node (lf 4094124077) (lf 6862945487022662680606) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962176150) (lf 882796797234806822) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727329366109) (lf 9224065669270903930894) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319071) (lf 918828892922937388) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9298140892434703007788) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 1126029660020228204) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 1062931982679687190) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1613957) (lf 3260747) (lf 882795691481907236) (lf 1613957)) (node (lf 11142112670088899641358) (lf 963883580894396494) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12249124504285802504260) (lf 141303082745889) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930605) (lf 9002902895471056437256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090458612408328) (lf 3375485) (lf 1062960569982206002) (lf 10035389090458612408328)) (node (lf 855785096552431766) (lf 6346391615862070296604) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 981902380739748034) (lf 1157532865903755278) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9298276040563618382004) (lf 16778215474) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102815008792731) (lf 918823944650850332) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 7600896314765679738910) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 91270270599206) (lf 14564384969) (lf 14564384969)) (node (lf 69827243728991) (lf 1062927584633176078) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 95119098552453) (lf 954858789453594670) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463857246212) (lf 6863008549512073887796) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587355) (lf 137448081276936) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 9224281846451064619030) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 909817292601770020) (lf 22541666230281)) (node (lf 3288670225) (lf 1144031966183538774) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 1157536164036034568) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080994217999302828) (lf 9529868302) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 98966516727940) (lf 734173610343907344) (lf 909834884787814468) (lf 98966516727940)) (node (lf 12416639157) (lf 8043555121041219354652) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 747686059164614682) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393817) (lf 134153975529546) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12684861595) (lf 900809546275553310) (lf 12684861595) (lf 12684861595)) (node (lf 12819325103) (lf 9371927861033094037534) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905995) (lf 945863684692525124) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 945833994992893966) (lf 2105593) (lf 2105593))) (node (node (lf 100617059377319) (lf 1080962877555081268) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839052807) (lf 9371864823832450269238) (lf 5839052807) (lf 5839052807)) (node (lf 1056857) (lf 675614714251886600) (lf 1056857) (lf 1056857)) (node (lf 3506473) (lf 747682203894595610) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900812294652559497) (lf 3178861) (lf 9002893904764476096550) (lf 900812294652559497)) (node (lf 168228903354419) (lf 6862900443329807499280) (lf 168228903354419) (lf 168228903354419)) (node (lf 8191291231262545068174) (lf 11007172644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 10335174682) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 100615985504407) (lf 1144003925214478352) (lf 8707809067571555745862) (lf 100615985504407)) (node (lf 4228341787) (lf 9371783744745506291740) (lf 4228341787) (lf 4228341787)) (node (lf 65426781003799) (lf 882795697723179044) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 675618012786769934) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 105014032031895) (lf 837761900606865448) (lf 105014032031895) (lf 105014032031895)) (node (lf 466993) (lf 7822257251347178405932) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 141300532691014) (lf 138003407855819) (lf 138003407855819)) (node (lf 3547567) (lf 7748371183765775745046) (lf 3547567) (lf 3547567))) (node (node (lf 11342766217) (lf 1116992774085738550) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 9371909862027747311674) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 9002704737087451774984) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 7305793443383040573466) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 945840592062660634) (lf 1597573)) (node (lf 130304812884133) (lf 981894680869027912) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410416439435) (lf 9372081013107238862932) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081609) (lf 909801896485994504) (lf 16712081609) (lf 16712081609))) (node (node (lf 96217938911371) (lf 3408249) (lf 909834881834975282) (lf 96217938911371)) (node (lf 31339772698647) (lf 7527046284777389129752) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 17248977012) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320629) (lf 115459861659686) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416393353) (lf 734173611149213724) (lf 1126015363751788626) (lf 12416393353)) (node (lf 4094074909) (lf 8043555122140730982430) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 891803996489564198) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 747675606824828942) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351843) (lf 963864889196724268) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 141304022384758) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 7453367393773962166294) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 90167872733220) (lf 2617319431)) (node (lf 12819226791) (lf 1135020366734786638) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 10805641224) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441600868396) (lf 9002920909869565952008) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 936836693155233928) (lf 3473789) (lf 1062964968028782642) (lf 936836693155233928)) (node (lf 855785096552431766) (lf 7379409283991684235292) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1744981) (lf 1098966829294845966) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 129755526299716) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407194820747) (lf 981874339434151964) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564735) (lf 8855274911780210950174) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 108856349179937) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893308837950) (lf 7453367389375915655182) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8412490009117514285188) (lf 1116988376039227438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 8855337974269622157364) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 639585917232857096) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 1098960780370280470) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 1062939679932645412) (lf 79791760605864921497911300)) (node (lf 11879702697) (lf 1117024659922944112) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 1098966828892192776) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734767) (lf 115458251046926) (lf 17114734767) (lf 17114734767))) (node (node (lf 116560313417860) (lf 810737552788455440) (lf 945863681806843972) (lf 116560313417860)) (node (lf 12416622761) (lf 8043591149838238384156) (lf 12416622761) (lf 12416622761)) (node (lf 16443449557) (lf 891797397272313882) (lf 16443449557) (lf 16443449557)) (node (lf 13872528070710125068344) (lf 134154512400466) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 34636696870935) (lf 954870333990141982) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 8043618178033072422952) (lf 12819292319) (lf 12819292319)) (node (lf 50033349713947) (lf 107760058925089) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 1125977980356444174) (lf 3195139) (lf 3195139))) (node (node (lf 1384489) (lf 1135014320561684532) (lf 1384489) (lf 1384489)) (node (lf 113263121064130) (lf 9298140897932261146678) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827025) (lf 8707538817509052563464) (lf 1827025) (lf 1827025)) (node (lf 3244331) (lf 7748380193164053757978) (lf 3244331) (lf 3244331)))) (node (node (node (lf 111061010333835) (lf 3285391) (lf 7748524314949199642662) (lf 111061010333835)) (node (lf 31339638579237) (lf 6862963493724590800912) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 1318962) (lf 7583965263) (lf 7583965263)) (node (lf 1974481) (lf 10335731738) (lf 1974481) (lf 1974481))) (node (node (lf 100066162573463) (lf 878296495538143256) (lf 9003074066341757288518) (lf 100066162573463)) (node (lf 8254873627) (lf 9298077833243826683932) (lf 8254873627) (lf 8254873627)) (node (lf 103366625961301253300994070) (lf 1157536165915082788) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067032763) (lf 7748308128972945932302) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122608365592731) (lf 963862690173468712) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564857) (lf 9150422824656682041388) (lf 1564857) (lf 1564857)) (node (lf 1126021967331868874) (lf 1157554860163170378) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 7231871356900223533078) (lf 3326217) (lf 3326217))) (node (node (lf 11342749833) (lf 1144021519950659638) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 9371927876426256826426) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 738665109035188232) (lf 2007269) (lf 2007269)) (node (lf 3359031) (lf 9002893898167406329882) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 9224434971037418749978) (lf 1089541)) (node (lf 129754989985965) (lf 927853684363739212) (lf 129754989985965) (lf 129754989985965)) (node (lf 981897982089117834) (lf 9372026973210245202010) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355549839560) (lf 7453367386077380771848) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 927837190414786698) (lf 3506553) (lf 1126007667169984562) (lf 927837190414786698)) (node (lf 65424633258023) (lf 7896026202248525037592) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 16778535034) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 137450094542886) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 32437673631771) (lf 783715955829489692) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 6862999530218191224862) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 945847186716147745) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 8707610878401625505806) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 24741763391493) (lf 1135001675037114412) (lf 24741763391493) (lf 24741763391493)) (node (lf 46734412161093) (lf 9150404811357684154414) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 9127215112) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 7748524306153106620438) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 9224254832549881741348) (lf 4764852231)) (node (lf 1450033) (lf 1117009266760155220) (lf 1450033) (lf 1450033)) (node (lf 129756332400842) (lf 738678858701897736) (lf 129756332400842) (lf 129756332400842)) (node (lf 139104396091565) (lf 9002956938666584981512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147990681) (lf 3383707) (lf 129750291808306) (lf 12147990681)) (node (lf 3825655833) (lf 8043492070646436053020) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610181) (lf 1125988427059118094) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 111063962566726) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983952629915) (lf 756694358199435294) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 8043681222930297585694) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 141303082745906) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118423230) (lf 7748524301755060109326) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 30239724216359) (lf 900818892459933748) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9371950412022486253726) (lf 7748272096877392019464) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227941) (lf 7231862351899992031258) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 891803990382493734) (lf 92919001391241)) (node (lf 11879686289) (lf 1135043456478969976) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 1125988426656464904) (lf 113813078204559) (lf 113813078204559)) (node (lf 17047617710) (lf 137448483930126) (lf 17047617710) (lf 17047617710))) (node (node (lf 47830836387863) (lf 918823943845543952) (lf 9224434994127162933316) (lf 47830836387863)) (node (lf 16711622825) (lf 7379535384781250838556) (lf 16711622825) (lf 16711622825)) (node (lf 48934106587207) (lf 84670314455066) (lf 48934106587207) (lf 48934106587207)) (node (lf 16711884985) (lf 15838658668) (lf 16711884985) (lf 16711884985))) (node (node (lf 52231030431771) (lf 1080953531370700830) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 6862999537914772619308) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357961242) (lf 1157536168196784198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 7305604289999667413014) (lf 3293443) (lf 3293443))) (node (node (lf 10920724719606218145800) (lf 918834390481076278) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 40136939708425) (lf 9298276005921082507318) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105561) (lf 6051225685288554807304) (lf 2105561) (lf 2105561)) (node (lf 3359023) (lf 9224119719063502241818) (lf 3359023) (lf 3359023)))) (node (node (node (lf 43433863553039) (lf 3457393) (lf 7748542329347709157414) (lf 43433863553039)) (node (lf 64325524299813) (lf 8043618164838932889616) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448785) (lf 17248583748) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 107763145932836) (lf 16443662547) (lf 16443662547))) (node (node (lf 117659959279767) (lf 819744752580083736) (lf 1126008766682021958) (lf 117659959279767)) (node (lf 104466222637210) (lf 9298113862040845713436) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441748119) (lf 1157559255659610148) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052860663513306) (lf 6125012664882062114830) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 8191210140627843104918) (lf 1134999476013858856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 9298077842039919706156) (lf 1548473) (lf 1548473)) (node (lf 1126020317460381850) (lf 1062964969438281810) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408145) (lf 8707610882799672016918) (lf 3408145) (lf 3408145))) (node (node (lf 3959808045) (lf 954865386523361338) (lf 3959808045) (lf 3959808045)) (node (lf 13490495625) (lf 9372081006510169096264) (lf 13490495625) (lf 13490495625)) (node (lf 15906676933) (lf 8707601867903835865096) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 7748524308352129875994) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1122437) (lf 3490121) (lf 7305658340891777351716) (lf 1122437)) (node (lf 3288719399) (lf 1080976071694614604) (lf 3288719399) (lf 3288719399)) (node (lf 51132458688581) (lf 9372081032898448162936) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355549610152) (lf 9224254817156718952456) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 26939175854089) (lf 3244411) (lf 1098987168514752562) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 9372026936926361485336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 185823505596499) (lf 1157509776159227918) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664461493) (lf 14093533234) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1270046982769180699) (lf 878301993364799516) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 7896026205547059920926) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 1098969576328445985) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975676) (lf 882783596854001678) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1315075283132653572) (lf 837765199141748782) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1459212463857270853) (lf 9371783754641110941742) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 115457848393736) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 9224263832052555104278) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3277139) (lf 9002902910864219226148) (lf 1122313)) (node (lf 7583703087) (lf 1080981569252753494) (lf 7583703087) (lf 7583703087)) (node (lf 43435743043599) (lf 1157532865501102088) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307497500845) (lf 1125974681821560840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147990661) (lf 3506559) (lf 8707755023276515573828) (lf 12147990661)) (node (lf 8120639541) (lf 9371657643955939688476) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230532) (lf 82471291199510) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69826975031351) (lf 13288521798) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279072873855819802) (lf 810737553727979550) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 4228243487) (lf 8043735266125826129950) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 141304022384690) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056889) (lf 7748542316153569624078) (lf 1056889) (lf 1056889))) (node (node (lf 3691372583) (lf 954862087988478004) (lf 3691372583) (lf 3691372583)) (node (lf 47834058006599) (lf 7527172402059630149686) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 9224011622776840503304) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 8707601877799440515098) (lf 3211559) (lf 3211559)))) (node (node (node (lf 756688309946753156) (lf 3473761) (lf 91267384360998) (lf 756688309946753156)) (node (lf 16174686353) (lf 7895891089861657165840) (lf 16174686353) (lf 16174686353)) (node (lf 14966972615) (lf 10067386390) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 129752439291926) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856673923078) (lf 981874338628845584) (lf 8707773038774536716358) (lf 10256632915856673923078)) (node (lf 4094124083) (lf 8043618171436002656284) (lf 4094124083) (lf 4094124083)) (node (lf 52232641470535) (lf 1125984577896005658) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827377979451) (lf 16778215542) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550798358) (lf 774711505823563816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516145) (lf 9297978762848117375020) (lf 516145) (lf 516145)) (node (lf 122610245066907) (lf 1157540566243360838) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 9224065673668950442006) (lf 3416479) (lf 3416479))) (node (node (lf 11342766245) (lf 963870386754863158) (lf 11342766245) (lf 11342766245)) (node (lf 12101460473106039095364) (lf 8043699252721969889338) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1153043564894748832) (lf 7305604282303086018568) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3195187) (lf 945840589646479386) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9961448981879765196806) (lf 3178869) (lf 8707809049979369701414) (lf 9961448981879765196806)) (node (lf 12416622757) (lf 5829873772398985314328) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 17248632906) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 129753378816036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028833030774806) (lf 918823944382414872) (lf 9003074068540780544074) (lf 10330573028833030774806)) (node (lf 137451571470490) (lf 9298140883638609985564) (lf 137451571470490) (lf 137451571470490)) (node (lf 118211661586583) (lf 1157562554194542628) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052310303523002) (lf 7453178238191565750286) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 270367) (lf 878300894926897196) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 8043744281021662281772) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 1126015366369067090) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 882787994900512790) (lf 3522833) (lf 3522833))) (node (node (lf 19998916654) (lf 1080966176089964602) (lf 19998916654) (lf 19998916654)) (node (lf 1663051) (lf 9298239989218691383372) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 7305658325498614562824) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 9224263834251578359834) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 17314136068) (lf 3195205) (lf 9224281848650087874586) (lf 17314136068)) (node (lf 7315365933) (lf 918844286085726280) (lf 7315365933) (lf 7315365933)) (node (lf 120410416455883) (lf 9372081009808703979598) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175112361) (lf 9224119709167897591816) (lf 16175112361) (lf 16175112361))) (node (node (lf 96217938927759) (lf 3252619) (lf 1098969576463302694) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 7895918115857467949080) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 17248911468) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 107763280150566) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14563877015) (lf 1080953530968047640) (lf 1062964968700084306) (lf 14563877015)) (node (lf 4094124061) (lf 8043537107742221467678) (lf 4094124061) (lf 4094124061)) (node (lf 972895731106496662) (lf 882796795087323174) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727329366077) (lf 6125057700878335901710) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 918841537910636588) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9150666019036560490540) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 1157562559026380908) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 1098960780235522070) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 891802890870865956) (lf 13221798021)) (node (lf 97318524477583) (lf 981897979403911246) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 134151224172660) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 891787500929466376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114908697059465) (lf 3391869) (lf 1098989367538040882) (lf 114908697059465)) (node (lf 104465954168998) (lf 6420178592157042720796) (lf 104465954168998) (lf 104465954168998)) (node (lf 1089988771796639938) (lf 891801246435426318) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9150688575524852891828) (lf 108864805060676) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120407194837147) (lf 927831143905607708) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091053) (lf 7822257243650597011486) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 141298385207334) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893577470014) (lf 1098956382189010958) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 125906229502117) (lf 963865988708352046) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 7896026217641687826484) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 5534662808028219293704) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 945838393039405078) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3473749) (lf 9224281854147646013476) (lf 40133852274697)) (node (lf 7583703081) (lf 1080983768276009050) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 945844441561317384) (lf 14027448523) (lf 14027448523)) (node (lf 1135039063399170220) (lf 107761669537806) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 116558702772356) (lf 756694357259911184) (lf 9224281871739832057924) (lf 116558702772356)) (node (lf 12416639145) (lf 9297933718055750565916) (lf 12416639145) (lf 12416639145)) (node (lf 14295916741) (lf 141297579343898) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393785) (lf 13556957258) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 103364831715482) (lf 918823944785068062) (lf 103364831715482) (lf 103364831715482)) (node (lf 12819325087) (lf 9372026940224896368670) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 1157540566109143108) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105585) (lf 9224317870850037137422) (lf 2105585) (lf 2105585))) (node (node (lf 95668787273890) (lf 1080971125033140276) (lf 95668787273890) (lf 95668787273890)) (node (lf 12027664488512367419398) (lf 9371900852629469298742) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1056849) (lf 7305586267904576503816) (lf 1056849) (lf 1056849)) (node (lf 3522857) (lf 7231871359099246788634) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10403045515) (lf 3244397) (lf 882796794349125670) (lf 10403045515)) (node (lf 168229171789875) (lf 7895918111459421437968) (lf 168229171789875) (lf 168229171789875)) (node (lf 1712209) (lf 17248321572) (lf 1712209) (lf 1712209)) (node (lf 1974509) (lf 107762474844186) (lf 1974509) (lf 1974509))) (node (node (lf 118208171548823) (lf 734173610880778264) (lf 9002956972751445442630) (lf 118208171548823)) (node (lf 3959840795) (lf 8043681221830785957916) (lf 3959840795) (lf 3959840795)) (node (lf 65427317907527) (lf 1157532867380150308) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204713140467) (lf 7231799294908138962958) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 122606218076311) (lf 900812295390167080) (lf 122606218076311) (lf 122606218076311)) (node (lf 1056825) (lf 7896044227642150830124) (lf 1056825) (lf 1056825)) (node (lf 120410684874907) (lf 1157562556476244038) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 738672810179985430) (lf 3383707) (lf 3383707))) (node (node (lf 11879653541) (lf 1135007172595253302) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 8855419042361449857082) (lf 14027399367) (lf 14027399367)) (node (lf 1597603) (lf 693629117324804104) (lf 1597603) (lf 1597603)) (node (lf 3375413) (lf 7453367395972985421850) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 9224317877447106904090) (lf 1335435)) (node (lf 103365905588388) (lf 1117002669690388552) (lf 103365905588388) (lf 103365905588388)) (node (lf 981897982156300482) (lf 9372026971011221946454) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712081577) (lf 945830694041829384) (lf 16712081577) (lf 16712081577))) (node (node (lf 113811198828687) (lf 3424633) (lf 945863679390810162) (lf 113811198828687)) (node (lf 65424767508519) (lf 9150359763266782461976) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948497) (lf 966689) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 129753513033766) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14563877001) (lf 878288799225069596) (lf 9224471044914414518380) (lf 14563877001)) (node (lf 8389107765) (lf 6862972508620426952734) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 891803994342080550) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672121417788) (lf 7231871352502177021966) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368227) (lf 981879287706239020) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 9372062976718496792620) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 78074452492296) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 7748515298953851863062) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 1125990074983792676) (lf 4764803079)) (node (lf 11745419407) (lf 1144027565989544014) (lf 11745419407) (lf 11745419407)) (node (lf 1062963875027697860) (lf 17248092168) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1639371844329504812) (lf 909801899438981128) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 936845490254913678) (lf 3506557) (lf 115456640434226) (lf 936845490254913678)) (node (lf 104465886920854) (lf 7526983236581629083676) (lf 104465886920854) (lf 104465886920854)) (node (lf 48933972369477) (lf 1157559254183215118) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511255) (lf 134153572876356) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073901723) (lf 981891931620196380) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 9150422816960100646942) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 108860308766770) (lf 14564368537) (lf 14564368537)) (node (lf 17114816735) (lf 7748515294555805351950) (lf 17114816735) (lf 17114816735))) (node (node (lf 8412526037914533249156) (lf 1144009973803499566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377182341) (lf 7896161325630509187124) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114587343) (lf 7231763262812585050120) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 1125982378402955286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 1098968476951674916) (lf 79791760605869319544422404)) (node (lf 11879702673) (lf 1135039058432458864) (lf 11879702673) (lf 11879702673)) (node (lf 14027448463) (lf 1157559253780561928) (lf 14027448463) (lf 14027448463)) (node (lf 16174932143) (lf 129751902421006) (lf 16174932143) (lf 16174932143))) (node (node (lf 1237015) (lf 819744752043212816) (lf 9224317900536851087428) (lf 1237015)) (node (lf 12416622745) (lf 6863008536317934354460) (lf 12416622745) (lf 12416622745)) (node (lf 16443416773) (lf 1157533966220705818) (lf 16443416773) (lf 16443416773)) (node (lf 16712114393) (lf 14093828178) (lf 16712114393) (lf 16712114393))) (node (node (lf 52228882915351) (lf 963859941058854942) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 9372026945722454507560) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694811) (lf 141300398473284) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227907) (lf 6125012669280108625942) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663461) (lf 1144013272338382900) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661167575234) (lf 9371927874227233570870) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105567) (lf 9002686722688942260232) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 8707610884998695272474) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1171471) (lf 3375473) (lf 9002902911963730853926) (lf 1171471)) (node (lf 33538661834789) (lf 9150359758868735950864) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465169) (lf 1056818) (lf 5436465169) (lf 5436465169)) (node (lf 1974449) (lf 137449289236506) (lf 1974449) (lf 1974449))) (node (node (lf 117658348617879) (lf 783715955561054232) (lf 1062958371630317638) (lf 117658348617879)) (node (lf 94905178124558541550665754) (lf 7896134290838605381660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 1157540563961659428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578857179) (lf 675618017350172686) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 122606218043535) (lf 981877088682983464) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564849) (lf 9297996777246626889772) (lf 1564849) (lf 1564849)) (node (lf 999919527894007962) (lf 141300801126474) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 11879653513) (lf 900822190994817082) (lf 11879653513) (lf 11879653513)) (node (lf 14027399365) (lf 9372026955618059157562) (lf 14027399365) (lf 14027399365)) (node (lf 1876165) (lf 7231862342004387381256) (lf 1876165) (lf 1876165)) (node (lf 3424567) (lf 882790197279359002) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 2483101701) (lf 3408201) (lf 1098962979393536026) (lf 2483101701)) (node (lf 129754989961380) (lf 954875282128011340) (lf 129754989961380) (lf 129754989961380)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 136355549839528) (lf 7748515291257270468616) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 927837191354318991) (lf 3539321) (lf 909835981346619442) (lf 927837191354318991)) (node (lf 65424633258007) (lf 9371765728147973521432) (lf 65424633258007) (lf 65424633258007)) (node (lf 1522266157846528083) (lf 17249026170) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 13153894450) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50029859676187) (lf 810737553593761820) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 7896017198347805163550) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 945847192018108454) (lf 5973385289) (lf 5973385289)) (node (lf 139105067180221) (lf 9002758783581515202574) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 29139809902597) (lf 1144008874291871788) (lf 29139809902597) (lf 29139809902597)) (node (lf 42336097181701) (lf 7527109347266800336942) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523604055) (lf 107761266884616) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 8707754997987748134934) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2617434119) (lf 3162451) (lf 7453376408669798318116) (lf 2617434119)) (node (lf 3288719405) (lf 1135023665269669972) (lf 3288719405) (lf 3288719405)) (node (lf 129756131049668) (lf 1157515273314795528) (lf 129756131049668) (lf 129756131049668)) (node (lf 132507057627309) (lf 945830696458010632) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295474329) (lf 3408255) (lf 134148338384946) (lf 14295474329)) (node (lf 8120639543) (lf 8855148809891132719132) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 1157515274254319638) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440148023) (lf 115462009143366) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983818403978) (lf 774708756708950046) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309039) (lf 8043699237328807100446) (lf 4228309039) (lf 4228309039)) (node (lf 9150562459341049888920) (lf 141303619682354) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105473) (lf 8707754993589701623822) (lf 2105473) (lf 2105473))) (node (node (lf 25841275035655) (lf 918833290969448500) (lf 25841275035655) (lf 25841275035655)) (node (lf 8412670170696942895236) (lf 8043618185729653817398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778333) (lf 8707502788712033533960) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 7305649328194964455450) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110511187435657) (lf 3375457) (lf 909818389160411174) (lf 110511187435657)) (node (lf 16174686381) (lf 1144050655733727352) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 10805690382) (lf 14966972619) (lf 14966972619)) (node (lf 16107815086) (lf 91269531746326) (lf 16107815086) (lf 16107815086))) (node (node (lf 47832447000599) (lf 927831143100301328) (lf 1098986069137719364) (lf 47832447000599)) (node (lf 16711622809) (lf 7527109337371195686940) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 84671053348890) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410180837560) (lf 137454792163436) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52228882882575) (lf 1116982328389730334) (lf 52228882882575) (lf 52228882882575)) (node (lf 9371806279240076607646) (lf 9150395803058917769260) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 104576584825608357357895706) (lf 945864778902454305) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 7453178242589612261398) (lf 3318163) (lf 3318163))) (node (node (lf 10920724719606218129416) (lf 927841589735833654) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535120453641) (lf 9372062982216054931510) (lf 44535120453641) (lf 44535120453641)) (node (lf 1777825) (lf 6125012661583527231496) (lf 1777825) (lf 1777825)) (node (lf 3457327) (lf 882790193923768346) (lf 3457327) (lf 3457327)))) (node (node (node (lf 25840603750407) (lf 3482023) (lf 9002920926362240368678) (lf 25840603750407)) (node (lf 93091568025198314593337380) (lf 7896134284241535614992) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965257) (lf 13288874054) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 108862657576996) (lf 16846315731) (lf 16846315731))) (node (node (lf 1253401) (lf 837759151089598488) (lf 8707809069770579001418) (lf 1253401)) (node (lf 137451705696443) (lf 8043744272225569259548) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441649815) (lf 90170758971428) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663513274) (lf 693632411296284686) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 8191210140627843104910) (lf 1144006675268616232) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 9371864818334892130348) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 1157554860700041298) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 9002758787979561713686) (lf 3440913) (lf 3440913))) (node (node (lf 163831125229612) (lf 963872585778118714) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027399305) (lf 9298113888429124780108) (lf 14027399305) (lf 14027399305)) (node (lf 15906676901) (lf 738665113598590984) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 8707755000186771390490) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 11074084997) (lf 3539273) (lf 7453232293481722200100) (lf 11074084997)) (node (lf 3288719375) (lf 1117004868713644108) (lf 3288719375) (lf 3288719375)) (node (lf 59928551710789) (lf 1319041) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664285675688) (lf 7453376393276635529224) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 44531361898505) (lf 3277179) (lf 108859570569266) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 9372062965723380514840) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410953392339) (lf 1157515273717448718) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 15838576690) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1270064576834273307) (lf 837759151358033948) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058221) (lf 8043600158137004769310) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 1098969579348983846) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606910140) (lf 891790796242960398) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1315079681179164676) (lf 900815593925050414) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 11953868503918762827780) (lf 7896125293534955274286) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523603999) (lf 129751499767816) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 7748542320551616135190) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271623) (lf 3293523) (lf 891802894092255268) (lf 13745036271623)) (node (lf 3288703017) (lf 1117010366271782998) (lf 3288703017) (lf 3288703017)) (node (lf 100948774286038799349235726) (lf 891801246032773128) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 82472901722126) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295474309) (lf 3539327) (lf 9002902928456405270596) (lf 14295474309)) (node (lf 3825541145) (lf 6862945485923151052828) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 82472030093334) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 137452242026566) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020239958042) (lf 819744752982736926) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 8855419026968287068190) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978123) (lf 891820489163980868) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056881) (lf 909805197973864462) (lf 1056881) (lf 1056881))) (node (node (lf 3154436103) (lf 954870335466537012) (lf 3154436103) (lf 3154436103)) (node (lf 5839069255) (lf 9371846809433940754486) (lf 5839069255) (lf 5839069255)) (node (lf 761937) (lf 5682272789415183171592) (lf 761937) (lf 761937)) (node (lf 3309863) (lf 9002749782979330211866) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900803498022609028) (lf 3490145) (lf 7305793449980110340134) (lf 900803498022609028)) (node (lf 8855234388183685070992) (lf 5829873768000938803216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439662223) (lf 17248206870) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200706608) (lf 10067296278) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 10256777031044749778950) (lf 1080953530431176720) (lf 9002920943954426413126) (lf 10256777031044749778950)) (node (lf 4094124059) (lf 8855274910680699322396) (lf 4094124059) (lf 4094124059)) (node (lf 52232641470487) (lf 1157562553523453978) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 5682272792713718054926) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798350) (lf 783718705078321192) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056831) (lf 9371765739143089799212) (lf 1056831) (lf 1056831)) (node (lf 138003676356811) (lf 1062958374515998790) (lf 138003676356811) (lf 138003676356811)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251))) (node (node (lf 11879653543) (lf 963877534855512118) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095304) (lf 9298077849736501100602) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990885) (lf 7453178234893030866952) (lf 1990885) (lf 1990885)) (node (lf 3227955) (lf 1062934181702942746) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9961593105863934074886) (lf 3277173) (lf 9002956955159259398182) (lf 9961593105863934074886)) (node (lf 16443187381) (lf 6862891440528599253016) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 14094180434) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 134151425392676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107210760) (lf 927831143637172248) (lf 1062960570653573194) (lf 84628054252200188107210760)) (node (lf 137451705688218) (lf 9371927859933582409756) (lf 137451705688218) (lf 137451705688218)) (node (lf 122609976533143) (lf 91262820859937) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 7748326143371455447054) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 819749701120606252) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 8855401020266358947884) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 1157562557281550418) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 891795194289471510) (lf 3211543) (lf 3211543))) (node (node (lf 1417261) (lf 1116994973108994106) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9372026965513663807564) (lf 50033081294923) (lf 50033081294923)) (node (lf 974919) (lf 7453232278088559411208) (lf 974919) (lf 974919)) (node (lf 3506497) (lf 7748542322750639390746) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1138821) (lf 3227973) (lf 8707809043382299934746) (lf 1138821)) (node (lf 59927477723173) (lf 918844288233209928) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813212455051) (lf 9298122900026426048596) (lf 113813212455051) (lf 113813212455051)) (node (lf 16711983305) (lf 882780298319118344) (lf 16711983305) (lf 16711983305))) (node (node (lf 113810124972175) (lf 3277175) (lf 1125991174495977510) (lf 113810124972175)) (node (lf 1499191) (lf 8043492068447412797464) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 16375881844) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 108862791794726) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 119307280507017) (lf 1116982327987077144) (lf 1098993765719113810) (lf 119307280507017)) (node (lf 8389107771) (lf 6862963501421172195358) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962077846) (lf 1157532867514368038) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 114852675792889672658419804) (lf 7748371179367729233934) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319065) (lf 927836092177694764) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9298239971626505338924) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 141303619698804) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 82471291338774) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 909817289648783396) (lf 1006706695)) (node (lf 11879702695) (lf 1080977171206242382) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323595) (lf 17247944737) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 9224263824355973709832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559503) (lf 3416479) (lf 111058593857586) (lf 114910844559503)) (node (lf 104465954168982) (lf 6641539521041959993372) (lf 104465954168982) (lf 104465954168982)) (node (lf 1089990970819895490) (lf 1062938032275816462) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9298262528114529304756) (lf 111063828348996) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120407060603019) (lf 954852741669879836) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091037) (lf 7896044219945569435678) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 1157562554328760358) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 78073244827662) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692565637) (lf 981880387217866798) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 9371765743541136310324) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038159) (lf 6051171642093026263048) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 9224317875248083648534) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 945846089620799524) (lf 40134926016521)) (node (lf 7583703057) (lf 1117012565295038554) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1157540562082611208) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 108861181181966) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 116560313417880) (lf 774708755769425936) (lf 8707809066472044118084) (lf 116560313417880)) (node (lf 12416639129) (lf 6862972507520915324956) (lf 12416639129) (lf 12416639129)) (node (lf 16443416787) (lf 891797393312587802) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950812216) (lf 137452510462026) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1302559) (lf 927831144039825438) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 67626341195803) (lf 1157554859760517188) (lf 67626341195803) (lf 67626341195803)) (node (lf 3162371) (lf 1062927585304739854) (lf 3162371) (lf 3162371))) (node (node (lf 100066833784994) (lf 1116991674574110772) (lf 100066833784994) (lf 100066833784994)) (node (lf 118211393167559) (lf 9371909859828724056118) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 7453160220494521352200) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624270987) (lf 3309933) (lf 9224254833649393369126) (lf 13624270987)) (node (lf 168229171806259) (lf 8043492064049366286352) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465229) (lf 11141390374) (lf 5436465229) (lf 5436465229)) (node (lf 16175177937) (lf 108861986488346) (lf 16175177937) (lf 16175177937))) (node (node (lf 118209782161559) (lf 756694357796782104) (lf 945864781318471750) (lf 118209782161559)) (node (lf 8254873651) (lf 7822338307344378200092) (lf 8254873651) (lf 8254873651)) (node (lf 65427317907479) (lf 891802896977936420) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204713140443) (lf 7305586271203111387150) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 105014032031887) (lf 918826693899681832) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788214909369626001440) (lf 8043618180232095678508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855771) (lf 945866983227408458) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178761) (lf 9224110709665224228886) (lf 3178761) (lf 3178761))) (node (node (lf 101716168319113) (lf 1135014320695902262) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 9150566947541339553850) (lf 114912455614601) (lf 114912455614601)) (node (lf 133056209371298) (lf 9224065665972369047560) (lf 133056209371298) (lf 133056209371298)) (node (lf 3391797) (lf 7748515301152875118618) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 9003074042152501477402) (lf 1597579)) (node (lf 1062952877965025444) (lf 1135017068199903304) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 927853687049044106) (lf 9372081014206750490710) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16174882985) (lf 74774709944328) (lf 16174882985) (lf 16174882985))) (node (node (lf 783713206245908618) (lf 3449251) (lf 1062957271447273522) (lf 783713206245908618)) (node (lf 34638307680295) (lf 6715425574329711493144) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855378520966094717072) (lf 1319030) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664576181) (lf 134151559610406) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7969822190145161576584) (lf 756694358065217564) (lf 1126029657402949740) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 8043564129339985739806) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 1157533967026012198) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792886373586534460) (lf 7453232281387094294542) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351717) (lf 1080958479508570156) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9372080991117006307372) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 90169080578056) (lf 8523604059) (lf 8523604059)) (node (lf 3195163) (lf 882787998256103446) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 7748515306650433257508) (lf 1543626759)) (node (lf 12819226767) (lf 963886879429279828) (lf 12819226767) (lf 12819226767)) (node (lf 114362968260804) (lf 725157614459142152) (lf 114362968260804) (lf 114362968260804)) (node (lf 1639378441399271468) (lf 9224281838754483224584) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7674638256168252850312) (lf 3539325) (lf 1126015363751493682) (lf 7674638256168252850312)) (node (lf 1515577) (lf 7600770212876601507868) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 88520216461326) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511223) (lf 13154304068) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 837756402579759242) (lf 1134996726765027356) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341807) (lf 9297996769550045495326) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 115459526115378) (lf 16711885001) (lf 16711885001)) (node (lf 17114816703) (lf 882783600209592334) (lf 17114816703) (lf 17114816703))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 9372026952319524274228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14966972575) (lf 7305550239107557474312) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 6125057707475405668378) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454789) (lf 3391835) (lf 1125990074984349732) (lf 92918464454789)) (node (lf 16174686383) (lf 1144046257687216240) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 88519813808136) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114456239) (lf 134149948997646) (lf 17114456239) (lf 17114456239))) (node (node (lf 17044108140551) (lf 837759150552727568) (lf 9003074065242245660740) (lf 17044108140551)) (node (lf 16711622837) (lf 8043600157037493141532) (lf 16711622837) (lf 16711622837)) (node (lf 1098997070630109380) (lf 1157554856941944858) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712114361) (lf 137453047332946) (lf 16712114361) (lf 16712114361))) (node (node (lf 34636696870927) (lf 981874339568369694) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 67626072629275) (lf 1126007669787672644) (lf 67626072629275) (lf 67626072629275)) (node (lf 3252619) (lf 693636809342795798) (lf 3252619) (lf 3252619))) (node (node (lf 22542605918217) (lf 837769597188259894) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661570228418) (lf 9150666024534118629430) (lf 117661570228418) (lf 117661570228418)) (node (lf 1826977) (lf 675614718815289352) (lf 1826977) (lf 1826977)) (node (lf 3309867) (lf 9002758790178584969242) (lf 3309867) (lf 3309867)))) (node (node (node (lf 25840603766799) (lf 3408241) (lf 891803993603883046) (lf 25840603766799)) (node (lf 64324987412517) (lf 8855247882485865283600) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 2105394) (lf 5436448841) (lf 5436448841)) (node (lf 16175177937) (lf 91270471270436) (lf 16175177937) (lf 16175177937))) (node (node (lf 117659959230615) (lf 878297595049787416) (lf 1098987168649347142) (lf 117659959230615)) (node (lf 138001394393243) (lf 8043708243428550230044) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215052822) (lf 1157554857613033508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578660539) (lf 9224047654872394416142) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7010483411371519295630) (lf 1080956280485314600) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564833) (lf 7896125292435443646508) (lf 1564833) (lf 1564833)) (node (lf 1126021967331868826) (lf 1157562556744679498) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244303) (lf 7453232285785140805654) (lf 3244303) (lf 3244303))) (node (node (lf 12416524425) (lf 918836589504331834) (lf 12416524425) (lf 12416524425)) (node (lf 14564270277) (lf 9372080998813587701818) (lf 14564270277) (lf 14564270277)) (node (lf 1876133) (lf 7305649318299359805448) (lf 1876133) (lf 1876133)) (node (lf 3359035) (lf 9224254827052323602458) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 4630585349) (lf 3424585) (lf 1125984577426210842) (lf 4630585349)) (node (lf 1062952877965025444) (lf 963882481382768716) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535388921925) (lf 9372063014101892137072) (lf 44535388921925) (lf 44535388921925)) (node (lf 131956697792680) (lf 9002893888271801679880) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 927837191354310794) (lf 3187075) (lf 945864778902454322) (lf 927837191354310794)) (node (lf 65425170161703) (lf 8043618169236979400728) (lf 65425170161703) (lf 65425170161703)) (node (lf 185823237144659) (lf 1157507577135939598) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 13288128562) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738724379) (lf 878300893853155356) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 8043591150937750011934) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 1157540564095877158) (lf 8120901717) (lf 8120901717)) (node (lf 139104664527037) (lf 747675611388231694) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29140078338053) (lf 810743601377476654) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734143692805) (lf 8043618181331607306286) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376054815) (lf 108860778528776) (lf 6376054815) (lf 6376054815)) (node (lf 3326235) (lf 9002902903167637831702) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764917767) (lf 3195219) (lf 7748524313849688014884) (lf 4764917767)) (node (lf 3288719401) (lf 1144030864524427348) (lf 3288719401) (lf 3288719401)) (node (lf 129756332400836) (lf 1157516372826439688) (lf 129756332400836) (lf 129756332400836)) (node (lf 139104127590605) (lf 1062924286769856520) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295441541) (lf 3441023) (lf 137447141720114) (lf 14295441541)) (node (lf 3825639465) (lf 9150296715071022415900) (lf 3825639465) (lf 3825639465)) (node (lf 12544200349672429731908) (lf 882787998994300950) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523800663) (lf 129755660517446) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983952621706) (lf 878296495940796446) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309023) (lf 7896134291938117009438) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 7919255585) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 9002902898769591320590) (lf 1056895) (lf 1056895))) (node (node (lf 3691323431) (lf 927840490224205876) (lf 3691323431) (lf 3691323431)) (node (lf 8412670172895966150788) (lf 9297996782744185028662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778329) (lf 9002650693891923230728) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 7453223280784909303834) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261177481) (lf 3408225) (lf 945847186716246054) (lf 110512261177481)) (node (lf 11879653521) (lf 1144052854756982908) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 17248141326) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084542638) (lf 107762206408726) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 30238650327047) (lf 954852740864573456) (lf 1126007667170394180) (lf 30238650327047)) (node (lf 9150418326558640242840) (lf 7600896313666168111132) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48934106488855) (lf 1125984577425514522) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 16375529588) (lf 2056315) (lf 2056315))) (node (node (lf 86440483642843358226989070) (lf 1134996726899245086) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516157) (lf 8855256905078282829868) (lf 516157) (lf 516157)) (node (lf 122610245066955) (lf 945864784204152902) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 7748326147769501958166) (lf 3326211) (lf 3326211))) (node (node (lf 97318121824421) (lf 927848737836482614) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964745) (lf 9372080996614564446262) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105553) (lf 693629112761401352) (lf 2105553) (lf 2105553)) (node (lf 3522863) (lf 891797393312727066) (lf 3522863) (lf 3522863)))) (node (node (node (lf 43432789794823) (lf 3506545) (lf 909818392113397798) (lf 43432789794823)) (node (lf 11363716799950966136882) (lf 9372026932528314974224) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436416017) (lf 17248600134) (lf 5436416017) (lf 5436416017)) (node (lf 137455330025682) (lf 111061680865316) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 48929945346057) (lf 878304192119652376) (lf 9002956974950468698186) (lf 48929945346057)) (node (lf 1126004373065261210) (lf 8855419025868775440412) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631495) (lf 141298250989604) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663316666) (lf 7231817309306648477710) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191210140627843072142) (lf 783720904101576748) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 7896134299634698403884) (lf 1548449) (lf 1548449)) (node (lf 6241869901) (lf 115459526410322) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 747680009434742806) (lf 3457297) (lf 3457297))) (node (node (lf 19998818348) (lf 981886984287633466) (lf 19998818348) (lf 19998818348)) (node (lf 14564270217) (lf 8855419052257054507084) (lf 14564270217) (lf 14564270217)) (node (lf 16443547845) (lf 747672308289945608) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 9002902905366661087258) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 13221568645) (lf 3162443) (lf 7748380198661611896868) (lf 13221568645)) (node (lf 4228243495) (lf 1135019267223158860) (lf 4228243495) (lf 4228243495)) (node (lf 59929625469003) (lf 88520216551438) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 7748524298456525225992) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090458612408334) (lf 3309947) (lf 1126008766681628722) (lf 10035389090458612408334)) (node (lf 101717107859607) (lf 9372080980121890029592) (lf 101717107859607) (lf 101717107859607)) (node (lf 133605092925651) (lf 747686058359308302) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 16375513138) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1270064576834289691) (lf 878304192388087836) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685058205) (lf 7379535385880762466334) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 1157559255793827878) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204256956) (lf 909805195020877838) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1315079681447600132) (lf 918829992434565166) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1459208065542299652) (lf 9150503890549486485550) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070935) (lf 134149546344456) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 9002920917566147346454) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134925950983) (lf 3342675) (lf 9224263839749136498724) (lf 40134925950983)) (node (lf 3288702993) (lf 1135024764781297750) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623630) (lf 1157533965012746248) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1135039063399366860) (lf 90169483231246) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14295670941) (lf 734170311808974864) (lf 891820486278299716) (lf 14295670941)) (node (lf 8120639529) (lf 8043537106642709839900) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771155) (lf 141297311465494) (lf 134704738771155) (lf 134704738771155)) (node (lf 13798732086666477617206) (lf 115462277578826) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 10478164998020239958042) (lf 837759151492251678) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341855) (lf 9150566932148176764958) (lf 8523341855) (lf 8523341855)) (node (lf 51133398212635) (lf 1157533969039278148) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105599) (lf 9224281842053018107918) (lf 2105599) (lf 2105599))) (node (node (lf 3691307015) (lf 963869287243235380) (lf 3691307015) (lf 3691307015)) (node (lf 5839118407) (lf 9150503894947532996662) (lf 5839118407) (lf 5839118407)) (node (lf 761889) (lf 6051207670890045292552) (lf 761889) (lf 761889)) (node (lf 3424553) (lf 738675009203240986) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812294115631236) (lf 3514795) (lf 7453367402570055188518) (lf 900812294115631236)) (node (lf 32439284441139) (lf 6862891436130552741904) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893165199) (lf 10805788698) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188794928) (lf 90170288537626) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10256777044238889312262) (lf 1116982327450206224) (lf 909835984299442246) (lf 10256777044238889312262)) (node (lf 67624059232283) (lf 9150422815860589019164) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003847) (lf 747687708901818404) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 6051207674188580175886) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 810740302842593320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 7379535393577343860780) (lf 499769) (lf 499769)) (node (lf 122610245001371) (lf 1157554859894734918) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335497) (lf 981884785264377910) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101460473106039078920) (lf 8043708259921224646714) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876163) (lf 7748326140072920563720) (lf 1876163) (lf 1876163)) (node (lf 3277107) (lf 1098962979258777626) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9961593105864873598982) (lf 3309941) (lf 945847189132427302) (lf 9961593105864873598982)) (node (lf 12685058213) (lf 8043483061248158040088) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 17248698450) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 11006820388) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774792) (lf 954852741401444376) (lf 9224434997425697816650) (lf 10330573028833030774792)) (node (lf 1548349) (lf 9372026939125384740892) (lf 1548349) (lf 1548349)) (node (lf 999917878962176198) (lf 91268122558502) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727732084845) (lf 9002704740385986658318) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 837764099630121004) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 9298122878036193493036) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 1157559260491448428) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 909809593067388950) (lf 3277079) (lf 3277079))) (node (node (lf 3288703013) (lf 1135009371618508858) (lf 3288703013) (lf 3288703013)) (node (lf 181424653697099) (lf 9298276018015710412876) (lf 181424653697099) (lf 181424653697099)) (node (lf 974887) (lf 8707610875103090622472) (lf 974887) (lf 974887)) (node (lf 3522881) (lf 8707773014585280905242) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1335429) (lf 3260741) (lf 9002956948562189631514) (lf 1335429)) (node (lf 130304007577765) (lf 963880282359513160) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410282221707) (lf 9372026969911710318676) (lf 120410282221707) (lf 120410282221707)) (node (lf 15369576617) (lf 891787497708077064) (lf 15369576617) (lf 15369576617))) (node (node (lf 113811198713999) (lf 3375481) (lf 891820483057057842) (lf 113811198713999)) (node (lf 31339772796967) (lf 6862963498122637312024) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 16375619700) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028083) (lf 111061815083046) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119309428007063) (lf 1144003925751349272) (lf 9224471030620763357266) (lf 119309428007063)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 999917328870719638) (lf 891803990382395425) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419772) (lf 738668412133474318) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 954857689941966892) (lf 1319057) (lf 1319057)) (node (lf 1614019) (lf 9372026947921477763116) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 1157562559563251828) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 7305793441184017317910) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 945846087204618276) (lf 1543577607)) (node (lf 11879702671) (lf 1117005968225271886) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871749) (lf 137449759055994) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441600868428) (lf 7748542312855034740744) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 792721505079378056) (lf 3441021) (lf 1126010965704917042) (lf 792721505079378056)) (node (lf 101167352037526) (lf 6862900449926877265948) (lf 101167352037526) (lf 101167352037526)) (node (lf 1089990970954113218) (lf 1157554856136638478) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040562678857908) (lf 115461874925636) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073885339) (lf 963859940924637212) (lf 120409073885339) (lf 120409073885339)) (node (lf 9298010295745849426076) (lf 8043618172535514284062) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368585) (lf 141300398063666) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577273406) (lf 7305793436785970806798) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8412526040113757855906) (lf 1080959579020197934) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 8043618184630142189620) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 6124958618387998687240) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 1062931983351250966) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 9224317882944665042980) (lf 40134926082057)) (node (lf 11879702701) (lf 1144034163059310682) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 1157554855733985288) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 111060204470286) (lf 17114734799) (lf 17114734799))) (node (node (lf 116560313385092) (lf 783715955024183312) (lf 9002956971651933814852) (lf 116560313385092)) (node (lf 16711622839) (lf 8043564128240474112028) (lf 16711622839) (lf 16711622839)) (node (lf 14564368581) (lf 891801247240732698) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070710259286072) (lf 129756465823826) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 17044242358287) (lf 954852741804097566) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 9371765736944066543656) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 1098986072023400516) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 1098956382323769358) (lf 3187075) (lf 3187075))) (node (node (lf 100067236438178) (lf 1135006073083625524) (lf 100067236438178) (lf 100067236438178)) (node (lf 963883583378350274) (lf 9150566945342316298294) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827033) (lf 7748308125674411048968) (lf 1827033) (lf 1827033)) (node (lf 3195179) (lf 7453232287984164061210) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624369291) (lf 3342701) (lf 7453376409769309945894) (lf 13624369291)) (node (lf 1482805) (lf 6715389541134645952528) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 17248337958) (lf 5436465225) (lf 5436465225)) (node (lf 16175177905) (lf 129752707727386) (lf 16175177905) (lf 16175177905))) (node (node (lf 118209782210711) (lf 774708756306296856) (lf 9224317901636362715206) (lf 118209782210711)) (node (lf 67623924949019) (lf 8043699236229295472668) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426780905495) (lf 1157533966891794468) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140411) (lf 7453160223793056235534) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 122606218076303) (lf 927833893154439208) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 8855274919476792344620) (lf 1564861) (lf 1564861)) (node (lf 138003407790235) (lf 1157540566511796298) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211529) (lf 747680004871340054) (lf 3211529) (lf 3211529))) (node (node (lf 12416524453) (lf 1144014371850010678) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 9298140900131284402234) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 6125057697579801018376) (lf 1941733) (lf 1941733)) (node (lf 3424565) (lf 8707745992987516633114) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 106663500660868) (lf 3227975) (lf 1062934182374506522) (lf 106663500660868)) (node (lf 129754184655012) (lf 1144024267454660680) (lf 129754184655012) (lf 129754184655012)) (node (lf 981896882577490058) (lf 9298239996915272777818) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16711753897) (lf 7305793433487435923464) (lf 16711753897) (lf 16711753897))) (node (node (lf 927828394321764490) (lf 3473785) (lf 107760058925106) (lf 927828394321764490)) (node (lf 30239992635415) (lf 7896017195049270280216) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 2105462) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 11141038118) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269787) (lf 774708756574732316) (lf 1126034055449460852) (lf 1269787)) (node (lf 8389107757) (lf 6715425577628246376478) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 1157536166049300518) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245805) (lf 7748380186566983991310) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29140078370853) (lf 1116987276527599660) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 7527082325669036064814) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 91268592222216) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 9224254824853300346902) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 882795694837497892) (lf 2617368583)) (node (lf 855780697969049742) (lf 981901277938794580) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027697860) (lf 1157507576733286408) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104396091597) (lf 8707809033486695284744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 936845490254913672) (lf 3359103) (lf 1099008059235991602) (lf 936845490254913672)) (node (lf 3825655861) (lf 7822131141761518780444) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 141296774594574) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 137452107808836) (lf 8121147479) (lf 8121147479))) (node (node (lf 981871590655615114) (lf 1144003926019784732) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341791) (lf 9371783745845017919518) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 141301337702450) (lf 14564270233) (lf 14564270233)) (node (lf 140204578693311) (lf 7453376396575170412558) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1368103) (lf 837768497676632116) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9372062981116543303732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 7453124191697502322696) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 738675004639838234) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110510650499205) (lf 3539291) (lf 882796790993535014) (lf 110510650499205)) (node (lf 11879686313) (lf 1144046259834699888) (lf 11879686313) (lf 11879686313)) (node (lf 13893198023) (lf 141296371941384) (lf 13893198023) (lf 13893198023)) (node (lf 17047617742) (lf 9530425358) (lf 17047617742) (lf 17047617742))) (node (node (lf 30238650343447) (lf 900809545336029200) (lf 1062957272118689860) (lf 30238650343447)) (node (lf 12416524441) (lf 9371765730346996776988) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 1157559254988521498) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 134156257230956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52228882915343) (lf 981891931754414110) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 6862972516317008347180) (lf 17114325167) (lf 17114325167)) (node (lf 104575551798932480008470554) (lf 1157562556342026308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3260675) (lf 7231817313704694988822) (lf 3260675) (lf 3260675))) (node (node (lf 26940786647049) (lf 900819991971561526) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 9224047651573859532808) (lf 1777873) (lf 1777873)) (node (lf 3326251) (lf 747682208457998362) (lf 3326251) (lf 3326251)))) (node (node (node (lf 43432789811215) (lf 3441009) (lf 9224263840848648126502) (lf 43432789811215)) (node (lf 64325255864357) (lf 9371765723749927010320) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965261) (lf 13154656324) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 11006263332) (lf 16846332147) (lf 16846332147))) (node (node (lf 963870386419859607) (lf 810737553325326360) (lf 9224471024023693590598) (lf 963870386419859607)) (node (lf 138001528610971) (lf 8043735265026314502172) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748167) (lf 1098968479837356068) (lf 119311441748167) (lf 119311441748167)) (node (lf 138005018534075) (lf 6051225688587089690638) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 8191075032088930599054) (lf 1116985077504344104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105535) (lf 8043699245025388494892) (lf 2105535) (lf 2105535)) (node (lf 1126021967331803290) (lf 1062964968028782625) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 7748380190965030502422) (lf 3293455) (lf 3293455))) (node (node (lf 6789194545579406164104) (lf 927843788759089210) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 9372026963314640552008) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 7453223270889304653832) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 7453376403172240179226) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 4630814725) (lf 3457353) (lf 7231871364596804927524) (lf 4630814725)) (node (lf 1433647) (lf 981896879892283468) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 9372081028500401651824) (lf 59928820162635) (lf 59928820162635)) (node (lf 136354744303784) (lf 882780301674709000) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 1187857) (lf 3219847) (lf 1062958370958917682) (lf 1187857)) (node (lf 65424633159703) (lf 7896134288639582126104) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505580115) (lf 693632416597884942) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664461525) (lf 13556596786) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50031738740763) (lf 819744752848519196) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 6863008537417445982238) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 1157554857747251238) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606975724) (lf 9224119712466432475150) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1315079681447624741) (lf 819750800632234030) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 46734412128261) (lf 9297996778346138517550) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604047) (lf 111059801817096) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 891795197510860822) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 8707755005684329529380) (lf 4765048839)) (node (lf 3288719377) (lf 981902377450422358) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 882794046778015752) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1098953083788886024) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295670937) (lf 3473791) (lf 7748524331441874059332) (lf 14295670937)) (node (lf 3825639449) (lf 9297870667660967264284) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230546) (lf 1157559254720086038) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8523800631) (lf 134153707094086) (lf 8523800631) (lf 8523800631))) (node (node (lf 1286173) (lf 783715955963707422) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 8043708244528061857822) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278219) (lf 17247944754) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 891790799464349710) (lf 1056893) (lf 1056893))) (node (node (lf 2751782919) (lf 927848737702264884) (lf 2751782919) (lf 2751782919)) (node (lf 1630279) (lf 9371783759039157452854) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 639585921796259848) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 7748371185964799000602) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 1098969576328544294) (lf 110512261243017)) (node (lf 16174686377) (lf 1144052856904466556) (lf 16174686377) (lf 16174686377)) (node (lf 13893197967) (lf 10805755926) (lf 13893197967) (lf 13893197967)) (node (lf 17047339182) (lf 108861718052886) (lf 17047339182) (lf 17047339182))) (node (node (lf 47832447049751) (lf 963859940119330832) (lf 7748542346939895201862) (lf 47832447049751)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 65426915254295) (lf 1125988427864424474) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827377979483) (lf 137455329034356) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664234464075638292494) (lf 1144003926154002462) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516153) (lf 9150404810258172526636) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 945864782056669254) (lf 138003676356819) (lf 138003676356819)) (node (lf 3350935) (lf 693636813906198550) (lf 3350935) (lf 3350935))) (node (node (lf 92919941079177) (lf 954863187500105782) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 8043681238323460374586) (lf 44535120437257) (lf 44535120437257)) (node (lf 1712289) (lf 7231817306008113594376) (lf 1712289) (lf 1712289)) (node (lf 3162419) (lf 909811792090644506) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43433863667727) (lf 3539313) (lf 9224281855247157641254) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 9372080975723843518480) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965201) (lf 13557309514) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 115459727441956) (lf 2007157) (lf 2007157))) (node (node (lf 10330573015638421454856) (lf 900809545872900120) (lf 945866980341727306) (lf 10330573015638421454856)) (node (lf 1126004373065261210) (lf 9150566931048665137180) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631447) (lf 1125990077601628196) (lf 122609976631447) (lf 122609976631447)) (node (lf 1135045111048782010) (lf 7305604285601620901902) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1318945) (lf 810742501865848876) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 7896161321232462676012) (lf 2105533) (lf 2105533)) (node (lf 8389369947) (lf 141301337997394) (lf 8389369947) (lf 8389369947)) (node (lf 3490065) (lf 9224119716864478986262) (lf 3490065) (lf 3490065))) (node (node (lf 19998916652) (lf 981891933633462330) (lf 19998916652) (lf 19998916652)) (node (lf 7969930299079227113608) (lf 9298140910026889052236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 7231871349203642138632) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 891797396534116378) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1351813) (lf 3244363) (lf 747687706016137252) (lf 1351813)) (node (lf 3154436111) (lf 1144026466477916236) (lf 3154436111) (lf 3154436111)) (node (lf 12249124504285802504266) (lf 141298384551969) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930637) (lf 8707754990291166740488) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072136) (lf 3342715) (lf 945866977925742642) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 6198817663272125448220) (lf 105015642742935) (lf 105015642742935)) (node (lf 133605361377491) (lf 1157516373229092878) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513076) (lf 966706) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 87421711769739) (lf 900809546141335580) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091061) (lf 7527109338470707314718) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 91267384262689) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 945833992576712718) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 927837191689322542) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463588810756) (lf 9372080992216517935150) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070927) (lf 9127772168) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 909809596020375574) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3391829) (lf 7748542328248197529636) (lf 13745036271621)) (node (lf 7583703085) (lf 1144031964036055126) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 909815644542287880) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399366828) (lf 91268994875406) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14295670917) (lf 734172510832263184) (lf 7748542345840383574084) (lf 14295670917)) (node (lf 8120639513) (lf 6862963500321660567580) (lf 8120639513) (lf 8120639513)) (node (lf 14564368595) (lf 1157515274522755098) (lf 14564368595) (lf 14564368595)) (node (lf 2039929) (lf 129755928952906) (lf 2039929) (lf 2039929))) (node (node (lf 1279072875734892573) (lf 878304192522305566) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 12819325111) (lf 9298140884738121613342) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978075) (lf 1157536168062566468) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 9002956941965119864846) (lf 2105597) (lf 2105597))) (node (node (lf 10846928735012546469894) (lf 981883685752750132) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 47834057990151) (lf 9298077847537477845046) (lf 47834057990151) (lf 47834057990151)) (node (lf 729169) (lf 6124994647185017716744) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 9224110711864247484442) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900812294652502148) (lf 3539297) (lf 7748515307749944885286) (lf 900812294652502148)) (node (lf 1378133375436881971) (lf 8043483056850111528976) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14966972559) (lf 17248239642) (lf 14966972559) (lf 14966972559)) (node (lf 1657395039200477232) (lf 91269800181786) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10256777044239291965446) (lf 1134996725959720976) (lf 9224281872839343685702) (lf 10256777044239291965446)) (node (lf 4228341811) (lf 9297996768450533867548) (lf 4228341811) (lf 4228341811)) (node (lf 47834326425623) (lf 1157516374705487908) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 6124994650483552600078) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 87421577519247) (lf 819747502097350696) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 7527109346167288709164) (lf 499761) (lf 499761)) (node (lf 138003676356763) (lf 1157559257941311558) (lf 138003676356763) (lf 138003676356763)) (node (lf 3514795) (lf 7453223278585886048278) (lf 3514795) (lf 3514795))) (node (node (lf 12416524455) (lf 1080963977066709046) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 8043735281518988918842) (lf 13490512069) (lf 13490512069)) (node (lf 1876131) (lf 8707556831907562078216) (lf 1876131) (lf 1876131)) (node (lf 3309875) (lf 84670314594330) (lf 3309875) (lf 3309875)))) (node (node (node (lf 96216999387275) (lf 3342709) (lf 9224317884044176670758) (lf 96216999387275)) (node (lf 16443220149) (lf 6641539518842936737816) (lf 16443220149) (lf 16443220149)) (node (lf 14027448465) (lf 15839010924) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 137449960325156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268893321) (lf 963859940656201752) (lf 1098989367672602698) (lf 10268893321)) (node (lf 4094124085) (lf 9372080982320913285148) (lf 4094124085) (lf 4094124085)) (node (lf 8191327264458147414166) (lf 882796790993436705) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732019293) (lf 693632415859687438) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270353) (lf 900814494413422636) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 9371909854331165917228) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 141303082827884) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 945838390623223830) (lf 3326231) (lf 3326231))) (node (node (lf 4094009381) (lf 1135014320964337722) (lf 4094009381) (lf 4094009381)) (node (lf 181425459003467) (lf 9372081008709192351820) (lf 181425459003467) (lf 181425459003467)) (node (lf 581671) (lf 9002758780282980319240) (lf 581671) (lf 581671)) (node (lf 3547567) (lf 9002920919765170602010) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c5e7865b0c422d6c1ec838106ee222c62585e90d4e08540cf861291171cf439f8bd50e862f3c32d861f17820f642ea881387e210d232dc3d90e7a1d045e98743179e1cfc5ea8733188e228c32d886f0eb6222c5678813178619e45dbc5150d91204e39e874117a60f646238acf07d21d0c5e788a30cb621bc3ad87bd1aba204c28e8a9300ae2d1c2ff81d0959f0af415f8b4700ae2a4a409c3d9188e1cf43a18bcf1146196c437875b11161e14610874117a61cfc5ea87330d921b1c33d8813174a03ec05b8a928cb71cf43a18bcf0e66196a451c243048a2d1c02a8a6e9027032c1ec873d0ba2172c1f48d5d0a0a139c5e245bf87b21cf43a18bcf0e7e2f541d18bc10c3e0fc462343d98bce187439e874117a61d0c5e7873f17aa1ccc2e885cb0c7a2edc1ec85b90b7e143c28a85190a3a2f145e18bbb15260e8c266867701662b3c188870d0a02228c07f8759243a21b453782450cc10f665db87430e7e18f430e873d0e822f4c5ea87330ba2172c91186770cf219ec5e18ba5099a02dc05e838f084e0e8c5498acf177605f42c2831107b21d643cc88a302761c2c087856b1796152c2a68d6687b31cf43a18bcf08e61d045e982bf02fa1ccc2e885cb0f06204c44480f907b21b1c06584e70a022f12911c61d0e7a1d045e98743179e1cfc5ea87330baa0e0c1c09223159e161418892210e1a0d8415e82bf11462d1c549875910da19842398477177629bc02b80aea4471d0c30e873d0e822f4c5e7873324461b24444888b11221d643ad875f114621bc3c49225152605f407e8039243a29bc913c24508ee1982912c73f0e7a2f5439980b301622f0c5d2857d06161c32911c2bf05722a4c0588ba4a4430c442c286c90e1a222490fc8a5114548762ea8383070202ba90dc6790a2a15f436484b7237222225dbcbb724331d043a18612a42f1ed4699c85110112ede3a1873f0c7e1cf43a08bd317aa279c4f4837d06ee0dbc90b85e50ce6466c5d2867b1a662eda90bc6710bc948563f3888d114d361e3b0878a976f0bcc5db4d339b0e0b946995213a2e22222908c2e52281483e0318134a41b1d0c39f863ca4170bcc09a5209893220e6001883910d21d3a903c7430e7a193a902c15f025d1d9644a8764a40713e48b2520180c6003a8ffc547092d47f639e85ab0bb147ee8fd830506022b0a8fdcabf061e2b7a199c50f0e720acc19986b306ca1b1c8fcd1bf0fed477624091dca3ef46f409f51f58e7a19428f9c21f1d0547c61b785cb02e50496092800ea37717148dd84b8a3df1cd42b986dd23d717148f58724a3db17148ba91eba35e214a8edc18323b51f963f28276a3d30d1c8f448af8ec622bc8ba51e98492479e0e0822ea3cb060c18b833f0709478e8e6856aa2270de41b49112a3c317b40d551df848e08428eec3a307ed476e2cf85d8a3b30a3c74751d798de31c41c251d58b9617341c251d3874610b28e8c7f506c9473e22c85d8a39b128425186730add472e2018430a3930e1c1d951b1a3620d928e3c189031607ba54dc7350e722a6a8e2c2e504c9470e3b0885ea383070415051b3866e46ca8dfc75b111546f62e28799114a21528ddc8552373229441f485b8ebe216c2e251b78306050a8dad03b09be41128d9c2af0d720d948ba91b18fe646be45888aea35b149c063477b912e1dea8d5c1ef038f062c0e35047a08e152482151a9914a1f923c7c8830f1d469e2f583b2a34b093c18d819f2347318c6308384a343093c18d819f041533de67b8cf90709467e0c291850ba20e128cec88d0fcd466e0cf831b0505466616480c0a32f179c2f2416d830205b28cac72d0ca1464e171904ea31f0b3c8c7519190d21f2a8c7c52b2309463620983fca3170ff4892d12503ed46262f585e4a30f0614297810ca30b061408651838022003a8c0c49722ff0ffc8bec81f106d45ce18891728e531cd42c98728a2f717b42f247ed91621fb28bcc389089e10421e3c389078d45de39a85970e5145d639a8728a2e71cdc2c28365027e1fd48b8c8a50f3145be39d865f22db0d9443888730ff145ae41b8899910622628b4c5c5109622c442951678bee17921e6c00d079920ae458882aa2cb0e241e64861912a21828b0c5ed22c1458e3e2874710c218b28b0c28103591df6434877ca25744ac200515fa2b207e23a5c74b0005457610f81f8a2b744a43c747cf81fe14123abc7570f9d45663e6875180061d4c3a85157880244940fc478d828e047403e878d0ed7225c3b5515589f203c28a9c7430e7a193c1b7873f0e7a0ddc8a982f10de9454e8a9844f0bfe17f46b0515386de1cfc39e85cb06ee15ac33982f10de5454600f800e903f220c40f514f802e06723e4c0170e9b1f240cc874d0f611ede3ab87b6a29b447c4195119800644640ce514b817e003a8a4c29109ba45028a3c263227e125a41dc851107545164348838a2870f7c30851418932099489fc83b10a21f7a89ec01f019144ee1478cbca2730a4413251378fae44d644a87aca26709b413151318e821cfc262869ca25f21a43ee512d87fe44ae001881f2253220c3a55127802e0662890d121073944963e6882390a2208a891c41b07fd448640e911f912a200288ec19b2237000c88cc7ad112a1d12406c8971019445e44187c8a22b13e425347b9912e1ee2889c18b045d444623982430cbd) (ReplayFast.packedGroup 6 0x57403580ab013229d292bc7430e7a29345278cb7016a047c64cc4cb1931026639e87430e82305492a851917de143c60585b50f06494c54c82b90fea1e8c39f8c17062205ec3998c5b01c603945a181a3066a0d940ae824101322d2c02b8c2aa4ab1cf43a18741182a0ae439f8c170cf6222439986c8993332640075253857205ec28e80f8a4a31e1c3dfc8730f7d1eb60be87aca49f1d0439f84c10ce21a72926c36501f61fdc3c2c88d0f09492e3fb8364a4931d6444486c8a48f17a434f52458bd618428fcd1f906c9490e3a191f4a48305f407e80a10ee71e144468772a47f301c05e8baca47b175408f91310bde17d4215523b8bda18428f8c73f0e7a1d0c60b8741182a19e433d8c07016e2eb23f4c8b10fd146f62b686d50e1104f68de813c99331d0c39e85d507060e041bb842d080e01940338405182202ac0a191f1180229d457e8b4300de044c64c52398c3a10d291bc891246b21743c4523380ca003a918c7430e7a08ac328522981ca461290bc311027d48563a1873f1a6f17bc31f43d98e861d041ec4ccd8b8a02743ae885897f71e84429488b87060ddc44580c2948317143bac785111a215a3aec75d0ee9213e3b0884e910321ac3d0c8b10f41047e2f4811e8f5b03f44f4813e8e8f225c440411f8e7e2b3c3a387430c7a047c5d28b5a823f1d0c39f811f0e8218f42df82810f5a2dca08fcb730e861cfc39e85d10b96131408f83890bba293c52b863d0c3e35746b984fd1afe1374520411f959e1d1c08f85e917492e1e24a913f04c11a3e2ea838307020f2402d8081015517de90a8274823f1314567874700322dcc3a1873f07060ddc63681a30bee176c2f0868f0c7a2d6c5c380ff01d20304007811f02852e1e2e885cb0a022e1c5fd45f7999a1d0439f82810bee1a7a666cb731a6e1eb45ad4c6d86fa0dbc1514c478bfe35725c3c7430e821cf49144acf870e2d1a3a3c747100120266ae8d7309ba35fa400c5d10baa0fdc6b3474796e61d0c3a0837d06de0e242f486130c220f3c9068c6d0e8e352c4008bbb05462b3c68248018f5a35123a9c7430e7e1cf45c39217182d1d1e2f48b730e821cfc3a3869f05021eb4641474783922dcc337875304ce0a043a387ad87020ddc10a8b8722751d1e6238d8319da00540cd87ad0e8e1f5c17282628ea719c433785e906fa0e048e381c90e821cfc2df84a90ea6311c6b98d83002a0e7c40087471066125c29a854b0a8e33346b48067081d1d4e5b987430e7e1cf49198017073e20243a987b524620662919c38106ee318c00f8211035948c63118625182d48462a39210a45f152c9084b5b9a6235fc1be836f16b548b66a5841b1ad548ae3a0873f016602c42df5229a44a187c60a86b3181548963a0873f0e7a30643598c0ca43b02f434e52178c462e3289dc73f0e7a1d0c60b838106ee08545c68623190534de3a1873f07020ddc1058642970f1d0c39e8b8697f734dc89d8d22970f187c3128b86979f1d0c3a085d50ba20fdc3084b4789962d1a5e5cbc307392f161f883b09787485c0cd4ba58e861d040f086128ef31d843bc4b7387022e9439e886f0e7e2ffc3a18bfb06ee08543508b729783147407e4bbb8bda1d0c3a081d90c252e962f6886f0e821d0c1be836f174a34c43098d7f03b22d6e5ad8d16974b0ddc43783810e7a1d0c5fd873f17fe18841088b7296b70a8c567c29103452a4e1ce8a6fa42e06624f4c799114a1e0a437c5e724191f963ae88708d4f0e041bb820c8d431884641461b911e21cc40b45bf8d4e176c35043d98bce18420d1c7430e821cfc39e873317aa2f3c5e985bf177611cc28c87e5152605f415f81a316b608fc310866110de1d6c3c289e901f9068e39e874117a616fc1ec873f17aa0e041bb8a6f0cf62e9410687430e82068c0cf861a94df1cf43a08bd30fca2a4c15f8bc30e862f3c2df8bbb0a3211cc1ec873f17aa1ccc2ea8d7d0d92187c4478bc10eba205c4f48acf07b927a639e87e5152616fc5dd80390086487453747e593d21cf43a08bd30b7e2eec28c83d90e7e2f54399838106ee2f2c5e280b7174a0c2c15c86c9111208543ac818d0fc92f164f4873d0e822f4c39f8bc517a92f2e5e189e90e7a1d0c5e7874117a60f6439f8bd516b618846be8bc58cf602dc5d24bc38e861d042df8bca93d31cf42df89e9178600848d34bc38e7e1cf45ea8bc30e862f3c2df8bbb07b217545e284351781359e3a18741179717a43084bc58c3e0e446a24b478bea20fe01083b48b7f1cf42df8bcb178116fe1ec85d518421cf43a08bd30b7e2d1c15e83d90e7e2f5439985d5178619e428a857d0d9222243ac883f09722b3e1c784348b7f2b3c1ec8d671afa104c2ea8607184216fc1e783d90e7a1d0439f85d10b961a9c34e82670ce235fc6b98d3104c21f5c3a38801244635141ef8d5d09fa13745e25223802a0e726b3c3d90e7a1d045e9873f17aa175433c8bc318430e8c21a4acf87b2175421a873d0e7e2f54567874117a61ccc1c783a3178619e428a857d0d9222243ac883f09712f2e39e8743179e1cfc5ea861f07b2320a445c1430cb7019c00745bf87b21cf43a18bcf0e7e2f542ea865b0c3e2f0444585bf08692b3e39e8743179e1cfc5ea862116b60f643a08bd307020ddc15e82b9168e2e94451c19f0429222e39e874117a62f0c39f8bd50cf2)) (q (ReplayFast.packedGroup 6 0xddc05f85be97d71cfc39e8a5514ae003c010801910012fa62f485e4976f1cfc39e8a5514ae003a5d6c85d169721d432f4b43840233aa55cc585242e222c386427787121d0439f82771572047c57d85f50996008434e85e1001d2bf627c80ea95f7175490a843495c317d492748418e7e1cf4912884118192ae613b838907020ddc1058a998312454253ac17d057e14746b380f8949f1614188870d0276222e455879f90ba1e7a420c0d319791f9e1d484348f3317d42f2475b8eb62bec570811715711d6e3ad8b2f02262fa23b1c3890bc91d861c4867122290f861f082e905c634e23afc2170ca91d663b087aa8b6b1cf43ad83e199b60b94661427787c2019413b43e187c21d6403485b524a91d6e08a811116811d661f087430e7e0e041bb8069042217bc31e85b5880a481a1f0c06704ef1d0439f85d507020ddc08f8431085a132c2df9215017f0a0410540b987c2016a04cc0bf191209dc39e874301322bf4526873f149e1d0405c85b5193216fa2dac73d0e86026457e8377017248ac13b8a4d149e17541c080bd0502222c218820b242902e63a0873f017202ec2df42778eb202fe39e874301322bf439f8c170e82305433c867b247d026639f873d0e86305c3a08c150baa0e0c1c0837d06ee0dbc04c80cb04ee02bc8cf8a75153202fc5b98c2b00822d2c08f8c890cf62eb48d09252817f1cf43a08743182a0e041b7837706fa02640658277233e2a6415f851d0baa0e0c0578a75017e1cfc60b83110b0a16d433c8c070f32474c5f780430a9d16d62ea80bf0862187439e87410e8630541c0836f06ee0df404c80cb04ee467c54c82bf0a3a1cfc60b8733244109de39e874300721d8c603827715321cfc60b858506221e643a08c150a3a16d22a7c17b0a9d09de3cc80bf0e7e1cf43a18c17062216140bd8741182a1ccc2ea838106ee47c405b8bad02761e6c3cf875b0ebe1f9c45582770e1a063430e8215176d1e6605f809901961d0c39e85cb07060dbc0878171168604440898beb182215bc2b586ef24ba2a648f8923d19111d8e05f809901961cfc39e8743182e0c442c28741182a1ccc2e5838306de19e428a8763021e05c45a18113182215bc2b586d5091e1c2445384b78eb612da3b1c73d0e821d0c60a85150e7e305c33c80bf062216140bd85d502761e6c3ad884109720e3c2168759823e32222dac17b057e153e07e89e9027502fe39e8743017e333c0338a4d149e0e9600c800e817f1d0c39e8ccf021e0e9460380bf0e8230541c0836f06ee0df404c80cb233e2a6415f851d0a9e30442b185670e7e305c188858502f61ccc09d87990eb2222436486770ce90e9639e87410e8630541c0836f06ee0df404c80cb233e2a6415f851d0e7e305c3998679249216d205fc73d0e86333c0338a4d149e003c39e874307020dbc1bb837d0132032c8cf8a990baa0e0c0578a75199e153c6088563017e2fbc0218c2a817f1d0439f85d1074a133405f92468a9f0264065873d0e8617442e5838306de153c2c5858f0b1230045a18c0b02ea1144282454f8a6a333c033810f07f21cfc39e8743182e0c442c2817b149a293c2ea813b0f2e1e7c3b1875f109622ac2a7848f2472003c00f8021086a495a92cc021001d48e666780670e7e1cf43a18c17062216145278741182a1ccc2e8861d0e1a103c33b8679084e133460351bd86ee0dbc1794ccf87f21d0c39e8ccf18221cf43a1836f0b960264065838302e22d0c2c781130e7e305c188858502f60ddc09d87970ec6212c2a986d50db60bd45f54ccf8e7e1cf43a18c17062216140bd87330baa496492f8a9923e204ec667879f023e1d7c455870d237a48e292fc73d0e860dbc2e5809901960e0c0b88b43019e068c1be836f054912de42084b6a4b31cf43a1836f0b960264065838302e22d0c1bb811117d6497c60392590daa0bda92fc73d0e860dbc2e5809901960e0c0b88b4324ba2a640a391f1016a497c0328407023e32aa92fc73d0e862934527800ea4bb1cf43a1836f0b960264065838302e22d0c2e880d11816496e24d8500a4b31cfc39e8743182e0c442c2817b0e82305439986790e1222ac3af879f242d495e1bb8381041649563a1873f16e6494e3218753190546f618885850e66172c33b85f5249e46f26b3c7890ebe22443644cb78bf20eca5dbc4310ea62dca13bc67b057209da04cc0990eb216d639e87430f3216d23fac17b242d16d639f8c170622161404dc17b027d026639e874302f61d0460a878301322a6428e82bf01f1026639e874301322eb44448741182a0e041be837706de026c8cf91f1016e32dc6038515176e0af45a580571acd026e39e87410e8617541c18381013629d4057805100a6186204dc73d0e821d0c60a85b51816143c42a87a30e7e305c2c2817b0e661fd41ab82b30346038407f8b430b2a171404d815c8feb222439e87430e8230542da8c0b0a1e494c42a87f50f461cfc60b83110b0a05ec399837706de0d948f880ff0d8a1acc0d180e11686165419785c517d60bc408781570137026c615525386c22ede39e87410e86305439991f10d9116d639e874301322eb44448741182a1ccc07281a3056647c405b8bb7180d02663d187830e7e1cf43a18c1702f61d0460a85d507060e0433d9253153249542da850f0a2a302c603925701c603945a181a3066a) (q (ReplayFast.packedGroup 6 0x2c32438cbf717ea18845b7476d828e00b403e800322521db240dc17b057603f23c5c0fd07b6206c3c54697808608f4920468b8d161a5c2f2484f84a202aa423c5a709f9210e245825901592106192871a903312042ec465f8e76197a40bc18501c605d2400c48901551f0e34d87188f571cfc16686930da51e26188870a8b7b16f42d980d10a3205643bbc7a10f011dd600e85eb17891da62f883b08ea714842d2847b0bb11a9e304860b00b91a3e1c8846d084119862e28bfb02b916fe0ac8551109e1eaa28cc51101a203e225ac01f23c104fe0bf8583027d0e0e0bd830d027d0466001915b02310aa6338838d098a12920a1c2bf0a3a17143ba80f8817f0aa400c85d502860e0c21680bf00ca2eda1c1c38106ee21bc108925485530e041bb82a924aa084443782a98baa050c05f842d086a0aa42289206855317540a187410e8617441fb8ae10be618420a1c73d0e7e02fc0108bb700c60ddc1c1814315fe17541c087410e86019415480af14ee02640bd806b0e660af430e922710ea21743bb8276857b17541c08377042210c492a42a98bd60fc430842058e861d041ef9244821b29bc1cf40bf98aa12d439f873d070617441be820507d20aa408680bf01c603845ea9225191d02fe25a820507d20e0c39e873f0baa0e040568a7706de2d140368b9f045e1cfc39e8b45040a12d42ea838107060fa40568a7700de300c1e28c0d0b2a1d0460c850f057a0f7c1be85d105520434078806d173e026423b817f017e295452b873306ee07041418b4d24322ec42ed85e70a3202d405984cd001e2bfc2538309081247dc215858317fd146615e873d0e7e02fc3a08c19181219f4678818f0d4e2e32154c73f0e7a1d0460c8a9d0a3a0afc25a820507d202642ea8381070602b453b8477048a05fc39982a90196146407c42a98e7a1cfc2ea8381070612d410283e9015a29dc2e5837d06de05d45a2806d00de2e7c60183c5181a03444208c2f17aa010415481c1169914665d68788840b16fc3a08743096a18442f3873f0e7a186404c8bf108e6306428c83b707b6205c43987871032217443a87fb017e0e0c2e885cb06fa0dbc3478175168a05e41028c4b021a313c54e86c301f9081639f873d0b960dbc1c18175168a05e415e874118320264399837d03c21a9c1548b8d17aa08fc15983350cc20d941028c628d1f1d043a184b50c2217ac39f873d14ae0f2c52a84f90f86006407f868f001d16fe39f873d17e212d405f874114ae1d0c1c185d50ba20e041be8039015a29dc0218a9d021a0f2c30884f90bd613346048c71191212bc63e42bd90020af40798843096a02fc39f873d0e8230643a183cf177617b41ef8613039216fc6558c9f194200a400a804b0ed21fc4405839d073e104c33e8bb1033e1d4c3218b5a8b7f1d0c2f68741096a184c1ef83cf057a03cc421818d004a072405f873f0e7a1d0460c837d06de31c4644801500961da43f8880b073a0e7c209867d24aa46945d842bd8e7e1cf454e873d0e7e17541c08383057a02b453b817f0b7e032c3a08c190a3a0afc07c878910ba21d404c8477048a2faa2dfc8430e7a1cfc2ea838107060af40568a7702fe12d41db85d10b960df41b7810d02ea2a745a2804300822fc45a68847078a300c2df806f192a033c8f38bd4908f1cfc39e87411832147415f837d06de3034068859501f21e04458884709da48945ea8bbb0551210e15e8bbb186a17f462747c3987202fc625873f0e7a174462284cd095e302215ec18d0e7e1cf43a08c190072200457d87c300aa014c5a68a9d057a210c0be851d24a203f23e1c73d0e7e29dc0bf880116862bec01c818d0e82306404c87330cbe21c443b88730ffe1e1c3e18843169a015c54e82bf1781210e15e81d290031d0c3a0923a896b2d2c3a187410bd618443a1873d0e7e17541c08383100202b453b8bed169617ac3a08bef0c260e3c04c8477048a05fc60c87330ba2172c921865f038221c45ea88730566495c44787871086477460485150d8e1b24912867d0a0a13f45d880cb091e03e425a8a9d0afe02c457f4bef96960e0440085eb0e861d041be81ef0c252fb61c0836f177608bc9214b4b8baa20043a187410ba20fdc91d8ae18baa1cfc39e8bcf0bce10d489d8bfe90371ffc40d480190022bec5a1873d0e7e2b8453b817f00722d2c42e877701412fae399865e969720045a18afb01321ccc5a54b438e7e1cf404c83830baa0e0423b80ab14ed2bee04c873f0e7a090c1228b4d00aa29da400c8010e7a1cfc57d80ff15392bee0798afa9003200457dc01900b62b862ea8381070602aa400c73f0e7a172c1b7838302ea2d140bc809917e211cc01c87430e821ccc30c81e103d2014453b82451002027c3bb885d10ea2b8430e922695c3326c39f873d0d4e2e341008ca690031cfc39e838106de01b41178b9e8b7f1cf43a186548b6b21d41d9c85d0eed09de1228477013902fe2f480be823f19c489840bf817e047c57d827700321cfc39e8a5709960fc41d94277817e09dc39e873f171a047c52a8a570e8217442e5880115c2132c0108c09242a1a748b0866f09fa303440485b5182612445a145b58ad2101c00740bf823e175405f84cb085a16d413b8bea8b6b1cfc39e83830b960ddc1b78065080e019c178817302862fb437a85b515fd02fe3a0873f0702) (ReplayFast.packedGroup 6 0xf8c1c48b530bca002c5c181a2975b1be4099873d178d2e0e6368bad23b62e0c2ec4bad8df204cc0c191fc8347002c0d189e7175a04cc5e3c1830bb12eb68ed91fd170706040964b53840207d410b81f70c3a18142f486010ca21cf43968a6b175a34cc4119115151734042ec4a6b865a0a8c1bc8371055a0b0416280ad041a2d4c5458a6b17060bfc0be823722cd2eb630e83f9179a2f1c372842b175a2f425e3c87d10ca479c5e3841b0c3e12443409060a3ef479c29a83fea3e3087c0fa51ef81fe017a8f3c1f70c5a2fbe16b8beea3c346448cd51dd81ba1df43a751d3804a1d428e6c7510fbe09828e1c755104a0ff28e0d12f182d469e0e381c302ca469616182a4a33f1f9432f519185da46428cdc66f0df21bdc3968711070946461778384a2e714c4063516b82fe459e23b916ea2c31b8c2f2515b8e56193a444c889243e1c220eac22503aa070a42bc8570fad45463968172a277106c911513780260662898c18b038607240cc8197002e3a8c898826d1d2944c63cc8eb6a2530a140e351158836005c1d0849107fd444644b8d7b8802359e2678d39886e4592697c54907920f2c21b84cf1a3310048be88969573152455c4ccf8836333c6384c2f906e20cc88b9135185d306660c81989a2b0f2441b8437103e100267fc0270ea133ae11581c299b7106c6388017199f32dc21b880519870f241e7839c997b11741e44cb7a22e207c42c81f507fa18ac10b8bec9933071c0e2821703923262655cc89033a0a143d881c7222e329e10b81f49943152444b82e3106e450488b828503f2085c0e34c9f879e10dc1e44c998e9a07d2442c6530c9e085c38f81f50d7a22143e54c9584da32261309137033931c6100841b002e312e61a83fc988b0b8c5f84c35903a209489a8757185f0664615c1f51833072410b81c28f330e1c3378798982f0b8c60ac26303ee099c0fd81ac98270e245274c11895e1252607c85b11713036209841b1d0617e401183b4981710dc1fe4ab9a2fe225a53ac495229a0e82527c1890cde459a458c54905c6100413287e1104922965e286570a6a10dc20048978a92126244ac8230801223632e88838fca21523c5c51b0f1516fe0bc85be90f705ec8fb4879866247ba34bc4750d2d050e0be814290e705ec55c4869871a4732431c17b149d217639b921a90a305ec8b9481b8a2e206a3ffc73914e914660be85188d1f15ec34747898e6e1e223f8c2c323811b2639c86c88d8f1ce4363413b82f604ea09cc17b02711c9639a87248e4f1cd439347238e6a1c8a362c7390d891c1e39b8706814305fc050409d82fe027207ec17d01f903de0be80f681f305f407c40fb82fa03ea384c7370e111c3639b870c8e0b1cdc382470b8e6e1c2a32ec73b0cb91f563ff87d48f5321743d447558fe21d523f0c7f10fc11e563f887948eff1fc43bf479390a21e4a417c873105d209e43988268fa721cc3e94849911a212240ac88d10291fae44687ea909b229442647ef914a1fba425c8b11095217e434887a8f2321a43c848599106218a3b3c8970ecd215e44a88788b8b217c2e2485590b21712429c8570b891fee42a85c48ff3214c2e243658ff60d923a2c7f906c9000e3a280028eab1d5400147498e92000a0abc17902ad05660bc815882b705e40ad415582f2055204fc17f013d05760bc815c902f16a440b47c38e7e1f0a420c73f1081213e0c3884e9003061c4004c09804632da3b4c3870ed112d60c484b4980f007c8b0427782fe09da601c73b244d20fe1c3883e9803149c8ee4bff8902474a5fdc387234d2fd6164919a815f061c05740a9830e02a2053c187014d02b60c380ac87630e1c1d840ab830e02aa206c38b081905d60c0817482e306040b843af870e0eba1dac3870769128e1c684a289430e3425048438e7644421d6c38707590f2e1c483ca87930e241e444a5871a1292253c38d094d102e1c5840a88230e2c20841c38316070a207c38b081d1c7639f871c838b062c0e246d38e821b4a0d4c189035106ae0c481aa834f06240d341ad831206b20b7c18102dd05ce0c081728e631cf4398471b8e7e1c6a38cc73f0e311c5e39f87168fef061c4214775870e1dd20e8c1d106ca1fdc3dec88d0f792fc613287dd03ed2fbe37d86f6968f10745a34bed8cb210dc3294b478826105c20d8b470ffb0d942e291c30ff92d1e67f8b471a312fae25484948fe70d9417587ed0fe52f6e3f9836497ab0d943ff87fc979f09940fc87dda3221f725e4c45d22c92f1637a86fb0c5219643284bc182be483a57fc06315fd2ef65d28bce8fa322c43e84bb7850a09925dac5fb1b111d3e3a78002976317fc6b1476f90a21dba5d6c61f17792e7e39f873d0ac21bc2442c8691109226e434889a971b003c05a80ea96df358c5b78d8897030ddc1b7915305ed2dbe26e8d7a95c32b8453b873f03462b8436c8bc896b71d0c39f8099181e1b645f147e78baa1f9a5a6c54d08011d7e21b875e96971b848b58498968b057c0784b438db21b5c8ab4aff82be025257dcd15052234ba570c73f03462ecc36b8bb494ef1b7436d80be8d431cfc5b98bdb0dae2f6215ec3f906ee0af42e5836f05ee15bc53b83e10d422a7662f854d19251a863a1873f0d4129de1fc85cb0ade1cfc62f8c930a9a29ba350cbe30d422f9a537cb650db22e0252bc06f00e2)))) (q (q (ReplayFast.packedGroup 6 0x1dd41d6845d095238f46c68495004a20e20d1c01107624724209921680f303d410081a300f217ec6178c4b186a2e0c912c41b1d45089611281db83b6070a625c0171d4530be07a81a300f208046258c2f186a2e0e1ff8537040230d41fe843719320a1436a8cb70f6206640ce81c90386085c0fa87c510c218ac3168659048611a418588850cbe19ec5c14c2f8022005c0098c2f091e34646c94f8788b21402625c41b01ea068c1008c4b1f0d445619286f69f0f3264142818b07122fa47558c951d2539560f083e9038607141e4864b053a1b4c30c4be98cde2fa2625c41b091e00440098c2f189634660f083e907920f2c02f84590a4a1402625c0130836364a617cc2f1b2607841f481c501ca017a617c3cb07d2364a04bc5491a3101e627084dd012e30bc2678201196e1ec44028079186a06640ce83ff222a072429a85491f0e34ec69e81c3038a3f84112829d23c2421c13690ba80f3005c03c8f86985f133c1009165086e31c46174097883613741008c2f1d4501e600080110026383c0f080ff038603ac02c82170456051404b81f51e4e01e43b7c76f0f9930be35d84e1099e0e248b283cb086e11741f483e70c4e30d420085351caa062c62581c3038a085c325864d053a07d43e687cb0ea244bc617826505ae1be42ed866f23131b4c3094c4b8392181c0cc85e50f6a1ecc3378751225e30bc130826d1d5530be70280251e31189e0098d92834703d40d18c2f03161e643134a6b852629aa313cc4b040232dc3d887db0bf6189c14281c5039207840cc913180263652625c5eb04020f7c1e49189086e312a617c18b0f32080465b87db099e346c26e86bb0c4d068e07a8201244a104c0d14beb907212520d1c5fb17d6062c3cc85eb040230bc3e687c50f9620ec89a912f034606640e481c5050a189a0d1c01103461252617cbeb040207d410b81c7050a44c25f5c5eb04020f7c8c483ad185e2faa912c18b0f32133c68d84dd0d76489c10b81f5244a1f2a915c4a9092d489e2678d1b0d761374898c18b0f3244c43d99225a25e189e74a8a6b1d6d080e315862704061c22911c32d002e44d488f8861033a06641ce862b05fe0ad411a847322dd48863ab81f4a4370afc3fe521987be0f2289bc1cd226d485e1fe84a91042451424a5215803a2fea8fbc01319fd476e10091f68ef71dec06f40f58bfa03d28c9c7a906c90a568df88b485170a5414587fca0d720bc42a4bad87d60fb48b5800b175a331c2ec4d1b87be0f2a07ac0f519f5340e2fd901899fb37e4828906b002609b40ce4cfb8bf63a120d1c4a9076903d60d180f51cd91ebe29186d284df0f3c1f4913b1bcd03d636a820101ea19bc13787af079210dc741841b1a06462a3d7c201079e0fa45338b57209e41846fb826d033a32243da87b1052620ec3a891171ed2225c24c802503ee3f0c29a8f0b05ae2f02137c0f50cde176c100848f0daa0f7c1e483cb1a5e10dc22c845d231233ec3da87cd033a06640fa81c90c2e148c28081f704de032c12e87ae99f7208c41d83fd08262fac1d647af85ae117422c844707be080436a821719f606743d787b50f621d1c4118859114a1c7c32386bd0d7e184267dcd1b04df0bfc1968cfd19f63c2482b82eb043609bc3f791d09a3708141368f731a36476a8c4c01117f60ec42548413092a32dc41b4cc188363a0a07ac201198203d41e483cb086e111c22c91932312462c20d8d051a02413c1498f6923b713cc2ec5193840233048c981f723161f2c20d912f04ca413a8c9c2011982462636a8e831a07080420d8017196e0ff45ab87b1100a20740ce81990742218417f84af095a18ac316884317071c2490f886c81eb080466083cf07c60fa45338b571bee03d43e6883b0ea2225c01380251f863da4785806308ba057c57f8b47811e089c05740f5840233041e783e914ce2d5c8278df71a060f9c1f1838903ee07d419691931f860b645c18f690526009c64487510e961d3c8ee826904da1ed465b914501ea066424c82350a822d1a5c1c2d7209e2e0c12e819d0f6a20ec3a88499004a14d45e08f0a9707413c6808d050712322413690610bd217945c184fb0bb12e0e00589d922ca11645c14b5788362d5a660c5eb07be08148b583c9079634bc0058007086e111c22c91c90762147c20985d92316060c0c08cc105ae04b20d1c4e109ba1aec35786b503463a128b5c3872311454607f8bc78032017a5acc41b002e2d5e1ce8b53996e2012533c017002637da0d1c4cf22ca11741e583df07d20f9c1f183cf0c3a2d4c10081a30cde299c3e687cb1a66208c8979115209e4184535c26d04c1299e0fb81f5042e299c53586510cd618245c5820d06ce0dc41514a6b8e5a191c15182c714d5299e10b8a6717a62d56304865094cf0cb433785db0c8e1b8c5ab837906e20ab4056820d16aa2d645338239060a45aa5abc6d30c262d5c12781ee96a7379c80b8f03002a009489d8605a23e000a0d1c4cf07960f7c0d187cd1a66208c88a8e8283470804267916508ba11641e583890c3a07dc0fa81a316a618142f28bc722a20d9c1b5872d22cf08344c9515182e62f461518bcd858a03aa5e3d16508ba11644f3915101e1181610b916508ba11641e583e907c6181430086510e5a05cc53580f096a73d9c1718f4a834708040fb82d708ba11641ef83e907ce) (ReplayFast.packedGroup 6 0x221644280110026383c0f091ee910b080464c828511092d5e5ab827a96a7080420d801716a52d5e2fd86730402062c1c685e50bd62fa45ab8b82986f17ec339820103160e342f285eb17d22d5c1c6818b0ce617942f584a5170714d491283fe910b325484341d1871a062c5f486730bca17ac10083cf0c0e18040e881c3038a42ec69d8d3d042e07d43e287cb226a44bc44284bf186e09ec3a9864f0e562e0c2ec4c379a7a34ec2ab8b8387e6383c009819d04da421a442c2850ce612942b28fe1210e180e1718264839f09bc03c838d03162fa46808b590ce617942f58201039e0f241e5843709de13e46388c370026326466d888503be070430186510e5a0a92561c31f0e3922160e186198c9618620e7c07904de19cc100818b071a17942f58be916ae34045c1841d16b208941e7860703a2070c0e28217050a07d43e2913510c20f9c03c838d04de062c33985e50bd6073c61b441d8a6a126c69c8400839f08040098199039e067413780790ce6062c1c685e50c020f9c5f485eb0c3a09ec26784f5078a481c4428d0704e219ec3168629083a105c32f88750f3e026c2ec83750306083438e8ac29a0f351c2ec4c37987230dc681c55704f613d42ec4d0187d207841e483cb03860714277864b0c32336e16386d2970719cc100818b071a17942f58be916ae2e0c66d8201002632645ac867303160e342f283e70c0e070c1148673094a128c27c83c5240e155c1bd82a4970719cc100818b071a17942f58be916ae2e0c66dc3c9086e1004667c53509492e0e5ac838d031619cc2f285eb079e0f9c0e88c39186e155c2524b59888e0f8c1e44b57903a209461a91350eae005c00981f5042e070c0e481e1032e38541368e0491070a4c13241d184022d6203cc26f00f207444414a8b83861834329488380f239da101c5eb07be2e0c1e441d19106080c2fd81af151608046ab8d53216e106c00b8b57196e1ec4402819d03320e840e8867f22c52a2e33b82011516333c1008c99050a32548454a8b8022005c00992451c260f2c68c84f31ca9080e44185fb040206bc36a8a8b1aae354c87190b70bd2106c00b8c71196e30d45ab87b1100a0ffc1e78467033a06641d0858b039207442b9851310b618543e288ab0cb221841014a8b8402062c1c48be919b6431a441c5fb1106176c5458eb30402346c1ef8205079210dc22384591a0634041fe4d038402104c1d8801119323a641428c949a03209461a87570022004c0fa8bfb042e147c0e185d903c2310a60fc3c91f0e0f2a545c18b0f323b22441c18b22d50aae0fb87dd04c50a9e1558369054d0f5e171913884df17f413783d71a0509be2fe826e9087163c2df44bb8bd60f7c1d8426f87ae01e480e84bb04de405a302c605074109be20d884307fa10dc1e4920307d209bc7ad8de71016005401387549087337466f881d223e09bc1e483cb088e116427785d8897701e480e867319ba337c2f583df22d6001c8e483c90976111c8e743d780f20804545841b002e17ec2fe8c1f1a16341c65b8b570f6220140ce81990742144c0e887cd0f8a208c43083fd07fe18ac233858b0ae6220c42141d18a260ad420d820103ee07d417f832d244608d440e81d107fa0ffc1eb858b0ae61ff260fc0170836327c6808673040207d40fb801708362d5c1e783c9079610dc22384ef07fa2074430922323ce05dc60f85569a0308040fa81f7002e106c688922316ae20745e24c9f8f9a34cc411839d178b327c1fe4bad85223702545c20100f22a2c90b8673175a1ed43d88823222e21640fb85fb0bfa0b5c82d8d0d1a1217ac8b591db000e104c1da83b109760fac5e24bad8bfa2eb267ec6150c220b443694bc58aae34025d6c0791516485c5d685fb20b52eb62f58673071a080430e85e500162eb4433875703ee17ec16b905105c63f142b28133094a1bdc19284c10e392eb62f58673071a17940038201175a17ec5e2841307fe18ac29a865904f6129428f83a3098218543088cfd247307b43694bc58bd61dd41da84c119f92eb62f58673071a17940038201104a1d5c0fb81f50bf60b5c10b8d0d20a20b8c7e28565178a479c3958413175a0ec290bc5fb0bfa41a28c6c20d1265155e2ab85d89a0319cc37c827b0b4e1762545d21700f248e433984ef09ea13e454587cd104617f48c68f691a02341492383c9088e1762923c3e923ee37da8c6c5eb07be45ac1e48007170710dc8c683b09517080430e81f70bfa0b5c27a84ef15160f242238b8309ea13bc339820522d6001c5fd849b09821bdc38e83750bb12a2e27a84ef078a0f8c1ef9207151549161ef83e91c2548e62fe8e88a42f45941e5847b1a360f9c22c85fd1707340468285d884f719cc25341a384f61a8a07ac1df038501e607a8079242e2e0c0d185fb247148ee24a88371066207c88f83fd193e0e6291cce73031648ec21b83c9079e0e241f4923f073a201c8a29238a47f00546c6523d8c0a0e7291dc18b07fa20848a28389247312542578be91cf5068e0d180791ce1489e0ef829d0389485e26e8079242e39ca5a9cb530741485e5c181a300f2133c8b2843707fa207488f83cb07d20f3c738913b1b192e0e03c81a3083639c20d1c079185e17ac1ef8d1b0792133c21b81a317060ff4410914507be133c24a84a900422fea617c5fb1ce52e0e1ef85eb0826)) (q (ReplayFast.packedGroup 6 0x2eec63a85ff18cd21be3a187410e7e17542e885e70c2618440e4886f177a0fdc0f4920d0c7e104c0fd8c331526337c2ff8ce698672ef469e85ff1a0921be43784130e821d0c2f386132486493c0e08bbb0c220fa439f8c3319c630e4009925d193130ce3a087430bce184c9278bbb0c220fa40e4873f186649760fd863e9867490c10b8a93186600540fa839d223e1f12549c0171525495e00b8c98a4a7453424a5121802e4482928c41303f630c661883fca49f490c3a1873d07020dbc117845d0c9d492688f839ea48f465432e52458e861cf41c0836f045e115c327523b85ca457a5cfc673173d48963a1873d089e193a911c2d70de548862578492a42f06242f985e48f931f240fb51dba24e1ed48ed87b0a42b208c1ff404f809e02ba8f9d21f0ff547be60185b504ed479e2a38498a3b7208c88b840114ef29dc0fb51cf880615a28e0c405001d22be457886aa32b1f9445b517b905e22da8b4cb730dae0ffa8b1c17f10aa214c3ae8785013e0d8407e5139a36e0c740635129862e46da044d05b01160224206506180460ec282dc34d02e53e1e293851f078d395633985650949355e1a38d53858a0a8a5a3cb470129346610b91289a0f0c143848ccfa43e474265fc41b07420ffc2548cce996f0a140e24c95a2b207da63ec1d9038930360ec8c37038a2f4e10b8285179d2e761a182f083ab0754339838d00f206248bd4b8f8aca09ea40ec31305e11d1e1c69200885f0c6c123838483ab17f421781d500f21d1c0ec8e888e8f17ec03c85ed0c3a3a241128bbb186e071411582290e8e2e3c759801b002236647538e490836080e0128b8283ab10bc40e80790bf607540ec8c95242d075601185f9035207ec0fa87cd1046080c6aa8d5903aa41a25cdcc7d18f60e125c9c229232907560ea80230bf206a40d581c3038a0c6c11482c107092e46337869b0ded10be2fd842e914b12bc342442f8bfa10ba3a3c1d90bda06245f480091aad1af627e80ea885f01e440e8d53085e007c03c85ed0c3a1af43a3905103b2355a3a3c0790bda1d1c74246bd80f217b460986bd114a08940ec8bbb045207145c7c1ab03520b0418d8385030a060c2e984cd018522968279057083612bc1ccc399100a207c1fe84371a32459235ec5ed0d7a1d1e0ec81c5050a395235ec6bd1d06106c91d84af1d191af62f684cf0d761abc35a91650796395422e864d0c1e078c117834717a510be03c801f1aa610bc03c8c371d091ac6001911f04dd10be03c8c370bda2074609842f209e415c20d84af0732201440f8cb71a0e0ff2217c0790bda2d646098c3717223e1c0f486bd0d620a4c21782670e8e21f47468e83095e1a0a217c1ad03f607d43e6883b092a12a45ce861d07f22e6c2178c0d062a2e3c12e8b928d7b01e460986bd03f606b413382610fbe1d1e699883b092a12a46068cbe8d7b2f3c16b8079182607d43e387cd0f8a1f2c3a38823107621848978495114a098438f86bd0cfa41846ff841b002a327a7c3c1ab035239540fd831b0d620a4c0fa87cd107612542548b9b173b3da42578f72973718741fc842f042230345cd8379173a13cc3694b918bda30dc26786bb0d5e0f2c72a81e70c1a183c3288b910e5a0a8a72ac1ab0352099c0fd82610fba07d26a9c0790bda18740118d5303b230dc6abc1ab03520c6c8ef4d53992a3a126a3c1e9035534e629284fc9a2746fc3644551a2d21542683c43703f6194c1e4860d0351340e8d887269937194c12c8090903b085c03c8c37103a326a670c3871531326e2fe8cfa982f1f343ef8c16903b085c03c8c9b186e17f47448c9500f217f46608d07198217b440e911f1d060e642578c131042451440e911f071206247899057003e344c007806319c1326e10b8079186e085c64d85fd00f2340c7444d13904a1d5c8e088209a07085c6898d031a0f0ff421b83c9003e18746834d039a262074410911f228a340a1ccc399079e0f2c68cc4cf2475344e20d91f29a23152424b8d0d906e20f488b87e1182d342e00a923c9a0f17b4329860d0cd606ac0d4831b0421340e6098cbe9a0317b40f483e90c2932fe7468cbf1d0533867e18fcd197f12bc1cc8cb3892a0f3c26783ca993701e461b8c9580f2008c2fc83890bfa081490c8d1b04060f7c26785a5104230241d891450952147c23c84951a26176261bc1d9038530c69108824976f2edc0e34c2f85c62f3a545c0151bcd1db61f89214839f13e490183cb08f6326a03cc079039e30ba20ec015004e1d2a137c41b074101e613780790ce6062c1c681cf0c3a45ac5f48b591a021db42548c31192a30dc20d83a1193e201440f841d07fa09ec21b84ef240e0f24545821703f20b5c37b8d0306ea1c7261bcb59031619cc8b58c3699370f2c13d83e70aad325600a8c37897e33846718d0298632d646188c33097e340a5c1c74b247a207c5e24b5784ca2d4e897874e8edb09bc03c838d03162fa46808b590ce645ac0e784a50a6a2d4c5ab841b002a0ffc40e911f073a0f3c1e48c6108ba10dc33984a309f213bc2528565110a47f43a18c9b196632fc32882170ed92d5e6708ce311092d4e6188c33110b19cc25284a309de155a0e8d11b0331073e03c826f039e0e340c58be90ce617942f5861d0bf6074461b84a916a642ec4428b570ce6126c28f85050e561be437883190e39) (q (ReplayFast.packedGroup 6 0xaf4102842b03a2106c5b987410e7e0dba401c2bd040a17f46824767857a08146a581d1057a081403d87430e82184430981c9079e17541ec842b09a22eec40187671a45200e15e807b0e861d0430883e9189d1d9e20d8015227600a440188050ece207c025804922d21d0c3a0873f17f229bc5fe4a69857e14745344a6f857e147423b824514d31b1c457c65f0fca223a350c4d100f6047c15e8bbb18da17541ec820508561b540e8873f0b9615a43508547115e35dc5b98afb0dae2efa350c2bd177631b42ea83d9040a10ac0e88a690d422b8420d922d1a0a0a446934a698daa46f2457c3d91ae6106c6a14655880210dc53b91648b7f226488b81f70c4a1b7a1b7c6a917f90af64578a690b7e0af40e885cb06de2e042b78655042e17fc5374a8785d207e2537c3d90e7e35746b18ccb05d215345f381f916b61f3430f92148cab1d0c39e8a6f086e1952537c2bd07b22a1c5378c46950f0af42df8bb094df074415e85bf115e29a41b785cb0ade2e0439f85ff19960ba42a68be716b6188430f918a94d316fc15e81d114d206bc03d83d90e861d041c0837d0c2618442ff81c903de35746738d6307e208048ed8c3294d31d0c39e84370c9d16fe15e81d10e861cf445785bf240e194410b8437035e01ec1ec87430e820e041be86130c2217fc0f78d5d19ce0fc41008d3d083630c2457c5d50b96118490345bf857a454c1b7c06300f61d0c3a085d50ba2184c30881e919c20fda15ec5d50b96481c23082bd246229a215ecc93115e01ec2ea85cb240e11841ec838106ee1b5415e818b17762ef4106838706de018c92c436f87b2175421886d503a21cfc2e5837706de0bdc2b79255153a29ba15ec07b0e861d0430886130baa172c903846103a20f642e8838106ee16fc0c481e907ee0e1c011800f0422018c15e4a6983a20f6468b81d51a4522be63383d910e32eec63145bf87b2345c03d87430e8218441e7861303920e041be8cdf03de08041f885bf1a0920260098c988f1b0f643c641d180f621c44048d51174a31040158bbb19d2004c3a187410c2607241ec8d6904020742438c7430e7a19441ec8d69101201ec3a187410c262eec10281c119d234fc10092569013343c2fe8d6a8f8f072430946ff97ce044457c407b80f61bfc63c476f89f2129a3b5c3d91ada360a350c73f16e62fdc36c86a08dff1d0c39e8651042e193c21b85db18ea1bfa399c7430e7e21c237fc7330bd61bfa399c5ed192601ec1ec85d508622dcc3a1873d0ca2085c3278437168601ec1ec85d508620ddc1c082150e7e318c5b846ff87020df41bb836f23ae106c26845bf88362a4a268c3d9190511ce1ec82011af90e762a48496817f005c1ce4099895e0e7a044d12f04c101f689283fe80f71dbc91287410e7a01ec6b0807d01121ad43578b8a81130f646ae82010bda339a03ec5cb0ba2022403d84fd07b2357423985eb0bd217b469e84cd1abe339c257820116ed01ee3a1873d0ca20f642df807b040217ec2f68cf480f7172c2e8808909fa085c05f847307b21d0c39e864f08ae10dc457880909ba137c26c84d1195e00c40fa87c70f9a1f143b5879310c201ec03e8733013218ac23886fe8e6702241ec88090bb61cfc39e861f08ee1bfc5b984030de22dbc37e85e91b091bfe61285db0e7e1cf4399833d22ea22e43d4885b02b216142bb86ff0236488c6c448af8e7a1d0c32785db0e7e2dec5bf88af0c3e2db420186f116f21b5c5da48af87b216fe2fd8d7e817f1d0c39e86510e7e1d0c4578b850e822e2405f80890e7a17442e5821709fa2df4355864f08ae32bc21b85be915f17b42f585e90ba20224266847307b21cfc2e588af1a8a35f425784fd10123012457c2010fcf17ec67a478d9afe080467a476f87b20e041bb85ed041916fe05f803103ea1f1c3b5807d00f617ec19e859b048a11dc457865e88e702249128d590bf635da1f0c01722b10226903876f0a6a11cc2df843701122e7c3f39243042e0f8462d8c5f005a1e323f3d20708ae31523b7d2070112176c2e885cb094e113c28245bf80ce158c20744738baa0f642ed9207080612941d3843488131dbc03e43ab964a2c5c0698a80816b1b5c5974089a40e032c5cf848f0bbe17741ec87430e7e172c1bb836f05e60224007806700ca101420483e123ea05cc8ef91b724aa02d41ec85ed18c502d65af8b6b157e2d9458285810b1a1b5c089833d0b7d022604483d9000a02d424d87e7081d02d61bb836f173e0bcc2ed83d90e861d0439f838106fa12942b1840307c217a42f68283041a02d45b08b5116ce2da45af8b6b0cfa187c6be40b587b2318a044c5df0bba176c25384a30812003c1d585df0bba176c25384090e82003c201856309462e7c1ec87430baa17442e5838106ee0dbc8a58b8d003e006405a817301120854057845107ee0bdc63183e116a22d8c5438b6716d229a45ae8b4f0572143411c847300864902933c7030ff9499633992638712493c930c18b0bc933de1ec838106fa0ddc1b78d83040233da631cc830402318a92fc021076121be00d886e9adb35b420d8d4ea4bb05ec186813c94ef133c24c475f94ee1d0c39e81f50ebe1002928c01707414836928863e98eb1cfc39e86f10de614d416b915690df075c0d443d990de0f3c1ec486f8e861cfc1c0837710de17c4102863f0416) (ReplayFast.packedGroup 6 0x6040c185d094f706040c1818514f6044c5404d7d95ee044459e4d77830e060c52f877308d62bd43238aec9ae704442c28b3e950b06040c18185150a044453e42bd86ea1b5438d81870302060c0c2875b0e6a358c6b08b2714e22f9c56c8a950b3616146b98245048208dc5f18b49057a182c306864b17ca2f5c5ee851d008611d403791629ae7060c56c83750daa1c6c5f3858506220604593859b067a061454a818714e21cd40bb8d7317aa22ec8ba8d7717c61aa45f2860917ae11d428d87fc9aef05dc5ea8877030e1dcc5384d7383022c9c2cd8185152a061c538873502ee0aec15f8b4917ca182c5f184770c1e197c5eb88750a36216a6b6c09f1ad71d743a24d69819e0ac48c9815c9ac706040c186dd0db2200a6b0c18103061b5c2e8c5d11659357e1f48d2e9abb048c8db4d5997d21cc26a8c0e70b5205c26a7c251015d352e10081f69a8b0f2c23d91649a870c8c69fc2470415102620481f89a7b103c23c84109a6319bc38786f69a4f1f6c41b8263092e099c25480c89a4b083c4c04d23800a481268ec5af0e612da623c867304f62da42524c09870e302268bcb050b3e103a687c3df0bd61852682c37b03020db40c28cf9854603a2627c4af189e488267bc4e1228133d62ff85fb1a4133c626f828f228133b60c38181011d33a622b809299cf061c0c08451011d2bf60c0818515f927a60e4861686af1e14925435586aa0d5c4f4809a99c7166c19e815a99c30c443844c3183ba30c40304bf788fe2fda66fc2c905820712350c59d0d41332e2a58498909f0fa41e4421380b2017c244884e841f083c1b98212995f00c421c91c29927017c02c852109120bea3b9c24508ee197a283c2bf0a3a03ec3b9809e8a07141c2e38502991f148427e4c8380da0ce40ae4c7988e215ec4294c75882a10644294c6d857e1b12633c5af02e9318e01780251bf1317e2a5849698b7149c28f83ca840f082410382f898ab1254627d14d073d1f0e18f87c2988f0194228840c9883115c206429f853e071a61ec4df092921be24480ac83af075c00d85ed186e06ac4378c39838a0d1c160807a986717e40d54c31858a0712612c5210a0130161a885af02e52ff633d8f8297f3076416381c497ef092c04380aa978712bc5bc4bbf8b421bb43984bbd8dea1be4337871c977716ac5844bb7879245945c4c59d17112ed62d4905a976347cc38441e5803607940d54baf8f2a20925d5c22b038d2e960d4831b03552e7e2cf85a5094d2e662d08730972f137404b4b8d8ac209ea5c5c1e103852e2629085d8970b10048be8498970316b42d7865696ff093c18a82f896fb076430b4b7b830e061400d81d700b12de61d0914d092d2dde179812c96e700840614a97830606140614a59830e06040c28a9714b201bc5414b71830e061400c805896df18fc5b6c31f0e312dae2d4816e96d3147c5b3c5a505f52d8e2b0840e96c3106c1fe410d802e04325afc64f010e1942597c621165d2d7628f925a96b70cac15791d096a3161490f91710e160ba409d4b4f8b0a18945a1c13b11161c2a597c23f0cb92c962d38b0986961cc2582c42708192bee290852f01d92b8630385e495431c6c54ecbe90e3927a64f480f895271a342f24a7787da185a53ac5df0c2529be2b086730949221633186110d2618fa438c663101220661a7864e9013198c32947e78cc61902217cf7f095e3de203dc07b085d073e03d81ce8ea701ec8f0474380f6466a3a0c07b1109155e03d85568e7b01ec8c845d980f620621ecc07b0ea50e1603d91e485f701ec2ec42f980f60e1208fc2f906ce0bea03dc07b07b2047c3a1873d0ca221c4922407b8e86047c39e8651248a2eec91287e70e861cf4328811f244a49143a0807b0c2607045d28809187a17ec6274805840220223f3c7e719cd200e37f8b3e8ba3044c56f42bd972e2e6436b8b94840b1f8413141d1802e2f0c1cf411f857a074408f82050ba2047c0e88d250bfa36222e8c80303a2047c2e88d4f177633dc0e8811f00f61d0c3a08613177607245498cf8900701ec3a18741079e18423c6c59b067a47aa3b5c33d0e4d1d9e2578a748ebf46bc3934205840a1daa39fcae7166604445ec436f8aca04ba0e8c36f03a20754647473395422c2408a8b048d43126c2b545d58bc21bc409586f28ba3081415e45cb915613463cf813a88e704ec13b83818eba1e721b7c3d9023e360c15e807b06de49946b9437d842e2eda1bbc217179d0dbe1c082bd07b20dbc676848f023e360c03d87430e8217441be8377240e498c3378d311afa0a0c1368611040a0f146a284cd095e2eaa1c0c2bd07b2047c6c1807b070219bc931438187b20dbc6768d7f0e821cf41be83771afa34c4141826d0d6a1abc5d7436f857a2eec927411f83a21344239841b06de1a842ea83d9057a0814215873f07020ddc106811f0f1a2dc2239c36f057a08146a5436f8e821d0c03d86130702184415e83e906fa1a840f784d1039208140e8836f1872338c009820103321ec461a91170ebd0dbe3a082bd09a217541ec82050856074439f841b16e60dbc08fc6a100f60e0415e81d109a2106c37e84730baa0f64102842b16e61b5c36a85cb06ee0834399811f0ad111ce03d87430e8218441e78613039233c42398a928d4313445dd86a10ece200c40286fd0bfa3472402c5d507b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c0a6858f057a1bfe393919f116d1b0e0c081830d821d6c39a814d030e0d5c0898a5d123a246c2c78a7b057a061445187270ba21bd445a88b9117615dc6c091bf0d862b7430586091b122aea361c187030629740bb82bf0a3a1b2442d870308d62f5456a82370c962b12360c14d030e060c1ab811314ba247448d858f057a174c1bd818102ee1bfc56d86490c8e228c5628ad501261c042e8823700da11ac6528cb10e6e2fa465686d319522b7436086c324cd1bfe0c183570226247448d85d30b9a0dec1b686ff183a2b7237fc1870306044c52e8477048a1cec2c78a7b02ee147437f87018306247448d83750aee15cc56f8ad70d171a2c38e46ff90b60d6643a865e829b061c0c183570226297448e891b14f606041ac833d029a052419c83350eb62b145658649177a2b6c56e84770a0e010457c8aba86af06040c18357164e1f445f186ff067a0ce43ad864917291bfe0c1835715b2060459389f713ea1f445f188a30dfe0c442c28185152a1c045f2851d057e1ef40c38a71057a05dc581875b0b361c9c45c88bb10b62f542358237167f2f743258b949607061c5388181164e05dc3248647172a2f7411b859908d61ff23b5c59b0ed5222644486c891470dd455047d1830a0d5c54a870117ca147415f87bd03062b640c38a7103022c9c0bb837506fe091423b81510dfe1c743e8881b06120c345d38b65248201044518b488fa327d44fb8181164e060c19e87d10eb5206e1228365076648d413b814701f10546122851d057e0c4440d815102962a761b2923501f1206e188858508ee091428e82bf0ffa05240a147018f7a0d5c4fa89f7030a2a540c1818714e2060459382bd0ba60dec59f870105760ac415b8b4917662e9c3058bbd17c61d6c23b859b0da6061454a818315b2060459381770cee1a543498bdf0dfe15fc28b8bb08f7b0d5c4fa89f703022c9c15e818306ea1cdc6138a9d0dfd1c061ab8d85167e1c040c28a9503062b640c38a7103022c9c15e817706ea0dfc1b291d1249648d459e921f0f7a2f5c6078b490082206c5ef8b030e3a1bfc30485850f12074c5f1818d0c4208545b24c0f86ae361459f8701181d36164fa89f703022c9c0c1833d066a1d6c5de8bb2967f060c1ab8ad903022c9c1ba830906222e9c59f86fe981f061454a818714e205dc1b28b3d0c1e2f5a59ed2350a362bda581c6770d221bfc2c287088e03061c5388241048a2d243058be286af0af40c3818102ee2a143808111060629941ab85c10b72145c28d851d16722cc459e8c0f0d3635b45ea8241048a2c0c3068b3a9adb060415d860f16051a6e2e9837b030222b436986770d221a6a6acc5d30b9a0dec1b68c1d9ab21b4a607c181129a253c0c1832b06622c6c1cdcbbd0eb50d5e0c087010222061c5328303150a060c1cd8b030082090415d83570eb6303c59d84772481303e0c3818114ca05dc3238649166e024c586846b14ae0cb460e8d6c86af2a1415d818703020444532830302ee1cd41988356873706043808111150a0af41cd82b1057e0adc58d8b3d162a182c4098b3a967f1a4c38e4813830204440c38a650606174c3d58cdb1ae62cfc33b8709102622a25dec5d30b9a0db46ac8cda87371c04088818107360cb41958b0d16362be60e0837b06da0a8a422c7d10e39204e3f2877287371c040888813030e060453282bd02ee060c1ba839b046e09145868b3b0c1a192c3248b31166e1d6c5de84750b2e1c6c3938d73181d0e6e38081111026061c0c08a6506062a140bb924b0f0a2bdc598839b0c1e2cf234dc709167d0e6e380811103020e6c58a8a85030e29940bb88130606492c3c2836515ee2cc43068b3b0f3e2f5442288ad06ea2be438e86770d362ce42bf8d76873705dc380811110260c0c9258785150a0e6c07e4d7781fa04fc25c803b007e48f257cc7010606044415e818103060dd41bf8d73167e1e24384867b0c422c54451873295ef010c07e481383021cec39c8b3b0c162cf21cdc1810e0204444a6894f06ea0e6c39b8aa1167d0e6e380818102222a140c38a65007600fc3aa880b00862cc4133894d129e0c0c15e85d302ee060c1b2879f027e1cfc4098b3907360e8c6a686070bca2fa433984cc9027060c0c284a901890d5e020824106ae03f2380c1830e02204c57c48318d521c92409c18306ea1c6c38e892b12522fa23e8c5cd06da3562380c18103062ac4197818714be2a1437d830510262bdc15f851d0e021bd43e88237048a2b1c3248af48fa31bec37a82bf0e6e060c0c38a5f03022ac40bb8bd517b620c443b87d11aee45bc57a86470c922bb4563859900de10fc2ff82208e03060c0c082bd0b9a0db46c087310eb606040c18ab10b361cdc0c38a5f02ee361457a824508ee2f543fe88930e021b226c2c18103062ac42cd8737030e297c0bb8727116a22e445d91bf17aa1b2411b8701158e216c325846b15d9204e37d8a851b0a1bd44094f798d2a2bba409c2bd1b02060c0c38a5f03023de457a861f0c421cfc560881318a2010c0208ae30c1e2af2409c5d71026061c1ba837f030a01840f482149ef3060c0c38a5f030a182c3048abd1b1301840208c509b0b1bec2e985cd06f60db439886d30cde1bda15ec5cd06da1b5439882bc9b07214c42484ea9aff061c0c08a61048a2ca256ec18103062cac0898adc8ba3) (ReplayFast.packedGroup 6 0x174c0c081830d2e2f5c1aa85bb0b0615fc920873f17be01041d18b49099a19cc5704355830e29c40c28a9502962d9434b8bd7047a065c0c08b27070205dc1c187ad0f361e7c0208785169203e43078149155e1ce41b24151830e29c40a58b65047a061454a8181164e0e042c28151155e147415f885102920d520a8c18714e2052c5b2823d02a22f8c39b8197030a2a541c081771b0a182c3048b4917ae0aec59e83648297065c0c38a71030a2a540c08b270702053434688030e6e16145628361048209145a48be30c1618cc5578bd90a3a11c404d887b0f36052c3c280f8958b1a34401818714e20604593814d02a22f8c3198bd908e22b143ae809d00da01bc59f4ac5830e29c40a6868d100605445f1863317b2065c3ce813e82a3161439b8197030e29c40c28a9503022c9c4fa89f70702053430e81770306054423b8aaf1b0a300c43a88770fca0ecc5ea8ac505622d24554860f177a2f5c3ad851b0b362152346c197029a18c431d8be317b2160c346879d01351a360c38a7108ee09140a6861d06131f9432e4197830e29c40c28a95029a0d7c186830906222d945d38be70c622f8c3468041032e2d2433b8bf48d1b061c5388477029a187405083b310ea19720cbcb65174e061c5388185152a27d44fb8041008600fc01d8b4917ae1d440cf87b5032e2b843468cee96231c3423891f29607060c0c38a5f15b20e040a6823d048a2b043188aca95f318bc6b04af587022c0c0a68d310cee18740c08183030a1f043ad8af50302060c553833d0b1e17446b0857715f21c12581c14d1a6219dc1c0861d0302060c08a81170f821d6c36e858d06622bdc55b83050e0e2be63af88a095ef06140c18af58d221a4c0624adf8302060c1c0814d1a621f043ad8ab1065e2a1433b817705ba358c173869315920adc8e891a904e92b2e0c0818315ea044459d4ac580820282557c381155e2f92401c3810302060c4014aaf8302060c6be4aa9870206040c18bb3162e044c5654aa585222732551c181030a03aa550c5e70cc6184254fc64d152518d631a91609527179c331919711461b8c31e48b78dc645aa451c6630ca12236122847722da1c02422c66302991f4622b84108f8317341b687308e071ea445c91748e03091432e46ff848a11dc44646c18a3a486a34cc189180d1a2e1c59216870306040c1813118b90d661c080a0829b06040c18131029a31721abc06508ae33b215ec1e9035102d605a86db0db22d0205ac0b5164d08562688364829b061c0c08183057a0d5c0a68117022a296c10a8ab3048a11dc1ac868b0eb60cc437f468b86b2060c1ab814d022e061c0c0811514b6085455984770e76242c484817706ea1a643b9887510b615dc2b98ab70d162aba34cc1830302242c0c28a79121214746ac8ab486b3060c1ab814d022a045c0c0890b12120dd41ac830505fe2adc552871d0d322a4a1acc14d06ae045c08a8181030616343ad858b155a1934551832d030a29e448589091ab22ad415f818714b608545598477048a05dc8b7421586ae053408a81170302060c10a858d0b161d6c3238aac842b0d5c0a68117022a0d6410a81810306242c48488a3156e0c142bb8737030e296c0c28a79057a174c1bd817710b617144558d870e1219dc3608aa900861c043698ab48e0306040c2818314f20afc07e46c186b206040c1818714b6061453c86090c1a2ad454f82bf008203f21acc181030a060c53c851b0a3a2aa43048ab4842b05340c08357022e04540c1890b1212228c55b83050e6e061c52d818514f20af40bb85b708d611d45568aa90c8e192c304875b15462ad41988237057e340a0a6c357057a061c0c0817703060dd453d814d127e2a9c530893d0e060d6456e82bf042a16dc23b846b16522c84323864b15421d6c58585d1067608dc1888d02842b0d5c53d835915ba147415f87030302060c0a68aa70af2061c53081770d821d6c2c685c51b0e085457b87bd163a01043068b008d831c0c1ab8a7b06b22b7428e818103060534553857902ee1c042e28779030e29843608b210f821924585823700e202723e0c181029a1c0c1ab8a7b06b22b7428e8183154e15e40bb870110b621d45948d7f0cbd1ef66c380fc8e0305340c083570b162c84360c647042b05340c08b2906ae29ec1ac8add0a3a0afc0c18aa70af224f40c38a61127e0af445187730ba221b4188921f11121e2433c867b0c3e18845918b11163e085439943598e0606040a6893d127e0d5c0c1870106b21b042c68d590eb51c0e0c0814d127a24fc0c183750e6a1cdc3ad884516590d660c0814d06ae29ec28d8b1d0c1235fc0c08b290e02061c530860f1602010405083b306b11c060c0818714c21b0e23b84751652182458e46c186ae06040c1814d154e15e40c38a6114f605dc42d87fb0b8a22ac3e091712372361c3608b290c1618245808b1d05762bda360c3570302060c0a68aa70af2061c5308a7b057a0dd42eb8659048a1b0433b871d0ba21e2430f8621163e1ccc3618b23042a2c4415b8af718422c7210ac3750bae0dfc10a84350bda067c1d186148d8706040c38a6106ea0dfc33f8b11042a06340cf8b0100820aec0e946c18302061c5308183154e0dd46708b2d0e3a1a443498b2316220adc1848af71aed05360c3818306ae044c52e86c315b611dc12281810d82)) (q (ReplayFast.packedGroup 6 0xdb428e82dd01f6032c06787f115990b7605a814b1606200c0c1818714be08f4560814d07022b641228acb0c662b9c2c0835f0c3a1e0c90f85b90e15053e0a3814f148203ea16dc183030e297c1208abd030a29f4021860d15c5052e0c08183016a2ac40c28a7d15b20e041b1814b028e0b741ae82ff15920d54557851d01f2060c05a814b03022ac40c38a5f00da2b1c0378aed0c9a2b641c0875b05b6053c197875f0f010b760c08183070202d41b1814b1562061c52f806d158e01bc576864d0eb61cd40a38ad9065e061453e85d306f605dc16e85c1155e10ec925878501f6145c369869115dd170628e82bf24990b7616d8183016a0604558818714be052c1c0814f06c62b64197818514fa24a449581770082010c55e8ae30c1e2abc39c82bf17b6492c8d791bf0b861c9c346875a85b7060c05a818115620e041b18ad9065e061453e817706ea0b6a0a5c363030602d456c838103022ac4197818514fa05dc1ba814b05b71b5416e87190cee1f043ad873515be2abc28e82bf1a26492a0a5c183016a2b641c082db030a060c05a8a7d06c6061c52f814b00822af40218ae30c1e2abc15f873915b20604558832f125224ac0bb836524961ea48df85c30b821a363718ae08b83060c05a8ad903022ac4197818514fa0e041bd817706da1d6c2cd815d1ad2032c2e045c3830a060c05a8a7d157a2b8c3078aaf057e14741ba87190cee1b220a5c3630296060c05a8ad903022ac4197818714be05342e9837b02ee027c1d985c3155e1b4c21d87ab1a622b2461382ff06c9170e0c18187016a297c0a581811562061453e837b06da141c06580cf0b830a94566443b830a060c05a8a7d056e0d5456443638296060c05a83810302061c52f880306c616042be873f15de170421d86f50b861a6c346809e8d3706140c18a7d030e297c021803f00762b8c91e869787463532346c5c1030602d456c8803060a1cdc0c08ab1065e061453e814d0c3a174c1bd81770ee20ecc90f83650e0e0afc33b86d3155d170e05a818303022ac40c38a5f00de2bb40368ac7070210ec3ad85c102962b640a6861d0c961dac9238aca8877060c0c080b51562061c52f843b15da170c036864d158d170e05a818308762bb440183630afa2bbc0c083810b021cfc2d98ad9060a1cdc0a58ab1065e061453e818714be24a449581771ad22b345de8aaf057e1d141b2875d0f52027c0ae8039008603445718af3078a300221dc183016a200c1b1857d15de06041c085810e7e16cc56c83050e6e052c558832f030a29f40c38a5f125224ac0bb806f1ad22b345de8aaf057e1d143ae882f013e00e40218ae317fe30041fc83b7087517060c180b515b20ba41c0436390060d8c2dcc6d50b9a0db40c081830702200c05a8ad90db21cc43ad4363830602d456c83050e6e052c0c08ab1065e061453e892912560e040a6861d0ba60dec0bb870b115622b45ea82b1057e0adc5668aaf15922ef43ad859b10b6145c7bc86d28297060c05a8ad903022ac4197818514fa061c52f8381029a18740bb85c30b7611c423b846b0e7e2b2c57686330c5e200c8fd814b0e1622b45ea82bb057e2af40cbc60b155d052e1c0818103061b6409fc6470eb502d61c0814b016a306c1708196816b061c0c08381029604445328237048a2c345658649030e06041c0814b022229941228acb029a060c11e87330c662ccc3188d7310060c0c30e80b50f1222ac3cf813e832f06041c0814b022225344a78303150a05dc0c18375032e16e428b851d0a362ce45578b311ab235b43ad8bd50d361b546b186910e31065e0c08381029604444a6894f150a060c0cb82b1057e0adc58d8aaf162a2ef43ad83551ac621144098aca86ab174c3d54197830e06041c0814b02222994181814d0c3a05dc0c1874517aa47443f288ad22e2065c1aa83630ffa35cc2c1873f0c5e223456543638702052c0888181030e2994181814d0c3a16cc32e8acb06c6200c38580b50c8e192452b8b3686c706041c0814b022205340c1863107061cca1aac17702960c0c8e881970e8a1d740c381810702044404e8a64832f061c0c08381029604445328303029a18740c1847108ee1cfc565862f16a2200a0a5c381029a0dec0c3818102ee060c1b68185164e2a54538819706aa0d8c55787390a3a170469887c10eb60cf42cd881b17c6052c5ee864b172a08dc03687451ad21f4c5548221035e0a8a0a5c17707020604593818714e2061454a8363155e1ce428e8355032e060c0a685c11a621f043ad833d10362f8c2cd814b0c3a11ac037868d047a2d9431888030b0a216c455870c8d1b1d143ae809c8b83052c642436386aa052c0cb818714e2061454a8381029a18740bb8d8506c6308c4468be30c1618245a48061008231221b1c3811b0a0d540a58197030e29c40c28a9503022c9c0a6861d02ee060c69887c10eb61cd44228be3048a206c5ea85b90a2e22b45ef870d0d222f9a1aac14b032e061454a814d0c3a0d8c15f82b7155e2e9c1aa869310e6200a1aac185152a0afc55782b11552174c66d414b830a2a542e9867702960ac415f8aa919b62aba0a8c6730bc9052e0c38a7102962d9411e8197030a2a541c0817702a217042dc851d07062abc3cf8d8506c905461ba867702a22f9c38c818714e2052c5b2823d030a2a544fa89f70702) (q (ReplayFast.packedGroup 6 0x53c09f85430b6e16cc0a5818514f20afc484818714b6242c39c861d02ee1f0437186350bca2aac31b8733083e20a41708196829f1b543e0413f870200ec170818103060e040a580b5007604540c2811714f214740c38a5b0e72053430e814f10ee0b6c3998301047a04fc2dd85770aea2adc555862f0cba2aca09fc8ad0c3a06040bb81830b8a1c2c09f8ab685b7060c0c3818114b605dc16d85c508e211dc555863315650b6e0c0818305b5053e0a58381016a00ec08a8181030a060c08b8a79057e061c52d8739029a05dc0cb8733029e0b6e2bb8575156e18ec555414f8702060c0c080b50076045c0bb814b0e7204540c38a5b030a29e415f81970e6614740a6861d029e2adc31886ff1565065e180823d17a9053e0a58381016a00ec08a8181030a060c08b8a79057e14740c38a5b0e72053430e8177060a1c2c5ea88ab048a08f442d8ab30e6611c43198aaa8287052c1c080b5007604540c081850306045c53c82bf0a3a061c52d8739029a18740bb86dd0b1a0cc40a18ab70aee0c1438588ab115a216c5ea847108ee08f45558ab30c661cca0a1c03b066202d42c686dd02960e0408a8181030a060c08b8a79057e061c52d8739029a05dc0a18575155618bc31d8ab30e6609141808d02828705341c080b50076045408b813f0662163436e814b030206140c18a790a3a1ce40bb87f9235e20c209fc183030e060452d847108ee2aac3178ab28077052c39c80b5070205340c3818102ee060c53d851d057e04fc698803b022615e453087c10eb616341aa80b50302060c1c0814d027e34c401d81130f821d6c2c6818714c215e433b814b14f6147439c8177028611c442d8891029d050e05a83810076044c0c08183029a04fc69887c10eb616342bc814b14f60afc28e87390c3a2c7c0a181970c661ccc18687ac832f06040c38a6102ee2ca423b82dc829303f425c91b90f05050e0c08b1d030e298428e873900820b6c580403b829a04fc6988381016a29ec0c3818314ba050c021803f00762b440a485750ae614fc569923d0d2e2b5a0a4c0b5070206040c18aa7030e297453d814d027e34c43e0875b067a163c33b814b057e147439c81770292065c448889310b62f54238847715a62b6c319862f23f5065e28e814f8d5231b20a4c183030e29741c080b514f6050c0218ad100822aec122860d15b5050e0c081830702053409f8d310f821d6c05a8aa70b1e061c52e8677029629ec15f851d0e7218740bb814302922b6c0a7835f047a2afc319863115a62c442e8414f830605dc53d818714ba0604553858f02922b6c19e814f08e2065c57c8ad28293091423b814e82870e040a6813f1a6202d429f8539055235e209fc187030602d41c081430226297453d8375029215dc2ba85730a72174456b8719027e01041b18aba827f05341c080b50286044c0c1818714ba04fc56d8477048a052c53d82bf0a3a18741b0814701f60c243c3436383062b4c48e891b030e2974021803f00762b4491e8ae1074619cc6a04361830e060c52e8477048a027c1d98875180505260c38183016a0e040a1811314ba04fc56d858f029629ec28e8739029a18740bb86fe827f060c05a83810286044c2c7814b14f6147439c814d02ee0e6c09f8abb029217146c381870306297453d82bf0a3a03f4021860d15a1052605a83810286044c0c1818714ba052c53d82bf0e7205340c0847108d62b4c56a8633157e191c11e875b067a0d840cb413f829a0e0405a81130736061c0c18a5d0b1e052c53d82bf0a3a1ce40c0817706c611c42358ad315aa18bc2e881490dae04fa0a4c1130306061c52e817714f6163c1cd836308e22b4c31785d10c6647ec02082410c3a065c3858149114e1e1407d439b830615dc2ba85d10c5e2b4a1b1c0410482053e0a785c50ef2027a0cbc1870306297430e81770b7611c456986330c5e47ec2e88bd5115a1c2a0a1c181030e29841c0814d0306065c6bf823d046e1ccc5858633163e11c43248142832f02d40c08183154e15e40c38a6102960e0453d82bf0e72053430e8177032e1d6c1b0814308e211dc2358b1f16522c84319862f0c961ccc2e88b0b061a1c2c19d8cce82870e0405a818103061d6c1b0858d154e15e40a58a7b0a3a1ce40a6861d0ba617341bd817706ea0db40c2885b11561e242e887190df219cc0a180cb054a14041d5436186ea1b5438c8d6085b706040c38a6102ee183416d4355808611d416ec7bd0b89065e05a818103062a9c2bc818714c2052c1c08a7b0a3a1ce40a6861d02ee065c33182db8dfe2ca20cbc381016a05340c085b70c3a065c32e86631651065e0c0858b164215140c18aa70af224fc49e861d06ea21b490f87890ba21c6431a8a9e829702d41c0814d0c3a061c0c08177030606140a581130af20454530893d150224fc59581970c1e182c58e86c31652146c39d8c0310ea2cf442d82b10b1a0e6c5544197816a0e040a581130302045459581851502061c530814d03062c0402081971a621f0457b875b1ac22dc46284197870202d40a581150302044c59585d306f61b4a0a5c0b50702052c0c0818315ba045c55a414b816a174c1bd8af50da502d61c08187030602d456c8a5f029609041228abd1596065c05a814b0702060c56c818714be091456582db04822af411b8ac706c20604558818514fa) (ReplayFast.packedGroup 6 0xb8c4588d67228131460148015184131262b5803a968300cc5a04c47802a33fa61cc14702392cfe3a8837c967b00cc59e4b1380662cfa1bec7df0f9a0df23c7c2e70a961076013841d0e9e48243c7912f162530ae1679184984f12bc5814c238a8e30863aa9209104a35ea53dc4af14f52d5e1728b56983b0b948ab4c0f85ca451a5a7c1b904c91c0601782e5169d0bd61b6837505ea1c02603c54920ed18ae1e79248833318ac0cc4c01a3f21b120d9c199036607d259dc80b104a2cea5ffc29316b92f9e147829320f92f66016814717b21d3a5f2c20118892d261008abb05c61f345a48bf08f2300b40a387910e9d2f8e22e8ceb16c618341e44bdfa36e03125eeccdd0d512f663be80de97af00b42709208929f13844a7888297a705743acc75911752f1613391cc977f17f48524bbd8c9618525d8c54d07fd2ebe3e6915c974f17f48294ba388ba213a5bec2e51fa12dc6228884e96d330dc0ec81ab187206a25b3c11d01aa09925b2c027006637ea5b1c45d0456194a59dcb6108362cea5aecf57051e3f3a5adc6fb04ce1a9257cc5ed15f12afe0178abe94cb00bc5324b1785c6152465084cf22ca10dc4588d1922ad0816136820516050a760c2837503060dec2e984cd162d077614e81dc96a3133c6654b4fa2b245725a4c1bd0ea10df6171837c96830a3c8e64b3f85c62cf61478b568c37179c81b43db8d8e186c1ed4b3b886e330a53fca7f15892ce610f8b37840207d2599c7b70fc21fa2558c1c9156129fe20d8a7e9663104c05f4b2d899e2cae227916488b7116c22482fa965314d48bc4b2787fe2ebc08e4acd959a0992591c1fb194d2c7e2a48b1e964315243aa8b1f907a20948884b1d88b2459258dc567081d0f163a185e90789036e13381370922031407980da962f0a0c0624ac184022b0255fc751157d2c561e287428f3b1f4c3ce4b13823a035c13247918f220472588c285185d2c3e1178652961b0d1c117468d8d1a0e8234dc3550d352c2e3aa8b03907a202c53d4b01a4a21a36346849695f317a481c4af7805a1d5234dcc4708a21a6a57ac54922452bce2b586f895df096412b805c95b7106c56d4aed868605c2573c897077a10023bdc77b04c92b8e17281f895c317b42f48fba95bf02d491b80fa95bb179c7fe4adb8a9245fc1cec4af07392b6600b8e7495af17a47ff4ad583c233aa0cbc255032d2b4e02c880100bd1eb613687ac95a3085c5c54acd823a1e4c3ef4aad955a0992565c03115931d443d64ac78ace10421bec37d03f12b1610087b50f9a2b066159126957f1f348f8420585c6081255ecfed05c642423ecc0310ea11dee3bd87d88fbb0b8c89987dd1a951e0e42687829577080455bc2e303ed2ad61718ab383c22ac60e28bd303852abe92992508f6300ac1e88d0a8c571ec4315410d895e0432556c1e1196d227e3f0889e955700d426f87788c6f152431b4aa98a9244aa553c3c30eaa204254fc24b05f12a5690980b4951f1bec3784a8d869a05c2249c83909252a162cf856e95031ed453fcd3310462f1405f43c5909e07840e181c505ba0f1253ecd33107629ee659839e94f313e41e54a779a66208c65f4a71899e1d0a532c41b170529862088a5f8b3a15b252ec283063a030a52dc2cb0a4a461252bc1370235290601a875093ef0c4c14148598a92460237ec6fd0dbd1ec642c87b0929f44fc24a41d187a20742495c5ff1e6124a65a9826292170b8c1008c99050a2fc2453c1c7234a070a449c1e1038922362ed84ef18b6128a43cc4111a7a2d9a0eec1dd038921de1a6865690e72e8c58780d11519218e2d1816e90af160442d483190622c4c0678a8e90a33b841718eda908b199c327483181ae034c53f4829830a060c0604619849602b21e2c3c50c31206e277881387ce0f2a401c7550826202c1d04089833602243d947fd8eb2224a3f8ccad0bf6328a3d5c7b70fc21eaa3f4c26d0f551f0642b86848f7b152417191468f5b1ed43ef87ab8336072465b82608f3f20f4405849507760e7a3c6c3e507911e2e1f384f307951e26266852b01811de63aa883d112d1d7e2a484008c030f9c30082fb0b42193a3adc56116c62da42084745a26a1f5c899474387d20f2a39fc54922591cce1718b5322651c3620992508e0315b401d46ff8a4a0f1a361c66b045d1b06227884e8d1b14d434646a9889e103434dcbb708211a5e01a84df17d51a36209840e8c6f20e424b463582fa1b0228bc7352365052628b81488ba305e43c645c58b0649722e1c17d0f1517062c6887882870cac0a145bb82fe31e22dcc2ff16b516de01d87428b67109c68b45458312349209cc5830271150e1878b4e8a7f17ac53b45398e6e218a05ac51d016912e62c28ce0887717d401084cb2391107e0188c6287571474636439b8b3a2d721c0c5ed16f90d8e2c2878886c30d1c3f8435f869235421aac06519cd0c261a88d1c85c30d4463341d796f6075a16ec52319b50b6e1a28bbe853717e4830419788fe02aa0bbc38924c1053e3318612829b0dac1bc82a08297091c117414385fe0abc3a2413f81f60a6c3f48780816b0afc363403b8302060c0a6861d070202d401d8115022e050c3ad814f027e16cc2db858b155a052c55b83050e1622a43f28183030e060452d86470e022aca0a5c18103060e040a1875b016a00ec08b8115029a)))) (q (q (ReplayFast.packedGroup 6 0xb94837478f843e2f3a3bdc66f0bde05da34dc31505e11a5e38786f08c070f3c59841ab826e322206dc0db09be180c34b8017002a06ac34d41d78bf641020d5c697002a005c008860301b600d426f81d70ef617b40ec81aa8ef717ec6f9469b8d361dec0ec81c5162230da3bdcca11bdd075e6c081d711260a1471e82e3028e1dea34bc0db1ae62aac76180db0c061a5c5d9869b1ae600d426f87552412204429a854b0f1e38e234bc0db0d3635cc01a84df0eaa1a5c9048811095e14d471b878f87a248f420983c3086e102a34dcab50c07036c2ff869b0f1e17b400a85ff0c0607a42fd8e008f1f005c2fd901e8d37036c2ff803509be35cc555907507161a5c1718a41241212a425787cd0fbe152c8418263210a17a4133866f0d4a1c3c8408abb149e407a301c011035706ac0d4826703f6114617182630fb6445c55b43978a6a1f4208cc26701e6031a06dc0cb091e0e5c06d8011002e005408c83c51b1a30a420e43c5878a180a20ec5ed16d1046606d8015002e00441cb811909c20a4c9178d7d083a17a4337894f1ab237b220ec9db03ae1a6c81c4119a076075c71140db872e032c247845101b610742f48603023235a42708293245e0e240c58b1717d238b208cc48f019617a430184e1052648bc5ec8bb31af6046220ec0db072e114458a841d1af635a434d8b171c511076270829317b235a434d8db4823335a46dc40db872e11441c4818b0196123c08c85e901b6180c5898027083a19bc8cb8b2121f60b8c4858c0d2081180e427874307d207842d286170a46140206dc119072e11445d986c11af6036c301411988a21e3c06dc02d028e2bdc3a8874f16061f7c3be84a905c61e4408c80db04c51e3e228839701961e3c5b280271626075c5858f0716663d1a5b2cb170eaa309c87f441d85c62c5c20e854b22012c4e58b8e2a9617213c1f481e10386224c043834718620a923c7c4510d8235ec7a38db7095e2c2a301cf490f1e36da228c39708a213841498bd9245e2c4c65480270c062d94337894f1942386a4a7c5e9019607840e18893068e0a9466f86cd0d4612a44a74b659942437a301c60313b52c4e22884e1052648bc1cb8b13176632a40138b651c492ece1c5818b17d12d960f081c3042e30ba589c45109c20a4c5ec86031ad2276e34d8e208c070e5c0f086030d3712bc4a7460399d63cd2228c39705c6114486e8549083a1a6a228c60305c60e5c0c5838b08a21d443ef8265050a224c711841d0a962fa48784603872e43b430180270d372ad4711460385c61d4439987df2076098c0ec8d8488a300b40138f371c4600646c0439781960a9c30185e908a2004400b801513b60e5c2708293245e17f434d8c9d1826318c80d469b8712043c0658e910cde293c2f2869b18da44b47814397802a005c00885e901960a9c1cb8d470502407a1cbc389002e0a3c1cb915303120b8c5f4810f091e047c2b88bb30a9629c62a49100872f0a3c00a80170022452c73e8397072a06245dc8d9e93b7032c153848f0a063114270829313b627649178be91a9911463018a7116261144171912309c20a4c5ec8cf70a923c346548ba316c93276087848f023e15c483b82e30a922eca228d12309c20a4c5ec838908a22fa4005869b16e332743544451a24613841498bd9245e11444278ca9004e380a589cb1305c62dc483a8549083a357c7004b7185c634841c48b710a9642145f4800b0d512dc63c8841d1e2a2dc4700512d828e24ea892c4371011446e88d913694e3180c06582a7091e140c89684e10526276c91789d917d22c4c8374603a24a12bc89d913f0022005c00a894f095e4534538883d0fc2180c147901f0bda3432538c4af073a12545388e2aa2a7318c820514d9d1e452e14782e304ca1f7c41d8d86a27f4494257894f16263a3a89dd125095e44ec0088017002a253c622d06d2076388c14785ed188944ee89284af129e44b6589906ca24b3b542fe8e8c97730e2442783e923822ee2891c03319514446686839ca0c30e241d24f7987122fa2588c217162131160f481a903f631126a6c5e91a9a40f2585c02716153cc610f8c2e840b12bc1024f1780122da2346c83d10161a32644c26701911a6e005869a8e1b005c1308c890fbe07ec699870d0c892c0641e880b160136260f484b49b0f113c24b84950a6a133c1e6c3cd0821361613384b497ef213c1f481e100322fda6c0c18b1aff0e2c91944519e2e11448374d7da07a075c7124d7b80ca1a6a6bcc70f0c8935de26e8c55802e31526b9c035195135b62fd90289ad3009c654494f85c6253a6b3c7511589305688b912f182903660bc817d01b1351e80f8d471c01358e26e904c9ac3137424a4d59850207640d54d518bf642d26a6c2811a8e38926a0c0170ea934960b5808e9a3b08ac404479d8f3a026a44fc6bb0d6a227c1324d178bfa426a5add12f1136098c5ad86de99ef0a4c67b4cb399660992685c457012933fe2a590de99df17ec7b54ced8e1e18f2673cfbd19c317f47d64bf783862fdc02e4cdd84aa02b2661c217150d32de3318614913f227c3704cb38d6e1b82658cc470fbd32b616182a299531384149874f24121df489780df022e220a5b1c66316c5329e33791969667005c2578b331605329638786a498f317f47684c6d96d605bc226916498cf00945854c638a92) (q (ReplayFast.packedGroup 6 0x126429a865a98fb30dc0c18185053a008406188290952099c5c3c181030a03a40758285099e2e1a626c3df17f530de1b6837b06ea0dfc5cd429d8ba613340c181850186007c14e46ef85ea06040c1837506da44dc179806702590bd62e682f48d1700142e68181030600ec096856a833f067c34582f70d7b018c861913a8d171a2c339838d21ce0dd41bf912c8d1744ec0cf86bd00c6430a0d2c5fb1899067e873837506fe067c8a58c370d16453489d868b2296439c0c4818103061af4007812d025e06943774c37a1ce44ec1bd836d18f9067e873913b186e0014873913b033e47a4873863906f6174c369837506fe053c108419f838a067c4144c7d854a31f28a6d13f0421452e17b8b77226d44fe339921685ef17341ba836d05ed44ee63285fd191944de2e6837506da0bcc2b4803a8d7b17341ba836d0d792dde0c0818306ea0db41b78b7685ef0bdc2b7803aa25b485c108511b800e00242f250e786fe0dd41054c4983c2016235ec2f118911a2e2e985cd030206141c4838d0d791016014911a83430e3c0c0818306ea175c1b6842d0342100c202865ba24600ea203cc6918ae3174171879083430dd41bf82110bae0e3c216820b0b9a06040c1836d0342101c00284110d1619c433782f321cd101e1c5818906ea101a31cc01f050220a20d0c65b06fe0dd410581a1042218cc31c85d306f6462232dc5d7071e10b41c5837f06ea082c0c4840786da003c32d8407208d448e09782f0a1cf04b42b650df830e061402d50cb8ba6060c0c2882901860a0426650c3830e0604115808ca08f0bc401d46ef8dde174c2e6818103060dd41b6818502ee0bc41b786bc8cab20ec4118654a073131c17d50198a5245ca077c52b01dd3d2629a82a899b714b466d4f178a52128a786c5250a56128a781c255015d38b617482e51f5d0af62f682bc9bdb0d24076816e9b7303b40b84d878dce0c226c2c2af04ba09d26bec479085933fe6be8fef19fe435a6becd7d21ce15347f84d7d8a92151c7fc465b8716196a6b9c3fb0aea1fec6b4c84d0aa510fe1dc843e9ab3465439348ed91ea23a647488ed001d353600c81a69a8f062c15048ed91ce07c447548e991d207c447648f591e623d40074d218642082a67ec24f04152a7e1a38a9e99ef12142164ce784a2082a4a4c949128e003a2fcc5f9035124d64998935001d24fe49e893f001d337e161814e995312142184c33872230ca5b8c48b16e13276017875099130c8417c824f04a20162439c2c510e50f5e3878d310de616842b5429f96a60f5a114c229053d084e00c80ff04252da62f484c516d219c4251859d16021412636d1b7018121ce2929228906320c44394c638bd60fac30a4c558b420bea622cefb1e7215347a14c33986631142a4854b21853116865854d217d30ce7f68fe50a8e3f8a618cc311f7e3edc2a38fb49863411c2a6854b207d309e0118c32980f301c83f8fc90a9a41c2603cc070a96151c7e34c07980e3f42606c4030add2f7628185010a420f225c4c2ff17112ee63598f6297130ad45ed47d58faa22ea5b8c25901552da633884a496cb0d1c12682f8966311648ad4b2d8c8218f419187189653147c43c4b1b8a3e167417d4b17879213f23dcc7b923912c4e2418610962311f43084545943a15143108a189617001c0634b01a2e61a8a57cc105020e2b8630b8ac78c22095c8e34ab586920a8a555cd3d23fa1042527c2c1058e1a7a520c11f05e60d0c097484b8b4e1be23dcc3b5171212923bec4af18a91a362ef82c9059a185a302d1c909b7147c17d44d38bbe33f21e3c12d0b4604ca0d3c18b001d036606c80df8bfe037a06cc0d9089e00542fe884f1b3d0376257868c81b317fc14780db00660fe41e380dd095e1d543a78b3d0c0a20f4405877d05ca104c24b8495073e036429a857509b6134c236840f0aa6019c4258cc90ff103761e380dd051e036c0198b410ea22cf413387bb05ca063457c8189071617f42f281a71e6e115c87883970cde3fd20d3c21f157e06fc0fd81c9034d0f1e0198a411af6113c06e818d01b600cc2fe87b916820f1c133806715c23bfc0d681fb157d290625788391b0d03762ff80dd0bfa00cc3dc8eb88e930a3c01987488f7300143dc49db8eee056a06ec1af0bfe037228bc5930a2d22162f788848ba31cd42e8415187160542485c5ed1e2d053e2f3814e8173007405c478380ce2c6a1cbc067158d037606e80270f060e5c06d87b900ce339a3dcc44f078f1044206853508260f1a1cbc783072d1bfe29786fe878f482491e84cf079e0f1a3c1c0dd039a0a3c0138c470eff2cf43da87bb226e07c40df47498e922d043dc821f037e063c55f411985960a0a06fc5fd1d71037606d80dd00ce037c7e286c11ba5037e06d80df1f661b046e840df96822cf41fc80db04d239941728b2d00661d3c3be8755107a0a3c06d920923ba125406f84ad0956163c2a9878301f9037606e811917ba406208cc0dd02320e5e2fe903a81bb0e5c06e8b2d02322dc40168b29241104665968033167a482416b853500761aa206ece8501ba138475c40dd851e00cc06e84a9051e00cc5a0811923b90e5e1cb8d7b1d0a13846bd80db167a0b94878890b1fed03765808c55155e1dfc3f0846d01ba098415b85c2872f35ec7428033072e48224a7c55d0821242e22b8ac68fa3) (ReplayFast.packedGroup 6 0x17340c381830bae31cc60d806102a60a7463d84ff09be04c43aa819f08c231dc4088a59087232bc1e18b7515d629cc23a851b0b8901860308b73007e31cc0c28777018a174c2e681810bae31ec27f84df0262118463b8439166904c601f8c730eee137c0c28b530002196c551403f830a2d4c17a80010ea21f340c0818300760edc01f853502620b5c062837b06da457c8ae821718ca0a940e343578ce645aa17acc53030b1af401d403f96ce00043aa803f05ea20f40308183030a00845b98d552456030a17ac0610173133c68d403f807615841ab803b0002061c0c08183007e018c1b780b90eaa20940478437241210046b240b98076018c0308777030e06040c28027011e10dc17a80b921861bf217acc43170a30fa01fc0610eee060c0c2829d05ea328c6aa802d0042030c254803e85eb01840c3818501720bd40308183030a008406184a9007e01840c281830042030413380010eee34b48e682931ae90d5e89b829d96e6018201fc001092500ee01f83570076018414e8c8d0bf61ddc0008af7107a00845b98d5509c212542548a96853b00ec3f8411d88720ff201fc11d0b9a00fc030403b80c203142e985cd06ea0db414e800705e200ec68d8501093e45aa1aac44f24310a761ba836d208e01840628d1b073631320d2c5f10e39068646581b1118d00fe5b9856a800300040308c6100262ddc614400180c2000421d85d306f6323436985fd07023192000c36d06f601845b9837506fe2e6c3bb83df18e6137c06285cd0ba613fc01f83cf18d200440008183030a03040618267095230f42ff8835107a319440687e103b20f0c1308ceb086e033c52c8c52807f0db41bd837506fe2e6c3bb80c50ba6173427f8c7309be1ddc062837b030e06041b6818514c62a0c01f8c2916f631a41508c65051e2c62049c6630c7d018614e85610342018414e809306ea0db417883c9080600ea0d0c29d012624a4030835518de104c1e783e905ea48f2030cc7301261ddc63781a1030e061401a89290eaa202c0d282bd0d620f3c03081e119e91ac66378093082602fc63e42bd80360af20d2c92918de1ac41e881a49253024c63781a10022005c00a8c61057a30a2358c777006a31bc24e8092880f19cc8cb42f5960e1dda14ec0930bae10b208ec03b06ea2bf2049c09318dd03361c6913e8127024c0088017002a03346308c29033e0af2066c11d05ea024c00b8c61012600448654093823a024c5448783018a033401d912d081d033629a84068127024c62e811d0eee060c0c2819f18ee033400280630182030c6298267095200b414e856518d200ec16b8928853b047414e87910d6231fa066c183023a0dec0c0837506fe0db41b7812d053a0b5c34c8791234631fc20d82010199024e5b38c17012631da3c8c5ef1af1024e087837506da1e446298c2d01251e46087877706ea0db43c88c2d8a6a411a60bc2e318d12d9e3bb803318ca2d4c8618777004e30a40028187030a31225a9c777005a314a583c027005a30b2544cc53113b01946204093830e06043aa915f104a085c2008437012503363bb8181030a07dc5448b07019a1f32414c1fb19291bf63bb8033006a3422377c75501b9033606687508c7310dc89542f78022069a08ecc690dde18e41ba836d05e60dec0c08183023a04b45a980051052099c1418c5318de324462382e504c630a43ed8b7b222e4574632411d98d21bbc1c6863906ea0db417982f7190a324462e82e5007614d408e81f9042e2d9c3ef889d22661bf46308c7f003e17cc60b46398dde30e45a9877718a631a46378c91005a30ec00b863918c130ee17287770ea230ea62bcd192389311e1728777188e005461dc7cd0fbe2cf40fc91c51a32319261cc37506da0bcc17b8c69187631746488777071a00ec08e81f9042e2d9c3ef91c5050a0a3c0e38c6496cf14d43bb818703021e4c61c8ce918a504763bb803b0a6a06143e687cb0f2644bc61c811d238a2d9c62980cf0ea20194479918298770b8c1728cd6986f17bc2f24777818a315a2b0c1810306019c2b0812e82ab1ddc0aa4bc584da0222062c0c518d12dde00e83f121bd2bf61b682f0954700ec0c0818306ea0db4178912d025d066e00b819a8ac3158c2b386ee893b104c91e42f586ea0db42b0803b05e244b45bb40c5818a006487340c595460bd457e8181030a341407480eb018a127c24e8cf2818b0a140624b5380c62dda062c18b071a061c0c091971ab603146518ceb045607640468ce500c62f9466340c598762f140c18185004a2d4c132826105ae099c01d849b01892f1600a8b731a752a8e873801905ea452c8738d05030206140748aa30936001486182850022060c61b8bc50189439e17a914b0302060c0c290e70185452e1ba836d00760bc40c0818305ea04bc002818506f60db40758cf3093a00ec1ba82f300160e342f28be90bda0a0c414513b80161792896c37506da019c17850e7893603aa679c37506da00ec252867305e52dce0c1818509862dca1d4c3a9094931f62fd8cf2986f00ac0188c2c970f004c0e6911c83a312bc0e8468ba266004c5a9465b8a6a482217acc7d186e06040c181851a0a03a40758285099e196c2548b87092a099c41e88290fc2001413282d7025a1a2c5d982f48cb706040c1837506da061406180c5000a099c13087df1076))) (q (ReplayFast.packedGroup 6 0x185446187f700d605743d387a10f5220bc3fc88b90ed614ec21e504791ca257c0c48153030216b42d2897301d233944b490398d7239867c28f6304da3ea272ec47f08f6230c716c04312c537b64b2896d0bbe256432086231b35373e149828f1c0136ee02288f68c8b104c2ef818903f6063c3128644953f260454f8a1c9af327744df825d13e935d60208047119d35ce6e78dc5170a36ea6b2c5a70de1356e88986529aaf062c1728e029aab30f40a94d3b82223d32696c95b031e25d2684c3b919fd34164af8047139d33d62d484fc99e7257c069896899d326141dc898899cb33944ec80cf1295339606880d31275247e48f89270772248a66bc087222532262d28c88998f3dac7ba84dd1edd32be47281b111d5324e16f859b192531be0c582c318dd328e0c58cac99270b8c172875982b21d6439248618b2a166c51f44f78cfa0ae4362437786ee117c2ff83770b3e17242e381810b5a169427b8c9310c2328c0788e5a994717840c5800b054e03ac62482c505460cfc4cc81350df20b8c17290149927062c6498f8501e203ac648c33f1aa513de1bb85ad0b92171c0c0859f09ee17fc4308c9108b2426a430c21f08b23cda27bc45f06ef17840c58c8509ee45944308ca30b4616bc0b58167094e0a9c657828f13b227741bb8ff70a9243921bbc28f09be402417183770cad32be6428ca302d613dc8b28c46994713dc8b28c85001602546248c43031613dc0058c85012a3124153821710c201ac2c3828f12762f3c19782d705c60b940ad87a911721c944f385a1026a1cac80a486189ee1f168b28c8c89ef32142f0800b031216742d485a7012a085c27b8c912052324c16b883503f21bc43e2864f0df6218432c8663216208043144c938bc2002c37c8135192532460c580cb054e1784005828f13ba24ec4f38bcf05ae1b7408b86f9026a405227bc00b190a16a404a8217011e092c2d3859d0bc213dc37c86f105ae0d0418c81f923aa1f2c8978e5b09f6324414285ff04ca426a621cc431f2d32462d4810101d132362ff909a89ef16a42ce800b106a04d46468c931f56405427b82e3221215244fa48358016047c1a08834991b16a42ce800b026a2e146498f5705ca13dc4fa8547201132162f0818b001617fc642859d0b52169c64682170c9e0934586822f06821be409a8c9119462e147fb84fb1ead328e87884fb1f5532462f086f9001604d46488c93a16a2e147ef4c918bc21be414789dd13ce273461786dd202932366428c898b4e195a642c5ff22ca3ae263fc6c30c9d31f61f3815298f70f8c6474c5d8bc2317263bc5e1097e128a639c18b01d631240788657058a31be1a582a298d327641dc89ce98cb09241174c618dca18f262ec5270a42128a62ac3cb07921694629c44702a531260c580eb1aae03c2623c5ff1f2d310e0c585ff1ee931062f084a30b3a129261fc3e302a530f62f084f522ca167c2534c3b808601044d8860f12b9271e5288a330cfa271a61cc007001627d4089893e9627177c2408b12985b001c08580c29853177c29782cf158d2ee60768189146228b447e89d701a62ee260dc24f238d305e51383b91415302e6f68172976f0c641794b6583122d925cdc189173519163228e78973738b40c4902b05c63efa5c2c54d16ff0ba44fa426f802e09ba5bdc7cd0f26046a5bac189049e2dd25bbc18916eb0c541054b738bbe18425b3c007018118c619181890c622d96129820c9483002c5204b5388ca0fec21e4b47862a0bc41b5820a966b25c429c890c965317f473e4b1b8cce194a445c88b09712c66005831314812c1e5838ea105c639aa583c2e905ca398257ec189040239c420d8e7495ef0624541ca831cb92bae1718e9a953f27b450f86d9153e2a5a555c6250a712a8e33c8888953f06241008e7e952f3b4c1728e9a951317fc67f4a838402399a539c057238d298e0c4820e896f1624248850b096e214a52cc03901f528160e689609407162c2328d7293ab17fc7394929925a1894490481d8686207204fc245013d242e01084c3000123a659286568fe31fc48b24879801a44ea41ac12f062e0bca406d2030ede13e43c587f18b3e35140a947b981fe03aa0d2c79903491dde23c83eb07611d6e2d283b108f215823a9ca85094d1d363a681f6880f0e34203474187d2017239ec51f09f91bf62d6808508fe05cc1b580aa8d7b3f1c358c5fd20011aa67e185fd1fd5196e82285fd2039181680582e51fb11026017821f081117e62fc88f50ffe27ea2fcc5f911d207c4300c7ff131d17e647587ff135117664e989d5001d000600084a28baf280c50285e48ba7176c3b784f90189000600087b88b9b000454f4561800218122abc0012071136e00084da8a0300045b2449f80022ca2249c0011555116e0008878883b000462a43fd80022c6a1ecc00119110ede000890a8703000420e437f8002116a1bdc0010eb50dd6000860086db000435442fb80022eda103c001040d0be60008c9285eb00045bf407b800201ea0e7c001039d0a760008752853700043a0419f8002155a0c3c0010e79061600085d8830700041ec4181800247f20a9c00105f504c600082f8818b00048b2859f1a8a223417d4061804617e42f6829b0c66185201fc06302ce2d1a01dc413181500060c28c53007e06145a9803b021e00043bb80c50ba6) (q (ReplayFast.packedGroup 6 0xfc400e877500ba12140d3807f21cd1b3e1b38373045d068e33786cf0992068a8becd1b24320f7c2d2917ca313021c30c5183849207bc1b4822ea3030b04151836705053026613805f016e3022053c255014d45fe42488b4a2fb00841d891c908f2155a8bcc7b50335297652e80c6a2e704bc66b8132a2db194c823864ea2d30dcc1bc828297970f440e68bcaa2c740d413690e28987130c72a50dd9f3e13e486e5161898a39528add1390185127e24f84a4a2b3028c04740c58bb603142535153a2ca35140c0486f849621ba65bc351196d348e2c98d2296ab164c5aa514d8f4205621c1c0e102e90d661ac8382a297084490b820a9a0f1cdc1978d06a287014c8c3443f88ce10fa3ead1750faa088289fc2cf03dd0a5639282950d8d44ee2c283110275439e12580aaa08f0d3c39850398bfe3f42687c63d1a861902168c5eb2286343c16887af1a35379e43c836c9b7b14840a94dbb867e0bd23c4c319026100261c6838700121e240644db58b4215a22dac7730b6a027a6d2c671098a128a6bac17b0b0a47cc1b14bfb8a260e448dd43ed87da2fea6adc24522dd353e36581529a5b22e43934d25865e056a691c6ab0e49342634886d28a2b18bc3b6843481f7033c15880fa89ef145427b42d385a614c48c24cd7868605d265bc5af02e132be691920098db12146a74c638a620b4c3694b558d721c9221fc591087d027e23b809e963b39cc429c2011d690e9e23c8853080610b41d3863e90a711e48e5464381a203ea1d7c4130c4a0e4432183af1d5120c6189834102611b7e89791451136098c24b867f0dbd206e331864e8dc32d6440d815309ea2c72368c47f1e051b362f38cb6887b1b840fc871f042e195a022c2d1059a0b1c16985e10d9a10f402286d10b92171c2cf85ad0b5616940d084a710622d544788d050c12214a5aacb5519ca238c06b88fe96ab06245aa8c63008223bc483903911fd318e0c488e111ae40e44644b55807206241bc8cd7015a0dfc5aa81cd03623d8c4d586b913452d560c58189198e3d6c7b38f7304da26f2429c03906f223c402088cb16be02b2418c6d10d9a0b1c02285ab0b4a0b4c0d085ad000e0b44166883100b2017c66b8b549063062c0c48c6303a6214c4188dbe98c7062447889ad19ca36f25d6c52d08f6054a476d13702a51b4602285df05a21b4489d81528f7f35d46dd88bc808b318c00382d105a60de402287bf0c12017c05741d383a62eb46e647bf86f2318c02282d3059a1b3436880af09a6054c2f0800707e2193c2d385a1094e13340634787800e002c47641a181d216a4076404598c61b440a98045087a1b34003818b0016062416882cd058e0b4c02c81a11bea214c4d68de71b9e444c6928dbe83430b4c00382d100b2318c3688153008a178400582c706e20da40d0808f18da16a42d7816b02ce168c304916505e2104425386f91ae6074c4e989cf13b234244ee41d38316373c14b8e0c834310f4163911303420b1c21e911318760b4c1688659000e016402286cd03120b34156837106f2194c30481d3135a265c0388db51b4a09b46d441d3848206246f381b11336146c07e87870f7e082c69681d29877274c0d8899e8cb332bc478404598c610f416986d102a630ec32c88bd008a23dc3048d5b18db002c04785af0c9d196663186d102a630ec32c843d0d9a0b1c1698d750c12372c02088cb0bc2062c005818922ca03b446b80d31cc21ae447085a10b5e129c0478cc7222606c46364f9d85fe45ba61dc37918c600e4057488185fe0c2c4fe465f91721ea467146598072318c21e82cd058e0b4c1bc88ef1876011c46489b1015a14b40a986590c12270232cc587136a23bc4d68659048611a46e589bd01a6194c03580831272197c19a888102b9379e46489b50316002c4ca8091036201c46d34dc18bbe19a430a4c6d91d601044634c6385a631b41668007018e173c2e486cd00160b4416382d306d214f4334895d0e62134c6319113091213340478b8f1b7131b616682d3000e173c2e482c706e22d644ae8505222603a40af8c6c92bb19a432948539bea37fc1368de68a7b19a4327443d8d9a0b4489f904721ce0b4482389670d9a44fc21e82d311ca05f4166895d058e257c0058189055a0de40a985871b8218244b6873b08d2372c076896919e6144473080fb0d721e043c289730f42214c2d085af082225ac4988f9d0a7a0cd40ac4dcb8b4e193a6e0c58711ca257c003805f12c6370428d85a70b5203f44b989311b961e0419b80cf01561e84035815ca08f44fc16682d112ba1b342ef82c705a644ec823513f887a0b34168895d0d9a001c16382d30a4614b402f8dc0a27711ec89bc47d0c293e767ce8f5f04da3df2896c48b0c9d372e461800700b2259c472895f001603a4498808f019e01bc6d14dc191ca06240768cf31b7b36f46e0826d1b9510f616882d311ca10f472e86d10d9a439e23186690ca625b42699113091201ac46182450ee621d41d9809c887b1b4416682d112ba0b4c47282c712be1b342f0818b0312054c823843d22ca03b44b48cf31cc21ae44b985a1094e331c86fc29121973dec26e8f7e887b1b4436682d105a60b1c166895d208e054c2c388e512be16a42d3859d126225cc4b580cf066a10f44b190c38c12193a21ec7351262259c01c817d0bbe0f3c28d804308ce) (ReplayFast.packedGroup 6 0x7cc1438c930de627cc37d883f1f521a444fd84f78a1e1b121f0c4a90316062406780d7051e23fc80f80b7137a09b41359083098a132c0598be720c6249c06d8aaf0b0604ea0f9c2d710c244ec45c87a9116a1e1445d8735066a05e40c581891eea3d8c3ac815d050e043c035821f005e072c17a89951cc209ac5ea84cb03fa3e341f081f285eb062c1a086cf05e1072e18980b705e20d044d1851911d5026e0c586d51296255c69182a712760cdc5aa88b50f0a026c4718511233d026e4ab809b128e348c4a8885712961b540c582a712760cdc5aa88bb0d721cd42f081890a5602dc49c82af03960a3c593901f1a3e41b4136826b0fe213dc5ea86f10d2e08c40fe83192319072e0c582a712760abc0c48cb91eea3d8c1358bd5043207f40e58937126624c416782f4964f252c0c582a712761ae40c4828f09be407c648826d098a13da42bc2d712961b540c582a712760cdc5aa88b90d721cd42c98d351f0a3394471852b2492426c26f84d519222e3c5c6827b033e3f7c85285350dd2118c593885712a949260c590591a8a45940a98377089a42924a8c94b0daa255c0c58d23054e24ec19b8b5511761ae404d89470e6a1784003800b03121bcc49f924919ca238c05b893905fe0abc12e8d3520b240a45ea823103fa072c49989310c6244fc0288951048a2302924c00b000e24fc0c582a712763e1412e82e3127248ae7ab80bd0259348e2f080070016312407880eb126e0b1439286f3127e07c449980f98c62194204dc957129617840c584a9094603e404d86f9129a124464882a7179b2f343924c919296062c078893b0d7242ac83e828f1f4503e64ab894b0bc21b54379895501f2011439280f112760cdc35c8b55116622d490f8785192219dc33f89f712713246392893b12aa142c25485e10bbe13dc35284b9121202c48cf88e28e4b062c91540f992aa12a44a585e10bbe062c34e89530cf21aac07c84f7192203c227bd0b30316420c1538fa9051e24ea07cc18b01d6238c1538ce51f51026e4a5850b12ae001c0c5800b0daa1ba449f83310e4a254c3558d23116622d48b891bf0f0a13dc49c809b01d6238c1538ce5057e03e204dc0b112120c0c2bf809a8e4b255c00580070dd224fc4a5818b0312011439286b912760a9c1518c4901d60d9c1b5893718c61c3c10681f112651c960c486931272002c00386e9127e178425484a312961c94078893b04ba3e148558ce509be238c84d92098e860b4a392c6d512ae252c2c9800b000e1ba449f83310e4a22e4285873503160a9c075853118e6167c8c981531286118c23f857b24122302289c50b0a26281a923c57f0af62482922c6630e39490e4ca895b2486090c11d89a70c6225d2921c9991712256a920c993247f07c44d544ed89da21243d2522d824e48b23acc861067a1d62312c6230c4a292a91bc47f00b927de0c489f68a27144c2868a2ca467112c0a9522d862e0bc2496c5810b0624b261ccc39022a04444a64f0b943a26048ca89209e131cec39c8a4880f7198c03d4ca5869e0d0437942cd9e123c3a03dc70f0bde18f4337869d0d9648b46528f0b23420b3430a848102a648c403d8808a4631bdc2d086f2a45b11e48c981810d2d48ae19f82a280f70d0403d52298ae612da912c145099e339406b88f097a7166c5e98722a447166c5fd51ed82fe14348f652218b3a054a785c5ef0e1e024a784cef11e123b7c06d8f0aa34b3e5c7cf84391dd545fe35c917f0e5102d605a851d160b48dc07c48118eaa204441291a50f3d1d1e00c8746907f0b8c3e0c26d0f8244ca2d9c5f1084e2c142d9883ea43734cc41d8a7a907f20fc92f847b0aad44f6140913ca42b1c3c218475b87be1d6a69bc70f1a6d2bc607f8af0951b023c5468090a427004c8e947298d721ca28e7c5c7239d47b623a87fa97e70ee40378f3695e3001402d45398cfe14e2574c59323d92b965788ae50afa15fc5744ae595e22b942c28bf295e315ec2c0858315e12ed60418bb4a41305fc42d52078d2213328f6c73523d91a4e18f8692a40b0e442bd814897f711b42bd8bfa9a071cd4681468f8af6144c42a88270d1d1ca619b8728a2ff45fc27551fd9d7e080473a4d498722164c39a83370d7235248f651fb8e6a164c35c91eca3f31ba438d4693859a1a4c141513b867a1c92445c88b227547d62908523154147c62418152994b19bc2f78ca48d2f19bc34b51eb88160ff48b251e98bd6242a890c41b22420ffa1acc23d06b145f623d8489011d1d6e2f583cb0eb60f222fac5eb22f90ea62fa84c10ce20eb41d491c8a3cb14ac0a94c5388b2314a8f0c00506d9477e1e58d4515f6054a8c4c47f2311476e277815295cf1524411883b15cd475e00b923e83c7005c0f1923ea3ab17ec71551d18b3a15ba8e5c831069a04b2155c2e5055547062fd8d9e83c700441c041a983c606a28dec673071a17928ddd009200a07547fd41a783c2069a8dcc5a30ad946ce2d1905aa34b0f0c24884008fdf0bfc12e85b90fde0baa8d1c23b060e0d928cfc2b101a603e28cdc1130275465611e858506b10bd61a082f490df014c43751938b3e11e40a951918a5a1b4a8c5c5a50ac1439e2f5885f803a1d0c3b6884f0a3e16943bb8152900f12bc00b877d04da0e7c58188070fc2217c13086b30d050ede2f68189076e17920d3c1c3070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea469644eba4822802226c44d09d61aac91f8a0089d727ec0f889a889ab062c07880eb058a0a8c1b583290e4a312406580f900e6026c43081790312318c8c084d50f7207bc28587350d5627ec4d4896f05c613aa285c179140226ac529897305c61ce4275c235229a2e2226ac9cb0d56271207cc0730bf603e2226c9930d56263a07cc0f900e6026c2f0818b09aa0a9c27583cb22ca13dc276804507de46445d692090de21c3c22692251f0207547be44f78d561acc4f344ed94a61ae44f044eb83160a9c2f080071ef6105c270922513ce425435584a313c202dc5b48c6289ab03e403985e10316062462480f101d60b1439282a30de61be41b3836b0932408c26a89ab0d5626a4631870f212e0834100897489ab062c828821f1e36195c22f844b0513040c0a940f980e6178414484d5189203c407589a3058a1c9437989f303e203e44c444d5947e062c15389d90d5a105c51d83cb22ca11645d6441783163dec14b905087df0f2c29687f087c319dc3488695016628f44de8927055e0c2c2fb84b8851317ec0394157859227da039c09b10c2062c36a807320b2055c0788f8519ca0f8406b828911fe28fc89d88b5237e0fbc9248c8c87df142429886c714750f86039815701e23e1404d89d9244a0f847ef8b8f2156137c84d83cb0a5e49221f0c09b00e6055c0788f8507c21b544f389d9244a17840879129122e044c4ee86e90932278c84d858509be13542e890ab08c63c340cf43e193b248942f086f9139a126484d84df21562e3c2518fdf022207ce059891682af01cc0c585e1054e03ac16287250df203ac24c80dba136062c2ff905880e7026c06d807302ae065416b85e1094621840c586d5054e07cc4f389d713b2489489d88b90f520f8467183ef09be12444ee84990f1e41b21f7c18b0f1e41f21f0c8610daa062c15389e7227622cc8b8833d13b207cc91289d705ae178425181790bc60624087814707de41f48228f41179e085c10c865707c2115c22f89ad23c602c44ee8113122d0fbe16b849104ca27743ef86e90f26278c08d857d0fe9055e14280f11cb6062c8ec40738136062c039828501e2055c5ae81cb1cb509861bb8f9e8397035c17189f282af026c039828501e2002c096815713e6035c72d415784ba396c06780d711fe02c44de407383963b0c06d85e10df213ac29a809b10c21b541f7807309ee055c3ef8261082e062413385e10df2001c06385ff207612661e5852f0fe1105e43085e10df214d40ab87df04ca0cbc13082ff10ca1f3437986fb02f209a413684171daa01ec768441784022cdc31686290432105c8b7415790761d4424c8497006600bc01b850b09da055a27bc18b1d1d0fbe0c5818907de157c1bb901f1f9e004c1718e01139a1ee415343ef831239f400b8013000e177c6cf8ead076a47241f7818489d71784251818b20fa17fc87283cb07ce1fc20e5c5e10df2026c36a85670396062c00581891cd20b8c4e68a0104ca0a9c19e87db0196312428c9117203e2aec00b90810b66418a0e5c5e10df2159c04d818b03121b540398fbd1f9e072c3a4821f0eb23d5c62489aa8397178437c856701b6128c804818b1f9e14d404d886100161b5477f8d7b1fee072c69287a9117244ec4f382a71892342a0e5ca0119e21d62039c86103160b8c4e68a0104ca0a9c19e913b0fbe032c62488b90ea226643d4807302b9036e04d88610bc21b540e580db0de613ac4f389d9227622d445c88bb235e46fc3d489cd1926489405b89ad05fe0cf439a817905c6338c03584f7055a0b3c8898bd50436490a27bc0b7135a14ac00581891a1202cc4f0812d0a1e0ae47de826d0d8913ae2f080db0df214d437981cb0952026c0c586d5054e032c62480eb058a14ac1518d0906520d9c1b584eb09ee14661718a011332087c5e944f78df6062c0c4901f05c620fc841870f21020834100897c89d721840bc818b03121d640ac8a3f1356280452987a50f421ce428791bf109213ac24b883d0fc2098417f82b917b61b1410c826d203d036e06d8195979a03c206dc2d70396026c430817903161b5415389e713b21cd419e913b117222ec3d481f3244a02dc4d680db19c61e3c035818b0312407c7e7826904d60bbc5ea8231043608bc4cb40db8396062c153809b13b2489405b89ad0a5606240ca901f04da420c26284cb20fa036c83141958136051c0c582a713b248944f3833d10c205e436a8bcf042e08640ca43e184d209ac681419583160a9c005818904ca2cf43ed911707c2257c167918503ee01440ca808d1e0d0f860058189056a064c6818f0705fa0c1c0468ce712f507ce430818b054e279c89d88b90f520cf47ba875902ba043c035821f05ea265a0e5c09b10c205e40c58189050a0cd407881f3147e035c7ba8cbb1ec60a1c1f084f7021e1f044c981fd0a3207fc7308bdb06ca272c3d092350396087c0ae451983123d8c10081fd19761b5433b851914aa0c3c66787068f8306245a3451983123d8c18c870f05e23e9c1b5820122cd13de16b8a3f095221847ab8159171e1e8c3d28fa3243e46fc28c86770f821a4427b8a528f83178436a86f114aa049c25c892e8a3306247b185e11f5239848a387c10a6a2a3a1f0c00b14020974171922b139507ce25488610bc2062c0c486d5227622cc45a9171237e0f847ba8f630eb2) (ReplayFast.packedGroup 6 0xafc0c483b908ce3dec7ae87ff04da022400985c2816b18a403984d1013613ac07880070daa142c05a86e50dda16840a985090a4e0fb41fa81d111e227844eb89e3139a0afc182857d154507462f085df0d3a062c66386c503a61ad42178a31177228cc35981cd0cf63e5c0e88f8c885f1b1421784af05223e3235acf8305223ea205ac09b09a213ac0c5807301e2142c6638629000e002c35f8493081e149c1f683f508261ad436286e90922240405a8a448dd328c447e80b58d660acc05a46b58316331c0c489dd13ae2c2c24882671ec23e447c586b51b8d1afe0c58cc70bbe002c0c48e5b21960a444ee86bf030219342d5864708c2149c1fa8613011a2c2c164825523551b167d182911efd1afe0c58cc7000e06244e9872b02a6149c1f683f513ae2c2c24882671ec23e6c7c88f8b1b8e0fec35ac017179518a603985d10bef1cac0a945d1808a154e00381890a3314a43658a5c8a1709ec62e819e89d7489467288e289a3062c26882c501d60a9a26ac93701a223aa268c073069612560c582a287c314bc57c43079852185a04dc073013608ee078818b04370d2c5e842198bbe185c2438a74822717fc6d640a38016028c046409b8436026c4f9894b02f201cc0c5800b03121b5415389d9043228ec08986e5147a08ec183825d137a0b8c121812d063a02c414188ff017a19dc1588a2d00f6396c2be820f0522341c4c481fd1eb50c1e36a809b043228ec03981130dca08ec0c58f850bfa3d9a11dc9f3147a0c140c582a713b2252c2f085df019e23fc631867704760f8451686a50afa02c4384892711560444268423b9296062c15389d9019e23fc4f9800b051e0a4c12e81cb1f9e26f4058812c8227062c15389d913e6252c0058a37026a044c24a83068433062c15389d90436026c4f9894b00e6002c11d82190dca28dc09a8113092b045c5ff42198d7e062c15389d913e617842ef8a3d092a26f434f825d0cf6086224aca3d1296062c15389d9019e23fc35f89f30bc2177c00580b7092a28b434e812d124e19e40888bff1fb908ee35f821b013627cc4a5807300160c1c37284d5047612540968d3b124d08ee51e86bf0bc2177c11d89bc89ab062c15389d913e6252c005825d137a125409689270222090a24ac5e10bbe062418e921d05050c1e0c582a713b227cc4a5800b146e04d4089811704873d2c1488f568437252c04d89f3065e05e403985df055a011451d821b11fe0c1c4de82c1059233944b48243092a0c041828989147a18c43094243846a090c4d186491471125628e873915390c1e0c582a704ce086c47f80451476026c4f980730bc2177c4ec8ce504ba044c3728a3d04771a7c5fe421b808a28ec04d89f300e617842ef818b058a0b2c4ec89bd04ba044c3728a3d0d3e19ec7c18219a0ae0a5c859411393e6252c0c5800b146e04d408b8fdf1e9a0a5c7e0409b80e61b9c51e809b022603e467288ff0436011416582188437026c03986e7147a044c07c8ce511fe19dc4fb89bd0cf6318c51d41138136252c03983450dda28dc089858f0dce28f42bb86d5047628ec0228d4713b2339419a88ff060e26f418582af04350c1e00583130162448a11dc09b129601cc1a286ed146e044c2c786e7147a15dc36a80f913b2339419a82b311fe08ec10d830b062226f4058892684371cdc0bc818b0e12228445687a117aa056c118806b04360c1a11dc73702f2062c16582cf137a25a41858709114222b43d08bd502b608d411d806b1346052c4c44299816202cc3524219947619ec4de409b929601cc1a286ed146e044c3738a3d01f208644ec867701360a62089c10f02260bc418b892685330cd42c785770daa05643d187a5243e21343f587090e0a154c1ae81d505310866039894b01f2276404d86e7147a1bb41a2800b1f0608644de89f7062601141788a3b025e19e405e8a2c84333e0c0c58f670dce28f400382670cf628ec80c91530bfe3dea07cc18b054d026e19a86ed146e1b9c1a281890daa026c07c82870432125473089bc892b27dc02282cb147602d447f42198b1e28f42bb82d70cee08644de831305e2043c0ac82630f461f6c90f91170e120c3c0fb42198cee28f439b81790bc2177c0c5826706161a7c3848045114222b43d08bd502ba08c410c806b060f04c436789a281f3062c7ba409b8bc21bb425386e7147a0b5c0c5818905223d6c7b7809b1ee609b489989bd0fbe27dc41d8045092a19e451d409b8316178437684a71ede06247ad86e705ae177c04d82670d4a1a7c294915319dd026e13187df0fb620ec88b84951a9612a403d8f7080e701cc183809b147e062c15386b713b1026e04d8307147e0cf407c88610daa032c07880eb058a1c9428589f2889b280435589fa860f03e40398307089a1ad40c582a709ee13b402285e10312279c148829309aa272c4fb86930d2a1bc425183ef198d13560c4818b1eb61784003826704da3dcc6d29019198e48241f78d1b018e481c378444d80e6062c18382a709ee13b407c85e103121bcc349844d13ce280412e89ca889b1ad4039430781f201cc04d88610bc2062c0c486d50196312407880eb058a1c9415186f306520d9c1b584d50e1e083422684eb060e1a4c28589ae860f13ac0bc850b133225f411983070ed6340c45c82b50f52258464191c700a22332285c2e302b2)) (q (ReplayFast.packedGroup 6 0x1c7425c8625071e108211fc189047e1874106871d0b73263430f8990847f178c2f08c032296263205ec09b00e60d442db821b06e20de42f185e10daa235c05e914b118902f602288dd11b60dc423185df03f608fc05e88df0e3a1874320865d08f21204435865311a6233c415911300d610fa05ec621061e2cbc436921f0e0e0d8c33d8679117e232405e88d48b6f122c3e0421b81360dc40398d45000e177c005821b08fa120c24386490cca2d9420683b1012230145c782730b6e262450a8a21134601c457e8e4a8b6f002c20681890b6e25fc4c2897519d201c479b8f3300f23cba2dbc0070bbe0ec4005840d0bc2062458e84b90bae0ee450844b995fa1faa139c18911ae231446988cf04770ee458e421b8cee026c02282ad06e20de4231818904361c3c106823b11ae236c46e88c50a1e08fc13944b781a60742139c8af0d9108ee0c4809b06e20de410d870f041a01cc6c380451e1219dc15685df0c260b0c16782c904e612dc51c89f31312276411d89bc896f143c364888f11221f9491a877313be467c481427f8476188c4f6848113d509ce78489e1149227ec4c789c504770c04122817f04ba050c2dc87e52352300c10082728437026c02285e10bbe1a7c16482188137172403983511a8a17842ef818b03121b5415186690f82134c33b809b196e30146dc844b014a04c410d82fd0e2212dc44e848d0c7a183c13f8da50d4a15ac05985b704761a6c3f184b911a2234c46c88c507f647f225cc6450ee621b490f87070972187c4904645943225b44c68645138112de2ef818b0312120430a80ff03dd026e03984d30cee0d4433487c103160a8c6a285df0daa043c5c784b708f212043298615049204c40c3829d045e0bf4388812300d6057c11d84d1013610bc05a44b780e6134c1a886690bbe062425b824702621c4431e820e848f091c127895d08f6370225bc783171e043c03984d30daa1fc40918121053a177c334864109a619dc1a887c103160a8c6a28463000e062411880a505c203b405887f50eee02cc424817f107e12dc58e8afd0bfe3a2a3fac0b30fea212646588c9119a0bae17f82ea8feb177c3208d4508c606240bf8849107e12dc3fa91fd07f628da25bc4b7131120fe4e88a1913da20fc4d944b7931a262c4c089870e7615d425b47f583122c748fe84391c9e137472447f180e6134c33b83510fea1fc2426c6690bbe184c308824908f62572269c6690b9e177c36984d30c26086c23d82490ca51fc62ef86690c822e3c08780730f8235140c486d504761f8c445890f12521fc23e0c47f0f82020c32947f58016361c37281328fdb19a42e785df0316062463184d30c2611ec8c186528fc7177c3208189149628743fa8990816b245c05a89e285d70cac6c2825d0fc61fb4175484993a628944f789b5107f1cec19587ee8feb188c3f8cb1d0fd73b4426e8ec68f83062c23f83e70ca51ba61468d6a8b972d4c2ba906a87b7112c00580910916194a052c44b0016089c0528090865f426c26f90aa847728e446b8a3d0ee6249c436921f0971086e33485df03160624309861107e607ba04dc67705fa177c0c581890c2a07bc01c827f013602d452585b511bd02d625c85850b95026e48d8913122e247c12e909a80e7177c0c58073013602d42e78d45043608ec1978045054e1b4c62184eb05a600e41ed83f30c2a01440f586e9069e193438246e988c617842ef81890daa1cb44ae813108f20bf4388827f0c7a1a94059820f0dd223044aa8909232a24ca374c1790b2a035c4ef89cf13a2278c28686e88eb3265c06b89368e0b062c0058189049207bc8ac822e8dd3160439d861f23e61c2a353c6a7126e01c446046a780ee01bc46344d79eda10e476f43db8916001c353432f8dd2135c11d821b016a35142e7809b03160a9c2758219059e461401c805700a20cbc06b89cf11962dcc23e8bf313a50cbe19785df1276254c4a082b30c22118c23e894507720f6a374c0b500e6177c005917d0b86192430846bf92be035c49846b583163dd410f8eea8b87002c046847f01291396241865289af02d411d821b1a8a310a11dc23b00e5105e2bc857512410cbe287850d1415086e039818b065e086c078432f816a3514231809b00e617840c582a70d6a123c5c78b8d04f6128c37286ed065e13ac27384e509ae02cc2e184171faa24ec4e68111122d170e0c486d5052624ec4f189cd0e6e245c0888d7500f23fba197c6bb065d13a62ef847908fa18f2197c18b054e002c49d89cd065e274c326847f132e232c046806d10a10cbe49d832f031613a442880770b8513a649d8595001601ac8be815d139e1e9428683b9109213a235ac18b016a351435a809a8b8701bc4cb88cb069e0f9e125822e816b02d41f386290b851ad62fe84d08c5314c42ef810b060d134666384d120da137c83e45c38bee01ca268c4e109ce41a2217c291052e432a1f3c0b500e614bc2fb430586ee3cea0e8c18b198e437c72d40b580e602d41e583e722a502d6268809b09d603c40e8830503a218a42ef80b50c2201cc268809b09d603c40c586b50b8610bc7b546b58c52177c05a861100e6134404d84eb01e210bc7bd45c385223e5c217c647182d0c160c586b3188e3dd20e8c4d111e218a44f0809b016a273c2ef86170c22072403984eb01e2074432389d283a3) (q (ReplayFast.packedGroup 6 0x10c6039842b0d36062c38381650202057c1508397171e043c04d810702a610c4424d16503161344276850910ae27844e989e7122e25ec4e885078e72165c23285c48857062c039870702ca04040af82a1072e45945c7810f020e026c2ef86d50a0e08fc3f1813105fa212418d842b0c7e10c42a184d110ca02d44f04865885e215e72d828f1d3d150e4938a3d1312150c50a442b909201cc38381650202062c0af82a10fc604c418d82fd030e141c11f810f0c92215439c842b13b2249c51e89f313462624159817b0b0a0cac119821488572e3c8b280730e0e057c0c5816502020a8408387e3030e2124098831b0c92215428382fd047e0e5c087809b0daa134442b8663016a1acc197c28f065d02d648b89e312f602d42a1867913a2275c2ab842a90af215c4e6899703e225ea42bd1650316134442a86b3188d21564d489fb03e2263a424c849020e026c0a985df10aa14bc30848558e0e01cc0b281010a0e08fc5b3484980e6040438381650a0e08fc3f1818702620c9c0c4820f0c9220223f1c00b044e326a283c507064a04c438e822716351c1e04d810702a601cc38382e10fc6038432e47e380e61c1c17083510f8304040c587bf854603b2383c0730136041c0a981010a7e197443b81748cbb177c0768afb0a622be229fc18b1569142e29884f709d9041e08080730bc2001c0c5800b0312171c2d685a30b5e1f8c20886f106860c64178812102ce058c150810709da1b4c34986910191041e0c58e8f190a3b0a080c09b00e6062c1b483790202041c29f852f0a1514fe08080450bbe0b3c30b410782020dc41b4809b00e62e743f18153020e05c20e8c7bf118638b4472410183a20dc40398369173a1f8c6dc804519be0402285c7c102a5074602281d1029e04020e8c073000e0b240e8869b01810746164809b00e6001c2d78153235a0114550810186e20da404d80730bbe19740e885af0202054c1618db9047e068c38e41d186e2026c03985df0e0e1a6c38e8b9d03461f8c0a94101813601142ef88490c2e142c32e837100e617840c586d50b5e1924323815322ca1424293853f0202043c091823f072e1c7421586a3058203b40e8885511fe19642684855a2ca05f442b8a3b146e288442a8a1490af05f40c584d1187612dc4f089dd13a2215639c8a0283a303b40e84101820232da424c65d06e201141b4807310921c74383823f0b5e36e46378a74909319741b8836900e6212416188550d362e743f18db890ab177c2f0804505921a8c04d80730b5e054c293861083a323944af896919e60742424c04514e9209e04280aa8fc717842d185af0df119761b8837906d201cc2f0818b0fc619723fac00701851fc629380c28fdf01143f5c5df0c2d197604d81530cba011400385df0186149c30b47e38b4616bc37c82f10f83059c1178b808eef062c4de89ad0ee710bc268465d800e466204dc65d08fa026c29e470786e20da42f086f30de204ac17841198312046232ec09b0cba01ca11dc23b11f51b9e2ef8cec8d37178409181210df119762ef818b0ca2193c225834d08f608bc12486148c4b11ec003847f00ba189447244f783160d246a944ed89ee13b451d44f789ee28fc35689d88c8b0d24651462588f239746f6423b831223fc47b823b11cd10864b788c311ca25944b5851d084117e6003800b0bf1188e74585ff1d69141e00585068c4333a44bf45078dca1b9c09940418082141a2dcce6704f62bac4b04115931a25ec487897d118a25dc4c5873b048a0cac0bd81150fdd16de2ef8641001604cc0c48a8323fa143c2a485779d8e080473b450f942e27d4521862315d512e6465825d119910860bf8a02847f1784091823e876707241b1c5df0c290c3e31285b884f7062c0c48e8b1cf207346cd409d8312083c04e8a2884ef3c2c468421b918a010c473420d8316062412a805103dd02f60c4890f123e2c7204ec189147a264411d8a0c813719a40398351013601141bc85df03160274035830e813b026c022809d06e20de42f185e1017a452c4c740bd8136011404e8a49017a08345898a1a841b188c8f7409d817a05fc04d80451e120dc4231809d10ea1f941d9820d06c601ac22584210436143c5c7827b0dca46dc49682768437026c05e809d10ea0ecc106836300d6108403983db08961f940228f0906a216dc10d837106f2351423184b9082605fc2ef81891a1e082c38e87e30b0209de42a859104ee289225cc50f084309dc51c436380e60d4404d804506f2177c0c5830f845e194c23d86108203001c08080ed0582031a106c09d01360dc41bc85e30bc20834187914b13010c3e0228b12841b21b490f807306a216dc10d809b008a0dc436a8b13041908fe09086f6841b07ec2ef8a190c821c7450e8621061e0d8c38589210aee357450b409d817a02743b98a38813b02f404d850f013a1dcc0228b131431027605e809b008a3c2403983510b6e086c1b8837908c6177c0c586d5082608fc10681fb047a108432088a90e3a1d74312809d18063a2c035821f045e269a106c41306e20de40c484b91806187c30e820d0e3a264225cc37106f2177c0c4898d1486318410644218826177c0c481fb0c821c743128c031cf2292c0ff85810e1508fe209817f1a8a118c2f085df0016062429a85890aea129c69e8855104e08fc0fd8641163a) (ReplayFast.packedGroup 6 0x54c11f85e1000e177c17086f10dee0d441d342e18a3e0f82080c51d05c1028607380730b52178400385df01422d9c40e831122b6147c0a981010dee0f8624d86a1099a108c1d84101800e02840c48b6701ce016c08085df07c10c460508b6701ce001c02d81010bbe062418883e18d26185a188c0730b5202845b3881d01ce001c02d81010bc2177c00586f30dee30141b183110d3a0ff4350847d09061032188c52302a619241ed430d82a609fe2918616820f01cc2ef870f00f61e4431f851f23e10406003818b03120b2411d81ef22d21a548ad40a1800e028413d80c0816b306c30a40a1821e039c003805b016a1b5408081070142466411d42198316363a08ac28f05222b7a050c00700b617540c4896f12be258c47288c3121a1ce415f804308ea02844ac8115041d02860c5830d047a02846c786e91b21045630e86310c6625c44b2858106222d0a083c0e70bbe27a2080cb7301cf01cc0c185a90a42054c243865300e616a429081530202039c0af8161097a062c426822e81cf039c34d80730b5214840a98487097a3c24210810101c6002c0c18481081a118c1e780b50bc2177c0c486d5020e2e7437b86f906a2301403580911a1e350c38e81150cee1a8c54191fd0b6e143c26085430fc615cc31a813115fa0ab44e8827f1365041e2d4852102a60dcc1b88431238e0862073c69b0bc2039c8db91292229039e039810101c61084585869b0b5214840a98487097a3c242ea80cb0016060c240840d016a062c0c486d5021e05840af8295024208fc299820f0e3a19dc15484cb0ca633d4117824907ca08c407383e1107e041c30045338bbe0624299469b884201cc08080e30016060c2d4852102a61204206800716ce048c35091388c6b175446e88bd11a6234428e858b0b9515ce2a191ef11a60fec4684543944a0fec50c45339a1e194a25ec4bd008a01cc0c185a90a42054c24387af0ca602945ac905b22c2323a25ec045084201cc2d4852102a617842ef84bd06a21ebc0988b590e22323c26286a4897b01cc2d4852102a6121c0c1864e886314841f981528843002c03985a90a42054c24081830842121c2ef81890d2618f408080e3081a09ec218872d0c9d09ee022807304f61eba210c0730b5214840a98481090e177c21086e70c822fd410c4421884201cc08080e30016060c2d4852102a6120420684870c9e0d44218c0730bc2001c8ad83a70d422e4456186f6884301cc2d4852102a6121c0c1810102be05840c58189084245a4587442180e616a4290815322c231ea1f0c189041e239c472810711f109ee00381890d2a1a4c11f80c2820f2bf413d410180e616a4290815307c61412073c42112cd02d6039818b01ce0a9a04dc449079101ce04d810702a60404039853f097a18a41f080b5020e01cc2f08c0b01da10c225ec3e1016a026c083815300e617842978afb181610c665b8aed0862115c5794431996e21dc0b843e1816a026c0838153020201cc2f084a31e1a317425e85290a7e03b46dc8cb715da0d9c3798aa10e390e9e00382f1062e0c4c06042e1857e2c141d5423b8bbe2b1a05ac07304761a6c1a88101016a0c84098824f047e18c404d810702a6177c170852d0c290b86039823b0d360d4408080b5064204c4127823f0c6229d211dc09b020e054c00382e10fe20b840808073031608ec0b087be847702d408082e1000e08ec03983cb074e021402d8c1b0bbe1854323843085c3026c08381530a5e0b8205ac09b020e054c2ef80b50a6614c41f0453380e602d40b087c0816b026c08381531026026c08381530a6614bc05a45338a6602d21d3c23b020e026c00584610ace45ca12dc5df0e0d02d612d823b171e043c04d810702a6040403985e1000e177c0c5800b03121b5406080c30a52132414189f70a7e0d9c17e831f026605d437985670116191c42a863f074e02d442485428a67096c04d810702a60b862958c2d051314c42ef830684b708ec04d810702a60404039869b052a0d4409882e10a620a240ba864704b612de0858c2885c301cc34d82e10136041c0a985330a4e14b4039869b06a2040414a813104620484091823b171e062c0af808501160a845e4864710aa3c243c38573096e26244f981f1134515ce4ec897b139a265c4ef89dd1196275c180832d0b1215cc23b86349093219426845d582fe1752299c0730d3608fc11d809b020e054c0c488490a6621ae3498b0a9093177c29487078c8e18422eac17d11790b86080807305c2141e29f80ec84b70214045825a84770404039870702ca08ec215c7e302610c6e0038529018508ee04d810702a608ec29480070a6201cc0618295864a08fa11dc18b00e61c1c0b2810102be0a841cb8b8f021e026c08381530a120a5418d823b0d36175490a88491476249c51f8a211312141c50a423b86360a5433b85e100e61c1c0b2810122ca026c08381530a12177c36a87e3030e04c414e82fd0e22048c34f869d0a56149c4428611047602f404e86490b0a215415f888886370a542f080730e0e059408085df0fc604c4191831b0d3d0a56080842b052a193c218c5e10c62094c0c386f2852b062c039870702ca04040af82a1085613b404d810702a6142436a84311476276451f8a2105660cdc2cb829488631c1c039842b0202059421887e30bc2061c09887130de5)))) (q (q (ReplayFast.packedGroup 6 0x4c4087804506b50c46039818b0622054c2db853319120d0e1a086c28623029411f879103160624334864f0ca61cb488982a305aa0c444bd42d59c7a080472541118ca6122c14a409b814201cc0c5800b0312026c08885a502a60e6c23f847d0ca2460c0c1800700e631543e7805a84f70b8c8af4111813602840058657049214f40a985b70d2a0bd41a08131085607b4781409b814201cc0c5800b0b4e1cb4637815302220924326822f0e0a45f404d82cf01d21412088c0730b4e054c4ae80a100e6169c0a98c6f0e5a062c0c481830c8e11e422388470a0a03a408880ff227d044605283730222091e8b091b682230dcc050823f001601cc2d380a5020e19dc36a836f05e2131415486e5048e24cc487897d13220444445424795ee09ec5758247061e250a13dc00713d627c44fe83af13d9091e088892915d504660bc817d11c5029616a80a5048e0464050807304f611941d38343248a14ca123c367048d09ee039827b00e6149428f80a505aa04642f086f10de6049c0ab8bde814b04640508073000e169c39684d306f20b3c16480a489a701cc2d380070312134c28f86348ccb199c4e386791389134e2698152814b0294210c42102a50e9e005815307361a8417ac18b05e90e6e225912d08550bd61a08c6485ab04641d3815700e6001c30080c105ea046405080730b4e1cb416a815285eb002c050800700e6180408c82cf041a10ac32f85e107361bc4097831905ea228c38e439b87360ff407f87ec8cbf001c06180c9059627da1d3c073000e0e9c23286018a4a147c061451d84b2016a232c5b70232028403981530cca0d9c1b980a4874f01cc2db80a102321cb416a81530a3e14943fa431f894a2f7216ac0a506f2134a052c5cf1946062c00584d3059e03a41d380a4823301cc0c4800701420b5430084650bc20a0c18f89f70dee14742928367023245a40c5800b074e1a6a28ec0e907362972232c2d5023206248b480a100e6062c00583690d1a0e9e0c185210bc6054c0478487161d04660c49169014201cc0c586d50b0e16942ce85a7068616dc34a85330cae2b0c349883102320d04117862f074e01ac087835b86b6250c50f865f0ed50b5603982d5030619b42d383430d2a206c38e435b88ca0d6c0ad87a70f5220bc45c872714562d4c5234465928a25342ba8b5307f635a4416435b82f20d6c19e83351456294c52389e708ca172c162851d120d19b603982d50a42054c0058183090e02848be86532226134a333c67f138d0b5616a83731b820d8c333871d0686054c13f807285ab01cc16a85250cda1a5434d46a792f6063c4d6466d80e60b5429287ef02621cb435381530b4a19b2353c72d0cca0d04350c65108fa195a332c23f0bc2177c379871d0cca193c23c86408cdb16dc16ec3410cad0b5633682dd05aa04c4039869504fe1a6e6e081528d2b0d0c18c85b6848f0c9412342d5808a0b52336c36900e61ebc3f542dd80e6177c16e86168c7711f45b946358a4a2972319c59b02b918060c581892301178e290848902a516de03985e10b3a212a2c0c28f0f1d15ce49d89d300ee265a2a1c1530a6716946e5450f8bbe306c022861084ff177c13f442b811e117c91942518ed61c8c4a986ad1275091e2f086f1245a1bca11fc0a10bc2062c0058189041e08fc319863b06860944123815309d2023c3298ca502950946123825087cf1584216434380e617842ce8d6484a30624107823f0c761784128848516ee48c40a942478312083c11f8633048e01ca11fc189041e198c0c4820f00e6177c687823f0b4a194a14ac6a7128a234c036899e847f01cc11f8153048f148c2908b72847f062410785e10bc6177c31e8323048e452a073c93d119a01b44cc40a1852a028400380730b5208fc12c84890792173c07383430aca13f21a1cb71176a194a17cc12301850a5600380730b52028411f829481cf001c03985a9014208fc073829588fe09660a9852507cd039e11f834301420d440398817052a16a4003842b0fee096417c81ed01cd10ae1a1823f01420d4417086528687028411f85e10df20d0c170865687cf02ac054825505f10b860c583e6852b08fc03985a90bc205cc60283430df109ee8fa871c847f01cc13d851f0bc2148c2ef82950d3a001c2928189047e0dc452e423f80e609ec28f8295000e1494061823f236d0a5617080a1010a0a541a8850f063e10aa287c07304f612f600385250843147c06342e1814201cc13d85a9000e173c292851f06f202bc17c82c9018d0a5605080850106195a13dc0a1010601cc2d483db02a5039e0058131030e0a5409940a180e6028407180e70a4a16a4052cc550a09028603985a90bc2062405082e1063a1084022852304f61a4c0a9881d0de60d4460280a502611086073800700b60b841f0c5df0d1a2b82188c18b1c7e39041488e4e85c3028407380730b5217842ef82e1064a0c441f08e55097a1a8c38e842123ea054a25ec52318aa33d21f0c0a105c20c9407380730b52136c1f0871d084210c602287ae8843177c336861087c301cc18885a905c2136c28f80e70d2245845b9847d162d0c4605082e1064a46da080c8e5020225ba170c0a101ce001c02d80730b5217842ef818b031208fc585851f02a60b8434f804506221bcc60280a503de3702188c343074d0b8603985a90a3e) (q (ReplayFast.packedGroup 6 0x8d458b40558bba0152081c56509361fcc07840a7801217741a7822b0dda1b9412481310382029c02a80e8814f070432686e5014e00242ee834f04561bb42d082490262040c02a80f10c0e2c5a053c0090c9208ac32681c10aca128c2788a6f0fe6067c07480ff0c0e04a4053848c8253062c03481a30bce10ca02ac18b236604a40918a99064e465c1074009845616840e0818b0bca05dc1c6856b2366048c02a867700110bae3698c630a4603b202ac22b038216840bb818b0bca0e342b591b30246043c37686e50daa015448e888b13fd0156124834f02621b940e085a102ee062c2f2838d045619241c5911b0daa193402a82eb08d115f629186108ad703a469c80f088d303240a0856a85d70e341c5873d0ad603c4087812305d62794445891880ab0e341c589b700aa270c4e484690e7a15ac078810f0246222c48a446993920bf44dd857d0e1222a43f28b2f12f20c84064405588d2119c2358ba900aa29b2077c51f01dd1fce2d7822b20b51fc654a813a8fdf41942a3905e8fdb149c0a947d581be33ec74747c98bfa3b2a37bc2010f911a0e37d88a489c300b4185c4af09c22faa013c027061518ae2578d768bb71b3c32940278bce009a0d2c5ff1d4501fe5b18e48804f1fbc3f687d50d0609b456480271cb21fc46cd85db05ae1f54012802b1c963ad403f82e3034a3b1c7338ebf178214d437b84af0c55009e34187f11b36009c3f787d504da1fcc14281c5039244723f9c7d504da1fbc8e647f18faa1fb433b8b1506ba3ad23f7c683002e1bda2edc6f70bb61fb663c8e8a8bb7176c3eb91350d061fb4558819a8def17ac75445db8faa44cc34141a58bbe176c16b82e305ca399c76980670f06159c69e86f702660c940d284348fdb1a0c13687e28ba70a44798407f9cb2174c75a4059800a017c02c807f049620023f3c02f006e391239bcb2517764592385c06706f518ae24b88330c563452155c26d05551a162ef85dd24011a0e2f685e71cf10d762fd8ed08617179c74d42b98e6e105463a87fb237e487c18586c706ba0ae4385868486171a0c340830b0e151cde39b87390d011e7e40883910f3d1f8e2f387d58bd23b3a3e7c5db002e1f063a58755103e1efe4058cbe8f131494910476b86821e22396c50d23f50146167805123091c8e2cc815a8e3b018c04a4711901200ec383c5e70fcd186e2f6861a8e0b397c0318e3e8df30c246da813488ab11540a946558a8e19543e687df18ae2b8a361c0131b211a8636180330d411b0e3618edf0052368a361c02f005a1b0a379c033005e3b9a378cb6b02de16b48b246e98dd242b42a6909e8dd315242a590a68dcf009456446c3804a36fa350c02d004e369a155c20105551a6e1498bd88d2b306459b46878bfa423a33fc0272399041e14781068cdb17f4817466b88262162333c0730712329a332c5ad1815190e3358612883b149c20e46359ab2300a319c33b0fa9189600e8c088bc70dac8e5413f856204fa2dcc4c9160116de23e8624848715e412145878b2645fa15ac2b5234514562418514807f172401f457981962ffa2a1c4a90cc9144e2bc919a89a714443214489867a18ca232c4a90a250e7e8e7919287070d241c143758a5234221a1c33716a90afe00b839e84ff167c6064271858636ea128c31923f108fe2938184846b0f8c1ba41f78bca1a1c31e40558912015466e41a3870e49620a4c01704021ed43e69127033a07dc0fa82b5046a09b4138832d0fe5041e14990628143148c0a9409b869a0d1c074407381420d0c039809b0a461484052c5df0c961842050c0a500e6026c2ef823f0b8e041c29080070b9e15840508149086a26720a4c0730136147c05089a10af614844cd83910a4a23ac29189a9057e029433b85df0346052401c80470476256a050c343014a1784039809b0a46177c28f869d0e22028429281190d4608fc2e381070a42001c2e785610a1219dc36a827f059208ec01c805b04aa18440988647065210d41f98251067e11944c089431436287c4f682330ed61ce42a1446588ca283c52984d31469119639a8465128225fc50589eb0ed608cc2a1c2bf060246c2232c46512a6251c269c2bf2409119639a859b0ed62fec45a8a31237e0afc36443f38232238c47b88fd1536241c91188f884a30ebc07e8781246a46bc44882510d92294a1d7c2b1057e278213fc0730136148413f436f83fe2f521a1c073013602942e385230bbe178428f86a30d3a1c441a18521000e173c30886170d1a095c098872d0cae08b412c41f985c62dec0fc43438a42001c292852305e3016c1f0409b813619a417843119266261403788c485e3026c188806b00e6054c2db8c89048f062c1a1409b80e6150c23283f3047e002c1d785c9062201ac327872d08ca1204206818b0142044436780a5020e026c039818916b2323c123836f05e216e415486e5061e26045088b1d087247f2123c2470149119604d8362875f026c03981830b4a054c1adc5df226d0c4604d80730bbe0c440c185a511d90c4605280a100e6062c005831106b6120c0a992210b4e16dc644845b0d2e0d04654824d085608ba1adc311013601cc2ef853302a6120430a43118136028403985df00160c44215835b0a66178c30a435b801602841888095045a10ac3f180730daa122c32481530b0e16742db869505e2) (ReplayFast.packedGroup 6 0x12342ce856d0846054c44e800b081a060c2f080071e1a1472211c00b0886103203ac00b0a461bd42ce852302a6085c20184e480030a5c039811f0016062424f8075000210342fb852308b6108a2fbc49f00e6047c246807500160a5c000840d13f617dc58992208bef123403a80730b3a15b408f849f1332062c2789047054e28044e686ad1d3d0006039811f093e123403a859d0ada126c4f885e10bbe001c0008297031609fc0c1844313da27ac0a9839109de413c2ff908680eb01cc24682970bc21f1403a859f088615b411fcf1702a501d611f87c5218601d2211c20f12fa39bc1f7c2011d3501d624f8073023e27bc0058297081a27cc11f8a010b261cd424687c507de1efc2f080070bbe062c0c489eb0a1a0ee42338d291faa41448118a870f9a34cc41d84232392128c4f89087237242541ca84ad127e457c19e807500661982211c413095214a462f9251212a421c21185f6847f12343e283ef00e6047c24f89f313320a5c2f0800b03121684326856d081a27bc251823f0a5227ac2ad83b9163a1f96107897c8f8b01cc08f849f1332123414b85e10bbe002c3e285a10c9a19242b6840d094608fc30847c580e6047c24f89f31332123414b844d0f8a167c221856d02a6317405247c583161f1482c476f8d5a4162355c99d13420e444cd456188f61fb224fc073160d123614b800b093e0db4246449f852e0b1c3df8073023e062c3f98b7f0316152c2ff9054891b0a5c16387bf00e6047c7ea86eb212a152c4fa42c78bc2002c24f84a6852f1efc039811f0bc20b1c3558297102612343a98561170a3f522b0c5e1094a147c629448d858e204c14b86ab0f7e01cc08f880113ea1bac22387bf052e20041638813105a060c50486ab00e6047c4fa86eb103a1dbc3f280070bbe062c2b08153091a147c2798017145e0a9c1c889dd0bfa06f4855873f1fbd20b63558073023e0b1c40989f50dd60e5c40ec2c710260a5c35587bf00e6047c2f085a5094e20044fa881788b21baa409c07315090a5e35580732126204c61e856f052d1aae0c5881d058e178403986ab0ea616942b788168d5701cc2b8881710250b1e03982c70ae2204c3b785ff0d55204e0398571023e3f5c40986e913e91aae3df8073023e1dbc40089f50dd60f248b2852107c6054c2fe8376858f1efc039811f0bc20b1c25286ab052e20b44f789f50a9a0fec7ea89ed187a08fc1e4482d8bc2129c252851f00e61bac61e8c3f07911dbe3df8073023e062c5c28fc0852f01cc08f85e10316414c84988130ede3df415390a5052e273240ec5ff20a51aae16386ab1026205e3df8073023e062c5c287f290271efc1748fd68d570b1c039811f13ea17fc3df818b20a615347e042c780e6062c2b785a10b3a30f462082c720a60ef62ff9092858f01cc08f82c713e61bac2fd8812858f1efc039811f10260ef44f78a2b0db21ae43558a2913a6289c1638374877b062c1de85fd20a1204e0c5837720b10ed600385df23920ed429081849003151c2a68fd88ff717fc37547f38bfe3f023f2c7bf00e6047c0c48faf170a40923dfc0731d411cf66a8909c8e13062c12546ff88722a9a22ac16302a5111622284548917122c04846f5881a103c22185f68ddb01cc8de40af82a6148c2948868809b0954242804d015d186624286188dd71bac17182e921391bae7ea82e51ff11b06042805a8c4f295c06443a987be0ea2303c07317d1116e212922108b5113e0398406849719c461b404fa402018c57f808f0496013a202c8250f7d0e8e1748606872f351463e83ca833f004c2024009889e067c004435589e6054a077c5fd1c2d00261cb844f001203bc1d1841100ce2cac26783551d5e177473146078a962d2a205c0151b1503be2278397091e2cac077840b0b3a2f72077c44f071e03ba2eec54b0bb903be1e4848101dd17761748ccb169620dc38f91171986195a1cbc44f0746102c1e48481072e0e3c077c0ef0869067e1d183c9165614840cf840a874700241b680670746297c595456b8bfa3d02250c731045e195a1d1c3a3089e12841e485c90012113c2b544a18bba128427a91da8bef15540a945dd889e15540a984ef22c90e5e07783968ab710940a943a3889e0f2459584f5093608fc205439787460d54004844f0ab6102c2aa83c9165614841cb856b890e45b22adc44f0792120421a44cd957a123617482e51fa511a61728580879b17f486443a386aa3a9a1cbc153086a16742054009889e0024205855b07922cac2908c3e85f717f476a42358c4e39c20d4c5fd1f8505de2fe8fc8801306a43608009089e0e5c8f08b2b02ee296c8ad41a9889e4594279819e825306a409841039cf612bc7384009a3c2113c081836706e60dc409480c701921bfc18b832500120f2417d84810bee1bd20cfc3c922ca13ec0c24009889e1bfc6bd840b0ab60f245958153090e0f94329864f230a21cc11786eb001207120bbc3c9074605da081d1e10252040a0bbc3c91f0e120417d823f09ea169c21a8697099904a6227835501de2d6421a91ea8207113c1cb91b7019103be22785e71012206c33180ef208e379c371863d084a31f41e440ef889e14cc2d083cc814f0f7c65e40558a8e0b9444f82e50a8e484435b8b4a8013029c004834f04561bb42d086e5049204c432681c10206015407880ef0ad6))) (q (ReplayFast.packedGroup 6 0x288c0b68185000217840c584a5094e3c340a984251e023f4410f899f0b3214f2212c073000e002c36e86db145628a459287c30bb209744da43fb82da0b8c0004273801610440b6818500e609cc3c482d522ca15542d085a30dd6135c0008073023e062c07884e507f6276412181cb12950fee000807309be0b8c302436f800e002c4c4897b01ae24d2139c00b081a01cc2e4848322d905b60c28073023e002c0c489ef02da1034208836f13320fec22d82d5084a09cc3f2445b82da002c208836f0de10b5603985e10ada3c340a9427383f64594005840d03121214212848105aa09ca1fdc00b03121e24292845b090a083c466897d05ab01c416a436f801605b4208840d00e6047c4f78185031606243678d3f12fa0fec327836f09061e221fdc00b00e6047c00391b3127e17840c485a1069e15b41708f0d119a156c03782d486df01cc08f89f30016001c0b68411236624fc0bc818903161b3c69f897d000228041fd8735067a273407880d70d721ca47ba8f63117607f4143836e82db01cc08f89ef030a001c005816d127e144c2b78749093216844f98a010f7e0fec4e680f101ae1ae48d247bf8a2601cc2b786f18b42195a289c1850de2144c2d387bf0a4a25740a947bf8b4e166603990468a270614039811f13ea27bc005800702da24fc2cc85e10316280432b833d0d9e444c1fd864f139a0dd445988b922e21ea43df8581094a0aa405b80b30e3226bc48d88810a250dd6039811f13ea00042f0818b0e4e45d436b82910d5a27f460389fb06ea12923dfc0cb222601cc08f848900de233443787f7041a4542378c18502da1784253858101e20b140c58c4905460d2c32b416d80e6047c4f7818500021bcc31082190f7e1bc45b5816d13e60d244e6828f085e46923dfc073023e1bcc4fa81850c42301450089ef01c603848b289f3139a33fc35c87c50f7e29c488447c59dfe10e480047bf970a152c87b46218bc2188407184a6830b061428086198c32195a379c0730b4615ba30cc18b013631fa280c073180a03ac59280e889af195c1fdc18b0d9e444c280864e830b0614039811f000e002c30c848f0c420fec47a893f09ae27d42b787490b4227cc50080d10a22195c37a85878b0e273226bc073023e27bc0058621000e24fc26b899900ee178429a84a70f7e1f144e680cf0de62e1477347c580e6178447484a68f7f27bc4cc807700e63bb406788e91399135e29a800b00e6047c3108007127e00042f085df0316062410b86f5139a033c37984d71eca3ddc776802f121609ec00b8f8e8de700040c5824289af0004039811f0bc2177c0c58189170a3db43798f5f04f6242c00b8f8887f71864310818509ae13943df86f50bc214d425384a50a3e0004039818b05c60b948018f011fa20a3c4e9893b07f610e403789d10dd6232c2428d548deb062c37a47bf89ca1884000807303160b8c1728f011fa20a3c153857289cb0004171800100e60b947ac44d78c3218840c284e510a2135c3a48a23129a01bc46c87bf00ee26923dfc7bf10320b823dfd11303161b3c0008073023e06242808d7905520a0a3a4c07323a1135e30c848f030a01cc2f0818b094e45942b786eb0b42195c36791130c9e14043a485ff09ad1d26003800b1442176451588fb0a22161a272c619030a01cc272856f187a16743a486ea89ab13544d147498c3218840c2800100e6062c17182e520063c047e8821f08720c444cf86f5829a2c32272c6190c4201cc2f0818b094e24044a680cf13ba053459284e48c4317844318b6b094d18660c28581180a21dc0b64581843201cc2b88001023e001c005829713ea24fc2c081470a9a152c7cd84691e71051e30c85491e86051c7d246199e7a051c7d0458180e6047c2b889f50432000430c8f590b023c0230cc6191df611a47aa46198a8e3d4c2c08ef8852f086400080730bbe0b8c1728b9b1eb23c043a48017002613346f2885f0ff5086603985710002047c0c58c0713ea0b8c5be4185800201cc08f818b001610440c2856d14c2168c8b280eb0c32086426889f313b20b8c12142198c320864039800b030a2984208856d0b4603ac0008311052d1866039800b030a2984208856d0b4603ac2d0818b029a13965868656852f01cc0058a6122ca10442b685a10316195c36791130c9e140430484ed188d08660058007052e016c2088073030a15b42e4821904aa02aa188cce5051e13ac5484297843201cc0058185082215b42d0818b0312460c32b421980e6002c0c284110ada1684206800700be086430c86568433001c02f80730016061453084110ada168c07591650bbe06240e886170c2a0114331820f04320b543108dac84330624107916503160a5418886cf0a022c7410c81d300e906160058411081a155414b8185000e054c242805b0312120c0c5836323062572246c1d11b450a5e00384bf22b501d663489d2800301cc0058297091a000410b807509ca10343298657090616840a98c770ad9139603a848d052e01cc005859f04fe15b463b86f4880731dc0a94075852e12342728403000201cc2ce856d00ea126c10b85e1000e177c0c486530cae120c3c492210e620d9c1b48b0b05061a74300862f1081139614b848d00e616742b685e10002108c0a98f0d001610340c180750936001c27285f787c2031a272c073052e) (q (ReplayFast.packedGroup 6 0x110c0a98523013602944cc409b80e6047c0b780d10222169408b844302a6147c4f885df0306001c8c5800b06da03cc47a809b16d624fc0b989cd019e27ac000818b0a061ad4163829104fe3da41c889ec82e7026c07c416f822e0004039800b05c60b642ff836d0dd5034608b811108a6026c08b80f302220004039811f0bc2001c2ef818b0016302c08c817304e6123c16384a30a6a09fc2b083b102de23d44f9893f13da03444f585110b2a11b416f8f4f1ed23b8c65a821f03f2174c16a42df813600041c9807303160eec7728f990e023daa16ac5831b0505be0798c0b0136139413486f509aa000403982e302dd0346003800b01a223d2139c0730ada05cc0798c0b0136000408f818b054e09a427289f5139a27cc12184d10d8a0a442a58faa84d3339427588fe82e72cac08b409b81e6044416a81110136060c2ef913702221694079827301d205cc1b583690306054c413852304d1026e08885a501e609cc074817306d60da40c1809b000e06248d586fd00b509ce088818301e6001c139847f08fa016c1b182c3238e0a5e1b58ca284e704442d2818302a6148c13982c30fd509ce08885a502a6001c0c582a306ce46dc300426981e6001c2ef818b0312016c0f786168137045c07981110316444c04d845302e633e208bc0f3022e09cc2e4905b052e044440980f304e611ec003847f00b6045c0c4818b230607441348073023e062c7018dd3170a37ea14bd1130316026c67c42698222045c139844708f611fc40980f3000201cc08f86f504d20a3c3fd89cc84e7045c088864b0bbe09cc0c185a50afa054a139c273043201cc088811701e6000408f82970b5a03ac37a831109ca2a94130429784e6086408881170c9a03cc000818b08c2302c1e58c49054e2eb4188814789da396a08bc0f30222045c1398219028e0a5c16ac66501d50a5e2d2835508c109ce08880730bc205b43a991db08c1051e08b8111000201cc08f8147051e09cc16a85a508c2054c277829685ab01cc08f8111028e000414782730bc21d4c14b427383160a9c4e640d193e6034449f41478222204c039811f09ca26644fa821f1dce3b6c2a68eec822f044440980f3000201cc2f085c90b9e11fc23d8117028e14046298b0904d214143a98311043109a6003805b00e6047c00584e51ae6061647a89eb008623320a3c147022105be0c282d8822f044423e8c050ca103ce08880f30b5a301482d811705aa051e23e8650822f03cc60281110b5a05bc071838323be045c00385df0016110c1398153081e14ac297850b020a104c8e48ff71fd61ec46f140f3828e03cc08885df0886192c22981530a5e14c4308414781e6045c0888269093e01cc08f818b1332039c10f847f04e6114c16389f502a63f24292852b028d09a608b8111000201cc08f8f0105ca114c221827302a60b1c4fa85250a563bec0a3c9f3092227c2079c117022201cc08f85e1000e002c409814701e624fc4fa899902f2163c19c82df1df23c040ad8c970a8e14ec3d08c4502da1d4c13482d503063bdc231847f08fa27ac3fc88cd13f20f542da42df828e01cc08f80f313320444073821f08fe08640b682d481e717840888073022e051c1b282d508f611e41ca8753099e123c2ef80070762133416c881301e600041728b9b05be06147808017134a24dc4ce802f0aea210c14791dc872b01cc2ef80070762133416c80010c0a0b945cd81851e02005c4cd899d005e17fc3aa839116061baa1b2c11100e60d9440b418585ca087c7804147822e0444039814704d206121b2c5ff05b30004039818b16f909a622c844705a9051e0c581110c9601cc32686cf1026047c00385df0016062449f89f5140227e40bc858f067a0b64209857508de051c13488cd0c6a1b5c4fe8d0f0e350b66039811f0222204c4fa89ed08f20b540b6845915120862134c64d1402062c88986cf08fe21bc2e682d513d627342d2872d13e5051e039861d0c3e1c6c4fe411782220004039811f0bc2001c2ef82e3028e045c40982d513ea11ec23c89eb076227b41348c39123602cc2528c3313e109a60888147022e0b5423e8c0520b6194208bc1470222178408b8f0d0886054a08bc14700020b8c039811f0bc2001c2ef818b0ada09a44fa81530a121494295852f0a6227cc4f889eb239227ec24882d91872246c05881170d4619f479f9107218e41ec1ca870085b3051c00082e300e6047c602816f070628040658586828f04442298073023e000417181110b3e27d40b68219028e2e142a58f390ba643da0a3c11102da08640058073023e000417180070b5a24fc2cf89f50b4a051c07882850f1e3cf42a48c4485ab054c23085250a5e0f2a139c59f05a909a6039800b0b9215b469e4117935e24e408b89be82db17845cf411187f605b40398111030b1bac000818b05ca40e2088c11104e630f48b285a909f61602088c16d00020b8c134807304e615bc0b681850002178416c8f0d0c42054c1728f01200610e437583c924060f940889113230d0b66000816d00e609cc10c82e50bfa4052134c07304e615bc0b681850002062c0c48a2307f6109410c8c310c0a0b7c16c82e5052e3354780900319b2032c10f85410a6e267c82d894502b21e8c3d49171117204ec3938923145602c41a789b5045e09a41188364884b01cc139856f07f6) (ReplayFast.packedGroup 6 0xbf408b831306320c5c09780fb091e158c1f38ae5022a23f42a183f2822b000408783af022a153c0678916822f01042d280d502a61494003805f03d604c436080390a3e148c284809f042e01ac000810f0016483c09683d9064a03ec2478787075e045406789e113ae21744f14115800e002c4a9894910ba255207dc0730a0635ec2b44041808a177c020861681ab16942e784490a0903460c581d31b9e36fa020c115008a027c10b85a5000e177c16486110082108204fc5df031603544cd80d1013e045447580f9132e045c07d8045059205744d48611132a2664323825d0ede26aa08bc5a50bbe1fac29188ec81f701cc0c5818923560dac1b9825505e6231c4cc80431aae37d2079c15d067e351a04fc0d5133601ac000810f000e00e404f86c111d624dc28d80cf01f2265a067c335019e055407d409f8072035403585a50002043c292816b02a6266407c847d08f211fc4cb89a7133a231c39d8245013e05fc3b8875d22e2050c09c899501622442068c5ff01a1035606885ff022e14d4043843700e6062c06a8115014a07446fa8d5722ae115c6fd40a58316062412480a5008a07ba068c0d101e6045c22b85350b4a10dc039818b0ad2056c828906f183a419a0adc4ef06fd045e045800102b6483a079c0d1133603cc07c8997022a23ac22e818b1ed637e40678043126e021446341158b4a045a079c0d100e6062c079852502d60dfc4cc87d120a103ce06885a5000e177c0c586c10b8603cc8c58e850a3e01cc00385df031635ec27783e70ad21aac4d287ef20b9034622e80d1022a001c0c480d5133205ac360805f00b603cc12a8b7712ea47d458e415d80e605720b5c06b0b4a000408780730a4a054c079847d08f211fc0b2812b0242269c46382f3134a244420b82fd08e50356003800b0116021c02d85250855034622580f90b4a01cc0a9852501aa35ec27780d10ad2056c4cd88eb132e074c023804312b6231c12a91c702bb0da41b882f282b701cc045883481ab16940a9851f0a4a148c08a815b1332021c06a415b8bc216940a9851f0a0612940038001024e180208ac18b054e045209fcb1102a504562d28115022f149491941158b4a48cc16b80d1022a148c28f8117014a265a08bc0d5010e021447580cf126d04560398f7b05ca3e6206ac00700b617da068c5a5000201cc003818b1af60dfc27785690a4a0a9c907808b010a1b044cd88eb132e231c02181d2815f0b3c539409b80e61cc43274001893e0002041c31d0fe90106005847d0915000604d800100e6047c2f0818901aa0c24500804113322e041ed86570676054c22b80850a12204c46689f502fe08dc04189cd06be14fc4f98753055a01141608c3113f6113408a89ae810701cc08f80d50612280402086570136115c40989f50b1a26645c083db02a6142419d86510002020c1488287036245d44b088b50c1646fc36389fa810701cc08f80d50612280402086570136115c40989f50b1a266404288cd046e0f6c5c0806b0c66086435680af13f5010606a809b000201cc08f85e103160d3402080cb054e05c44e685a90b460a3c4f98bc9094e1342020c073023e035404d808b13de020c466846b00d6001c00580d109ee14fc32288f5008a25844fd824100810346039811f01aa026c04589ef01060c24500806b0016273408b8a8d027e054c57d89eb01a227cc394917b087d0346039811f01aa0c245008337000e002c07180d111e904fe039811f01aa0c2450083370136022c4f78083119a11ac0bf85970c9e1cd4035800b090e120c4f5840d13da1bcc4fa85750b961cb428d89f301c623ca08bc073023e03541848a01013617840c5800b0b52168c0b589f31792129c20886b904c2134206ac00100e6047c2f080070316002c49f80d51402045c3269047069e171c2d385a122a627cc0888c49094e10444e684d101ae0a44130411780e6047c06a8a010016001c49f809b0002062c4cc8095011a170c22b845f0c8e06044098b090e6227e428489f5139a0da41b582390b1e045c2bc80cf03961494479411780e6047c4e689990672026c0358001000e002c0c4815d0f4a1e9c3c287d304420a1c0d88961041a46ac52c88f481ab002c039811f000e24fc04d806b03161c7c2cd833d01aa045c4e682a7019612243d387a90fa622e4393813f133202542e1865108ae117c409815313ea1b5c4fe863112fa08cc110815b13e603ac298844c82b7026c22f815300e6047c22b881313ea11742788a88827f002c039811f000e24fc04d806b0316035408b89cd054e032c24487a9067a1cd40bc8189068e089c1518ca306e20b044b089af056a082c4be4117801601cc08f8007127e0cf42cd871f013601ac00082930d721ab424489f313f61ea42918045117203cc215839b010e054c2ce841106e903560058073023e001c49f833d0b36026c0358001031606248ba88b90f5212240ad80cb054e2734067828f01aa072c479901f0a4a03cc215821700a2457c4b081910326114208ac73904da09ac600411183162f4415340f3801602542e185a502a50346065800100e6047c0c5850909e613c428f85230a4215b41da89fb13d627d435680d1022203cc7f590d50a964322088cff721e2152c87240f385620f4408a40d1827e418c1e8906c813701cc08f816f01a204440c185a5022e))))) (q (q (q (ReplayFast.packedGroup 6 0x34e04385e1008203e425484a308ca0354021805d059e083403985df0bae274446889ed143e11d435c817f0b8218a450b8153084615a2052c5df01aa021c2f080f900860174167820d014a175c4e888d113da284c50f8475066e05fc29580b702a626cc23e82af05fe356c50c40a5813e010c02e82cf041a021c000810f014a233c47088cd11aa143423687350b2602dc05988c9117e0bfc0bd85830279029606a80f90086021c000810f02fe034c4f38a35140214ac05b80b30656054c4e5892f08fa097415782ff0b06293463580a481a7027c02080f900860f2c03980d30b06036c08a891b125a249405687c304ba244a08ac0b1016627c44dc825d0159036e0f989d681a7027c2c9873501f2010c000810f01a6273c4eb91ed016645c409c891681a7027c238817f0082010c02e83cb066e18a4069872d13d5034e056825d01a602c405989b881a70b3c8c2803908e2034c05b91a1130e0d6449240d38b261cd423889b112261434181887a815b1ae406d409f81aa021c02080f900860174167820d0002043c46b89d9147e28544f9817f0e6a0cdc04f8a2d0a5602dc0a989bd016611f415782ff124e28e42c180a5848a085204fc8d7140e11d450a85df000e0ec4000810f031211942bd8391013e2624127820f2342082c69083230c3a26f449385391479027e39a817f00e6062c11e83011d5a3a0c7578721051501763f580430146001c2ef82d300ba185423f8aef02a6117c05540878086021c04f80a38a621faa04fc0430b56021c0528369000e054c91b9184810f010c04381810a62096a043c08700860b3c039864d0002177c00581890b9e11f423c9185013e0dac1a880a3025a348408a409f80e616ac3984043815a010c043c5ab068a0292021c0ad01e6021c021809f00820f2c00080730bbe002c06985c70b3e16b40978269023211145ba80fd09da182c369843b19ee190442081430bf63e4a07ec18b01f9046604f8197010d03f61308f7481a7021c04f847f02a6065c05680f30082062c02180870312027c12a81ef000e1b041348553028d02b60c58043010e062404f825503de02b408c8196814b01cc398409f8086021c003805b238e0dac039837305e603540c5814d04ae08c411d8c1b014a01041e585df03121cc404f815722d21a4c365863f02a611e40a180d301a238d46e48e1f09ce2762069c073152e001c0058184813f001c02d800b01a6034404f8185000e016c06885d505fe03f40f8821a81fb283c28b8a0681a717544cb89cf11e2273446589df08ea0adc1968f9c8087021c0208073000e0da402282c302ba0b2406a873109da03f4325815500b6055c02180d11c1a38e417289cc8087027c06989cf11e2010c46540d38baa034c47f88bd120a23cc11b816a81a7034c0218237140e282c4f5816b85fe0cca069c8d70972034c7c24157800e016c4d689b111de232402180d082ab021c0f686d0823303540008073000e002c360815481fb01145b940ad8bbe02b4588804102da100a056c0ad010e01041e58073000e177c0c580450c1605ac23c847f00b6471c60d83730c821c6c0a18dfd0bfe387a056c16d010e00e405280ad008a182c8e3836b00e603f2056c04102da177c308847d0805021e08c8087015a01042ef81570c2e01140b58d47068e170a0abc087031602b400085df02ad046604380f3031602b400085df0232483c0abc1650542011430b4119815a021c07980d500e604620aac1350233115c2b44087808202b40aa808504d20464043847f00d6001c02f83cb0002043c2ef818b0312185c0ab80fb02d6011c26886590d8a10bc158851119763e5c7c28f6309b20a340e6896312620f4c2de8660808f25a447f8047140d05ae2f0816d047d055e134818b1b8636fc32c818b1b7e000408780d11b9a257c4cb89d91276138c15d821d13b6134a0aac0ad0bbe002c30b861502aa192c046415588fa011400080070312059c08b40ad800e017c05681d100820f2c2ef818b06c611f407c861702aa09a46e185ff1b7d05560228007031216b408bc51902a502b6039847f231202b43fb836b06e60bcc06a80fd8e62194206ac0010016167c2d681348083177c2d28041061a0d6c020c0410bbe169406a852502a611f407e8611059e461401c847908fa00040c48117028233f403985df022b190442081150287177c320830f0a890456039818b0229045e23c847d08c60b3c1068073000e062c0c480c90d2646842748277061e04567698e9b1c963a2c2348e5881fb16942928153000201cc00580b322e6126c27f80e7888215a206ac0f90082177c00385a500e6062c0c480d502a611f423c847f00b6460c28786110c8201148d5836b06e60bcc38d81750bbe19040398731153e0c3c7258a9701cd035602085a5000e173c291851f018e0964164805b0475027e4cd88eb0086231a020c18b054e01042ef85a501aa054c291809f15c103ee68288f081a3062c0e980d11be9027e2d280d502a61494291809f042e001c2ef86c10c2203ec07e864706a503f62ef81530a461494308800700be00e428f850900d6000408785e1068a04540ab86770d3a14541f983af01fa1e0491a87a111221b245298ce312a5045625e815281f7169406a81530a4a001c02f804103d61b0401c851f0a461424035800100e6177c00587310262) (ReplayFast.packedGroup 6 0x2d207cc001021e001c00581890192197c045867706d6178c8d58b3481ef00040a0807301ee21040428045016202942ef85e101661a943d740f7810a14c405285a502a611e423e85df03121904105824f0c29029602080ff07960214298818b031202d40528693016203540a9847d08f213a410781430c45035602080010016035205ac0850a620104000800b016602d40a980d582c6167c09740b5810a01cc0c4847d08f202d410780d502861a4438b40d58316188a065c14502be102472540b588f211f404280730bbe13a43488b2c814b02142988001000e03240a080b5014a054a05ac041000201cc0b180d501e20cfc17940a5810a000400380c9028201cc2ef85e1014a1a9438d804508fa11e405a8640814b318c042c11500da001c042805f03da0104042800700da017c09c8001014a057c0cb40578a86015c4dc40a58082001c036808500be029401c850901960004039800b01d603a428f84f1164a328c3928329026a0e7c0638001021e062c0c491810cee0fcc07b87ff0f02294c4a987a10b360562042c13901f201b402087f7010a03a43f5813d858608ea09cc0a500da001c09c85250a3e016c09e823b0d1a031a09ec06d0fd504e603680410bbe045407580ed0c8a185a08ac0a500da01042ef8af881f301b45b940a58082177c0368001014a058c09f40a580da02940ae80d50c76054a052c06d0bbe029406a813e814b01b42ef80a50b4a04fa06dc36b06e60bca06bcb7706d60bca052c0410e4a03c2036c0410002060c23d806d02a6058c0ca80d480db010400081830a5e03ac0b08afb031601b404fc2c10545022e039831305e501b6293852f1615015e2a189c70cf628c2021c07321660b94887404181f201040c185df00ae0724021806d0a5a13b4323861280db010c020847b030601cc0c0815309da167c0524043808201cc0218bad0c12167c2d685ab013d010e02b80430082060c036808b0b8e317408a80ad87ea034a045c06d00ae010423d81830316054c2d6808b04d206d47ba408b808211ec0a980d500e6002c2d680010b3e04bc18b82f306d620d403680430bc2177c0c480b101661a8c5bb808b0eb239844ca408b80ae010c02081830316062472d81b101ae0dbc80f818f127101b6021804108f60004039800b011604e40a9859f0b5a05b406a80ad13ba04bc41a893b00a604dc4cb808d1196036c03684911e8104e61fa80408117015c4f08043008211ec0c18001021e01cc04588f1015a054c2938c5d13ae034c275830913ce04644e6812b13ba0e7c0919247122e0c0c3f8412b8dba124488441198002001c09080c281a7062c0c48f751ec607346e640ad8082060c2d682691cb5022e020847b0a5e461c0a9815d01a9015e020847b030602b44af860f01a613b472d808b02a616b406a826902ba015c8c3408b8082060c056895f0c1e034c2768e5b008627842e3852f00ba23c42758175010a022c4658997046e18344ef847714d1034e23d80730b56060402e8730815b010c020847b030601cc05685ad0612054c0698e5b18ba04561cb80af83160cbc26840ad808601040c1800100e6002c056859f0b560354097831705e60dac0578e5b01a713b435c860f12e502be13480af0d7d02b6021804108f6060c0398bad02a614bc2758e5b09da1acc398896f00bb062c0c4836906d602b2021c04108f6060c039818b0312010c51f85ab03022eb4398864706d20dac02e8969015b0fd40f7405d8bbe1f1a021c041030601cc38f804300ba13b45d680a58c1216b404fc0d5106a194202ec041030601744b4804313b211ec039818b0016027c043852f02a603542d6815d106a252c8a189a311ae02340d8806d1e29027e51b800100e6002c0c48133163229044de83150632262451e818f0dae413202ec0430082060c38f805d0c1e13b4043852f00ae30aa043ca3713b201cc0c5808713e61b7485a9085051e3eaa043ca370b1a276419b8001021e0484134894b0e06056202ec47b000201cc0c5800b031204cc520812f02ba0dcc2d681ef07ea054a021c04103061c7c23d80070b3e2eb40a984ed0a5e149c0618001024e048c4f982691296324c7c240418002043c00385df0082010c043805d059e083407c809f16ea02941d880ad140e235c51f8a15131211c439a80d30b3e04ac093894b124e21842e28509074d034e167820d11ae285439a847102fe002c2078a3715fa16342ba868f145a463c059803906b2249a056cb750bc20f2c0c580ad13ce287c507899308da143406984a71091034e000810f0256049c4ab892f0b2a035c62c85c4815b2dd4167820d031602b435c88571d1d02b62c987350bbe001c1d88001021e002c4e788cb13a225ec286846d02fe171448b80db024e1a3c2078afc814b027c0438043000201cc00385df001611e40528153232616b40978835016647244518434814b010c052805c813f027c06a804300ba11e40a980a58a6212da04fc0870bc2010407c804300ba0b3c10683cb000e177c1d8809f014a12a423284a301a615ec08a80ad119e232c2368d48822b062c26889e7141e10bc1c8908f051e3e32056c465015a27344f58337022902b60bf846508e215ec39a859310b622e41e58331022a273c1a182e5015904562c987350b762054238817f0af60e4408a84ed15d10456169803907b9)) (q (ReplayFast.packedGroup 6 0x1b40008073001604d41848083000201b45e080410c31020e0368039006a01040c582a700de054c041916518ee13b4043818b054e01cc72d80af13c627344f386d91db1020e02085e10a3e0c7a037c18b054e00040058135008210442d484ed01c603f2036c0010072050402080730242049c1798835013500e60008073000e030401c815300ba022c58c834502d21674069405d8002002c1e34039800e030c25480c1031606242e3860118b6149c26484bf098e460432e868d0312062c8c08267000201cc005828313ee0d9c09987310a6a15a427680cf00723eac7c28c0f1f4500e6020818b0072423c85e810700e900e674f8041051e036403a90e4806b01cc02e80350e6216bc2d080a2806b0104000803500de00e42d481530a4a01b40af861880db01042d485e10002001c5ee82f9094900e603785e100da00e401a805d0196128c276809f019e020c06a80e304c1020e04f803900da13b403785e1094601048b2803500ba032c00080730bbe054c07c80e70d46020c0918e5b010e02bc4e689e713ae04ac4ee4087810e28fa041c07301061c6c0208001001604cc2b4840d0c5e193a073c073000e2db4063409f807200d400081630cba054a037c039006a0004037809f02c64794076409f807201b401a806f09da396c01c806d006a01bc27680730f860174065800701c6054c04f852b0e320c9406040e3800201cc2f080d50b46059c25380cf060a0ddc85284692201033e020916500e6062c2689059210a0b944f9409f8bc2001c2ef85b902a501de0c58f9720da0a3c84d4039806a01740368001031612541618039054e058c0a985270fd501be2d484da807301cc2f085df06e20b043518718806b0174065806d000201cc2f085df0316002c09683250e32039c0a9810109b61a8c04f85df00e6002c00080cb025a0c9438c85e10d4604041da85250a42142433b8841008200d403780cf022a00e451386ad145500e6020818b007201ac03b80e3108a08ba08ac9530d5a255a01cc32b0002043c39187fd0071033e4fd86ad140100e6000810f022a2414067803907c1045615986c880df01cc0058001019604b419287190cee010408789d311e227844e689e71276165c1d7806f1a4a344c3d2406f927601044e9806b00de15cc17088ca806b03a4039800b0002032c09683250e3201041e48677014614d401a811513a623c44f089cd13ce0eac1988887235e45da01ac0730bc2177c0c581891eea416480f908520da418c1728035002e2d6c3a7411580820f24646828f188d040633b80410002043c03980070316002c08880f109da03e41348fab1f0a3dd417289fb11e627cc4e6893f13de0eac2c8828d0ffa056207cc52f0c51039e039800b00020174065812d064a1c64051806d0bc2177c2ce80d3016202cc35140cb80e62eda051c00100e6002c0978135064a0bca02ec06d00820004005836906d6028c065805d02a603dc07380d3831603ac15380d281ef000400585a1068a04d2073c59d026a1dac32b40e3935626a4356899681a7068406a826909da03f202ec05d00e60d9c264871880bb032c051807306ce1c6433b836b00da178400385df0d46017406980ab05e1034e00080cb008202b6116871c80bb01040008c5d0a42017407580d30e3a0d1c1a7826909da02b408040d3800203ac020916506d601cc003818b001602ac56980d3069e0d2c1a2829504d204d47768ee51dbe3bac7748ee10a6a0b948a440d381d6062c153826909da034c08040cb80820d4443b40a386d201b400080cb02d2054c297810b0476028a065c06d01960dac1b480410002002c059812d0ed6026a065c07306ce1c641b48041000217842ef800b0d4602c42f1812d01370d1432b40858002058c039818b0016038a036c06d0d220214039809b0a5a054c06a8c410c120104000800b01960bcc37c864e819701cc04280cb0e35038e17982a3026a167407840cb808221c204dc073010a1c6c065809b0d99035e0c584d101aa0ddc761409b808a010404d40d580820004005894e819701b434880cb0a62054c03980070bbe4724042871b03120114000818b00160b4c0b180d5227e182c60d836b0c820bcc216855d0269035603986cd0e35032e0368691031221aa05ac0410792034403a8dc2814b0104000800b02ce023a04dc1eb10e204c2042c06d0002002c1928319025a04cc2d18d4e80db010400080730bc2002c38c871706ce0c9418c812d0266168c0a985230a52128c2b4840d0c5e026a020c06d014a001c06b80850312010434980c08083035c06a806d014a021402280410196298c27480b48197038c27480ca81c7035c06a806d014a02140228041016b054c29180b4819701b40528085008a010421b800100e6001c0c5847d08f211fc02d814307662a5c74585b70196471c14b80e881af021406b85a50a46054c22380d70b4a021429180e30862131427e40e3800201b4052800701ae1694042852302a611fc02d847d008a01042f085df031618548e384fd06d61294151812301d1035e03680a5010a011402080b58a0e03aa052c0850a62010400080730bbe002c05285a501c6054c23e847901ee04b405a84e90c820c6406b40b58016010405280e3000203dc097812d010a14c42d2815308f211f4072804500e6298c1288143076603fc07c849b01ce) (q (ReplayFast.packedGroup 6 0x85c91d406f9ffa400435e81c900de01ca03ac6cd19b6053a039c6cd029e336c0e2406f8392005c0378ddb00e31af46758ef90d9a01b41f480311fdd01be0e480170d7a33ac77c802500db000436683cf029e198c2f785fb1fde0e2424e81f680bf1af43bd803880bb006c0f4884f1a021d040408b7080b70f44315404587a20afa021c04500863fba02bc15b0791014e3588fc700a3007c1c04047802607341478088808b1b847fd40438bf64002020cbc718c6185a01cc5fb1fdd00d613c81e48017054c629878c800f00446104001800e19a4000400780021724020807322d900060008039008a010c023800701e2041422a40078086001c01c804103160424085815300161b3c01a85af069a193c1268130806b062c003800b0d9e010c01c810b02a603540238045006a010400085e10bbe01442d8864f0ab2091c02e80b101661a9463184ed00ae033c1bb90fe8017010c01c810b02a60104000800b00a6016c378812e80b7010c01c810b1702054a029c0430072042c0a98035000217842ef80b1028202cc3528053024216bc2d18c6300dd014e020865700a30004039800b01ee16849054047800e010426b8039058a010c000818b00160d2c150810501c2054c2d08135025e017c1c24043808a00e400080430a56054c023816301e20b1439280b300b9011e29580b3230a057402e4043807201440219185230e0a22021c5df0bc200d401c805105a61a740c582a7008a06241b4815d05960b3c023805709da38dc8258043140a420a028c0450bc2128c01c8041000201cc00580510a5e054c06a8163189203c416287250df2195a028c0390bbe01441b5837306f202140a98531060d01460228007008231cc020800100e6062c0b181610941011601c8041000201cc005852502a616a42ce85a7026a20d432b40078072010400080730016001c29281530b52167438e88350269001e01c80410002001c2978153014a014c01f4007807200d42f085df000e0114298815300ba0a646314045808200040058051008a059404a404580a20d1c1a7804480a3001c01c8047008a0b1429f8110808b13b40224047800201cc00583090e62168409a4045806a00045a28045000e00e42f085df008e27cc51d8051016e1a7451686790085014651d85e10bbe1a7c041404780022d14003804122ca00e400581890c52054c06a805d02ce029407e806d016204d402885590d7e02bc35391b4808b01048b28a29147a28344f18a5107721acc03b4007800e017c0ae8039006a010400085e10bbe011407980470cae13b4418869f00b6059c0a9852b00ae3b5202dc041000e057401c85df0016023c1068616808f0104000807306120b6c41a871c808b0104000815f18922bfa003c05f02ba00e4020800100e614c40a9808b02ce1c741a088350c9220c4179812705fa0c543928001007214c40a9855902ce0354020916500d600d40878007168a032436984cb103619dc21a809d017a161409d87970f3620ac8ce8047008a03f406b836f15562852022c04122ca1ddc157804504e9011e02089d3139e10fc4ec404585260a4404f4039800e062401c804500b6011c30580710116045a038c039008e016c020860b05ea194a02fc07301b5011e02d80390082002c02381530a520464038809500bd01c608c800100e620d409387f480bf00e402381530a46016c022872501da001c043805f19ae09a405a80a903a1011e003808700be01041e4805b007201142ef87250342185402382470fee074406889d31196265c0388dad191201d2023c05b0072011439281a101aa001c043805f00820f2400080730316059c38e88350136156413480b501fa011c3b980fa810f016c01c852d02a61824043808b80820004039800b02ce023c38e88350b422d7a043c03900b6182402080730316021c2ed82f2810f016c020834505b9016e01c8001000e002c04381350116028c0a985af00b6017c30480a080b700e4043808b01460004005813502a6059c003860f03d602ac02d40a38002002c09a804100e6001c296805f0c160c24327408b80720114045860b238e09240208652811700040058087026a010401c804500e6022c0a9816302d2059c2d785a91a8e459405086090fee074406889e713ba273403a86dd1c490286020864e8117174401c40878002021c09180390b460c6c0a940878072026c02280410002001c07580871a8e02842d086570c9e182c126860900be00fc04540a1807201142a98152813f062c729408780020104056836b0072026c0758041000e021c2d0834b069e054c134852d0ca6182c055805f052a1232043c36b0072026c0758041010e0d1c045864e81371674050408b8072182c00382690c1202ac02f81d10169021e0208656810726f433d804280db06241908ce6807300d400080730bc2001c2ef81890072020c091806d010e1a740638a5d05820da4074808b04d2396c5cc84ec811716746de408780da000401c80830246149c1fe841d01a6054a036c5df0c2e000401c8083024600d402085e1000e177c0c4806d04aa02ac38e808707fa1a7406382c914b9021e03980eb06c209a472d84ed0b42411a036c0010072020c091806d02820104003818b00160624047805b027a460c11d80e9052a0de4164820b018e0ff41348ee11dba17e413681568107) (ReplayFast.packedGroup 6 0x78467586cd1dfe0f3c0188810810700ac1e8881080e303e4020c0411cca00b4040803901063fac0388fed00aa3f4a04ac0250026027a039c26d012901c6039877b1fd23f4c136807116c63bd2038c0711bae025600986e6810700b40418081014200e4083809501f6015401c40a19cd200e4041802d002e02045b180a11cd6151c02a8ef317ae3d32050c5e7091e0e24913866316b2089406482290cea04c438a842d0c79020e0168081071200e408280fb01062ccc30380a0820b02043bd810520262ccc7ef410581021dec2f38017007204145998b6300e2198c1128ef31baa2e4c012830b1e9a489c3c581310da61c4c550814f0c7e0f3c0e481fb021904161c4877b002e2d8c0388efd1bc2484c01281018f9a2e0c057c413010b1c1c59180ca808300b47d88fb31f7a00e47d78041010a01547df40419f5e02040208fbf05ca2d8c0388eef1ba200940f1809e8083179c1c4806f015e078c0f083e9008102be0578b030eaa2d8c0388eef004a374207ec2e5013f2d5c04ecd1922bd025653f901080fb09b4565402d82020254080802d020a3faa016c101013e0274040802d1cd1010e21b8d1d0f8900b601c802d021617ec7ea8ff30dd60aac20d82011fea3d2403e402d871a00b438480fc805b042c2f38017071a07144498c9903be07ec384866317561c1c08885fb1faa3d4477b8dd91fea00b4021411185d618442408afb07ed042e2fd8ff88203027c04e808100721b847f2810114fe4012080d0091fb218140808f55078a220c6588ddc8203402c7ec81010e6e1e2c3318c530c9d040600b81c71932085c0fd8ae30202327a083ca7f1fb50406209870681fb01d40e08052813f03f404a81010daa027401c844f013e33446698feb201e02b4809409f813a040407e809f020b17ec7f0409f8072113c33986d5020a17ec04f41058bf63fca080c0fd011e025604a900881fb0274040803900ee1b847f291bb200e3f64136900900e2377407e8f55196229aa07ec663172608942f392270f161b4c098814f0e26072431e819b08262a0207dcfeb14fe403a04ecfbd1f6e1b8404e40f98bf63ef207bc15307c6015a079c029170d03b613684af228d013e41c91fe8003000402740eb800207da074c0010345039e00088b681c700043a340e1800230da06dc0010ec5035e0008cae81ab000409240d380024182068c0011afd033e00081508197000454940c98002465a063c0010749030e000916a817f0004900400f8002003a05ec0010bc902de05980b5836e06f404440b3802e44740da91cc815f12a4257807b1f7502b620d81491a66208c13780bf16c20ffc25884b308ce162c2a8409f802e33246628ff514ee0522047c0010bd246f2045c201033d021e01886fe8103022c7e78081011e374c8738086811f022c7e78fad010200e40568fc9011e3f44603808707be004c65e809f1de1023e7e780871f9e0e1c05782d11f9e198c04740b1800a1d6a057c06f011d02b60458fcf010e022c0408fad015e3f0400983df015a3f341368a791e96090c33f40af8002022c7e78039080e023a045c5fd010217d404540ad87be17ac26083a9243209fc1d640ab80021e62054c00106ad028603c900c81371b3491c8aa081031aa47348081013600e42fe8fd100aa3f0204fcc21004a374c3a183e9099e34548f3409b8102026c7de8fcf2012022c01c80171f9e4054054900f013e0282054c017083608047ef82e505562cf403e90131eae14d43b040a180020e348cb867120263f7c1368b411eae480c8aa845d014102960e481fb01471b343018706814316b482d91550612228a04ec5fb1f65026e01c8081013617f47d68fd11f92027404fc001071a465c0298671068e32b403a409b807217f47d68fd11f92026c04ecfcb083608047e082e5055601f47a48fcc8137021c2f38fd11f5a026c7e68fc1023e0b941368663013a097c5d087d716de44d40fd914e813b1aec35b824309f245541848be0813700041c6824a812b17ec7f8408f80f23f2a045c5ff1fed015e02b83ca810302040458ff70bfe3f3a045c0810bfa021e2fd8fc4810701e47ed408180ee02040418fbd1f9e3fac80984af002e3f7c0368b03036e3502041c1a9007201dc040808319c217f47e08fcd00bf201c03681c900bd020601c80811f7a3f3c7f59009002e19cc22781cf201e3d5c01987c0810300e4040808380f2020a042c0791f71020e2fe8fca8103113c0bb407780023de2039c0791fcd014e4518bbb101100e6029803880870b943454039a002010c01c406f8002329a021c5f500863f8a02fc3cf0d99010e7da900100be01bc7ff85fb1fde1af400b804324362b12037d00100de00e400086bd0086123c1c48be920063f5c0398ddb03c20fa48a883c480e701cc3d9912f00ee0a148e24077900a1af2039c201224d01be33b86bd039201bc6ed81c30bf63fbc56b83e9177a213a037c1c90d7a33ac77c92131589017e8008fb51ffa017c0378ddb00721af4038c1e107d21b32037c0431ffe12bc0378ffd2002005c02d8fef15ba198c90d87b510fa449c0fd87070c7e104c37d87670d5e1a02036c4af002e09b453e917880bf3ed47fe9001002e017c6ed86bd03c201c202fd0011ffa17ec7f786bd1f6a400402f9003002e2d8c77c8fd7004a01b403981c10e6e228a039c6bd038e)))) (q (q (ReplayFast.packedGroup 6 0x1edc3ab81b281db4254339844f0f82425a06dc09501b603ec09c8095014200b409380ed07121ccc14f875102961f3455d8118824f386c0e682e30dee052206dc0952112025405080fb2126036c076c0290066389c0e78dc481b702cc04a80a121262d6465e83cf0eaa202c15f84a90536427a050c095005a028406d80ed0bfe00443ad8013024e3652076c5ff012a00b406d80a1002e08d46af8ea281b7028400b80950bfe051a050c0a1012a00b406d80ed026e02d42ff8127027e00a40958e20827f0b8c3a8827b0fbe2d3a09bc0ab01b503b606d85ff016602540538eb081b717fc09b80a1012a00b40598b4901b603b405a90cd217604fc5d180291c2902d6399826d016903b6171854901da17f48768bc9163e133c3aa81bd2281036e2f4866f01b62d2417185fd21d604fc3318d37036e07ec3a641378bfe028404a802d01662d2407d813707122f2465e8607099e0f3c0aa87330efa00a470841559c5200a414f90fe826f386c86c8029033e198c39981fb1a6e436a07dc09501662e8c75840cb84da03ea050c095005a123c065801700263a5c00881370bfe028209bc75b1d25032e2ff80cb0bea3a52065c095016600b40658151026e0e245e48cbd0c0e133c1e78e930a9244846278d91215e00a409f41378a92421c70381370052106c09f909682a302cc5d18e94826f2de45e184a9213201ec09b40cba112424c1c48607179232f406590a2828f3ac42fa8ea4827f15243a8912b0e7e1f3421b841310122c8c38340cb899e0f3c3be40c5802e3a9a059c5ff0166004c00880c50bfa032c3ad8e228197439c75c40c5819602ce2ff80b3027e03142fe8f3721ce0e1c6db8607020e3d1a09fc5ff0166031410f802f0ea21eec3e685fd03ea457409f80f31d72439c6cf40b38bfe051c0598e42829b0a3c8fb81cd0efd02ce06281471c8a0e2405980290066362c0908e3a816702cc13686071c99052e22790f68293435c22790d8828f031410f802f193a2afc8af87bb0bfa04fc0598eac827f063c12e81be8243034c42783e915e2065c8a840c5818a048436190e70bfe3a52090c0171d25032e00b813a818b032c09080c51e4201e479240c58196031209bd09700f2426a065c5ff0195045620c82b88197045404a81210cc6179c0d78d170712036c33382d1043e032c3298871027d032e2f3843701961b3c09b820b1afa1c1a065c6630bce228c06586e3241900761c3801c828719bc3878ca4827f198c0a5822f1a6e04de12483790c8646443664121812a2efa089c639109d02867039087024e4252034c6072175002e2ff80a10226002c00980290152113c03487550bfa3cb40098673080a3d12034c09502260482005c11300d2362c008811301420e34722800b001d01a608980a1012a01a46d681af1b5e19cc054844f101a36ac6d986a10f8104562fe8f248227044c03480a1002e004c33991e901dd044e08a80a1089e0316017874b222e2ce42fe90b080d30254050810f00d1002e3398879111a19cc43c80c509ea002a05cc0c9212d01a61c68069018d028605c80130142044c6d880171e56439c4954113814202e40098095027e36bc0898017002604dc6d5413f8bfe02e40508095002e04fc09390e71e5d04fe7948d5f1e4d028605080b9002604fc0a185d31c65050e2ff80b9014204fc00b81430ba6439c8724145a1ce0fc421d90e28287174c864413f8bfe028405c8013027e382c8739094827f005c1e640a18bfe028209bc0110285049e3ba81270ed9028609f80b90022028409b81438976049c62641378026005c09b8d5f0ba6385a09bc0170d0d02860098017002204dc05580a11d2a09b43de84a90eda174c71141378a92421c10f82e303f2457409b91171a4d04fe05c8013012a050c00b813e82873ac48738d96827f422409ec5d3218104ee2fe8eac827317f486040b98bfe02e2099c5fb2149046630390f8817302e408c8eb3070e439c74c8d9901e609b43038ec8817304640998e45012a439c1ef80b9005234bc6d740b98e9e451405c8e468267046404a80df005e1d3c8a280b9024904c62fe90f682570f7c6974127895219aa05cc0b9112d048e33783d68233025408c8ea71d4a3a8c721802f1641046608c80950246049c7248ebd14ca3b1a093c095024e391c7258adb00ee3932093c389005e1d3c3aa9145104a049c1ce8af5004e3b3c33780bc824f00bc3a887cd16723afa092c5fd1d85048e0918e49005e3a6433387331d91048e04a8125021e049c09586370052048c6c5412b895212bc03d8e4c824f00bc333874f228a0e7417d41259d7a391c01780030e9e447c8a28a7b0cce3b02091c06901a504862fe8f3a82331f9c04a8eb30e9e1d5441291451d620e7457a8eb71d6a01ec2548636822f17fc81a4115993a0b8c5d74111853e4322086c4a90922189a085c5fb211d03e61c5842701f1041e13680f2820b00a46d640fb8e8a0672045d0e901163882050c0a1213103e633185e71a1e032a050d0ed0ba63cd204fc5fd21c9025600480de81031ccc84b4071899601ea00ec01d001d010e172809480831ed43e686948073198c168402d805a39a42fd8e64805b17d4016804100e200e42fd8fea8073020401c80430bf6403c00b841b0f62378c0f08ac519d61f6477f40838446076a021c5fb002e00e402180831bc6) (q (ReplayFast.packedGroup 6 0x35c30a404d80ca115c115889d012201340e1409f826a0e14097409ba07601e481b406d80fe40fa02fc02918410156071802c801f019400740498bf6411201ec5f5007a01fc2fe8049002e01540148c230bfa00a400b8007033e2e0c0fd841308361c1c886405587f2002c6cf4049807a17f4003807f07f2002c0648e1721aa00a4611403d809200f403f8e8f00aa3a4201ec09b07f2002c02480a7007a3a3c03f83890c0e32f41e788071d1900f6052805f00fe0e2478a80791e2201bc789806d04da201c01e809e814b017c03f8389004a1d5441e880b14f6181c746405f80fe0fe400583891c0201e46fe806f00bd026e0248e8280bf38046ff805f1bf90126052807f00922ccc5f180eb14fe026c02180551c9d026e3f18be316b208941fc80f301363b4a075c07f07f2002c6cf80551b41029636a807f00922ccc1fc8389044a2d643038be3014a29fc3f180f31d9e026e07b86630136104c07541078f9a02ba052c07f16660fe400580a481ef005c101404980fe0fe4005804901ee2f8c72180431d5d03de70b80551c31012607b804900e62f8c72140f787f2002c6c940f39c9639343bd8e50813710b4383407f8dc239dc03f809b0bfa1b84765409b8dc23a2203fc5f5013603cc370807f0dc201cc0218ec90ef63b32079c6e101e629fc75340f38dc23b1a04dc3f900161b846cc400b8016006e1c48019017e0064370874307d2213c09085a5183e173c04d400b8016006c016409b8a4a1472005d0e70016026c8528bf7174d026e005809b01e617f400d904081e7026c0058bf701e5026e04d80f7002e0b8c09f80fb837a06ec5e740f78016026c09e8ba31e51026e04d80f701f6005c10240fb801603ec5fb907281f7002c04d838917ee41d43a18607099e41dc91786b7074503de0058bf720b903ce00d901a81371b840058bf720e21b84098400ba1ce2e8c00d86e10016026c07986e917ee357c370902720aa3c7c00b80f681e7026c0058bf71abe1b84079901d1e0a174c82240f7805e044a079c6e101e603dc2b58f0e81ef0b9c2a680170dc2213c21b840122562084017912f113632cc83e40f38dc241fc2fe910881372fdc6af86e1079a417a005cd5f0dc2002c5fb865a80170fa4079878b0dc20e240058bf70c0e41f404d807920f103ce37083c50e86133c42784371abe03cc087865b0016005c7b7907d059a1a6c82a40f3812e417c003902c81df330474540ed8a9a16fc5d840e981d237ca075c63d0646082a074ca7f1c69036e2b182a881af464430940d395b23a92064c01301dd02ee05d8e92815b02b474140c7818e005c00a8de8818f40840098e04814f299c05340c58816390a05dc0151b2102de6d080151d5d02d62fe80b38166367a056c015015902ce00a8eac815b078c6c740a79516405a040c2790969017620d8ed080af17f474f404b886e2d3200dc38900360174007404184020102023c5ef01d500ce8eb8234800f0634003401d886e10f2000d17d00010046031801c800f00440598007006617fc1c685651caa015c5c7851f008e45840718d95002600a40a6804a80af02fc05d80d680670254059800700222e3c72a851f01c6130c8b08033008e043c2ff848f0daa421c84c8d291a5602b422790968067011c1de80470bfe386c86d826d0065011e27a80f68067011c019404b820e3e52019c5fd21b9001e059801100c603a40038017046a001c00b80b30022018c06981a4800f00cc02b80b5000e17fc0838ea300930e243038eaa800f02540628007014e03cc0cf826d010215da003c1cd00520044059806b016e067c00187550bfe09b40fe82010eca1f8c0638389160602fc5c184ab095a001c20a83910a82012c024817d199a32043338c86818f3adc0458b1c818b3af42ff81cd1d620e2403686071d8102d66c985ff016e09b46ca80a580ee367202bce9300663a6402b85ff0052000c3aa911f107a3a541c48607014329ec74e400182be000202bc5fd1c1900ce2ff80b3002200cc03180d31d4500ce05080570166004403180c701a602542ff8033163a3ad420d80a4806717fc00880b300321a1403180d3016a395c0198b4104da022c75b40b580c6034c0af80690f7102862ff815080d347d4331853309f9015e2ff80fa802301a405080110ce647a405980a100d2004400b85ff046a3a8c1f4805680230044062875b014f17fc759406980d217ac37685ff012a00b405980a100d2032405a80db0052029c70e40db81b61d443aa87cd104a2aec13d8ab7042e07ec38880a721c1036e0539094816b439c84a80b50289032605390d680d317fc03440a58866083c4c1408b8cc6022a04fc75510164464052911c811701ec38784a9100618f2034c0690dc201a40768095005a036c050808b1c2600a4088908a811702cc1c480a1012a00b4303808b005232f41e78755033e48f459d81fb08261c1c763408b9c1602d471840818bfa049a034c0ed012a00b406d809f071a020484380b500d10206339838d0dda181c064811900521f3c040808a8233381c05a8e20813f028404f40ed81662e8c07680db014242dc339838d019242e403c90bc81db02cc06d80ed17460462093c38900de441208cc095005a028404f86730bfa113c58e8ab70eae101487540ed81662e8c06d80a101da4254339844f163a046420290968233) (ReplayFast.packedGroup 6 0x69c0488c4b00c50246449828503c22f9403a8eb480c7024413687ab1d46018c73240919fea0236033838b1a990226025808d012202240398eb6811337640338088812301346ca80250e663ada046d13101f2214c0698eb680ff0b8c03f80cb21d102260268e21014e383a03fc7dd1576388490987cc80d7109c3c1406380ce0372025c04b001238f402ac03d1c8d012e37085f50012002c025807f009201b47138119004a01543bd8d6721e50156370807f0016389c02a806c809717d4004800b0096018c3bd806b1cea00940198e711706020e20d8e7880d737ac6f78df100f203a2031c0090016018c01980251ce21d540818b0280c7002c6c6404b8bea002403b800b009601cc01e8ec0809700f4025405b895e319a02ac07321e9014e2098d0e809b005c0098e0e80971b847088e27166638a200cc01901fe07741ec80c0803b003400e8ceb039208ac370804d00a6408c339804b071a015484380970171015600e80a90019014e006804b003a01346b68673045633ac0e480c30bf6423c04b844f216101361158b8b001a00743768bab050a013402583f90dc203ac01680530136187430d404d84562e2c026405397ca009a026c00d003a1bb467581c917560a1402583f901d600b4029804d011209b45f287e280a7003437685eb006501361be85fb0ea200ac6f9401d803a0034370804d204608ac5d58ceb00a62e2c0e490971c0e0804009874d01d61baa026c04b07f200741158bab19d6014c5c581c9009a01540168d510d860ba41f7874c80ab2eac1158053009a03d4041804b003a00341c6806301220bdc04f871d0a6a10dc20085fb104601aa026cd6d003b01345d582850456007400686e100a603cc375812a809b012c5d58285045600741fc805301e600b45f2835c803b013402583f9001a1b845d5828501e600b417182650fbe1f6c41180550bf6007202ad04d01da412200ed03d0a9a0072025c00d0096113c025804d8456014c5d5404b801a1b84026804b009a2eac142822b001a1b8476185fb0246015400686e10246038c016404b8266424a006cbe30019012685f807f21150046100862c801b016c00680f721290036026805b011a435c0248ceb03922eac142804b21ca00440ea90b721c2005c0069163011102360248ceb03922eac142805b009a0234049800d002e2f142fd9104812f005c1008c7108362fb40cc4093812608042fd91028127005c67581c90e9a0b8c079802c811b3af4088801197560a141158011005a0b8c1be8bf1104607ec38885768093016c024903480b7013402580c9025a08ac09e800d00b6424c84c808d210e044c016839d106e207c892875e811b424c1158011011a00b202dc00d0096024c115805b022600b44048b8b086e031c04b83c11551016e84490a52146016c09c4093802200b41158133011b17c445188090cc6069c07384370c7e1b0c3af81fb1869004600880ea801b08ac07a8ceb1756012c33780e101260034048808d04aa035c14e413d819235b4811412d819201340258e97025a425c0ea909a825b3a5c09681d51d3d04e65c58e08826f1d44020412d8bf642c2064c04d019204b409b802d04562eac1428eb1224a22c209bc04b025a044e5d5822b01ea33ac0318091022504b6064804d01e600b45d582851ce60b8c095c85317e1048e8198be521b1034e1368caa819301340698123019200b2091c063009604ac1158bab19d6024407a8113811a095404f80d79146198c2f38b8b0dca18fc636863c81a7044c02680d3005a2eac142822b05c609943ef811f17164752049c1230bde1c3c138809281a704ac089804d0096024411580f500c62eac675808d04aa061c09681c9050a035c0088cf701a63484044879104da17ec87f412b82260134079802d019203cc0168bab050a2f942fd90fa823f004c09b4119802e004c7084113809a046408940918456024208ccbab050a08ac4048b8b086e038c01688b103ad044e025804d1cea39f40ea8e78814f09b43d580dc8123057c8d3406b808242c2025c06b009a03cc0168bab1d9a0a141748ebd1d321534132837d0fb6208c88b8899009610f2035cbe301e601342b8822b1756047c0168285014e024467f86eb172a3aec0358e9481230464053804d17560a140898017024217ec0488e9e824317ec7614113809a03cc016812b1aa1029e02680f317560a1461880a7207a007481940a7809a03cc5d58285005a044c01680a702422b9c3ef4121a38a04848144113822640aa09bc02b0ea104be2fd8eac82332f8c09780f3023201342b8804d005a152c5d582850456047c1748b9500d604c474a406b85d2152c03581af06fa2b345f8879310760ce40ff81fd0236317c110857f0f3904c62fd8e9e825f03cc026802d0e7a04ae76280c91d75049e2fd910082332f8c0798119009a30c45d5802d050a029c00e8e7d02432e5c26e84370bb9007600e9022814f029c8194119a05640f47df903100423604089d0431ac63282088c5fb219101b60369026821f0b9455940f78bf642aa06bc22b01ad03ce56a80eb8456038e071815f01ad038e0e388a70692035e031871d011a1b440e1401d85ca47143ef87db1046445c44c801d08010326573837c814f4094821904109ba48ba052c5fb21ed02462a391c501fa48443ef83bf112901360268d8080cb))) (q (ReplayFast.packedGroup 6 0xbc02585ff0056421c84890892116002c2a38e050176017a015c5ff005600bc00f804b1d463a9c757806d1cc63434024402b80963aac017804b1d4a3a9c757802b1c8500be2f686ed005d01ce262913c805f00bc02b406d871202fa031c6cd2322053a017c02f0f91017600a8d98804f106c013402f81be01b4031804307121b5400f804b005e02fc02e861d0be6199c05a8073005217f471b91111bc501ce2fe807480bb018c06f8043009601cc02e802900f206ec0de8c2e80f3377c0ea8de280bb2e0c2fe805c80e7005405981d51b3500be06f806300da010c1c4804b016a01cc03c85fd005d01e630e86d50bfa01bc03aced50eaa21fc405883d095e026460883a1092e16242868c8b022901ce02180b50bfa00bc6098755101620f45c18a7b08363b3a009cb1f1a2215243ca87e1002501b6025813a80c7037c2fe80091d85014e15e81e9042500be01780291b6d0066010805300321cac22f881a80b3081c094405580a6006201bc02f006d0066010801880a710a41f5876880570b942a386df0f9600aa026c1e907e2189201bc0370209012e2fa80de80932d445e4404783724712022c38f01dd00f6370806c803b063401e4011803a0042021c3f9001501060f38080801b003400840138952004a018cb29002239b2015c21f15c500662ab83ed02a5004e171811b0356098a008c019002217ec73e4011802200640098017025d00460318011008200ac00c80130062042c0f08b8b0bce198c36683cf00a648f2020c0410056004c0088019008600c43ec87550f9a202c0f08b8b1646028a021c0310fb21ed43ef87e9008610e42fd90d3238644ac07e84130a6a01cc86a40438bf64302020c041002200ac00c838b006201340f086630d9a053c1e7849d008d0106008838b00560064009808d0fb21f7c02084cd15590106037804c8057010c0208019002600ac02280310fb21ed43ef87e90fc61bb40248439225614d415480fd2215012607e90fc808b011402a803101fa434401386ec80830104021c013002200640218e9b008b00c46b34043a11a08043ec87cd15a207d2020c019002600ac02180a500621f643aa88250bf60474020841b2205010602090c4808700c43aa88250092010c21c879f0239010e6b38ebe80570044046801900261f643da87cd0bf600ac1be8ac11ccd00ae1be8fea8027069c008c013003204c4031804300320044015843900623d24895402b8086004401580190062036c3ec87df011e012a008c019008600440228059006217ec07e9108808b0064021801100b210e401886770eaa1f648e1912b1016104c29a8073015601047178d711ade43141e88415008a48a4043405980b200c43aa85fb087244ac2a391c308261e7c56790d480b300c421c91c3082644ac29a805900e734c43c882d71051016601880ab0872470c3aa879f009317ec3ec8041219d004600c8043005601cc00880310fb201643ef85fb0092442202ccbb31d79012e0248126802300443ec87df006201242fd8ed880231f643ef80310eaa202c41e866f002217bc387807b0952125c6b085351a621a5c16b826304ce1a7c294804b21820114715404b80ce124a008c7d90f9a1ed401887550022012c75f40118cde219c33b85670f06104c02c87e3040200445f78c9480e7006401587d900e6048403385b280e71ed43e6804b06b9018e00c85fb1c9d010e00c806300e6010c6c54063803201f403140738bf63d1a031c0190bf63b5202ac031026d012e1008694805700ac0988018805700ac009c01900264702015c01900aa00ac2fd8efe8057015400c8b3f0056012a02cc38b0179015600c80550bf639a202ac0190fb20df2025c5fb1b6d010e08f87ac8033010c73980431cde1b840218019001201b432a8e748033010c00c8e7e80930b9404e91c48087012474a80491c8a012c087804b0092010c6ca404b8092006475d40498092390400480490dc2006474c8063004a3a8400586c318463a5a024c04900120152024c019001201240218009007a002c6cb4049807a3b1200cc0191cde006474a80770032012c1fc800b00923c8c6d480130bea3c6453f8f210dc23c7c25783892436041c1cc404980960fe4370801900e601640248a7f21520e241fc800b0dc2382c01280130ea2040202cc6e105a2016433190a880e7012c00c85f507f2002c0638073004a1d5441e880b01423a4a039c3f900c7002c6c8405980f23a7a025c6e10032012c004909e809700640048f1d0012002c70480250096428400990a3214a198c5ac85f5166242242708f7d0f16054a025c009009617d4844404b801638240098d668033012c00c8e72809b078403a88928033012c722804d009600647598eb1089e01fa00cc04d0096016462580630cde3ac475185e900e63ad403d870f095202246ca889317162acc1428a4f02860b5c3868d3104ce14d45bc82a50826006438340898bd20094045407f9d6a01ce03c8eb880c7312c75b8ea304da12bc6558201163a009c0398d9511261eac142887f0d061c3202cc0ab00963adc0d380731b2901360258e45009639cc5d980630096022402681e111262e2c1a38eb306f62e3402c810901ca0a92026c04d00fe113c759407f90a601fc0488eb7004a09b488c40919c3a1c2c6ec408980c6012c2f580cf1d65018e5d9804b0112) (q (ReplayFast.packedGroup 5 0xfc81780071d5d006e0088021003617d43ea4011805a0144008402d8dc21f52011c0471d21006e1c0800c80330024743400587f2002c6c74001800a0004011801a8003008c002802d000a00040118e80800b003c0038095000a00f42f386ed022d0016003800f012a000c2fe8005001637ca002c0070009000e0018019000e003c3364003802a00a43aa883d0006447c003800f13aa17f4003800f00ee29ec825401b805e000601c8009007200d400c801b071201bc74686e11d0e007401b8e89071200ec00080be807702b471f805b1b1d00de2f38039006a006400d80ad071237dc80b801f008201b40248e3f006e00948e980590eaa1f3443888250076021201ac6e1006a003201cce85004700d40084019809a012c01180110156006401c90508033012c0268019004600440358e87003a3a12026c0ab000e008c02585fd007240ea025c5ff00460044017c5fb1d1d006601180190061008e06680230be2010402a855f009200dc02c8169026a02c4007802f0be2008c020804900aa157c01b805902d2483c71f872f070e01c42e386d3009a01ac743841f10e2228c0348aa1086e0d1c1e780f109a23a141e1880f222e207c057811c80930bb41778058807f012402b40378e26082413e8141064d00d61db81d90cde053c5fc8062805f07646138387242e01840a78bf90d124642016c5fb20b100ae007802c800b003c4ea4001800a1b8422e8cbd1792000401f8c248003057c1c48cbd08ba0002007c5ed005e003c00f81e9174a00d40158037001e00ac0314037857a07a4108825300c900be00786e1009617f42ff90bd0bfe17f400786e12136003c01785ff0dc2017c2ff85fd0dc20124878402b80561a640398321236d00ae1c6801f05520354039400f801e00ac2ff80091d65003e015800f001217fc0258ea2801f00ac00780090bfe3a542ff80d91cae007c0688052801f00ac01b8009003e1a640fd85ff0bfa0e2c02f8abf001e3cda01bc5ff005600dc0048e94806f00ac017801f009617fc06885ed009e002401b404f80120344027805d04ce06b40fd8c9500bf00546ca404f85ca1bac033804e80bb098c3ef87db222e45740628750809f43bc05b86ee808f1d3c3a582e5182900ae0158281009636242fe80471d3e02cc02440478bfa00bc76c402b8bda011c74e85ff008e00ac74c802f009612bc74b8ea11d2a002c05d8d910052013a023c02b0bfe011c764802f1d823b5c75b8547001631446ce4047805617fc01780471d663b34005805d00930b9407d82e516ae06e48af4047805e049425780470bfa3b62023c2e50a8e47fc36f883d0f961f840238ae28057) (ReplayFast.packedGroup 3 0x440008051001900063ea8001005a002c007802100360014018803d179232f40198e751b1a133c1e7803f00521de491e8e7f0056000c04140058042000400b80070bfa00fc76c400180021f547408009003a3a1a000c7d500323a043ea80211cda00bc0098001003e0e240028a9917060e6401284af0e0a3a3455c8b1f05c60a043ca810c8027005400240018faa010c736801f0042004c022806d1b1e3a040138001004638fa009c7d5004239b4017801f1d02009c0098e5e805f00447444023804a008a016c0090fa9008600d8e8300361f5401080091d4900863ea83f9001617f4007801b0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39874 : (runProg 6 (evenMask 217) (s39874,get4 s39874 0) p39874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h110 h116 h117 h119 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s39874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7466 u123 123),(R u1 Z3 1)⟩,⟨(R u21 Z1102 21),Z4550,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5834,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2666 116),(R Z6816 u123 123),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z330,Z3852,(R Z7625 u123 123),Z330⟩,⟨(R u74 Z1353 74),Z4926,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2067 112),(R (R Z6083 u6 6) u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z6960 u6 6) u70 70) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4102,(R Z7817 u123 123),(R u74 Z594 74)⟩,⟨(R u32 Z1521 32),Z5197,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2238 u123 123),Z6410,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3175,Z7081,Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4334,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5501,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),Z6686,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R Z7348 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3666,(R Z7512 u89 89),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1173 u55 55),Z4626,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1950 u6 6),Z5934,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2749,Z6853,Z2749,Z2749⟩⟩,⟨⟨(R Z379 u6 6),Z3873,(R Z7707 u89 89),(R Z379 u6 6)⟩,⟨(R Z1407 u89 89),Z5058,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2131 u73 73),Z6132,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2995,(R (R (R Z6991 u6 6) u70 70) u89 89),Z2995,Z2995⟩⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,⟨(R u96 Z1559 96),Z5260,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),(R Z6442 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3223,(R Z7123 u89 89),Z3223,Z3223⟩⟩,⟨⟨Z921,Z4394,Z921,Z921⟩,⟨(R (R Z1737 u33 33) u50 50),Z5587,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z6730 u6 6) u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,Z7376,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3710,(R Z7544 u123 123),Z158⟩,⟨(R u32 Z1218 32),Z4692,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z6000,Z2004,Z2004⟩,⟨(R Z2783 u117 117),(R (R (R Z6890 u6 6) u70 70) u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3982,(R Z7746 u123 123),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5097,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,Z6298,Z2170,Z2170⟩,⟨Z3055,(R (R Z7013 u6 6) u70 70),Z3055,Z3055⟩⟩,⟨⟨(R u74 Z703 74),Z4214,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1600 96),Z5306,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2306,Z6542,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7156 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z967,Z4454,Z967,Z967⟩,⟨(R u51 Z1785 51),Z5679,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2466 48),(R Z6768 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3514,(R Z7412 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3810,Z7594,(R Z192 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4773,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2025,(R (R Z6046 u6 6) u70 70),Z2025,Z2025⟩,⟨(R Z2866 u52 52),(R (R (R Z6935 u6 6) u70 70) u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z544,Z4046,Z7777,Z544⟩,⟨(R u21 Z1480 21),Z5147,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2205,Z6362,Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7057 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z762,Z4270,Z762,Z762⟩,⟨(R u32 Z1636 32),Z5457,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,(R Z6596 u123 123),Z2338,Z2338⟩,⟨Z3339,Z7313,Z3339,Z3339⟩⟩,⟨⟨(R u116 Z1025 116),Z4502,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1848,Z5742,Z1848,Z1848⟩,⟨(R u113 Z2519 113),Z6790,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3561,Z7444,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7472 u123 123),(R u65 Z23 65)⟩,⟨Z1139,Z4570,Z1139,Z1139⟩,⟨Z1912,Z5852,Z1912,Z1912⟩,⟨(R u116 Z2671 116),(R Z6831 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z340,Z3859,(R Z7689 u89 89),Z340⟩,⟨Z1368,Z4957,Z1368,Z1368⟩,⟨(R u112 Z2074 112),(R (R Z6092 u6 6) u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2976,(R (R Z6964 u6 6) u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u74 Z605 74),Z4122,(R Z7832 u123 123),(R u74 Z605 74)⟩,⟨(R u32 Z1531 32),Z5217,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z6414,Z2242,Z2242⟩,⟨Z3181,(R Z7096 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4346,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),(R Z6712 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,Z7354,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R (R Z7520 u89 89) u123 123),(R u1 Z91 1)⟩,⟨(R u119 Z1192 119),Z4642,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1962,(R (R Z5954 u6 6) u70 70),Z1962,Z1962⟩,⟨(R (R Z2756 u50 50) u53 53),Z6860,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z401 u70 70),Z3877,(R Z7713 u89 89),(R Z401 u70 70)⟩,⟨(R Z1411 u123 123),Z5063,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨(R u51 Z3004 51),(R (R Z6996 u6 6) u70 70),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z659,Z4170,Z659,Z659⟩,⟨Z1572,Z5264,Z1572,Z1572⟩,⟨(R u112 Z2280 112),(R Z6497 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3236 u55 55),Z7129,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z932,Z4410,Z932,Z932⟩,⟨Z1756,Z5613,Z1756,Z1756⟩,⟨(R u112 Z2434 112),(R Z6737 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,(R Z7395 u123 123),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z164,Z3719,(R Z7559 u123 123),Z164⟩,⟨(R u96 Z1232 96),Z4710,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,Z6018,Z2010,Z2010⟩,⟨(R u119 Z2822 119),(R (R Z6894 u6 6) u70 70),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3998,(R Z7752 u123 123),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5122,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2178 74),Z6315,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3078 u52 52),(R (R Z7019 u6 6) u70 70),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z736,Z4228,Z736,Z736⟩,⟨(R u96 Z1604 96),Z5368,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2313,(R Z6561 u123 123),Z2313,Z2313⟩,⟨Z3319,(R Z7172 u123 123),Z3319,Z3319⟩⟩,⟨⟨Z989,Z4464,Z989,Z989⟩,⟨(R (R Z1814 u67 67) u115 115),Z5700,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z6774,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3521,Z7416,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3823,Z7598,(R (R Z244 u70 70) u85 85)⟩,⟨Z1309,Z4802,Z1309,Z1309⟩,⟨(R u48 Z2038 48),(R (R (R Z6058 u6 6) u70 70) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R (R (R Z6944 u6 6) u70 70) u123 123),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4064,Z7788,(R (R Z559 u67 67) u73 73)⟩,⟨(R u21 Z1486 21),Z5163,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2211,Z6372,Z2211,Z2211⟩,⟨Z3141,Z7061,Z3141,Z3141⟩⟩,⟨⟨Z766,Z4290,Z766,Z766⟩,⟨(R u96 Z1644 96),Z5461,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2342 u110 110),Z6612,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,Z7322,Z3359,Z3359⟩⟩,⟨⟨(R u116 Z1031 116),Z4512,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1854 116),Z5746,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6795 u89 89),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3572,Z7450,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z7482,Z35⟩,⟨(R (R Z1145 u70 70) u85 85),Z4590,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z1923 u117 117),Z5865,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6840,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3863,(R Z7696 u89 89),(R Z349 u67 67)⟩,⟨Z1375,Z4996,Z1375,Z1375⟩,⟨Z2084,(R (R Z6098 u6 6) u70 70),Z2084,Z2084⟩,⟨Z2984,(R (R Z6970 u6 6) u70 70),Z2984,Z2984⟩⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5236,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z6421,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3191,Z7102,Z3191,Z3191⟩⟩,⟨⟨Z895,Z4362,Z895,Z895⟩,⟨Z1723,Z5529,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R (R (R Z6720 u6 6) u70 70) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,Z7363,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,Z7530,(R u1 Z101 1)⟩,⟨Z1201,Z4662,Z1201,Z1201⟩,⟨(R (R Z1974 u70 70) u110 110),Z5974,(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨Z2775,Z6866,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z497 74),Z3881,(R (R Z7725 u89 89) u123 123),(R u74 Z497 74)⟩,⟨(R u32 Z1419 32),Z5068,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2150,Z6166,Z2150,Z2150⟩,⟨(R u51 Z3008 51),(R (R Z7001 u6 6) u70 70),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z667 u73 73),Z4190,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1576 32),Z5272,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),(R Z6516 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3260 u123 123),Z7138,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z941,Z4430,Z941,Z941⟩,⟨Z1761,Z5652,Z1761,Z1761⟩,⟨Z2453,Z6741,Z2453,Z2453⟩,⟨Z3491,Z7401,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z184,Z3756,(R Z7579 u89 89),Z184⟩,⟨(R u96 Z1241 96),Z4722,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z6026,Z2016,Z2016⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z6900 u6 6) u70 70),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z519,Z4014,Z7762,Z519⟩,⟨(R u96 Z1457 96),Z5138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2191,(R Z6341 u123 123),Z2191,Z2191⟩,⟨(R u116 Z3098 116),(R (R (R Z7029 u6 6) u70 70) u123 123),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z740,Z4238,Z740,Z740⟩,⟨(R u96 Z1608 96),Z5432,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2318,Z6572,Z2318,Z2318⟩,⟨Z3325,Z7298,Z3325,Z3325⟩⟩,⟨⟨(R Z1014 u52 52),Z4478,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1822,Z5705,Z1822,Z1822⟩,⟨(R u112 Z2482 112),Z6779,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3536,Z7422,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z310,Z3829,Z7605,Z310⟩,⟨Z1325,Z4854,Z1325,Z1325⟩,⟨(R u48 Z2045 48),(R (R Z6064 u6 6) u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R (R Z6949 u6 6) u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4074,(R Z7796 u123 123),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5176,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2219,Z6392,Z2219,Z2219⟩,⟨(R Z3152 u117 117),Z7069,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z773,Z4306,Z773,Z773⟩,⟨(R u96 Z1648 96),Z5479,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2346 u110 110),Z6635,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3393,Z7327,Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1044 21),Z4526,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 Z1860 116),Z5788,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2554 113),Z6801,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,Z7454,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3658,Z7492,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1149 21),Z4606,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1929,Z5872,Z1929,Z1929⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6847,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z359,Z3869,(R Z7702 u89 89),Z359⟩,⟨Z1383,Z5053,Z1383,Z1383⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6112,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2990,(R (R (R Z6985 u6 6) u70 70) u89 89),Z2990,Z2990⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4144,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5252,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6437,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3207 u110 110),(R Z7118 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4378,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5541,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z6724 u6 6) u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7369,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z7536,Z141⟩,⟨(R u32 Z1210 32),Z4678,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1990,Z5992,Z1990,Z1990⟩,⟨Z2779,(R Z6883 u123 123),Z2779,Z2779⟩⟩,⟨⟨(R u74 Z502 74),Z3885,Z7736,(R u74 Z502 74)⟩,⟨(R u32 Z1426 32),Z5072,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2162 u10 10),(R Z6285 u123 123),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3018,(R (R (R Z7007 u6 6) u70 70) u123 123),Z3018,Z3018⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4202,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1580 32),Z5293,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,(R Z6532 u89 89),Z2302,Z2302⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7145,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u51 Z954 51),Z4442,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1770,Z5663,Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z6747,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,Z7406,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3761,(R (R Z7586 u89 89) u123 123),(R Z188 u67 67)⟩,⟨(R u96 Z1247 96),Z4745,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2020 119),(R (R Z6039 u6 6) u70 70),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,(R (R Z6927 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R Z533 u9 9),Z4030,Z7771,(R Z533 u9 9)⟩,⟨(R u21 Z1471 21),Z5143,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2200,Z6347,Z2200,Z2200⟩,⟨Z3109,(R (R (R Z7036 u6 6) u70 70) u123 123),Z3109,Z3109⟩⟩,⟨⟨Z747,Z4254,Z747,Z747⟩,⟨(R u32 Z1629 32),Z5452,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2334,Z6576,Z2334,Z2334⟩,⟨Z3331,Z7306,Z3331,Z3331⟩⟩,⟨⟨(R u116 Z1019 116),Z4490,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1839 u52 52),Z5720,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6784,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3555,(R Z7437 u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z321 u5 5),Z3842,Z7613,(R Z321 u5 5)⟩,⟨(R u74 Z1347 74),Z4904,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2058 112),(R (R Z6072 u6 6) u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R (R Z6954 u6 6) u70 70),Z2958,Z2958⟩⟩,⟨⟨(R Z588 u10 10),Z4086,Z7809,(R Z588 u10 10)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5185,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2230,Z6400,Z2230,Z2230⟩,⟨(R Z3157 u117 117),Z7074,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4320,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5494,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),Z6650,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3399,(R Z7343 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4538,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1871,Z5812,Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z6809,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3617,Z7460,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3633,Z7467,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1104 21),Z4554,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1899,Z5837,Z1899,Z1899⟩,⟨(R u116 Z2667 116),Z6817,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z334,Z3854,(R Z7630 u123 123),Z334⟩,⟨(R Z1355 u89 89),Z4931,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2070 112),(R (R Z6084 u6 6) u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6961 u6 6) u70 70),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z595 74),Z4106,(R Z7825 u123 123),(R u74 Z595 74)⟩,⟨(R u32 Z1522 32),Z5203,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2239 u123 123),Z6411,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3176,Z7082,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4336,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5503,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),Z6688,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R Z7350 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R Z7513 u89 89),(R u65 Z71 65)⟩,⟨Z1180,Z4630,Z1180,Z1180⟩,⟨Z1951,Z5943,Z1951,Z1951⟩,⟨Z2750,(R Z6854 u123 123),Z2750,Z2750⟩⟩,⟨⟨Z386,Z3874,(R Z7709 u89 89),Z386⟩,⟨(R (R Z1408 u89 89) u123 123),Z5059,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2133 u73 73),Z6134,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2996,(R (R Z6992 u6 6) u70 70),Z2996,Z2996⟩⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,⟨(R u96 Z1560 96),Z5261,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),(R Z6444 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3233 u55 55),(R Z7125 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z927,Z4398,Z927,Z927⟩,⟨Z1749,Z5592,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z6732,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R Z7381 u123 123),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3712,Z7545,Z159⟩,⟨(R u32 Z1219 32),Z4694,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),Z6002,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2784 u117 117),(R (R Z6891 u6 6) u70 70),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3986,Z7747,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2171 74),(R Z6308 u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3056,(R (R (R Z7014 u6 6) u70 70) u123 123),Z3056,Z3056⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4218,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u96 Z1601 96),Z5309,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2310,Z6544,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7157,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4456,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1787 u33 33),Z5692,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2468 48),Z6770,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3515,Z7413,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3813,(R Z7595 u123 123),(R u65 Z231 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4778,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2030,(R (R Z6048 u6 6) u70 70),Z2030,Z2030⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R Z6936 u6 6) u70 70),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z545,Z4054,Z7779,Z545⟩,⟨(R u21 Z1483 21),Z5152,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2206,Z6364,Z2206,Z2206⟩,⟨Z3132,Z7058,Z3132,Z3132⟩⟩,⟨⟨Z763,Z4274,Z763,Z763⟩,⟨(R u32 Z1638 32),Z5458,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2339,Z6600,Z2339,Z2339⟩,⟨Z3341,(R Z7318 u123 123),Z3341,Z3341⟩⟩,⟨⟨(R u116 Z1028 116),Z4506,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1850 116),Z5743,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2520 113),(R Z6791 u123 123),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3563,Z7445,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z7473,(R u65 Z29 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4578,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R Z1918 u117 117),Z5859,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 Z2672 116),(R Z6832 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z346,Z3860,(R Z7690 u89 89),Z346⟩,⟨Z1369,Z4963,Z1369,Z1369⟩,⟨(R u112 Z2076 112),(R (R (R Z6093 u6 6) u70 70) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,(R (R Z6966 u6 6) u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u74 Z606 74),Z4124,Z7847,(R u74 Z606 74)⟩,⟨(R u32 Z1532 32),Z5224,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6415,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3182,Z7097,Z3182,Z3182⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5507,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z6713 u6 6) u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,Z7355,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7521 u89 89),(R u1 Z92 1)⟩,⟨(R u119 Z1193 119),Z4646,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1971 u110 110),(R (R Z5956 u6 6) u70 70),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6861 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z403 u70 70),Z3878,(R (R Z7716 u89 89) u123 123),(R Z403 u70 70)⟩,⟨(R (R Z1412 u89 89) u123 123),Z5064,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2138,Z6160,Z2138,Z2138⟩,⟨Z3005,(R (R Z6998 u6 6) u70 70),Z3005,Z3005⟩⟩,⟨⟨Z660,Z4172,Z660,Z660⟩,⟨(R u32 Z1573 32),Z5265,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),(R Z6499 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3251 119),Z7130,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z933,Z4418,Z933,Z933⟩,⟨Z1758,Z5632,Z1758,Z1758⟩,⟨(R u112 Z2435 112),Z6738,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,(R Z7397 u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z165,Z3733,(R Z7564 u123 123),Z165⟩,⟨(R u96 Z1235 96),Z4714,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2013 119),Z6020,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2823 119),(R (R Z6896 u6 6) u70 70),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z512,Z4002,Z7753,Z512⟩,⟨(R u96 Z1451 96),Z5127,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2182 74),Z6316,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u116 Z3092 116),(R (R (R Z7020 u6 6) u70 70) u123 123),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z737,Z4230,Z737,Z737⟩,⟨(R u96 Z1605 96),Z5414,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2314,(R Z6564 u123 123),Z2314,Z2314⟩,⟨Z3321,Z7294,Z3321,Z3321⟩⟩,⟨⟨Z990,Z4466,Z990,Z990⟩,⟨(R (R Z1815 u67 67) u115 115),Z5701,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),Z6776,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,Z7418,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z300,Z3826,Z7602,Z300⟩,⟨Z1312,Z4810,Z1312,Z1312⟩,⟨(R u48 Z2039 48),(R (R (R Z6059 u6 6) u70 70) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R (R Z6945 u6 6) u70 70),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4066,(R Z7789 u123 123),(R (R Z560 u67 67) u73 73)⟩,⟨Z1489,Z5166,Z1489,Z1489⟩,⟨Z2212,Z6376,Z2212,Z2212⟩,⟨Z3143,(R Z7066 u123 123),Z3143,Z3143⟩⟩,⟨⟨Z768,Z4294,Z768,Z768⟩,⟨(R u96 Z1645 96),Z5462,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2343 u110 110),(R Z6624 u123 123),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩,⟨⟨(R u116 Z1034 116),Z4514,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1856 116),Z5749,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6796,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3575,(R Z7451 u123 123),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3653,(R Z7486 u123 123),(R u1 Z38 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4594,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6841,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3864,(R Z7697 u89 89),(R Z351 u67 67)⟩,⟨Z1376,Z5001,Z1376,Z1376⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6100 u6 6) u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2985,(R (R (R Z6982 u6 6) u70 70) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5241,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z6422,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3193,Z7104,Z3193,Z3193⟩⟩,⟨⟨Z897,Z4366,Z897,Z897⟩,⟨Z1725,Z5533,Z1725,Z1725⟩,⟨(R u48 Z2407 48),(R (R Z6721 u6 6) u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z7365,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,Z7531,(R u1 Z102 1)⟩,⟨(R u32 Z1203 32),Z4666,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1975 u70 70) u110 110),Z5976,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨Z2776,(R Z6867 u123 123),Z2776,Z2776⟩⟩,⟨⟨(R u74 Z498 74),Z3882,(R (R Z7730 u89 89) u123 123),(R u74 Z498 74)⟩,⟨(R u32 Z1420 32),Z5069,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,Z6240,Z2153,Z2153⟩,⟨Z3009,(R (R Z7002 u6 6) u70 70),Z3009,Z3009⟩⟩,⟨⟨(R Z669 u73 73),Z4194,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1577 32),Z5280,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2292,(R Z6524 u89 89),Z2292,Z2292⟩,⟨Z3264,Z7140,Z3264,Z3264⟩⟩,⟨⟨Z942,Z4434,Z942,Z942⟩,⟨Z1762,Z5658,Z1762,Z1762⟩,⟨(R u48 Z2456 48),Z6743,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3493,Z7402,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z185,Z3758,(R Z7580 u89 89),Z185⟩,⟨(R u96 Z1242 96),Z4726,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2017 119),(R (R Z6030 u6 6) u70 70),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z6919 u6 6) u70 70),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z522,Z4018,(R Z7766 u123 123),Z522⟩,⟨(R u96 Z1458 96),Z5139,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2193,(R Z6343 u123 123),Z2193,Z2193⟩,⟨(R Z3101 u123 123),(R (R Z7030 u6 6) u70 70),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z742,Z4242,Z742,Z742⟩,⟨Z1624,Z5440,Z1624,Z1624⟩,⟨Z2319,Z6573,Z2319,Z2319⟩,⟨Z3326,Z7299,Z3326,Z3326⟩⟩,⟨⟨(R Z1015 u52 52),Z4482,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1825,Z5706,Z1825,Z1825⟩,⟨(R u112 Z2483 112),Z6780,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3540,(R Z7434 u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z317,Z3830,Z7609,Z317⟩,⟨Z1329,Z4877,Z1329,Z1329⟩,⟨(R u48 Z2047 48),(R (R Z6066 u6 6) u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),(R (R Z6950 u6 6) u70 70),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z565,Z4078,Z7798,Z565⟩,⟨(R (R Z1514 u85 85) u89 89),Z5178,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2224,(R Z6394 u123 123),Z2224,Z2224⟩,⟨(R Z3153 u117 117),(R Z7071 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z774,Z4310,Z774,Z774⟩,⟨(R u96 Z1649 96),Z5480,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),Z6636,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,Z7329,Z3394,Z3394⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4530,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u116 Z1863 116),Z5800,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2555 113),(R Z6804 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3614,Z7456,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3660,Z7493,(R u65 Z64 65)⟩,⟨(R u21 Z1151 21),Z4610,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1930,(R (R Z5879 u6 6) u70 70),Z1930,Z1930⟩,⟨(R u116 Z2680 116),Z6848,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z360,Z3870,(R (R Z7703 u89 89) u123 123),Z360⟩,⟨Z1385,Z5055,Z1385,Z1385⟩,⟨Z2110,Z6116,Z2110,Z2110⟩,⟨Z2991,(R (R (R Z6987 u6 6) u70 70) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4146,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5253,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z6438,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3208 u110 110),(R Z7119 u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4382,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1734 u33 33),Z5553,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2411 48),(R (R Z6726 u6 6) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,Z7370,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z146,Z3704,(R Z7537 u123 123),Z146⟩,⟨(R u32 Z1212 32),Z4682,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1999,Z5994,Z1999,Z1999⟩,⟨Z2780,(R (R Z6885 u6 6) u70 70),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z503 74),Z3886,Z7738,(R u74 Z503 74)⟩,⟨(R u32 Z1430 32),Z5077,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,(R Z6287 u123 123),Z2164,Z2164⟩,⟨(R u51 Z3019 51),(R (R Z7008 u6 6) u70 70),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z694 u10 10),Z4206,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1581 32),Z5303,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2303,Z6534,Z2303,Z2303⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7150 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u51 Z955 51),Z4444,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u51 Z1773 51),Z5671,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2462 48),Z6764,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3505,Z7408,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3762,Z7588,(R Z189 u67 67)⟩,⟨Z1250,Z4751,Z1250,Z1250⟩,⟨Z2021,(R (R Z6040 u6 6) u70 70),Z2021,Z2021⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R (R Z6930 u6 6) u70 70) u123 123),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R Z534 u9 9),Z4034,Z7773,(R Z534 u9 9)⟩,⟨(R u21 Z1474 21),Z5144,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2202,Z6348,Z2202,Z2202⟩,⟨Z3115,Z7053,Z3115,Z3115⟩⟩,⟨⟨Z748,Z4258,Z748,Z748⟩,⟨(R u32 Z1631 32),Z5453,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2335,Z6582,Z2335,Z2335⟩,⟨Z3333,Z7307,Z3333,Z3333⟩⟩,⟨⟨(R u116 Z1022 116),Z4492,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1843 u52 52),Z5723,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2508 113),Z6785,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3557,(R Z7439 u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3847,Z7615,(R Z323 u5 5)⟩,⟨(R u74 Z1349 74),Z4910,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2061 112),(R (R Z6074 u6 6) u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R (R Z6956 u6 6) u70 70),Z2959,Z2959⟩⟩,⟨⟨Z590,Z4090,(R Z7810 u123 123),Z590⟩,⟨(R (R Z1518 u85 85) u89 89),Z5186,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2233,(R Z6405 u89 89),Z2233,Z2233⟩,⟨Z3158,Z7075,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4322,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5495,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),Z6652,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z7344 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z1095,Z4542,Z1095,Z1095⟩,⟨Z1873,Z5813,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6810,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3618,Z7461,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7469,(R u65 Z20 65)⟩,⟨Z1113,Z4556,Z1113,Z1113⟩,⟨Z1901,Z5841,Z1901,Z1901⟩,⟨(R u116 Z2668 116),(R Z6829 u89 89),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z335,Z3855,(R Z7632 u123 123),Z335⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨(R u112 Z2071 112),(R (R Z6090 u6 6) u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6962 u6 6) u70 70),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z600,Z4110,(R Z7830 u123 123),Z600⟩,⟨(R u32 Z1523 32),Z5211,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2240 u123 123),Z6412,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3179,Z7088,Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4338,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5504,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),(R Z6704 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R (R Z7351 u89 89) u123 123),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R Z7514 u89 89),(R u1 Z89 1)⟩,⟨(R u119 Z1181 119),Z4634,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1953,(R Z5946 u123 123),Z1953,Z1953⟩,⟨Z2754,Z6855,Z2754,Z2754⟩⟩,⟨⟨Z389,Z3875,(R (R Z7710 u89 89) u123 123),Z389⟩,⟨(R (R Z1409 u89 89) u123 123),Z5060,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2134 u73 73),Z6150,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2997,(R (R Z6993 u6 6) u70 70),Z2997,Z2997⟩⟩,⟨⟨Z653,Z4162,Z653,Z653⟩,⟨(R u96 Z1561 96),Z5262,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6448,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,(R (R Z7126 u89 89) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z928,Z4402,Z928,Z928⟩,⟨Z1753,Z5597,Z1753,Z1753⟩,⟨(R u112 Z2432 112),Z6734,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,Z7382,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3715,(R Z7550 u123 123),Z160⟩,⟨(R u32 Z1221 32),Z4698,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6004,Z2007,Z2007⟩,⟨(R Z2785 u117 117),(R (R Z6892 u6 6) u70 70),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3990,Z7749,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5104,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2172 74),Z6313,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3075,(R (R Z7015 u6 6) u70 70),Z3075,Z3075⟩⟩,⟨⟨Z724,Z4222,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5312,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2311,Z6552,Z2311,Z2311⟩,⟨Z3317,(R Z7165 u123 123),Z3317,Z3317⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4458,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1796,Z5697,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6771,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3517,Z7414,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,Z7596,(R u65 Z233 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4779,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),(R (R Z6050 u6 6) u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2869 119),(R (R Z6937 u6 6) u70 70),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z548,Z4058,(R Z7780 u123 123),Z548⟩,⟨(R u21 Z1484 21),Z5158,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2208,Z6366,Z2208,Z2208⟩,⟨Z3134,Z7059,Z3134,Z3134⟩⟩,⟨⟨Z764,Z4278,Z764,Z764⟩,⟨(R u32 Z1642 32),Z5459,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2340,Z6602,Z2340,Z2340⟩,⟨Z3351,Z7319,Z3351,Z3351⟩⟩,⟨⟨Z1029,Z4508,Z1029,Z1029⟩,⟨Z1851,Z5744,Z1851,Z1851⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),Z6792,(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3564,Z7446,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,Z7480,(R u65 Z30 65)⟩,⟨(R Z1143 u85 85),Z4582,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1920 u117 117),Z5862,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2673 116),(R (R Z6837 u89 89) u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3861,(R Z7692 u89 89),(R Z347 u67 67)⟩,⟨Z1371,Z4979,Z1371,Z1371⟩,⟨Z2079,(R (R (R Z6094 u6 6) u70 70) u123 123),Z2079,Z2079⟩,⟨Z2979,(R (R Z6968 u6 6) u70 70),Z2979,Z2979⟩⟩,⟨⟨Z616,Z4126,(R Z7848 u123 123),Z616⟩,⟨(R u32 Z1533 32),Z5230,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z6416,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3184,Z7099,Z3184,Z3184⟩⟩,⟨⟨Z883,Z4354,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z6717 u6 6) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3443,(R Z7360 u123 123),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,Z7524,(R u1 Z99 1)⟩,⟨(R u119 Z1194 119),Z4650,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z1972 u70 70) u110 110),Z5958,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6862,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z404,Z3879,(R Z7717 u89 89),Z404⟩,⟨Z1413,Z5065,Z1413,Z1413⟩,⟨Z2141,(R Z6162 u123 123),Z2141,Z2141⟩,⟨Z3006,(R (R (R Z6999 u6 6) u70 70) u123 123),Z3006,Z3006⟩⟩,⟨⟨(R Z665 u73 73),Z4182,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1574 32),Z5266,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),(R Z6506 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u119 Z3252 119),(R Z7135 u123 123),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z934,Z4422,Z934,Z934⟩,⟨Z1759,Z5649,Z1759,Z1759⟩,⟨(R u112 Z2436 112),Z6739,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,Z7398,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z179,Z3735,(R Z7566 u123 123),Z179⟩,⟨(R u96 Z1236 96),Z4718,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2014,(R Z6022 u123 123),Z2014,Z2014⟩,⟨(R u119 Z2833 119),(R (R Z6898 u6 6) u70 70),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z517,Z4006,Z7760,Z517⟩,⟨(R u96 Z1452 96),Z5133,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2183 u110 110),Z6332,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u116 Z3093 116),(R (R Z7021 u6 6) u70 70),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z738,Z4234,Z738,Z738⟩,⟨(R u96 Z1606 96),Z5417,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2315,Z6566,Z2315,Z2315⟩,⟨Z3322,(R Z7296 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z992,Z4470,Z992,Z992⟩,⟨(R (R Z1817 u67 67) u115 115),Z5702,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),(R Z6777 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3524,Z7420,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z308,Z3827,(R Z7603 u123 123),Z308⟩,⟨Z1316,Z4834,Z1316,Z1316⟩,⟨(R u48 Z2041 48),(R (R (R Z6060 u6 6) u70 70) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z2878 116),(R (R Z6946 u6 6) u70 70),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4068,(R Z7794 u123 123),(R (R Z562 u67 67) u73 73)⟩,⟨Z1502,Z5167,Z1502,Z1502⟩,⟨Z2214,Z6384,Z2214,Z2214⟩,⟨Z3147,Z7067,Z3147,Z3147⟩⟩,⟨⟨Z771,Z4298,Z771,Z771⟩,⟨(R u96 Z1646 96),Z5475,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2344 u110 110),Z6628,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3385,Z7324,Z3385,Z3385⟩⟩,⟨⟨(R u116 Z1035 116),Z4518,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1858 116),Z5752,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6797,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3589,Z7452,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3654,(R Z7488 u123 123),(R u1 Z39 1)⟩,⟨(R Z1147 u70 70),Z4598,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1925,Z5870,Z1925,Z1925⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6845,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3866,(R Z7698 u89 89),(R Z352 u67 67)⟩,⟨Z1378,Z5007,Z1378,Z1378⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6108,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R (R (R Z6983 u6 6) u70 70) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z628,Z4140,Z628,Z628⟩,⟨(R u96 Z1547 96),Z5242,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z6424,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3202,(R Z7105 u123 123),Z3202,Z3202⟩⟩,⟨⟨Z900,Z4370,Z900,Z900⟩,⟨Z1727,Z5537,Z1727,Z1727⟩,⟨(R u48 Z2408 48),(R (R Z6722 u6 6) u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3449,Z7367,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3699,Z7532,(R u1 Z103 1)⟩,⟨(R u32 Z1206 32),Z4670,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1976 u70 70) u110 110),Z5980,(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,⟨Z2777,(R Z6876 u123 123),Z2777,Z2777⟩⟩,⟨⟨(R u74 Z500 74),Z3883,(R (R Z7732 u89 89) u123 123),(R u74 Z500 74)⟩,⟨(R u32 Z1424 32),Z5070,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2158 u10 10),Z6255,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u51 Z3016 51),(R (R Z7004 u6 6) u70 70),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z670 u73 73),Z4196,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1578 32),Z5286,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R (R Z6525 u89 89) u123 123),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7142,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u51 Z945 51),Z4438,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1763,Z5661,Z1763,Z1763⟩,⟨(R u48 Z2457 48),Z6745,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,Z7403,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z186,Z3759,(R Z7581 u89 89),Z186⟩,⟨(R u96 Z1244 96),Z4730,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,(R (R Z6032 u6 6) u70 70),Z2018,Z2018⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z6922 u6 6) u70 70),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z529,Z4022,(R Z7768 u123 123),Z529⟩,⟨Z1463,Z5140,Z1463,Z1463⟩,⟨Z2198,Z6345,Z2198,Z2198⟩,⟨Z3105,(R (R (R Z7034 u6 6) u70 70) u123 123),Z3105,Z3105⟩⟩,⟨⟨Z745,Z4246,Z745,Z745⟩,⟨(R u32 Z1627 32),Z5450,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2332,Z6574,Z2332,Z2332⟩,⟨Z3327,Z7300,Z3327,Z3327⟩⟩,⟨⟨Z1016,Z4484,Z1016,Z1016⟩,⟨Z1827,Z5707,Z1827,Z1827⟩,⟨(R u112 Z2484 112),(R Z6782 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3543,(R Z7435 u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z318,Z3831,(R Z7610 u123 123),Z318⟩,⟨(R Z1330 u10 10),Z4900,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2048 48),(R (R Z6068 u6 6) u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2942 u89 89) u123 123),(R (R Z6951 u6 6) u70 70),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨Z574,Z4080,Z7800,Z574⟩,⟨(R Z1515 u89 89),Z5183,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2226,(R Z6396 u123 123),Z2226,Z2226⟩,⟨(R Z3155 u117 117),Z7072,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z775,Z4314,Z775,Z775⟩,⟨(R u96 Z1650 96),Z5482,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2350 48),(R Z6646 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R Z7330 u123 123),Z3395,Z3395⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4534,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u116 Z1864 116),Z5807,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2556 113),(R Z6807 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z7458,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3661,Z7494,(R u65 Z65 65)⟩,⟨(R u21 Z1159 21),Z4614,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1932,Z5883,Z1932,Z1932⟩,⟨Z2734,Z6849,Z2734,Z2734⟩⟩,⟨⟨(R Z377 u6 6),Z3871,(R Z7704 u89 89),(R Z377 u6 6)⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨Z2112,Z6118,Z2112,Z2112⟩,⟨Z2993,(R (R (R Z6989 u6 6) u70 70) u89 89),Z2993,Z2993⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4148,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5258,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z6440,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3210 u110 110),(R Z7120 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4386,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5556,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z6728 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z7374,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z151,Z3706,Z7538,Z151⟩,⟨(R u32 Z1215 32),Z4686,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2001 u55 55),Z5996,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2781 u117 117),(R (R Z6887 u6 6) u70 70),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R u74 Z504 74),Z3974,(R Z7739 u123 123),(R u74 Z504 74)⟩,⟨(R u32 Z1431 32),Z5083,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2165,(R Z6288 u123 123),Z2165,Z2165⟩,⟨(R Z3022 u57 57),(R (R Z7009 u6 6) u70 70),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z695 u6 6),Z4210,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1582 32),Z5304,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2304,Z6536,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7151,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u51 Z956 51),Z4446,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u51 Z1782 51),Z5677,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2464 48),Z6765,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3510,(R Z7409 u123 123),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3763,Z7589,(R Z190 u67 67)⟩,⟨Z1255,Z4757,Z1255,Z1255⟩,⟨(R u119 Z2022 119),(R (R Z6042 u6 6) u70 70),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2864 u55 55),(R (R Z6932 u6 6) u70 70),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z536 u9 9),Z4038,(R Z7774 u123 123),(R Z536 u9 9)⟩,⟨Z1476,Z5145,Z1476,Z1476⟩,⟨Z2203,Z6350,Z2203,Z2203⟩,⟨Z3121,Z7054,Z3121,Z3121⟩⟩,⟨⟨Z749,Z4262,Z749,Z749⟩,⟨(R u32 Z1632 32),Z5454,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2336,Z6584,Z2336,Z2336⟩,⟨Z3335,Z7311,Z3335,Z3335⟩⟩,⟨⟨Z1023,Z4494,Z1023,Z1023⟩,⟨(R Z1844 u52 52),Z5727,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2509 113),Z6786,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3559,(R Z7441 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3848,(R Z7616 u123 123),(R Z326 u5 5)⟩,⟨(R u74 Z1350 74),Z4916,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2064 112),(R (R Z6076 u6 6) u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R (R (R Z6957 u6 6) u70 70) u123 123),Z2962,Z2962⟩⟩,⟨⟨(R Z591 u10 10),Z4094,Z7811,(R Z591 u10 10)⟩,⟨Z1519,Z5189,Z1519,Z1519⟩,⟨(R Z2236 u123 123),(R Z6407 u89 89),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3163,Z7079,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4326,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5497,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z6680,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3427,(R Z7345 u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u21 Z1096 21),Z4546,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5814,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6813,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3619,Z7463,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z7471,(R u65 Z22 65)⟩,⟨Z1134,Z4566,Z1134,Z1134⟩,⟨Z1906,Z5849,Z1906,Z1906⟩,⟨(R u116 Z2670 116),(R Z6830 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z336,Z3858,(R Z7688 u89 89),Z336⟩,⟨Z1362,Z4955,Z1362,Z1362⟩,⟨(R u112 Z2073 112),(R (R Z6091 u6 6) u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2973,(R (R Z6963 u6 6) u70 70),Z2973,Z2973⟩⟩,⟨⟨Z601,Z4118,Z7831,Z601⟩,⟨(R u32 Z1530 32),Z5213,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2241 u123 123),Z6413,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3180,(R Z7093 u123 123),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4342,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5505,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,Z6708,Z2401,Z2401⟩,⟨Z3436,Z7353,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R Z7515 u89 89),(R u1 Z90 1)⟩,⟨(R u119 Z1184 119),Z4638,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1956,Z5951,Z1956,Z1956⟩,⟨(R (R Z2755 u50 50) u53 53),Z6856,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z400 u70 70),Z3876,(R Z7711 u89 89),(R Z400 u70 70)⟩,⟨(R (R Z1410 u89 89) u123 123),Z5062,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R Z2135 u73 73),Z6152,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2998,(R (R Z6994 u6 6) u70 70),Z2998,Z2998⟩⟩,⟨⟨Z654,Z4166,Z654,Z654⟩,⟨Z1570,Z5263,Z1570,Z1570⟩,⟨(R u112 Z2279 112),(R Z6496 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3235 u55 55),Z7128,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z931,Z4406,Z931,Z931⟩,⟨Z1755,Z5603,Z1755,Z1755⟩,⟨(R u112 Z2433 112),Z6735,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3464,(R Z7390 u123 123),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z7551,Z161⟩,⟨(R u96 Z1229 96),Z4706,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),Z6012,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),(R (R Z6893 u6 6) u70 70),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3994,Z7751,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5110,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2177 74),Z6314,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3077 u52 52),(R (R Z7017 u6 6) u70 70),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z735,Z4226,Z735,Z735⟩,⟨(R u96 Z1603 96),Z5362,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z6558,Z2312,Z2312⟩,⟨Z3318,(R Z7170 u123 123),Z3318,Z3318⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4462,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1812 u115 115),Z5699,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2473 112),Z6772,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3519,Z7415,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3817,Z7597,(R u65 Z238 65)⟩,⟨Z1307,Z4801,Z1307,Z1307⟩,⟨(R u48 Z2035 48),(R (R Z6052 u6 6) u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2870 119),(R (R Z6941 u6 6) u70 70),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z557,Z4062,Z7781,Z557⟩,⟨Z1485,Z5160,Z1485,Z1485⟩,⟨Z2209,Z6368,Z2209,Z2209⟩,⟨Z3135,Z7060,Z3135,Z3135⟩⟩,⟨⟨Z765,Z4282,Z765,Z765⟩,⟨(R u96 Z1643 96),Z5460,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2341,Z6604,Z2341,Z2341⟩,⟨Z3352,(R Z7321 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u116 Z1030 116),Z4510,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1852 116),Z5745,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6793,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3566,Z7448,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3645,(R Z7481 u123 123),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4586,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R Z1922 u117 117),Z5864,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z2674 116),Z6839,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3862,(R (R Z7695 u89 89) u123 123),(R Z348 u67 67)⟩,⟨Z1374,Z4985,Z1374,Z1374⟩,⟨Z2083,(R (R (R Z6096 u6 6) u70 70) u123 123),Z2083,Z2083⟩,⟨Z2982,(R (R (R Z6969 u6 6) u70 70) u123 123),Z2982,Z2982⟩⟩,⟨⟨Z618,Z4130,(R Z7852 u123 123),Z618⟩,⟨(R u32 Z1534 32),Z5235,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z6420,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3189,Z7100,Z3189,Z3189⟩⟩,⟨⟨Z894,Z4358,Z894,Z894⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R (R Z6718 u6 6) u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,Z7361,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R Z7529 u123 123),(R u1 Z100 1)⟩,⟨(R Z1195 u85 85),Z4654,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1973 u70 70),Z5968,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2774,Z6864,Z2774,Z2774⟩⟩,⟨⟨(R Z405 u70 70),Z3880,(R Z7724 u89 89),(R Z405 u70 70)⟩,⟨(R u32 Z1414 32),Z5066,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,(R Z6164 u123 123),Z2144,Z2144⟩,⟨(R u51 Z3007 51),(R (R Z7000 u6 6) u70 70),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z666 u73 73),Z4186,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1575 32),Z5267,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),(R Z6508 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3253,Z7137,Z3253,Z3253⟩⟩,⟨⟨Z936,Z4426,Z936,Z936⟩,⟨Z1760,Z5651,Z1760,Z1760⟩,⟨(R u112 Z2437 112),Z6740,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,(R Z7400 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z180,Z3741,(R Z7578 u89 89),Z180⟩,⟨(R u96 Z1238 96),Z4720,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2015 119),(R Z6024 u123 123),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R (R Z6899 u6 6) u70 70) u123 123),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z518,Z4010,(R Z7761 u123 123),Z518⟩,⟨(R u96 Z1456 96),Z5137,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z6340,Z2189,Z2189⟩,⟨Z3094,(R (R Z7028 u6 6) u70 70),Z3094,Z3094⟩⟩,⟨⟨Z739,Z4236,Z739,Z739⟩,⟨(R u96 Z1607 96),Z5420,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2317,Z6568,Z2317,Z2317⟩,⟨Z3323,Z7297,Z3323,Z3323⟩⟩,⟨⟨Z1001,Z4474,Z1001,Z1001⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z6778,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3525,(R Z7421 u123 123),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z309,Z3828,Z7604,Z309⟩,⟨Z1322,Z4848,Z1322,Z1322⟩,⟨(R u48 Z2044 48),(R (R Z6062 u6 6) u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),(R (R (R Z6948 u6 6) u70 70) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4070,Z7795,(R Z563 u67 67)⟩,⟨Z1508,Z5173,Z1508,Z1508⟩,⟨Z2217,Z6390,Z2217,Z2217⟩,⟨Z3150,Z7068,Z3150,Z3150⟩⟩,⟨⟨Z772,Z4302,Z772,Z772⟩,⟨(R u96 Z1647 96),Z5476,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2345 u110 110),Z6633,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,Z7325,Z3388,Z3388⟩⟩,⟨⟨Z1036,Z4522,Z1036,Z1036⟩,⟨Z1859,Z5785,Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6798,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,Z7453,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3656,Z7491,(R u1 Z45 1)⟩,⟨Z1148,Z4602,Z1148,Z1148⟩,⟨Z1927,Z5871,Z1927,Z1927⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6846 u123 123),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z353,Z3868,(R Z7700 u89 89),Z353⟩,⟨Z1380,Z5030,Z1380,Z1380⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6111,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2989,(R (R (R Z6984 u6 6) u70 70) u89 89),Z2989,Z2989⟩⟩,⟨⟨Z634,Z4142,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5247,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6432,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3205 u110 110),Z7106,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4374,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1730,Z5540,Z1730,Z1730⟩,⟨(R u48 Z2409 48),(R (R Z6723 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,(R Z7368 u123 123),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,Z7534,(R u1 Z104 1)⟩,⟨(R u32 Z1209 32),Z4674,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨Z2778,(R Z6881 u123 123),Z2778,Z2778⟩⟩,⟨⟨(R u74 Z501 74),Z3884,Z7734,(R u74 Z501 74)⟩,⟨(R u32 Z1425 32),Z5071,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2159 u10 10),Z6284,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u51 Z3017 51),(R (R Z7006 u6 6) u70 70),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z671,Z4198,Z671,Z671⟩,⟨(R u32 Z1579 32),Z5287,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2300,(R (R Z6528 u89 89) u123 123),Z2300,Z2300⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7143 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u51 Z946 51),Z4440,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨(R u48 Z2458 48),(R Z6746 u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,Z7404,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z187,Z3760,(R Z7585 u89 89),Z187⟩,⟨(R u96 Z1245 96),Z4732,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2019 119),(R (R Z6038 u6 6) u70 70),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6923 u6 6) u70 70),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z531,Z4026,Z7769,Z531⟩,⟨Z1466,Z5141,Z1466,Z1466⟩,⟨Z2199,Z6346,Z2199,Z2199⟩,⟨Z3108,(R (R Z7035 u6 6) u70 70),Z3108,Z3108⟩⟩,⟨⟨Z746,Z4250,Z746,Z746⟩,⟨(R u32 Z1628 32),Z5451,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,Z6575,Z2333,Z2333⟩,⟨Z3328,(R Z7305 u123 123),Z3328,Z3328⟩⟩,⟨⟨Z1018,Z4486,Z1018,Z1018⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨(R u112 Z2485 112),Z6783,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3553,(R Z7436 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z320,Z3832,Z7611,Z320⟩,⟨(R Z1333 u10 10),Z4903,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2050 48),(R (R Z6070 u6 6) u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R (R Z6952 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z587 u10 10),Z4082,(R Z7801 u123 123),(R Z587 u10 10)⟩,⟨(R Z1516 u85 85),Z5184,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2228,Z6398,Z2228,Z2228⟩,⟨(R Z3156 u117 117),Z7073,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z777,Z4318,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5488,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2351 48),(R Z6648 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3397,Z7331,Z3397,Z3397⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4536,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1866,Z5809,Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6808,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,(R Z7459 u123 123),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3665,(R Z7499 u123 123),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1160 21),Z4618,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1948 u6 6),Z5902,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2748,Z6851,Z2748,Z2748⟩⟩,⟨⟨Z378,Z3872,(R Z7705 u89 89),Z378⟩,⟨Z1403,Z5057,Z1403,Z1403⟩,⟨Z2121,Z6120,Z2121,Z2121⟩,⟨Z2994,(R (R (R (R Z6990 u6 6) u70 70) u89 89) u123 123),Z2994,Z2994⟩⟩,⟨⟨Z646,Z4150,Z646,Z646⟩,⟨(R u96 Z1558 96),Z5259,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),(R Z6441 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,(R Z7121 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z920,Z4390,Z920,Z920⟩,⟨(R (R Z1736 u33 33) u50 50),Z5586,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R (R (R Z6729 u6 6) u70 70) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7375 u123 123),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3708,Z7539,Z152⟩,⟨(R u32 Z1216 32),Z4690,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),Z5998,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2782 u117 117),(R (R Z6888 u6 6) u70 70),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R u74 Z505 74),Z3978,Z7741,(R u74 Z505 74)⟩,⟨(R u32 Z1432 32),Z5091,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2166 74),Z6296,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3052,(R (R Z7011 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4212,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1599 96),Z5305,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2305,Z6540,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7155,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z957 u17 17),Z4450,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1783,Z5678,Z1783,Z1783⟩,⟨(R u48 Z2465 48),Z6766,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,Z7410,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3764,Z7590,(R Z191 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4763,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2023 119),(R (R Z6044 u6 6) u70 70),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z6933 u6 6) u70 70),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z538 u9 9),Z4042,Z7775,(R Z538 u9 9)⟩,⟨(R u21 Z1477 21),Z5146,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2204,Z6352,Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),Z7055,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z761,Z4266,Z761,Z761⟩,⟨(R u32 Z1633 32),Z5455,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2337,Z6592,Z2337,Z2337⟩,⟨Z3337,Z7312,Z3337,Z3337⟩⟩,⟨⟨(R u116 Z1024 116),Z4498,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1847 116),Z5733,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2510 113),Z6788,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3560,(R (R Z7442 u89 89) u123 123),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z329,Z3849,Z7617,Z329⟩,⟨(R u74 Z1352 74),Z4924,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2065 112),(R (R Z6082 u6 6) u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R (R Z6958 u6 6) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z593 74),Z4098,(R Z7815 u123 123),(R u74 Z593 74)⟩,⟨(R u32 Z1520 32),Z5192,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2237,Z6409,Z2237,Z2237⟩,⟨Z3166,(R Z7080 u123 123),Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4330,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5498,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),(R Z6684 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3430,(R Z7346 u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1100 21),Z4548,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5816,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6815,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3620,Z7465,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39874 ok39874)
