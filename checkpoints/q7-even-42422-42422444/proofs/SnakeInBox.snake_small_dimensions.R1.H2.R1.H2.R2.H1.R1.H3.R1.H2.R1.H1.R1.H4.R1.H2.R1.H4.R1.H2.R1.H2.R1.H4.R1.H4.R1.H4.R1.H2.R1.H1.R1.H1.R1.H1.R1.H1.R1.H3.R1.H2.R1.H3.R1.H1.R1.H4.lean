import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s41545 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3473791) (lf 1108000964973789266) (lf 548875)) (node (lf 7315365933) (lf 1135043456478969976) (lf 7315365933) (lf 7315365933)) (node (lf 1504246261309030414) (lf 5682236760618164142088) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 16712130793) (lf 9224065673668950442006) (lf 16712130793) (lf 16712130793))) (node (node (lf 25840603766799) (lf 783715955829489692) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 9371657641756916432920) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 9224254817156718952456) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 747682203894595610) (lf 3318163) (lf 3318163))) (node (node (lf 963870386017198226) (lf 1144006675268616232) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094124061) (lf 7527109338470707314718) (lf 4094124061) (lf 4094124061)) (node (lf 16443580645) (lf 1125976880844144652) (lf 16443580645) (lf 16443580645)) (node (lf 3408169) (lf 1107993268392067108) (lf 3408169) (lf 3408169))) (node (node (lf 270367) (lf 1135007169977540662) (lf 270367) (lf 270367)) (node (lf 1459212463857246274) (lf 76973061971980) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 139653413453998) (lf 747675606019506190) (lf 139653413453998) (lf 139653413453998)) (node (lf 3473751) (lf 1107993268392067122) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1188989886728896521) (lf 810737552788455440) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702671) (lf 9371630615761105649680) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 7231799291609604079624) (lf 7583965201) (lf 7583965201)) (node (lf 140204713140467) (lf 747680008763654166) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 113260302041231) (lf 981870486714081308) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802505322647) (lf 7822320290746845429784) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 1125974681821478920) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 1125984577425653786) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 981879287706239020) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 9371846801737359360040) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642281) (lf 7305793435686459179020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 1126027458379579428) (lf 3277107) (lf 3277107))) (node (node (lf 127005875364007) (lf 927851485340483656) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762757849154) (lf 945838390623084566) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 68727597867093) (lf 9002758783581515202574) (lf 68727597867093) (lf 68727597867093)) (node (lf 3228003) (lf 1126027458379579442) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1812045835) (lf 1144003925214478352) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 7379409277394614468624) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970819895442) (lf 9076491713382424199176) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 114852675792889672121417788) (lf 9076680872263355498518) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 96766755176584) (lf 900806791725080606) (lf 96766755176584) (lf 96766755176584)) (node (lf 8120639529) (lf 7822230220953321111580) (lf 8120639529) (lf 8120639529)) (node (lf 6241820749) (lf 9224011624975863758860) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 9002956948562189631514) (lf 3326231) (lf 3326231))) (node (node (lf 120409073901723) (lf 963865988708352046) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9297969755648862617644) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 1044912086612508684) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195205) (lf 7748515307749944885286) (lf 3195205) (lf 3195205))) (node (node (lf 97318121824393) (lf 1135019267223158860) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101532530700077023300) (lf 882796790993436705) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9298276040563618513108) (lf 9076680867865308987406) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3539313) (lf 9076743947946906239044) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9887797121270329483274) (lf 954852741401444376) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1482805) (lf 9371900831738748370960) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 747672312182259720) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114816703) (lf 1098960780235997206) (lf 17114816703) (lf 17114816703))) (node (node (lf 47832447000599) (lf 783718698635870248) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341787) (lf 8043555122140730982430) (lf 4228341787) (lf 4228341787)) (node (lf 778333) (lf 7305604284502109274124) (lf 778333) (lf 778333)) (node (lf 3473695) (lf 1098969576328445988) (lf 3473695) (lf 3473695))) (node (node (lf 12617752716) (lf 1116991674574110772) (lf 12617752716) (lf 12617752716)) (node (lf 96718788214909369626001440) (lf 9298113875234985246772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13429788193594314408012) (lf 8559964868217642598414) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391821) (lf 9224317884044176670758) (lf 3391821) (lf 3391821))) (node (node (lf 7181131821) (lf 1135023662652096579) (lf 7181131821) (lf 7181131821)) (node (lf 14698537165) (lf 1107993269130674244) (lf 14698537165) (lf 14698537165)) (node (lf 136905775308983) (lf 9224416950041839468558) (lf 136905775308983) (lf 136905775308983)) (node (lf 3506553) (lf 9224317901636362715206) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335443) (lf 100066497421366) (lf 9224480037820018114642) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 1144052852273938499) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695943) (lf 7231763262812585050120) (lf 1695943) (lf 1695943)) (node (lf 16712016057) (lf 891795194289356822) (lf 16712016057) (lf 16712016057))) (node (node (lf 43432789794827) (lf 819740898585133084) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638307680295) (lf 7822176175558769311768) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108003719927611542) (lf 9002902895471056437256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3449251) (lf 8560036932408750424090) (lf 3449251) (lf 3449251))) (node (node (lf 1677910025) (lf 810742495423397932) (lf 1677910025) (lf 1677910025)) (node (lf 8389107765) (lf 6641602578033813061672) (lf 8389107765) (lf 8389107765)) (node (lf 1908967) (lf 7748380185467472363532) (lf 1908967) (lf 1908967)) (node (lf 3195179) (lf 108858899480612) (lf 3195179) (lf 3195179))) (node (node (lf 1368227) (lf 927843788759089210) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 78073983025166) (lf 117111747289221) (lf 117111747289221)) (node (lf 13577380161132188794928) (lf 945833992576598030) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3490139) (lf 108858899480626) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110510650499205) (lf 900809545336029200) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226767) (lf 6641530507245635469328) (lf 12819226767) (lf 12819226767)) (node (lf 1522263958689046594) (lf 675614718144200712) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204578660539) (lf 891795194289471510) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 9346855575561) (lf 1144003926019784732) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287310998) (lf 6862900449926877265948) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 67626072694811) (lf 5534662810227242549260) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 882790196608270362) (lf 3408145) (lf 3408145))) (node (node (lf 10404224882845128286218) (lf 1116987273641484332) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341815) (lf 9372062974519473537064) (lf 4228341815) (lf 4228341815)) (node (lf 1621357445551554600) (lf 9002893890470824935436) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522871) (lf 1108019656671526948) (lf 3522871) (lf 3522871))) (node (node (lf 1035927981531652258) (lf 963880277192015939) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117661570236615) (lf 84671052791834) (lf 117661570236615) (lf 117661570236615)) (node (lf 1675407239156768852) (lf 891790796242960398) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3178857) (lf 1108019656671526962) (lf 3178857) (lf 3178857)))) (node (node (node (lf 221195) (lf 711652308504789016) (lf 221195) (lf 221195)) (node (lf 16174686383) (lf 8043492064049366286352) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 882780298319003656) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105000128700) (lf 891795196839772182) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 115459056910483) (lf 954852741804097566) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416639129) (lf 6420223629252828135454) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 675616913275142156) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 9003056027753991962650) (lf 3490073) (lf 3490073))) (node (node (lf 981886983818403986) (lf 1135002771931029550) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325175) (lf 9150539918246993887276) (lf 17114325175) (lf 17114325175)) (node (lf 9150666052578913616040) (lf 1098955282677858316) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342661) (lf 9076680881059448520742) (lf 3342661) (lf 3342661))) (node (node (lf 128104447402121) (lf 963883575726948419) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532530700077006856) (lf 107760797122610) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9298262528114529304756) (lf 891790798793261070) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3342709) (lf 9076843027138708570180) (lf 3342709) (lf 3342709)))) (node (node (node (lf 112710479126669) (lf 981868287690825752) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325524299827) (lf 6198817661073102192664) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426780905495) (lf 891787497708077064) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056893) (lf 9224470997635414523926) (lf 1056893) (lf 1056893))) (node (node (lf 1252047979033067543) (lf 900812295390167080) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8254873627) (lf 7379481342685233922078) (lf 8254873627) (lf 8254873627)) (node (lf 761889) (lf 9002704739286475030540) (lf 761889) (lf 761889)) (node (lf 3195173) (lf 108856349179940) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798358) (lf 837769597188259894) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 8855355999663247949896) (lf 1548473) (lf 1548473)) (node (lf 16175128783) (lf 9224047654872394416142) (lf 16175128783) (lf 16175128783)) (node (lf 3440975) (lf 9224416963235979001894) (lf 3440975) (lf 3440975))) (node (node (lf 7181033483) (lf 1080981569252753494) (lf 7181033483) (lf 7181033483)) (node (lf 1786060) (lf 1098993765584617505) (lf 1786060) (lf 1786060)) (node (lf 9372063017957968363734) (lf 9076897040647423164430) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 3244411) (lf 9224416980828165046342) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 13221601413) (lf 734172510832263184) (lf 9076897090125446414440) (lf 13221601413)) (node (lf 12617883788) (lf 6346364587667236257808) (lf 12617883788) (lf 12617883788)) (node (lf 5436465225) (lf 639585921125171208) (lf 5436465225) (lf 5436465225)) (node (lf 69827377979451) (lf 1098960780235407382) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 9961593097067841052682) (lf 900805692213452828) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633258007) (lf 7822194189957278826520) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761433) (lf 9002956938666584981512) (lf 1761433) (lf 1761433)) (node (lf 3178761) (lf 9224119719063502241818) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 900814488306475052) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 7379481348182792060968) (lf 12685107381) (lf 12685107381)) (node (lf 2023655) (lf 882782497342373900) (lf 2023655) (lf 2023655)) (node (lf 3326251) (lf 1044950569250865188) (lf 3326251) (lf 3326251))) (node (node (lf 160532187643941) (lf 963872580610580538) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026932878649892996) (lf 945833992576573454) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577896691) (lf 1107963581577854990) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 1044950569250865202) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110511187435657) (lf 927831143100301328) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719401) (lf 7895909104260166680592) (lf 3288719401) (lf 3288719401)) (node (lf 118211795902611) (lf 693629111821877256) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135045111048782010) (lf 1098960780235522070) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 82209907429036952849055752) (lf 783715955963707422) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 7822131141761518780444) (lf 1515577) (lf 1515577)) (node (lf 16846119123) (lf 639588116256112652) (lf 16846119123) (lf 16846119123)) (node (lf 3522833) (lf 7748524308352129875994) (lf 3522833) (lf 3522833))) (node (node (lf 87421711769747) (lf 810743601377476654) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 136905372803301) (lf 8560181039900245147660) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 891803990382493734) (lf 3375425) (lf 3375425))) (node (node (lf 22542605918217) (lf 1117002666804314179) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 107756703219745) (lf 1646665) (lf 1646665)) (node (lf 139104933028083) (lf 1098956382189010958) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244397) (lf 8560181070686570725444) (lf 3244397) (lf 3244397)))) (node (node (node (lf 42333143932939) (lf 783715955561054232) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879653521) (lf 6641602564839673528336) (lf 11879653521) (lf 11879653521)) (node (lf 14295916741) (lf 74774038741000) (lf 14295916741) (lf 14295916741)) (node (lf 2089087) (lf 8560235088593331830806) (lf 2089087) (lf 2089087))) (node (node (lf 5704687645) (lf 981871586225709086) (lf 5704687645) (lf 5704687645)) (node (lf 16711622837) (lf 7822176178857304195102) (lf 16711622837) (lf 16711622837)) (node (lf 8523604059) (lf 8559964867118130970636) (lf 8523604059) (lf 8523604059)) (node (lf 3277083) (lf 1107970178648211482) (lf 3277083) (lf 3277083))) (node (node (lf 4093878299) (lf 837768491234181172) (lf 4093878299) (lf 4093878299)) (node (lf 9371806279240076607646) (lf 7822239241346715402292) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 68727060930667) (lf 9224479999337111142412) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293511) (lf 891803992932794406) (lf 3293511) (lf 3293511))) (node (node (lf 1044936280432255142) (lf 1117005965339246659) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15638012103) (lf 135247849472033) (lf 15638012103) (lf 15638012103)) (node (lf 69827109511223) (lf 8560235084195285319694) (lf 69827109511223) (lf 69827109511223)) (node (lf 3252619) (lf 1126007667170312260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552966797) (lf 1134990677303123992) (lf 112711552966797) (lf 112711552966797)) (node (lf 7852204085) (lf 6862900447727854010392) (lf 7852204085) (lf 7852204085)) (node (lf 12618104422856248573974) (lf 1098953083654127624) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 882790193923653658) (lf 3187075) (lf 3187075))) (node (node (lf 100615582834835) (lf 954855490918711336) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466222637210) (lf 6862999530218191224862) (lf 104466222637210) (lf 104466222637210)) (node (lf 23757406274) (lf 76969169682444) (lf 23757406274) (lf 23757406274)) (node (lf 3326245) (lf 134148203626532) (lf 3326245) (lf 3326245))) (node (node (lf 105014032031895) (lf 927841589735833654) (lf 105014032031895) (lf 105014032031895)) (node (lf 565315) (lf 74769206878216) (lf 565315) (lf 565315)) (node (lf 16174932143) (lf 7231817309306648477710) (lf 16174932143) (lf 16174932143)) (node (lf 3162451) (lf 9076897053841562697766) (lf 3162451) (lf 3162451))) (node (node (lf 1342130966160048138) (lf 1144031964036055126) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 59929625468997) (lf 6124949611188743929864) (lf 59929625468997) (lf 59929625468997)) (node (lf 2039929) (lf 6125012669280108625942) (lf 2039929) (lf 2039929)) (node (lf 3391869) (lf 9076897071433748742214) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 40134926016521) (lf 756694357259911184) (lf 1126035154961088620) (lf 40134926016521)) (node (lf 4228243471) (lf 7379382255796850196496) (lf 4228243471) (lf 4228243471)) (node (lf 7583965261) (lf 5682272789415183171592) (lf 7583965261) (lf 7583965261)) (node (lf 13946306041455445885018) (lf 7231871356900223533078) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 113810124972175) (lf 927827290380328988) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802102669479) (lf 7822230218754297856024) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040009) (lf 9076842994153359736840) (lf 2040009) (lf 2040009)) (node (lf 3244301) (lf 1044919782925025306) (lf 3244301) (lf 3244301))) (node (node (lf 17044376608779) (lf 927836086473351212) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685058221) (lf 7822230227550390878248) (lf 12685058221) (lf 12685058221)) (node (lf 16577781927) (lf 76973062111244) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 1126015363751493668) (lf 3457327) (lf 3457327))) (node (node (lf 161631296618535) (lf 1116994970222878778) (lf 161631296618535) (lf 161631296618535)) (node (lf 47834058006599) (lf 82465788272662) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577880275) (lf 7305658328797149446158) (lf 16577880275) (lf 16577880275)) (node (lf 3514795) (lf 1126015363751493682) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294115631236) (lf 963859940119330832) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3288702993) (lf 6346391609265000529936) (lf 3288702993) (lf 3288702993)) (node (lf 133605361344659) (lf 7305604282303086018568) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727732019293) (lf 7748515298953851863062) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 97316510998665) (lf 819744752982736926) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639465) (lf 9371657643955939688476) (lf 3825639465) (lf 3825639465)) (node (lf 137453652033690) (lf 8559928838321111941132) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326229) (lf 9076689881661633511450) (lf 3326229) (lf 3326229))) (node (node (lf 120407060603027) (lf 900815593925050414) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341871) (lf 7896017206044386557996) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803241) (lf 8560235083095773691916) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 1098969576328544294) (lf 3506497) (lf 3506497))) (node (node (lf 57727112224777) (lf 954875282128011340) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 127552006717476) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104933028021) (lf 7748515294555805351950) (lf 139104933028021) (lf 139104933028021)) (node (lf 3441009) (lf 9224263857341322543172) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217707533) (lf 837759151089598488) (lf 42334217707533) (lf 42334217707533)) (node (lf 1378133375436881971) (lf 7822203192758487072784) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134154714497220) (lf 7231871349203642138632) (lf 134154714497220) (lf 134154714497220)) (node (lf 14093889002893577273406) (lf 9224317875248083648534) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 151738242203676) (lf 1144003926154002462) (lf 151738242203676) (lf 151738242203676)) (node (lf 9150418326558640242840) (lf 7379472335485979164702) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6376054815) (lf 693631310845132812) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 891803990382395428) (lf 3522845) (lf 3522845))) (node (node (lf 103364630364300) (lf 954862087988478004) (lf 103364630364300) (lf 103364630364300)) (node (lf 466993) (lf 7896044232040197341236) (lf 466993) (lf 466993)) (node (lf 68727060930637) (lf 675618012786769934) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424585) (lf 8560235097389424853030) (lf 3424585) (lf 3424585))) (node (node (lf 3959808045) (lf 981901273039798339) (lf 3959808045) (lf 3959808045)) (node (lf 13490495625) (lf 1044942874347372612) (lf 13490495625) (lf 13490495625)) (node (lf 1684412239320891446) (lf 9224317870850037137422) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3408249) (lf 8560235114981610897478) (lf 3408249) (lf 3408249)))) (node (node (node (lf 918828892453732493) (lf 711654507528044572) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134153036562613) (lf 7822131139562495524888) (lf 134153036562613) (lf 134153036562613)) (node (lf 14430134423) (lf 7748515291257270468616) (lf 14430134423) (lf 14430134423)) (node (lf 3252619) (lf 84669643391002) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 1080956277062393896) (lf 100615985488019) (lf 100615985488019)) (node (lf 137451705688218) (lf 7896017198347805163550) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990887) (lf 1044912086343516172) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 945863679390810148) (lf 3260711) (lf 3260711))) (node (node (lf 87421510402190) (lf 981884785264377910) (lf 87421510402190) (lf 87421510402190)) (node (lf 46734412161093) (lf 675616918576742412) (lf 46734412161093) (lf 46734412161093)) (node (lf 139654084739278) (lf 693632415188598798) (lf 139654084739278) (lf 139654084739278)) (node (lf 3293523) (lf 945863679390810162) (lf 3293523) (lf 3293523))) (node (node (lf 3288703013) (lf 1117024659922944112) (lf 3288703013) (lf 3288703013)) (node (lf 13758922892) (lf 8559919828922833928200) (lf 13758922892) (lf 13758922892)) (node (lf 13872528070710259417144) (lf 8559982887014198624278) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 3359103) (lf 9003056058540317540434) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 17314627594) (lf 3506559) (lf 1126015363751706706) (lf 17314627594)) (node (lf 7315234829) (lf 1135043453861691459) (lf 7315234829) (lf 7315234829)) (node (lf 1504253957957607438) (lf 639585916293333000) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16712130745) (lf 747680004066017302) (lf 16712130745) (lf 16712130745))) (node (node (lf 43432789811215) (lf 810737553593761820) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796967) (lf 6420223625954293252120) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 7748524298456525225992) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 7231871359099246788634) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419859607) (lf 783720904101576748) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 7822257243650597011486) (lf 8389107771) (lf 8389107771)) (node (lf 15638241477) (lf 747674507313201164) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 1126007667169984548) (lf 3424553) (lf 3424553))) (node (node (lf 270365) (lf 1144014371850010678) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 675618011645919246) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974385) (lf 78068681310222) (lf 1974385) (lf 1974385)) (node (lf 3539287) (lf 1126007667169984562) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1188989886728962057) (lf 810727102260609040) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 105015105872015) (lf 5829873768000938803216) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (node (lf 140204713140443) (lf 9076545764274534137878) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 113261375783055) (lf 1080949679992627228) (lf 113261375783055) (lf 113261375783055)) (node (lf 135801968320663) (lf 6198817663272125448220) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978131) (lf 9076897037348888281096) (lf 67626206978131) (lf 67626206978131)) (node (lf 3244303) (lf 7305793443383040573466) (lf 3244303) (lf 3244303))) (node (node (lf 32437673615371) (lf 1080958479508570156) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091037) (lf 9371873823335123632168) (lf 16980091037) (lf 16980091037)) (node (lf 62129453998121) (lf 7748515293456293724172) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 134148204101668) (lf 3309875) (lf 3309875))) (node (node (lf 819750800968704162) (lf 927851479636181059) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 118211393167559) (lf 1107967980363235350) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727597867061) (lf 9076545759876487626766) (lf 68727597867061) (lf 68727597867061)) (node (lf 3260771) (lf 134148204101682) (lf 3260771) (lf 3260771)))) (node (node (node (lf 106507) (lf 734172511369134104) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 7526983229984559317008) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954113170) (lf 9224065665972369047560) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 114852675792886373586534460) (lf 9224254824853300346902) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10403111059) (lf 918823944785068062) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 7896026204447548293148) (lf 8120639513) (lf 8120639513)) (node (lf 8389369941) (lf 5682272791614206427148) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 9076743924857162055706) (lf 3375385) (lf 3375385))) (node (node (lf 120409073868947) (lf 981880387217866798) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 9371756731943835041836) (lf 17114325179) (lf 17114325179)) (node (lf 8855486620552901755048) (lf 9003056020057410568204) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227973) (lf 8560172046994641551398) (lf 3227973) (lf 3227973))) (node (node (lf 128104984289447) (lf 1135019264605519939) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101424440460528091144) (lf 882796795087323174) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9298276040563618513076) (lf 9224254820455253835790) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178869) (lf 9224317900536851087428) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9887797121271134789642) (lf 963859940656201752) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 31339638579237) (lf 5829873772398985314328) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 9076545756577952743432) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783935) (lf 1107967979624955926) (lf 17114783935) (lf 17114783935))) (node (node (lf 47832447049751) (lf 810740302842593320) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840795) (lf 9150359766565317345310) (lf 3959840795) (lf 3959840795)) (node (lf 778321) (lf 7748326142271943819276) (lf 778321) (lf 778321)) (node (lf 3490079) (lf 1107976775717404708) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 1135006073083625524) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 9371900851529957670964) (lf 1564861) (lf 1564861)) (node (lf 13429734148749316948012) (lf 675618016679084046) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3457357) (lf 1044926380263669798) (lf 3457357) (lf 3457357))) (node (node (lf 7181017099) (lf 1144030864524427348) (lf 7181017099) (lf 7181017099)) (node (lf 14631420108) (lf 945864778902454305) (lf 14631420108) (lf 14631420108)) (node (lf 140204310421687) (lf 1098956382189486094) (lf 140204310421687) (lf 140204310421687)) (node (lf 3539321) (lf 1044943972449714246) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 10872832132) (lf 102265520676922) (lf 1099005860212736104) (lf 10872832132)) (node (lf 103365905588364) (lf 5756068777307456864272) (lf 103365905588364) (lf 103365905588364)) (node (lf 13893165199) (lf 7305550239107557474312) (lf 13893165199) (lf 13893165199)) (node (lf 1121531563521933496) (lf 945838390623109142) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 43433863536651) (lf 837759151358033948) (lf 43433863536651) (lf 43433863536651)) (node (lf 34638307680279) (lf 7895963151853741735960) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761493) (lf 9224263824355973709832) (lf 1761493) (lf 1761493)) (node (lf 3482023) (lf 747682207786909722) (lf 3482023) (lf 3482023))) (node (node (lf 3825410071) (lf 819749701120606252) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 7379472340983537303592) (lf 4094009373) (lf 4094009373)) (node (lf 16577798375) (lf 747674511205515276) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 1098987168514752548) (lf 3244331) (lf 3244331))) (node (node (lf 29140078370853) (lf 927843783054745658) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 882783596853862414) (lf 125907840311429) (lf 125907840311429)) (node (lf 13577380161131920359472) (lf 1044913185855143950) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539291) (lf 1098987168514752562) (lf 3539291) (lf 3539291)))) (node (node (node (lf 92919001325701) (lf 900799095143686160) (lf 92919001325701) (lf 92919001325701)) (node (lf 855780697969049742) (lf 6862891436130552741904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1522266157712302146) (lf 9002686722688942260232) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1144052860663513306) (lf 945838390623223830) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 44531361898505) (lf 1144000075715338268) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986675685179542) (lf 7379409283991684235292) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765696389844770185298) (lf 5682236762817187397644) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3440913) (lf 9002893898167406329882) (lf 3440913) (lf 3440913))) (node (node (lf 10404368998033204142090) (lf 1135001675037114412) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341807) (lf 6641611587432091074604) (lf 4228341807) (lf 4228341807)) (node (lf 1621361843598065704) (lf 9076680866765797359628) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359035) (lf 1126034055449444388) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 1080973872671359048) (lf 1384489) (lf 1384489)) (node (lf 126457663258823) (lf 891797393312587802) (lf 126457663258823) (lf 126457663258823)) (node (lf 1675407239156768820) (lf 945833992576712718) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3211625) (lf 1126034055449444402) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1155085) (lf 756694357796782104) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9297870661063897497616) (lf 11879686313) (lf 11879686313)) (node (lf 5704933445) (lf 891787497707962376) (lf 5704933445) (lf 5704933445)) (node (lf 139105000128700) (lf 9002902903167637831702) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 3557007385) (lf 963859941058854942) (lf 3557007385) (lf 3557007385)) (node (lf 16711622839) (lf 6862945487022662680606) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 7231799293808627335180) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 9076843004048964386842) (lf 3522841) (lf 3522841))) (node (node (lf 981886983952621714) (lf 1144009973803499566) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 9298113870836938735660) (lf 12819226783) (lf 12819226783)) (node (lf 8255283307) (lf 1107962482066817036) (lf 8255283307) (lf 8255283307)) (node (lf 3162439) (lf 9224254833649393369126) (lf 3162439) (lf 3162439))) (node (node (lf 128104984289417) (lf 1080977171206242382) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512069) (lf 108856349179937) (lf 13490512069) (lf 13490512069)) (node (lf 9298276040562678857908) (lf 9002902898769591320590) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3162487) (lf 9224416979728653418564) (lf 3162487) (lf 3162487)))) (node (node (node (lf 112711552868493) (lf 1080953530968047640) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187621) (lf 6346391613663047041048) (lf 3557187621) (lf 3557187621)) (node (lf 12618104422856248672326) (lf 945830694041829384) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1056889) (lf 9224480004834669281302) (lf 1056889) (lf 1056889))) (node (node (lf 10256777044239291973655) (lf 900812289283219496) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 94905178124558541550665754) (lf 7527055295275178770462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 663585) (lf 9076491715581447454732) (lf 663585) (lf 663585)) (node (lf 3227941) (lf 115454224252964) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550798350) (lf 837769590745808950) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 9298077857433082495048) (lf 1548465) (lf 1548465)) (node (lf 16175128751) (lf 693632410356760590) (lf 16175128751) (lf 16175128751)) (node (lf 3457359) (lf 1098969576329019430) (lf 3457359) (lf 3457359))) (node (node (lf 7181131787) (lf 1117010366271782998) (lf 7181131787) (lf 7181131787)) (node (lf 1786062) (lf 5239505895649074839560) (lf 1786062) (lf 1786062)) (node (lf 9372063017957968363702) (lf 9224470993237368012814) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 3277179) (lf 1098987168515063878) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 1122313) (lf 702640711203520528) (lf 9224480049914646020200) (lf 1122313)) (node (lf 1433647) (lf 6420151563962208682000) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 9002650693891923230728) (lf 7583965263) (lf 7583965263)) (node (lf 68727732002907) (lf 1107967979624366102) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 9961593105863934074890) (lf 918823944650850332) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65425170161703) (lf 6715425574329711493144) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745097) (lf 9076743914961557405704) (lf 1745097) (lf 1745097)) (node (lf 3211529) (lf 882790193923768346) (lf 3211529) (lf 3211529))) (node (node (lf 12416393353) (lf 918828892922937388) (lf 12416393353) (lf 12416393353)) (node (lf 12685107373) (lf 7822203205952626606120) (lf 12685107373) (lf 12685107373)) (node (lf 1892551) (lf 891789696731332620) (lf 1892551) (lf 1892551)) (node (lf 3391789) (lf 115455969345572) (lf 3391789) (lf 3391789))) (node (node (lf 160532187676709) (lf 981886984287633466) (lf 160532187676709) (lf 160532187676709)) (node (lf 1026937276696404100) (lf 1044913185855119374) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16846332147) (lf 1125977980355772430) (lf 16846332147) (lf 16846332147)) (node (lf 3440993) (lf 115455969345586) (lf 3440993) (lf 3440993)))) (node (node (node (lf 110512261177481) (lf 927820693310562320) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719377) (lf 8043483056850111528976) (lf 3288719377) (lf 3288719377)) (node (lf 120410819158163) (lf 6125012661583527231496) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144052310303523002) (lf 1107967979624480790) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 79724190736521) (lf 783713201077731358) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 7895918118056491204636) (lf 3825655861) (lf 3825655861)) (node (lf 14698569883) (lf 7231763265011608305676) (lf 14698569883) (lf 14698569883)) (node (lf 3178773) (lf 8560181047596826542106) (lf 3178773) (lf 3178773))) (node (node (lf 102815008792731) (lf 819750800632234030) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 132506789388457) (lf 891789699281633292) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408193) (lf 945847186716246054) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241189) (lf 1135017068199903304) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 108856349065249) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104664576213) (lf 1107963581577969678) (lf 139104664576213) (lf 139104664576213)) (node (lf 3342701) (lf 891820485607211076) (lf 3342701) (lf 3342701)))) (node (node (node (lf 42334217674763) (lf 810737553325326360) (lf 42334217674763) (lf 42334217674763)) (node (lf 16174686377) (lf 7379472327789397770256) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 1098953083654012936) (lf 16443416787) (lf 16443416787)) (node (lf 69827243728991) (lf 945838392368316438) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 151736094523416) (lf 1080950779504255006) (lf 151736094523416) (lf 151736094523416)) (node (lf 12416524441) (lf 7895963155152276619294) (lf 12416524441) (lf 12416524441)) (node (lf 6376087583) (lf 675616917167456268) (lf 6376087583) (lf 6376087583)) (node (lf 3293467) (lf 1125984577426128922) (lf 3293467) (lf 3293467))) (node (node (lf 6241361933) (lf 900818892459933748) (lf 6241361933) (lf 6241361933)) (node (lf 516145) (lf 7896026217641687826484) (lf 516145) (lf 516145)) (node (lf 68726792478797) (lf 5682272792713718054926) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342663) (lf 9002902911963730853926) (lf 3342663) (lf 3342663))) (node (node (lf 1044931881915957384) (lf 1135020366734786638) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13490512009) (lf 891820483057057825) (lf 13490512009) (lf 13490512009)) (node (lf 66528440148023) (lf 945833994321805326) (lf 66528440148023) (lf 66528440148023)) (node (lf 3277175) (lf 9076897070334237114436) (lf 3277175) (lf 3277175)))) (node (node (node (lf 774704907479523460) (lf 1144003925751349272) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64325524299813) (lf 7379409281792660979736) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038389123694614) (lf 1107960283043086344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195139) (lf 891797393312612378) (lf 3195139) (lf 3195139))) (node (node (lf 100615985504407) (lf 963862690173468712) (lf 100615985504407) (lf 100615985504407)) (node (lf 137451705696443) (lf 7379508364282998194206) (lf 137451705696443) (lf 137451705696443)) (node (lf 1892581) (lf 882782497342259212) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 135247849472036) (lf 3162407) (lf 3162407))) (node (node (lf 105014032031887) (lf 954863187500105782) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 74770146402312) (lf 581699) (lf 581699)) (node (lf 17114652879) (lf 7305604285601620901902) (lf 17114652879) (lf 17114652879)) (node (lf 3195219) (lf 9224471006431507546150) (lf 3195219) (lf 3195219))) (node (node (lf 1342130966965354506) (lf 1117012565295038554) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 59928551661581) (lf 630578717978099720) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528440393833) (lf 693636809342795798) (lf 66528440393833) (lf 66528440393833)) (node (lf 3416479) (lf 9224471024023693590598) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 40134926082057) (lf 774708755769425936) (lf 9224480056511715786868) (lf 40134926082057)) (node (lf 11142112670088899641358) (lf 7895891089861657165840) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448785) (lf 675614713312362504) (lf 5436448785) (lf 5436448785)) (node (lf 13946306041455445884986) (lf 7305658333195195957270) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 113811198713999) (lf 954852741669879836) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669463) (lf 7896017195049270280216) (lf 135802102669463) (lf 135802102669463)) (node (lf 1646745) (lf 9224416946743304585224) (lf 1646745) (lf 1646745)) (node (lf 3293453) (lf 84669643505690) (lf 3293453) (lf 3293453))) (node (node (lf 32437673631771) (lf 954857689941966892) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 7896017203845363302440) (lf 12685058205) (lf 12685058205)) (node (lf 15503777959) (lf 1098955282677383180) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 127550597431332) (lf 3162419) (lf 3162419))) (node (node (lf 161631833489447) (lf 1135009371618508858) (lf 161631833489447) (lf 161631833489447)) (node (lf 12027664488512367419458) (lf 882787994900373526) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16846315731) (lf 7748380186566983991310) (lf 16846315731) (lf 16846315731)) (node (lf 3539297) (lf 127550597431346) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900812294652502148) (lf 963849490866397200) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7583703085) (lf 6420178585559972954128) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970954121427) (lf 7748326140072920563720) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727732019261) (lf 8560172038198548529174) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 79724123619464) (lf 837759151492251678) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 6641602571436743295004) (lf 3825639449) (lf 3825639449)) (node (lf 6241869909) (lf 639588120148426764) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 9224263834251578359834) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 918829992434565166) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 8043591158634331406380) (lf 8523341855) (lf 8523341855)) (node (lf 132506789159081) (lf 945832894810177548) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522881) (lf 1107976775717503014) (lf 3522881) (lf 3522881))) (node (node (lf 89462576903014139050622984) (lf 963882481382768716) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120453641) (lf 7248052257) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905641074869) (lf 8560172033800502018062) (lf 136905641074869) (lf 136905641074869)) (node (lf 3457393) (lf 8560235113882099269700) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217805837) (lf 900809545872900120) (lf 42334217805837) (lf 42334217805837)) (node (lf 168228903354419) (lf 7822230214356251344912) (lf 168228903354419) (lf 168228903354419)) (node (lf 1761367) (lf 7305658325498614562824) (lf 1761367) (lf 1761367)) (node (lf 14093889002893308837950) (lf 1044917584170647574) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1237015) (lf 774711505823563816) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 6125012663782550487052) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 945847186716147748) (lf 3359007) (lf 3359007))) (node (node (lf 10537353356) (lf 963869287243235380) (lf 10537353356) (lf 10537353356)) (node (lf 466977) (lf 9297996781644673400884) (lf 466977) (lf 466977)) (node (lf 68727060930605) (lf 7231799294908138962958) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457353) (lf 945847188461338662) (lf 3457353) (lf 3457353))) (node (node (lf 3154485259) (lf 1080980469741125716) (lf 3154485259) (lf 3154485259)) (node (lf 128106595131529) (lf 1098986069003108385) (lf 128106595131529) (lf 128106595131529)) (node (lf 1684415537855774774) (lf 1044913186124136462) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3424633) (lf 945864780647383110) (lf 3424633) (lf 3424633)))) (node (node (node (lf 918828892453707908) (lf 756694358065217564) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134153036562613) (lf 7895918115857467949080) (lf 134153036562613) (lf 134153036562613)) (node (lf 16577650887) (lf 8560172030501967134728) (lf 16577650887) (lf 16577650887)) (node (lf 3260675) (lf 1098962979258662938) (lf 3260675) (lf 3260675))) (node (node (lf 118209782210711) (lf 1116985077504344104) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 9297969747952281223198) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 76973061996556) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 1044942872669356068) (lf 3309863) (lf 3309863))) (node (node (lf 104464276209814) (lf 1080963977066709046) (lf 104464276209814) (lf 104464276209814)) (node (lf 11953868503918762827842) (lf 76968230133772) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 139654084739246) (lf 9002704740385986658318) (lf 139654084739246) (lf 139654084739246)) (node (lf 3342675) (lf 1044942872669356082) (lf 3342675) (lf 3342675))) (node (node (lf 7315267629) (lf 1117024657037197379) (lf 7315267629) (lf 7315267629)) (node (lf 1695823) (lf 630578721870413832) (lf 1695823) (lf 1695823)) (node (lf 13872528070710125199416) (lf 693636813235109910) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 3383707) (lf 9076843034835289964626) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 9076897078030818508882) (lf 1204357)) (node (lf 33538124849165) (lf 1144050655733727352) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322848423588720590862) (lf 6124958618387998687240) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16712114409) (lf 82466727821334) (lf 16712114409) (lf 16712114409))) (node (node (lf 43433863553039) (lf 810733699330375708) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 7379454317788934766616) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 8560181037701221892104) (lf 135804116164759) (lf 135804116164759)) (node (lf 3350935) (lf 7305658335394219212826) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851410) (lf 783720897659125804) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 7896107270340352737310) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 7231871351402665394188) (lf 16443547845) (lf 16443547845)) (node (lf 3522857) (lf 945864778902454308) (lf 3522857) (lf 3522857))) (node (node (lf 270361) (lf 900822190994817082) (lf 270361) (lf 270361)) (node (lf 125908377215173) (lf 693632410155433998) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129722695761) (lf 882783596853886990) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359067) (lf 945864778902454322) (lf 3359067) (lf 3359067)))) (node (node (node (lf 84122371432581) (lf 819744752043212816) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819226791) (lf 6198808649475800924176) (lf 12819226791) (lf 12819226791)) (node (lf 50033618231379) (lf 7748308125674411048968) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140411) (lf 9224119716864478986262) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 113261375897743) (lf 1116982328255512604) (lf 113261375897743) (lf 113261375897743)) (node (lf 855785096552431766) (lf 6346391615862070296604) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51133398278171) (lf 9224470989938833129480) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260687) (lf 7748515301152875118618) (lf 3260687) (lf 3260687))) (node (node (lf 50029859659787) (lf 1080958476085649452) (lf 50029859659787) (lf 50029859659787)) (node (lf 9298010295745849426076) (lf 7896161319033439420456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500509225) (lf 8560172032700990390284) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 135247849947172) (lf 3326259) (lf 3326259))) (node (node (lf 1035923583082487970) (lf 954873083104755784) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 127008023109831) (lf 84664811528218) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528305913909) (lf 9224119712466432475150) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309923) (lf 135247849947186) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1812062219) (lf 702645109250031640) (lf 1812062219) (lf 1812062219)) (node (lf 11879702697) (lf 7822131135164449013776) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 747672307484622856) (lf 1744981) (lf 1744981)) (node (lf 139105067245757) (lf 7748524306153106620438) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161207443) (lf 927831144039825438) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 7822320292945868685340) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 675616912335618060) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 9224317877447106904090) (lf 3424537) (lf 3424537))) (node (node (lf 837756402579759250) (lf 1116988376039227438) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 9150634525732254580904) (lf 9076842996352382992396) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260741) (lf 882796793678037030) (lf 3260741) (lf 3260741))) (node (node (lf 101716168335497) (lf 1144026466477916236) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532526851584983048) (lf 891803990382395425) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9298276040563618382004) (lf 7748524301755060109326) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3277173) (lf 1044942872938086468) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112709673787525) (lf 963853888912908312) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661834789) (lf 6346382606463792283672) (lf 33538661834789) (lf 33538661834789)) (node (lf 65427317907527) (lf 9224119709167897591816) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204511772862) (lf 1125982378402873366) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1252030385236410391) (lf 819747502097350696) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8254873651) (lf 6641611579735509680158) (lf 8254873651) (lf 8254873651)) (node (lf 778273) (lf 8559982881516640485388) (lf 778273) (lf 778273)) (node (lf 3522847) (lf 1125991174495322148) (lf 3522847) (lf 3522847))) (node (node (lf 17044242358287) (lf 1144013272338382900) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 9298122882434240004148) (lf 1564857) (lf 1564857)) (node (lf 13429788191944845393964) (lf 9002686725987477143566) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3490125) (lf 9003056034351061729318) (lf 3490125) (lf 3490125))) (node (node (lf 3959808011) (lf 1144030862041055299) (lf 3959808011) (lf 3959808011)) (node (lf 14631420108) (lf 945864782056669254) (lf 14631420108) (lf 14631420108)) (node (lf 140204310323415) (lf 1107963581578444814) (lf 140204310323415) (lf 140204310323415)) (node (lf 3187075) (lf 9003056051943247773766) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 9463472261) (lf 734170311808974864) (lf 1108013059601694824) (lf 9463472261)) (node (lf 12617908397) (lf 5829855753602429288464) (lf 12617908397) (lf 12617908397)) (node (lf 1695887) (lf 7748272096877392019464) (lf 1695887) (lf 1695887)) (node (lf 2056315) (lf 1044917583901655062) (lf 2056315) (lf 2056315))) (node (node (lf 43433863667727) (lf 837755297094647836) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 9371702677753190219800) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761481) (lf 8560235080896750436360) (lf 1761481) (lf 1761481)) (node (lf 3514795) (lf 9002758790178584969242) (lf 3514795) (lf 3514795))) (node (node (lf 10330428900450345598984) (lf 837764099630121004) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107757) (lf 7822194198753371848744) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 9076545758776975998988) (lf 15638257863) (lf 15638257863)) (node (lf 3260715) (lf 1107994367903711268) (lf 3260715) (lf 3260715))) (node (node (lf 1315079681447624741) (lf 954865386523361338) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1026937276964864197) (lf 891790796242821134) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16175145137) (lf 78072573624334) (lf 16175145137) (lf 16175145137)) (node (lf 3318163) (lf 1107994367903711282) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370117) (lf 918823943845543952) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 7379400270195359711248) (lf 1450033) (lf 1450033)) (node (lf 1522266157846519874) (lf 9076473698983914684424) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1144052860663513274) (lf 1044917583901769750) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 82209907429036952849072140) (lf 756694358199435294) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 7526983236581629083676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 639588115316588556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457297) (lf 9076680874462378754074) (lf 3457297) (lf 3457297))) (node (node (lf 10404369013426366930954) (lf 1135001672419401772) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341791) (lf 6715425585324827770924) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803303) (lf 9224254819355742208012) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 1126035154961088548) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 1080973869248479299) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200129735) (lf 91262015537185) (lf 126458200129735) (lf 126458200129735)) (node (lf 1675405039931916340) (lf 1044913185855258638) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3309929) (lf 1126035154961088562) (lf 3309929) (lf 3309929)))) (node (node (node (lf 15944059559947) (lf 774708756306296856) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686289) (lf 6346436645261274316816) (lf 11879686289) (lf 11879686289)) (node (lf 7852433491) (lf 945830694041714696) (lf 7852433491) (lf 7852433491)) (node (lf 16980590780) (lf 9076689879462610255894) (lf 16980590780) (lf 16980590780))) (node (node (lf 5704491033) (lf 963857187447791646) (lf 5704491033) (lf 5704491033)) (node (lf 12416622761) (lf 7379454321087469649950) (lf 12416622761) (lf 12416622761)) (node (lf 6376087639) (lf 7305586270103599759372) (lf 6376087639) (lf 6376087639)) (node (lf 3195163) (lf 9224416956638909235226) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9298276000423524368428) (lf 17114325167) (lf 17114325167)) (node (lf 893035) (lf 1125976880844734476) (lf 893035) (lf 893035)) (node (lf 3211591) (lf 7748524314949199642662) (lf 3211591) (lf 3211591))) (node (node (lf 128105521160329) (lf 1080977167783411779) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 127550328553505) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023543) (lf 9076689875064563744782) (lf 2023543) (lf 2023543)) (node (lf 3211639) (lf 1098986069003436100) (lf 3211639) (lf 3211639)))) (node (node (node (lf 112710479093893) (lf 1116982327987077144) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412517) (lf 6420178589958019465240) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 1044909887320375304) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1056881) (lf 747682203089272858) (lf 1056881) (lf 1056881))) (node (node (lf 1252047979033116695) (lf 918826693899681832) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001394393243) (lf 7822203200455068467230) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084340327048937504) (lf 9224065668171392303116) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3260709) (lf 127550328553508) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614550765582) (lf 900819991971561526) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 8855365006862502707272) (lf 1515697) (lf 1515697)) (node (lf 17114734799) (lf 6125012664882062114830) (lf 17114734799) (lf 17114734799)) (node (lf 3490127) (lf 1107976775717978150) (lf 3490127) (lf 3490127))) (node (node (lf 1342104577880981514) (lf 1135024764781297750) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1679437) (lf 5682227753418909384712) (lf 1679437) (lf 1679437)) (node (lf 9150697582724241866934) (lf 9224480000436622770190) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3342715) (lf 1107994367904022598) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 22541666230281) (lf 734173610343907344) (lf 1108019656671527020) (lf 22541666230281)) (node (lf 3288719375) (lf 6641512492847125954576) (lf 3288719375) (lf 3288719375)) (node (lf 5436465169) (lf 9076437670186895654920) (lf 5436465169) (lf 5436465169)) (node (lf 68727731871803) (lf 1125982378402283542) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9961593105864873598986) (lf 918820090991370268) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65424633159703) (lf 6862999526919656341528) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040021) (lf 1044909887589253128) (lf 2040021) (lf 2040021)) (node (lf 3326217) (lf 891797393312727066) (lf 3326217) (lf 3326217))) (node (node (lf 101165338640520) (lf 918828887084392492) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685107357) (lf 7379508369780556333096) (lf 12685107357) (lf 12685107357)) (node (lf 1892519) (lf 945832893065084940) (lf 1892519) (lf 1892519)) (node (lf 3522861) (lf 1098993765584617508) (lf 3522861) (lf 3522861))) (node (node (lf 1368103) (lf 1080966176089964602) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 78072573599758) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443662547) (lf 747675606824828942) (lf 16443662547) (lf 16443662547)) (node (lf 3473761) (lf 1098993765584617522) (lf 3473761) (lf 3473761)))) (node (node (node (lf 756688309946753156) (lf 954852740864573456) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7583703087) (lf 9150287701274697891856) (lf 7583703087) (lf 7583703087)) (node (lf 133605361377491) (lf 693629112761401352) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072701) (lf 1125982378402398230) (lf 2072701) (lf 2072701))) (node (node (lf 97316511015053) (lf 810737553727979550) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 8855148809891132719132) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855771) (lf 7305550241306580729868) (lf 138003407855771) (lf 138003407855771)) (node (lf 3277077) (lf 891797395863027738) (lf 3277077) (lf 3277077))) (node (node (lf 120407194837147) (lf 837765199141748782) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 7600869300864496861228) (lf 8523341879) (lf 8523341879)) (node (lf 136904835899561) (lf 9002902897670079692812) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440961) (lf 1044926379994791974) (lf 3440961) (lf 3440961))) (node (node (lf 26940786663433) (lf 1135017065582231619) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 115454224138273) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028069) (lf 1125977980355887118) (lf 139104933028069) (lf 139104933028069)) (node (lf 3285391) (lf 9002902928456405270596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 24740957921293) (lf 819744752580083736) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 7822194185559232315408) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 1125974681820889096) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093889002893577470014) (lf 9002956946363166375958) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 151738242007064) (lf 1116982328389730334) (lf 151738242007064) (lf 151738242007064)) (node (lf 16711622825) (lf 6420241643651337650206) (lf 16711622825) (lf 16711622825)) (node (lf 6376054863) (lf 9002686724887965515788) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 91262820859940) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280076) (lf 918833290969448500) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516129) (lf 8043600170231632674868) (lf 516129) (lf 516129)) (node (lf 68726792478765) (lf 675618011847245838) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375433) (lf 9076689888258703278118) (lf 3375433) (lf 3375433))) (node (node (lf 1044936279962468488) (lf 1144027565989544014) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 891820487016497220) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826975031351) (lf 9002956941965119864846) (lf 69826975031351) (lf 69826975031351)) (node (lf 3309943) (lf 9224471022924181962820) (lf 3309943) (lf 3309943)))) (node (node (node (lf 918820095555379332) (lf 1143997876692082712) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852171301) (lf 7526983234382605828120) (lf 7852171301) (lf 7852171301)) (node (lf 14430134471) (lf 1125974681821003784) (lf 14430134471) (lf 14430134471)) (node (lf 3219847) (lf 945840589646364698) (lf 3219847) (lf 3219847))) (node (node (lf 118208171548823) (lf 981877088682983464) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004373065261210) (lf 7600869293167915466782) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1990885) (lf 891789696731217932) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 137447141163044) (lf 3211559) (lf 3211559))) (node (node (lf 105014031999119) (lf 954863182198366262) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 74775448141832) (lf 680003) (lf 680003)) (node (lf 15503843503) (lf 7748326143371455447054) (lf 15503843503) (lf 15503843503)) (node (lf 3227987) (lf 9224480013630762303526) (lf 3227987) (lf 3227987))) (node (node (lf 1342130966965370890) (lf 1135026963804553306) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 12249124504285802504204) (lf 7231754255613330292744) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13872528070710259515496) (lf 7231817313704694988822) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3506557) (lf 9224480031222948347974) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1188972293469110281) (lf 774698305241579536) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 97318524477583) (lf 8043465042451602014224) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 6124994647185017716744) (lf 7583965257) (lf 7583965257)) (node (lf 13946297033705294348346) (lf 7748380190965030502422) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 113811198828687) (lf 963859940924637212) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642742935) (lf 9297969744653746339864) (lf 105015642742935) (lf 105015642742935)) (node (lf 2039961) (lf 1098953083654602760) (lf 2039961) (lf 2039961)) (node (lf 3326221) (lf 1098962979258777626) (lf 3326221) (lf 3326221))) (node (node (lf 50029859676187) (lf 954857684640227372) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 9371756729744811786280) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 1107962482066341900) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 1099005860212703268) (lf 3195187) (lf 3195187))) (node (node (lf 161631833538599) (lf 1144016570873266234) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468216364308684866) (lf 882787998994300950) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1126035163149394130) (lf 8560036925811680657422) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3162467) (lf 1099005860212703282) (lf 3162467) (lf 3162467)))) (node (node (node (lf 900812294652559497) (lf 981874338628845584) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288670225) (lf 6641539514444890226704) (lf 3288670225) (lf 3288670225)) (node (lf 981902380739747986) (lf 8559982879317617229832) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 114852675792889672658419772) (lf 882787997585014806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 96766755192972) (lf 837756396606275614) (lf 96766755192972) (lf 96766755192972)) (node (lf 8120639541) (lf 7822194192156302082076) (lf 8120639541) (lf 8120639541)) (node (lf 8389369947) (lf 9002650696090946486284) (lf 8389369947) (lf 8389369947)) (node (lf 3277079) (lf 8560235090792355086362) (lf 3277079) (lf 3277079))) (node (node (lf 102815008776339) (lf 927837191689322542) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 8855247897879028072492) (lf 12819325111) (lf 12819325111)) (node (lf 136904835670185) (lf 9002956940865608237068) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 1125991174495420454) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678582280) (lf 1080976071694614604) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 135247849357345) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104664461525) (lf 882783599538503694) (lf 139104664461525) (lf 139104664461525)) (node (lf 3482023) (lf 945863681135755332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9887652997286160605194) (lf 927831143637172248) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 168229171789875) (lf 7822257235954015617040) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232641470535) (lf 7748380183268449107976) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114816759) (lf 9003056025554968707094) (lf 17114816759) (lf 17114816759))) (node (node (lf 30238650343447) (lf 774711499381112872) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341811) (lf 7822194193255813709854) (lf 4228341811) (lf 4228341811)) (node (lf 6375989279) (lf 693631311784656908) (lf 6375989279) (lf 6375989279)) (node (lf 3408159) (lf 1044926379994693668) (lf 3408159) (lf 3408159))) (node (node (lf 12617752730) (lf 981883685752750132) (lf 12617752730) (lf 12617752730)) (node (lf 1056825) (lf 7822320306140008218676) (lf 1056825) (lf 1056825)) (node (lf 62129722466349) (lf 7305586271203111387150) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490121) (lf 9002956955159259398182) (lf 3490121) (lf 3490121))) (node (node (lf 7181033517) (lf 1117009266760155220) (lf 7181033517) (lf 7181033517)) (node (lf 15638012041) (lf 1098986069875916868) (lf 15638012041) (lf 15638012041)) (node (lf 140204444672215) (lf 9003056021156922195982) (lf 140204444672215) (lf 140204444672215)) (node (lf 3449251) (lf 9002956972751445442630) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171471) (lf 774708756574732316) (lf 1171471) (lf 1171471)) (node (lf 16376070325) (lf 8855148807692109463576) (lf 16376070325) (lf 16376070325)) (node (lf 14430036119) (lf 882780301003620360) (lf 14430036119) (lf 14430036119)) (node (lf 3285391) (lf 1107970178647621658) (lf 3285391) (lf 3285391))) (node (node (lf 819742003801809042) (lf 1116985074618228776) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124085) (lf 7379517371482252951582) (lf 4094124085) (lf 4094124085)) (node (lf 1990819) (lf 1098955282677268492) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 107759387836452) (lf 3326247) (lf 3326247))) (node (node (lf 104464276209806) (lf 1116992774085738550) (lf 104464276209806) (lf 104464276209806)) (node (lf 1459208065542299714) (lf 882782497342234636) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 131956832059566) (lf 9076491716680959082510) (lf 131956832059566) (lf 131956832059566)) (node (lf 3359063) (lf 107759387836466) (lf 3359063) (lf 3359063))) (node (node (lf 3020201997) (lf 1135039058432458864) (lf 3020201997) (lf 3020201997)) (node (lf 44535523106831) (lf 9076428662987640897544) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775554793) (lf 9002704744784033169430) (lf 136905775554793) (lf 136905775554793)) (node (lf 3408255) (lf 9224416987425234813010) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 1335429) (lf 94568939282476) (lf 9224471030620763357266) (lf 1335429)) (node (lf 59926403915789) (lf 1144052854756982908) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504253957890424846) (lf 639585917232857096) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 16712114361) (lf 882787994900398102) (lf 16712114361) (lf 16712114361))) (node (node (lf 25840603750411) (lf 819744752848519196) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508519) (lf 7600815246673852039192) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 891787500258377736) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 7748380193164053757978) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 810742501865848876) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 7896161313535881281566) (lf 4094074909) (lf 4094074909)) (node (lf 134155989721284) (lf 7305658327697637818380) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162411) (lf 1044943972181000228) (lf 3162411) (lf 3162411))) (node (node (lf 270353) (lf 918836589504331834) (lf 270353) (lf 270353)) (node (lf 125908377247941) (lf 78068681285646) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129722695729) (lf 891790796242845710) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391835) (lf 1044943972181000242) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92918464454789) (lf 837759150552727568) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745419407) (lf 6420169578360718196752) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078758056002) (lf 8559964864919107715080) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139105067032763) (lf 882787994900512790) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1187857) (lf 1116978477548462108) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 6420178592157042720796) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232909905947) (lf 9224479997138087886856) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 8560172040397571784730) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 1116987276527599660) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 9371900844932887904296) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098120) (lf 882782500026875916) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359031) (lf 137447141638180) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981128999074) (lf 963880282359513160) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1035945575865450695) (lf 84665751052314) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727329169461) (lf 882783596854001678) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342691) (lf 137447141638194) (lf 3342691) (lf 3342691)))) (node (node (node (lf 122891) (lf 734173610880778264) (lf 122891) (lf 122891)) (node (lf 11879702673) (lf 7895918111459421437968) (lf 11879702673) (lf 11879702673)) (node (lf 6241820755) (lf 74770146426888) (lf 6241820755) (lf 6241820755)) (node (lf 16980590836) (lf 8560181045397803286550) (lf 16980590836) (lf 16980590836))) (node (node (lf 14161240211) (lf 927828389891956766) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 6346436652957855711262) (lf 12416639145) (lf 12416639145)) (node (lf 8389369933) (lf 6124994649384040972300) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 1044919783193903130) (lf 3473689) (lf 3473689))) (node (node (lf 981871590655615122) (lf 1135002774548742190) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 9150666052579047833768) (lf 9224416948942327840780) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293509) (lf 9002893904764476096550) (lf 3293509) (lf 3293509))) (node (node (lf 128105521160359) (lf 963883580894396494) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532530700077023240) (lf 891803994342080550) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9150688575524852891828) (lf 8560181040999756775438) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3309941) (lf 9003056050843736145988) (lf 3309941) (lf 3309941)))) (node (node (node (lf 95118293082253) (lf 981874339165716504) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074931) (lf 7379400274593406222360) (lf 4094074931) (lf 4094074931)) (node (lf 65427317907479) (lf 882780298319118344) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056895) (lf 9076897045045469675542) (lf 1056895) (lf 1056895))) (node (node (lf 1252047977422454807) (lf 837761900606865448) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67623924949019) (lf 6862972508620426952734) (lf 67623924949019) (lf 67623924949019)) (node (lf 1056861) (lf 693631315676971020) (lf 1056861) (lf 1056861)) (node (lf 3178789) (lf 107756703334436) (lf 3178789) (lf 3178789))) (node (node (lf 52228882915343) (lf 1144013269854871604) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 7896107283534492270646) (lf 1564849) (lf 1564849)) (node (lf 17114734823) (lf 9076473702282449567758) (lf 17114734823) (lf 17114734823)) (node (lf 3359055) (lf 9076843010646034153510) (lf 3359055) (lf 3359055))) (node (node (lf 7181131823) (lf 981902377450422358) (lf 7181131823) (lf 7181131823)) (node (lf 1687756) (lf 108858899480609) (lf 1687756) (lf 1687756)) (node (lf 140204310192311) (lf 1125977980356362254) (lf 140204310192311) (lf 140204310192311)) (node (lf 3219847) (lf 9076843028238220197958) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 13221568645) (lf 684626312694005776) (lf 1126027458379612264) (lf 13221568645)) (node (lf 11812577420) (lf 6198790635077291409424) (lf 11812577420) (lf 11812577420)) (node (lf 13893165199) (lf 8559928836122088685576) (lf 13893165199) (lf 13893165199)) (node (lf 69827377979483) (lf 82470620135446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 9961448981879765196810) (lf 900809546141335580) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633258023) (lf 6641602569237720039448) (lf 65424633258023) (lf 65424633258023)) (node (lf 2040023) (lf 945830695786921992) (lf 2040023) (lf 2040023)) (node (lf 3547567) (lf 9076545766473557393434) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 900814494413422636) (lf 10268893321) (lf 10268893321)) (node (lf 8389107741) (lf 6641611585233067819048) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 9224119711366920847372) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 1126008766681628708) (lf 3309867) (lf 3309867))) (node (node (lf 160531650773029) (lf 963872585778118714) (lf 160531650773029) (lf 160531650773029)) (node (lf 954875284611965060) (lf 891790800202547214) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16175136944) (lf 1098956382188896270) (lf 16175136944) (lf 16175136944)) (node (lf 3375457) (lf 1126008766681628722) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92919001391241) (lf 918813493921603600) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719405) (lf 7822122127965194256400) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 9224047651573859532808) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144052860663316666) (lf 82470620250134) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 82209907429036952849072136) (lf 774708756708950046) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974220062870) (lf 7600770212876601507868) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696389844770185242) (lf 6124958620587021942796) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3490065) (lf 9224254827052323602458) (lf 3490065) (lf 3490065))) (node (node (lf 10404369013426501148682) (lf 1144008874291871788) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341883) (lf 6862999537914772619308) (lf 8523341883) (lf 8523341883)) (node (lf 136904835915977) (lf 7748524300655548481548) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 882796790993535014) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 1117002669690388552) (lf 31338833174565) (lf 31338833174565)) (node (lf 126458200178887) (lf 3355738145) (lf 126458200178887) (lf 126458200178887)) (node (lf 1675407238955171892) (lf 78072573739022) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3178861) (lf 7748524331441874059332) (lf 3178861) (lf 3178861)))) (node (node (node (lf 24740957888523) (lf 774702703288090648) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174686381) (lf 6641584550441164013584) (lf 16174686381) (lf 16174686381)) (node (lf 7852433477) (lf 1044909887320260616) (lf 7852433477) (lf 7852433477)) (node (lf 16980541628) (lf 9224263832052555104278) (lf 16980541628) (lf 16980541628))) (node (node (lf 5704687641) (lf 981874339568369694) (lf 5704687641) (lf 5704687641)) (node (lf 12416622745) (lf 7600815249972386922526) (lf 12416622745) (lf 12416622745)) (node (lf 6376087631) (lf 7748308127873434304524) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 1098962979259252762) (lf 3244315) (lf 3244315))) (node (node (lf 1946378253) (lf 837768497676632116) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 7822230230848925761582) (lf 17114325151) (lf 17114325151)) (node (lf 1007723) (lf 9076897039547911536652) (lf 1007723) (lf 1007723)) (node (lf 3260743) (lf 8560181054193896308774) (lf 3260743) (lf 3260743))) (node (node (lf 828759099802173576) (lf 1117005968225271886) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 110514274869385) (lf 7248166945) (lf 110514274869385) (lf 110514274869385)) (node (lf 69827109511255) (lf 9224263827654508593166) (lf 69827109511255) (lf 69827109511255)) (node (lf 3228023) (lf 1107993268392394820) (lf 3228023) (lf 3228023)))) (node (node (node (lf 112711552835717) (lf 1134996726496591896) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852171315) (lf 6641539518842936737816) (lf 7852171315) (lf 7852171315)) (node (lf 12618104422856248672278) (lf 74774038855688) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 84665751076890) (lf 3162371) (lf 3162371))) (node (node (lf 87421443301523) (lf 927833893154439208) (lf 87421443301523) (lf 87421443301523)) (node (lf 138001528610971) (lf 6715425577628246376478) (lf 138001528610971) (lf 138001528610971)) (node (lf 876611) (lf 747674506507878412) (lf 876611) (lf 876611)) (node (lf 3309861) (lf 7248166948) (lf 3309861) (lf 3309861))) (node (node (lf 87421577519247) (lf 918834390481076278) (lf 87421577519247) (lf 87421577519247)) (node (lf 104466222612656) (lf 9298122900026426048596) (lf 104466222612656) (lf 104466222612656)) (node (lf 17114734767) (lf 693632411296284686) (lf 17114734767) (lf 17114734767)) (node (lf 3539279) (lf 1125991174495895590) (lf 3539279) (lf 3539279))) (node (node (lf 1342130966965370924) (lf 1135024762163740739) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535388872717) (lf 630578717038575624) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372058511608756486326) (lf 693636808403271702) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 3375485) (lf 1126008766681940038) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 40133852274697) (lf 711647910458277904) (lf 1126034055449444460) (lf 40133852274697)) (node (lf 3154436111) (lf 6862873421732043227152) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 9224011622776840503304) (lf 5436448841) (lf 5436448841)) (node (lf 69827243499579) (lf 747680004871340054) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 96217938927759) (lf 927831143905607708) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 7379508360984463310872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745049) (lf 9003056017858387312648) (lf 1745049) (lf 1745049)) (node (lf 3178765) (lf 945840589646479386) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 927836092177694764) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 7600869298665473605672) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 1044912086343630860) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 1108000964973576228) (lf 3359023) (lf 3359023))) (node (node (lf 30239724216359) (lf 1116994973108994106) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 78073983500302) (lf 1630279) (lf 1630279)) (node (lf 16846348531) (lf 7231871352502177021966) (lf 16846348531) (lf 16846348531)) (node (lf 3490145) (lf 1108000964973576242) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900803498022609028) (lf 954842291477438480) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288703017) (lf 6198817656675055681552) (lf 3288703017) (lf 3288703017)) (node (lf 120410953375891) (lf 7231817306008113594376) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727732084845) (lf 7305793441184017317910) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97316511015049) (lf 810734798842003486) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639543) (lf 9150296715071022415900) (lf 8120639543) (lf 8120639543)) (node (lf 16846119067) (lf 7748272099076415275020) (lf 16846119067) (lf 16846119067)) (node (lf 3293461) (lf 9002902905366661087258) (lf 3293461) (lf 3293461))) (node (node (lf 102814874558611) (lf 837765192699297838) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 7822230229749414133804) (lf 4228243487) (lf 4228243487)) (node (lf 128108474212521) (lf 9224263826554996965388) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473729) (lf 91266713272358) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241161) (lf 1144024267454660680) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 127550328438817) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104933028053) (lf 7305793436785970806798) (lf 139104933028053) (lf 139104933028053)) (node (lf 3375473) (lf 9076689904751377694788) (lf 3375473) (lf 3375473)))) (node (node (node (lf 42333143965709) (lf 819738699561877528) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 9150359758868735950864) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416773) (lf 747672308289945608) (lf 16443416773) (lf 16443416773)) (node (lf 115457138711704186634616894) (lf 9076743922658138800150) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 151738242203672) (lf 1134996726899245086) (lf 151738242203672) (lf 151738242203672)) (node (lf 16711622809) (lf 6641602572536254922782) (lf 16711622809) (lf 16711622809)) (node (lf 8523604055) (lf 9076473701182937939980) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 882796790993436708) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 927840490224205876) (lf 103914386186381) (lf 103914386186381)) (node (lf 499745) (lf 7822257255745224917044) (lf 499745) (lf 499745)) (node (lf 59930564993069) (lf 6124994650483552600078) (lf 59930564993069) (lf 59930564993069)) (node (lf 3408201) (lf 9224263840848648126502) (lf 3408201) (lf 3408201))) (node (node (lf 8560118009301034123400) (lf 963886879429279828) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15638012101) (lf 945863679390810145) (lf 15638012101) (lf 15638012101)) (node (lf 1684415537923154006) (lf 9076743918260092289038) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3375481) (lf 9224480030123436720196) (lf 3375481) (lf 3375481)))) (node (node (node (lf 918828891648401540) (lf 734173611149213724) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12617973941) (lf 7600770210677578252312) (lf 12617973941) (lf 12617973941)) (node (lf 16577650899) (lf 7305793433487435923464) (lf 16577650899) (lf 16577650899)) (node (lf 3227907) (lf 1044919782924910618) (lf 3227907) (lf 3227907))) (node (node (lf 118209782161559) (lf 1080956280485314600) (lf 118209782161559) (lf 118209782161559)) (node (lf 137451571470490) (lf 7822230222052832739358) (lf 137451571470490) (lf 137451571470490)) (node (lf 1876131) (lf 945832893064970252) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 891820483057057828) (lf 3227943) (lf 3227943))) (node (node (lf 855771350710796430) (lf 963870386754863158) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 639588115115261964) (lf 1613893) (lf 1613893)) (node (lf 17114456239) (lf 8559982882616152113166) (lf 17114456239) (lf 17114456239)) (node (lf 3277139) (lf 891820483057057842) (lf 3277139) (lf 3277139))) (node (node (lf 1417261) (lf 1144034163059310682) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 7305541231908302716936) (lf 13758931085) (lf 13758931085)) (node (lf 13872528070710259515448) (lf 7305604289999667413014) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3539325) (lf 1044950569519480914) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1188989885655154697) (lf 783715955024183312) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702695) (lf 9297843639466133225488) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 675614714251886600) (lf 5436416017) (lf 5436416017)) (node (lf 13946306040904549089338) (lf 8560036930209727168534) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 95668115996815) (lf 963856087936163868) (lf 95668115996815) (lf 95668115996815)) (node (lf 135802505322663) (lf 7896026202248525037592) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117010369560772760) (lf 1107960283043561480) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3162383) (lf 1107970178647736346) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442059) (lf 963864889196724268) (lf 50029725442059) (lf 50029725442059)) (node (lf 12684992669) (lf 7600959370658021179432) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642313) (lf 1125976880844259340) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 1108013059601661988) (lf 3227955) (lf 3227955))) (node (node (lf 100617059377319) (lf 1144016568389754938) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762355195970) (lf 891795194289332246) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2007157) (lf 747675610717143054) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 1108013059601662002) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1006739467) (lf 1116982327450206224) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 6862900443329807499280) (lf 7583703081) (lf 7583703081)) (node (lf 1089988771796639890) (lf 9002704737087451774984) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 114852675792889672658288700) (lf 9002893895968383074326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96766755192968) (lf 900809546275553310) (lf 96766755192968) (lf 96766755192968)) (node (lf 3825541145) (lf 7379508363183486566428) (lf 3825541145) (lf 3825541145)) (node (lf 6241869853) (lf 9076437672385918910476) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 945840591391571994) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 954858789453594670) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 9150395803058917769260) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063176) (lf 9076743917160580661260) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178821) (lf 7305793449980110340134) (lf 3178821) (lf 3178821))) (node (node (lf 89464347826477860678565896) (lf 1080976068271767619) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 135248588226596) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104664330421) (lf 9002893891570336563214) (lf 139104664330421) (lf 139104664330421)) (node (lf 3506545) (lf 9002956971651933814852) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9887797112474236461066) (lf 927825091357073432) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 168229171806259) (lf 7896161305839299887120) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426781003847) (lf 8560036922513145774088) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578889919) (lf 9076843001849941131286) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 47830836387863) (lf 783718705078321192) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576115739) (lf 7895981169550786134046) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523603999) (lf 7231817308207136849932) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 91266713174052) (lf 3440927) (lf 3440927))) (node (node (lf 103364630364300) (lf 1080962877555081268) (lf 103364630364300) (lf 103364630364300)) (node (lf 401441) (lf 8043735278220454035508) (lf 401441) (lf 401441)) (node (lf 68726792233005) (lf 7748308128972945932302) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539273) (lf 9076743931454231822374) (lf 3539273) (lf 3539273))) (node (node (lf 3959791627) (lf 1135023665269669972) (lf 3959791627) (lf 3959791627)) (node (lf 1044945627757707400) (lf 1107993268392067105) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140204444672183) (lf 9076842997451894620174) (lf 140204444672183) (lf 140204444672183)) (node (lf 3473785) (lf 9076743949046417866822) (lf 3473785) (lf 3473785)))) (node (node (node (lf 17043571204107) (lf 774704902311346204) (lf 17043571204107) (lf 17043571204107)) (node (lf 16376103093) (lf 9297870665461944008728) (lf 16376103093) (lf 16376103093)) (node (lf 16577650839) (lf 9002893888271801679880) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 1125984577425539098) (lf 3293443) (lf 3293443))) (node (node (lf 963857191877664914) (lf 1134999476013858856) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124077) (lf 7379535385880762466334) (lf 4094124077) (lf 4094124077)) (node (lf 133056343867554) (lf 1107962482066227212) (lf 133056343867554) (lf 133056343867554)) (node (lf 3375401) (lf 1098986069003108388) (lf 3375401) (lf 3375401))) (node (node (lf 104464276177038) (lf 1135007172595253302) (lf 104464276177038) (lf 104464276177038)) (node (lf 1459212463588810818) (lf 891789696731193356) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139654084542638) (lf 9224065669270903930894) (lf 139654084542638) (lf 139654084542638)) (node (lf 3424599) (lf 1098986069003108402) (lf 3424599) (lf 3424599))) (node (node (lf 7315234853) (lf 1135039055815114819) (lf 7315234853) (lf 7315234853)) (node (lf 1504253957957607494) (lf 5534662808028219293704) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16712130805) (lf 9076491721079005593622) (lf 16712130805) (lf 16712130805)) (node (lf 3441023) (lf 1098993765584830546) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p41545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d4318473b86c213b4594873a8e6313c4816879c8e570d84175872b0e61461e3988360a30b0d8439e873aa193097c0fa8721a1921c828c1c16f01414606289917f881e0eba8bec0b300ed45ee061816f029545e6059809e8dfb0dcc37e47178ff61c5a8bbd0330dd145d606282a8a2e700343b05171a0661c721ced03b07391a9e3c686a6a2df11a41d045bd808a16f28b6c4fb001545ae2f985d8a2d311b48b3c76b0f7a1e028b2c39d0a96445a8b1c4b307d51f4e3da87d2a2c318743f5c7b50fd5457e25c83eaa2bb40ac857515ba0661c228acc373073944160c986e789e2441437351578956195c3c48799100541561b99054a1670dcc859819ca05b1f94373818e8fd340b43f4515588c240f28a9c0c302de04128a8c46920791d361b9874ca29f0a0482c47118e22187c39787eca07b0dcc81e47a386e6117c3d1842ca29b0a3482c50a782de029282ad0a703391e9e3d384f0a06b0ba4858502989e600441c84b6b8092414a5b4c21720512d1e278903507391a8e5b58b470ab62da22dec165012a000c82a86a28b6716cc2de84fea2970c6c0b05149849a02f28a3c255017d4516191864ca28700340ad458b8cda162a8a0c2350b1144fe2df864aa27b1b6c361511d801e140c88e46ad89da1ab40b650278006409c09446fd8dfa066a89dc2c1037d44e61fb80748d5f1efc3cc86aea26f1644280850b09fd44d627e800a8daf1fd43cc86d6a267164427f5131879e00ea897c50509fd0dee1b8837a8dcb102c1f5468f8d1e1b92896c2e903e5443618784cb0c7e44342fb512b86c2043439a86c58fba1b12894c73506c143c68788360a24f1b143ee86aa8e531f8c14b868f0e511c9e3fd87268dab1b540aa51258fc21b263cc86c88d5b1b6c3c7468b8d161ab236dc7fb0db5448e2ed91218e3a1f363f387cca23f41fc12d511d87b60e4288dc381223344240c846b18d1e1ac288bd03509e144562848540a2271cfc1c047bb8f3a13c22a4c68b0f75151e2a484f30a8d1d6e3ef85cb8f7a1d6a2e2c5cb09ea1712888c00d00151c1634787048ec3030c00546878d0e1d841fa510fa09a1d2a321c30f099617ec321910d8fb21fc63f987f086f70dec885c7490de2064a884c6ef0e8f1e343a346cb8d1e1b2a883c37d0e7f13c439f91058fca1e72881c2e521011dde216867b80061ddc3da867aa20314442bc50ff8a260eba87ec16f028d1a463f286908e9b1bd40ce46fd8dfa1d341cf50fb851a41d2241c483075d43e6063800aa1ef09d40c950f58cd60adc19885d321e70d842fc90f18d121cd209bc137001543be18d815ca1d7199c25d861709da43ac32b50ed89da42fc875d0d50f1d43a618d90e7827205723fcc7f90ff61fba872c31521c70cf41b7502186da0d9481050e18b2613fa86fc3e109260e52399c73306c140a6278902903e1435e86b8360a1bb06240e7507d8b2e17a2594c68f0f351f6e0cf82a48f2f199c3358b288d7741f435d46898d121f6a36ac4ed0daa1fcc3c847138fe61c4a346c68d0f2e13b286dcf0d08c23c5a3b2c7990ec9436615985d506c242fc86bc73121ab1fec3fc50d38fce1aea3bac12f0eea1b3e3e886cea1a3140c1c950cf8b2e13fa866c2e31e5d432e19e82f0a1931ed43864177868205da863c51109fd431637b90c38fa21a8a32dc66709ae196a860c65d0a2217ba395c7fb0e5542fe333865aa17b1fcc36a50bb8cda162c1b087bb0f7a1cda85cc7d10fd11df63fd877c8ecf1fec3b347af8fca1eba85bc6f503311e7e3cf84f0a16b14442f646f98df21af63da86bca167428c1ce47518f1a1d42858c049215640fa857c047042e07d2856d0650de5409e82a86ce8cef19dc81346858d0a1c42855c67f0e1d42a634286fca14f1bf41d0874d8d0a1d4a33ac67506e61d341d0509b86ea426a366c6cd0d431f9c3505075a0ea0672852c3732075428e3a8878d0df519f6390867d214319ec001509f801e002a84ec37508be426e1d0842d21331d343f38772a12f0e04338c73f0ce219be33780028e171cfc3f2871a8cf31c2c0c786790dd542561ba844921091bc634286f0a12700441fb839488570dd421550918326423e8328706a11b41343b850438006410c0c946b38fca1aca845c041029e04b2844c28f08be4202843c3750b46168412e907f08551de63c687788f471e8c278508589e210ac3d1c7a321071ed43bb46f589e21bd43f3879ea1030dd4216825f20ff1de43c68722a0fb1f9c38e507b8366066a83cc28f20b313c482c825ea0ef004400550758dea19d438e825ea0e7053c06c5071a0461c72837c71d20db19d437a819aa0d70a3c12f50698f4613c2833c71b20cb1f943735063a0be4164278506184ee170a82fc26d04b91a5e3f28696a0bb09bc82dc4f104ba41663d190578f6a1c8282ac7d10ced414e81581f2a0a31c2433a86f50331413e33b8002a09b1f9439f504b8166028a824c19d207340e437a468189e21e9433fc6810cfe000a823c191208b000c821c6e70fca19ba820c14f00c540fe02481f4a07b0e8481dc74d207319d4339c673000540de27883a1206b1e7c819c7e70e9940c6278902903e940be3e8870aa05b19e43d0c7a109e140ae27890298e161f443d050278092000a812c70920471f9c37a442786ea109a810c1890455407e20e823f0a46162a80ec19f03a1) (ReplayFast.packedGroup 6 0x4b960ff818ea5c70a3412d52e18762456296fc68503e54b768229202a5b707fc8cb52a3808a4a8a8bec00d22f94b668328190a5af1a243c752d588920dfa969d06925a3415c12d52cf8a46063a918d23106fd4b360238092a5970dcc34052c987424b043a552c7a0ca064a962c54d21914b0e25983e8a41f483c04a52c1a09a0e0295fc3f707cd4af601a8537006d4aee17290588ff70a443fd52b98fae435432b46d583060c2c02d86d4a56f003487c5221a442159295ac7950f754ace1479054a56306cc0cc52afa1564a3a956c27503214a5694a825ca55706cc0c790ada15a0662954d04d06fd4a9e8e983a0a54b0ed45a345d78be6175a951c16501294a861da854f168d1c4638881f4a53f0fb41be529d808a19fa94dc449084d4a6639f837ea52f03e40bd46798cf207ca8dcc03f2371464601f919096530b940218b28a52b41fc215506da0da1ba2949c0430cfd20062a48800a5231dac400528f808607c2398c1fd0e614a361da9218a517443c8ac5219a2b248643a55107876a441a944c34b02f94a1e249848b074d4a162cd84b5018e1102941c34525030b24153527f848e03028d2c2132349453e10981d9229d49f622f83a0a4f70b1415452798fe21cca93bc281034d49d604280aea4e7084c14090c8a4e30a3c0cd526f86820bc28a7d14f035149b614a819aa4d7116c934c445087d499e22d84450875499625a80c72435498e14a8d5884f70dac1b6827aa4c30a4412f525fa1421b44095525d82f6029292dc5130755496622485aea4af0a3c12d52558be616aa929cd71076e3002928cda7076e301a927c45f073d493619c90d7a1ae1962925c57d04aa028a924c4a10855491e1018060a48b10a41d8845b0759490e22d83a0986730cc1718c56a4030f6c90052418e8e0e02385c70b04b948fe822818ea47b18cc31583170c9d48ee006803aa473069491bc5710a8d48d69158074a4670df4918d109031d0abe220843b000a116c8da42ab855e0d94155522f85c641aa916c3b506f948ae18f820ca453084c0ce51af852a06742ed8213235d489e2229096a44b0a3c60f522383662fe205ac0b5014548863d787baa43f4194901521d88aa10fc0028394a437166c2215219a09a0df290bc67106f948563a883a08387143c10f81c30349484e2268428a423164c28084fea41f1a9c387520d852247b2905c3db21a14826222842a8d3b1a743a45207801e0f3c1c952058a1a0f341d552038362063a900c00f21a147fe3718360a3fb0fec0b180a4a3f71a243ff51f9842e0672149c293050e1cea8fbd117073d47d624590d0a3e7128421651f184da064a8f7c50309fd47b6136825aa3d7083449751e9854e479e16480fea3cb0ec42228392a3c71764292819aa3970ec48e58392a3c3085c0f851df83fe064a8eec3b5073d1c6638c8658a3b702cc01c51d9877a0e7a3cec2db0f39475e14081ab034d47562f985ac8fcb1f9427851d3a13210a28e8c6bd2141473e33f91cd8e46096a8e5c4450851472616382a8a3830bb48e051c78f22172c1e351c584b6033c21451c384de096a8e0c2ef06dd46fe19181608fb31f643f8863ea37b16b48ddc7950e3546e60548060a36f07fc8d351b587260ec41cf51b3876e0e7a8d8c45f08c638228d7c6510b0146b62258efea357094c2c751a988960e028d3c1b9031d469614081a8a34708d489451a18ef21bba8cfc227034946761359188a3371134137911fa23e10a28cbc1a9034e084c0d59196a33306ac01d51978cf207c28cac2130b0615f28c9c44b0fa14646054904f0d3201828c7c67f231b1bbc387912ea31709b48c4c25b2283419c0c9513185c62ca2897c18f03e244360d58213034943ae2c9912ea1b309ac82147fb8f3e1f342ec47f3889210a238cc68d10051a0e10d87190d051f9e2f9844d0b591f963bc84288fbb19cc3edd033073d1f4621487c5a11a0e023e1c25b0d771aec07447bd86ea44123dac3750d011ec619a90d88f570cbc87547998cd24432321c6690c851e3633691408f13003c898473d858e1f6a1c0c371070117ee33585fa8bf319ac2fc45f58cd617d20aac18302a9195e33386568cb3199c32c46558cce19521bfc37106fd0df61b8837c8bef19ac2fb463d8cd218f21cdc37307350e7e1b9839e8163061c05840ad830e02b2086c185021918fe334863e8c8319a432045898cda162238ac73d0e291b6639e86d88edb1e643c4475d8f321db2397c7990eb91b8e3cc86e280071cbc00147258e5e1c92360c72f0d811ae639786b88d3b1cbc34e46958e5e1a52369c78d0da51afe3c686be8d6f1e3435b469b8f1a1a6a3b5c7bd0ed51d8e3de87628e331ef438c477f8fba1dfa3acc7dd0eb11e1e3f987868e5b1fcc39647858ff61e123d4c7b50f891b463da86d08d6b1ed435a47a58fa21ec234cc7d10d311e6e3f387aa8d271f9c34947958fca1f0a3c9c7e50f5113c63d284f089db1e6c27647918f2a13b23c7c79309d91ce63c884ec8e6f1e3c27643618e720d82341c73706c1000e3418002a2af19a4268860f097a455a214c375085110b61ba842c82d306040b4416b830205aa057c187015d0e861b983a082db06040b65139802244e280fc66d203d068e0c481a2834b06240d241a78312069a0d4c18903511cd60de83610e6a1c0e3ee87029653097c39081f28f3b)) (q (ReplayFast.packedGroup 6 0x1974a3bc4b1247951d62a78680a8e715346e954718a9e15346f3546f849208aaa36c67f03fe1bbc87b546b87ce4d5e1f583ed09424d5aa34cd871b1e519e204938987ce4e241f554658a9a367a9f2c40927c9518e842911328c31284a10545f81b243dc0a681f700f5517621487730ee240cc826945b87024c541d0538989420fb49c454598a9a465a8ffc18523fd1f961ba87e4a5d71534975521786e2485a3d8c6670f611ce60c28738a1e7061487946cd80921b32907c047241d1b5626486d48e23153c38847ab89a21eaaa09c1852825500e2089402a6670bf499952478086491a88dc3712235510e2ca9442a78b0dcc00146d7861a1b5a991c50326454bc600692f0a43b141490e516f86e645ba0eac4cb2789074e0ea836d03a50be628582f8a65f080c99750c18b2e43029a3c597268d1cf61a2873ca80b0d1ca025401863e5002a2bc51b075d08462868210a8ab0d3c3325453869e05faa28c51b07594e1e1a19386a6834d04295544f87da0f9aa26c44923a7493c22f91d2a8970efc1bf5449a8420e02a23c1890a3613faa22c26b032144e61fb913902720fa2a21c455087e00141c9544186ce0db4152543f889a4212a1ec21f035150ee234839ea873146415181a8a86f147c2fc5435848608aaa19c2350b1550c61228345033e08aaa17c36d06d609da393c0bf222202f214bc10d052e1c9c361542d858617e239cc2c322551a1e3438738a85741cc359866ea8531e542d754278a3213fa317c5770c5d50963d0902f23c147be28491eea84710341f5542187da0fa2a0fc4bd0c2a12baa0ec45f254d4f262a593c8a837117c95954198ae60faa879c2c321e5505e3f88640a5ef137c97b47d98fb217eaa0ac78f0efe11baa09c66b05864b5c2fc51ff81ba0ad48ff816ca8230fdc00892bf07d2503e86f8390a81b117c909540b81a20e0298bd3170855502625083eaa35b11348d6540783fa063a8f0c04723c12aae0c181870302288c0188aaaa3ef0dcc1da91f68d9b060c0c3818103c2077409486cd011d501607d817aa8071354276523b817a48ec05f540180e205829ffc04500054ff60ff93cea7f743fc246925aa7f3012400153f7a1ee09d427885558aaa16ba9fac491092e10ea9d8c31904ed0e6e954839aa41f483c0fa4775a76212a43ba53f3801e0e3a9f8d0a10d6a415c06c93ef824209721e7c3cf07594fb61078912a1fb001487e53eb8b36486c9f4c48b08814f9e225842aa7cb120487f53e388f210f29f0c1fd20e6064c35a86eca2270dc488953df8a1647ba842c375210919d633a8772a7bb0e8484c8426a7b71974880529b88924e8494d53d98a9613c29ebc461051a466a840c461051a42029ead0a322b14f4e31b844f04ea16ba9e8c26b279f450412e53cd84d609729e5c5990bdd4f2631b9220a78f137c19d816aa78b0c3c31f53c3881a02829e0c6910cdd4efe28085fd0a894ef633e825ea7774134832837f019e06429dcc0cb04b14aa6954874aa76f067c0e74c7998f232341da8c82a76b0b3416281a6a7670dc433f539f877e17cc1bf939f0a554ec6254842c84230f541d5420f841e0dac10853af891a00ea9d6c2410842162a893c2c3021a449c05753ab81020cdc0b653a9858617da9d3c4a9085540a61fb9028a74b124c24583aca74710a49d0d08d06fd44fe18e913ea73f1d1c3d6539d88160f9a9cdc7f10e01467e28a919ea73314648675397881a0f9a9cac69100414e4e2308428a723113c1bf80d70d721d229c7c34f02f948661db9218a68b14549a2538d8b4638c29c5c247013602f29c4c44926ad4e1e3148664a70b0d2433253838af24e062c0937f8492163a9bece1701863a029bdc3ab26f312341d753778c6e16ba9bac42b26e74c2c8ea5371877e0df230dc6370c354dbe28a822703514db67c383b71ef54dae2f5848f0bdd4da61db837ca6cf0424011534b8be64d2c2955365876a0dfa9b1c4b124354d8618a813b02b94d7e1a380fb02fd4d7605380a2a6b7092c189836ea6b31ae43bd5357a6a20e02992c51726494d563bd9353808e000a9a8d08d08554d3e230909aa43f06c40cc921f0de54d361da852922b24d2e3a887aca693146c1d546c181da0e843608752a577153c95d53478a2219742f453458af646ac0d25343868205040bd5341a04640cc1cf85d3033545f6059800d22fa4cfe03a933d863e057299dc579013615ea99cc55b0b114cde2849210a66b03142428599087d4cce19482b30e651b5e265805b0abe055436b86408b1308ec2c453318692179c332532f8a9a4a3a996c3210c994cae12a80c0a653123424d8100a64f00340b05325890e0eba991c3d70a894c8627d84f70a814c7e25883e8a63b165c863531b80f601d412680be85f3071c14c81a685ef38ac2248e2684ff0bdc1b182f884fb09fc1b4827ca633003408792f0a62f12841fd83eaa62b0fb4989c3fb07cd16ae95a85aaa62300fc33f530f8e8e1f1a986c5af08564c2e3bc87c6a613064c983d1a108554c161f69220a60744641bf530187f6456297fc3b5089e0dfa97ec3f722394bee1b88680a5f323fc47b855b11b54bde19d86588fa311243e852f584de4b4a979c45b23354bc60598036a5df0b0c2fc85498b1615243ef52ed836e0662975d0b9205e07cc2af861ca5d30ba40fa52e7846a10842c586af015d) (q (ReplayFast.packedGroup 6 0x157c9634b95835649dc12d455784ea464c21483ed0ee20fa43599065209a1e542ab84a101b2035c95690f706fe49642d68b97172a36bc00d82bf046e0c2c843919b06521cd25b7d28716dd46be0e4803a96df36245b78d87290a35548d78d91171e153c6c951afa972361a5c7c2a308fe43025b7cd8f07e30dc4278874707e250fa5aac65d29151f162278d8e8e4f17e42d44619876e0dfa2a9c45f0fc9119613a846489070f44233c47d07591196a4c8dd287e31284a2443a788ca0e9c94383f0884f113c2258dd487e3113c6e543a788ca1864393837706e213d49fd842708b60e9c3e28dcb09060fc46ae80c50aa6110c60594cf036252b21f8c45b06e213d406d829508ce0fc4a678443018e36a41558d7302f209d45aa93f1024a2bba1f8cb8d171e0dc427887a722261d1c854837f0336105c0d881b3078e172c3c883f11b911f162798409075d120e6e294cb28c50e9e2798dcd08120e9c1e88506884f4fec21387c50906372c20483eb07ce378c25883ed1bd6152c8894483884613cc5b7929b0812120c1f583e707da0e043a090230f9a46bc6b1854b0d0d46be27991aea5374a6c6ae80c529454a6e06d829525365344a51d4cf27d6528aa68c431055609d45a954cf896251c294dc2ab04ea2d425b7c3710f4e444c1f683e7258610246b9837127f11f162798de91b9a10241f58de509622dbc6f64427884e4a1c6e24427884e1f146e54427884e4a6ca65c54d1b914a6e279840907d60eac25083b12535109e1b890692226420c1f68427296f12841f447c588120fac1f384a107da1f1421353fb9b324a1e20493fa96df191c23a92870c6e2dba232c6190e4e1194a5b844b088a13d4a63844f1baa532c22d8469087e03146b254cb9baa532ca66c54d1bc5532e1b884f320d213c43d387d30ea242a41d0839f07f60edc6098553235e3592a64c1070045531e2278de8a98b128484d54c3a0d213c4841875129830e848f9c3fb23e60faaa5dc3b506fe443c92752c9a5160dfa232c37108ca37a46f194b91baa4b24a34c54d09e14b263a3945b06fe11a41db8d651826154e06294be88cb52ec2a992c908ca15346e9946908b611a46b180c526c651c2a34d45b0faa51a46b180c5297e30441db837f221e0e7aa5fc4f7222151a627a82950bb61944a3b94708d0f357c2588d6888cb0dc483484f122261ea43a3945b06fe11941d98275293216bc5cb8b95098e1a1a964c3711bca375c964854b28d237b22a9d4b90aa54f761f483e709420fec9ee455386e23794a3193f70e8e0e0413a8552a7ef1bbc3e393f6a977368c6d08d9f06e252e46cd92c90a963694a34d31f07da0e043a487450e8e1bc43d493f6a59309d4a4c46198e4e363c30c844f1b1a361c1b8840907ce0fac1f69469070236243a384b109e2152c6c946199b223634a5d8d89089e0dc430c92c8a97b12c49f5461989ea116c2348d55018a4d8c2218d930942152c31b90690f521fac2d485cf0c314b261b8945b09e2152c6c984b1263e0fac1f683fb2591516e3a8874728b552ee22494b988be5172a5bc44f1b4152d60ee818ea96717c49a354b183b6063aa57c1b3256242dc37d86f30cfe41940f1818ea95b1e9ca55c6f1255952961ea83aca94309b49714487890e0eb22abc27520ca1e5487b855f24b11556a4c855307021d243a286f10f5215540c945538aae154c0c993250b5d52661b890690f4e444c3d486f10b5e157c0c9547fa78a1e9a9f2c5570aa6064c92c93258f521bb2962c45b21811c9e27a8727258a51fca4c94a1294a4f94a3c8dc508124c946af9481051a462a9f2d47f294a09b4a5493e51bb2529c6e954a99b9e3724a53c2e527f952966e593e51ba9528e6e7854b1b9152866d593e51b5152666cc93e51b354b16393837109ea5264962865d28f2522c6ea8d891b5612dc6ba949f80920b8ca4ec67d20bd4b161b892c51b62363c6f5854f0f4e1bc4342949d03fe378aa4ec54f05ca0dc40c781ef2937065c95d530983660ed498152c5a9360ddc2839471258a09b4227837128fa4c241f3549b86e2360c6c982e50a9e4172a4cc37109ea36046d08d951b3651e46d282e50a9e418aa4bcdd90a96374aa4ac44f1b61524e2d6845b050252362f885eca8cf18042f4530987f613d427990690f4e13c43d486f10ea216b40c883a122b217c40d5845b076217a42b68546a58b0dc46d88db51b5e522483487a927a51c9e2798727291a1974a4584a1096e4c24a349467089236c46e58d7b08124c9402482e30b0235946f18213051a4b12a33d46708561dc43bd904d0e4a0e041f683e70812372c6b9948f85c6417aa46c72706ee51c4a46946928c611246d88dcb1bd6102499282e51aca141c6f1828d042207fc12f8c1320ce480aa33cdb128ce36a2393c371291e1974984948b094212dc39384491b6235ec02482e30cfe1ddc391845b04be0a0486047278cba522c250946328ba10ac22d87730ef6430481193c505021c9aa48c54d21094c266c08da11b2a11241368d9f291607fc2509308a91f112ca389462a91b36046d08d951b4a112413682e504ba4a5439184a10e8e5122a45c4f5247952266da854b1b5d521e98585aca90b1184a2e548385ce12a494a548183fe374aa3fcd8727ca3622a3ec3ed28e2444aa3dc0491ae91c9e0f4819c80f313dc3938078a8f3) (ReplayFast.packedGroup 6 0x37441fb83e92a6e0e1424a84b9021e122c9a3803b1bae06ac8ea93252889049603c82f5018a049217ac04b221636e2092c0792a6a48dc13e804b0192442c6d38d5b1ae236fc1b984f5024a111417a83eb08760fec23b8dc1241a45c48b742f59b7a36fc1b984b11b860b9c2a59062824b35c46ad800516c204942188493092e05e401d81c703562dba092c2f516be05dc9f8812515ed2d866de8dbf096210cc6e186470c6e2d82a9ac04b1b12442c6c2949187ee0fa4219953680f3012c21180c929e6442c03c953507ee0fa4a8484a11bc65244a9cc4452a6f0f649f9553588460324a79923706e6369c6df8d71089a54c6a979530aa6707fc8ce553180064fc43bd842aaa5f01246b854f3816645f4a85810f257b001495e407984fa012c6c780791b0a0fdca798d8caa5b07fc7d9552b8372411a8d0d1a1255954a6225837e823f19fc06c811f0855549e1db844929d954961db9158a7230edc9c85523a22e543aa90c6932a21547e0248afa96d707fc1748b6aaa3b113c843c275210d546e82291b6aa33091c1b755178a9a1a02967d2cf0ac55456280951389e64e0632e938127b554461de81b926cd543e23083a0aa1b1534024947eaa170fdc2835509889a0fa4250842b0ee21acc832945f800a09d4a2f467588c219d49c9544b8092485a338c6712895541e77b9505889653d2a81c6350c55540621694ff8942508aa7ed04b01660284a7dc34b02f553e6225946aa9ef103495f54f5881a51aaa79d4f307d1531623092bf07ee0feca6283e8a9e71284a78c54d287d53be22583b529db0dfc88794eb88c20e7aa74c44b0385539e2a694e5a7f21e9aa71c04927894f76025910b27b953861b983751b894f766c78d851b12361c6aa83f708c211349ee54df88965212a6ec54d1bb5536e08a849b007153660ae8072874708440e481a5091e0e8a987d30f0b59535e05f807287ab00141ea803a86330c6410654d583fe012482154d1877e06e498154c78e46417aa54c31104f145de8bb839ea93318dc30e549583261594a3ec7a50dd551d62a787baa10f18dc2d790870f914a661b89298a8b71eec968d06523bd48e68bb9158a39b13d4279930ca39315348825189a0fe10a2885c27d00f12e561db9302874f442c1c041c38a9a518a03cc3a7038601e25b1d23709e61bbc3918b9525a12d66024947496af0124171905295f70edc90b4aef85c64ff23e2c31705e1070e94387c5084e0ddc283844506e213dc27a9237292a070c21f844108b612c4a54947109e21d448d9911115dd070ea4a9237084e11141b884f509e6031c0628afb298e070ca3884b128ee0fac330857716a706a48e481a4838741a496990570522070c12e4afb86e213d423b843b096251c4969828129a12bbe2278c12953713d42798a9a958317cc3fd4a9d862a057217acb5716be049c17a4a9b88ea4e9421f4079a50e01e21f8c2e304b901e61f88079074d2a66279822503520d242c04a958cba18aa549c34b0b011a1e5a98aef01be2a4a21bcb5915e2037c54a429d80920b8c33e825c838f2a6457c80dd1535070e6ac82e31aa501e61bb850700f2535427a81c3018a10fc2218497020203fc14e84b302f9070e91b84f509e610dc14081c3087e110c24b842326c612cc3238179038e2a646b286871ac6152ca4c4a9981c6038453741c795f22a6c5608b64838700140e181a7035206ac0e481c7044a446c05f836f07da01d418f8076886f13d454c843f092e13d4221923706e24d8c2598a9d0c8e05e421b4a99a46e13cc54c8433092612541f583e907da446c0d59238953348dc1b884f5087612c43238a9d15322d8221bc43716c52a766d7947125a510de91b8371086e2a649698afb153a152c06f8d6896c748dc5b28a991b9236bca2d91cc953348dc8c484379b625224a4c40798916124423c94d5246e2a6424683770a0e0dc427a807916a210dc2208423096212cc323817916c22bdc560c0dd1aca358c31b8686886f031c21b82f582f22bda03cc48b092211dc23c94d5246e12341bb850706e24d7c57b843709ea110491b935f15ee12c425993310c8e2d8c5b0807905520da417a815d16ae2b04308811b1afd01e61b18367041a0574a3e8078886f2a645ae8005018e10dc8d781c316be02fc52d8017180e300409293f0a9ab0ddc283837109e6363c6c38d8d1b0609bca6a8281034e072460183b70a9a4a62a6ac37104b64b4c391854b0e8e364ca24c4b12891534e1a5817ea9a313d427981a7035614d40c885eb20ca1974a67d4710f7553368fd90bea997091c05f523784ea09ac6d843a3874648da968c191288a09d46d8524188ea0f44a28437b83fe0dea8c4c25b23121c8c2af924096df064496886ec87e34a1c1f844658de21c9494d43f1874e2dbc1f88dd528e611929a8d35106fd0fc61f894cd28c50fc61bb83f10a0d52b6832904d0f2a06441bf85250b594e866d68557a7ce0ed49d043f187e2528c6e443f1874e2dbc2798275295a0fc4a318557034e0a04a5cc25b0e464f963a38779171f0e04a30842a8aaf06ac0e4911b26064f941db8c1087e314740ca83f10aae522422f8b8f1b6552b6a428d63294715341f851bba37616ba9fdc2e325294c3632e85eaa58f1bbc391929b972a06425cbcb9724ef0e043a490878de2477a5cbc3ed07d21284215930d0ee2)))) (q (q (ReplayFast.packedGroup 6 0x7cc81f914f1dae48bca61950d1e02116c8608f02aa1b152c3405165a98a030c9aa837322ca5434749516586e64592a2dc54d28b52daeab28f831d2615345b5556584d6529caaf8eaeaac706cc0c8556189425532aafc54d03fe2d5aaaecfcd0a023f12aacceaf05c63e0aa9bc2e304d64ff2a62d5370a0a0fdca6295591c1e54247305559aa6e0fdc1f484a1257e0fecaa6c54d2a9954de9aa8423072e54dc2ab80c9081a0fac25084b72ab2381c7138e3d1c86556e13594a6aab34d541b98461085a1de427894690a9e3f42a9bd35506e654dc02386810a9a38f2aabc37328d15556135955389e64b1aaa8c26b23bd553e1858154aa9b0dcc002879f210a40cc5b0c44516c154f60d9953caa9706a416381a4aa9351a4aa3c4610ea21de4aa2d1f32a1d41fe83f842ca9870dcca615543816600d2a9cc37327fd52de84b877b07da52dc9f354cf87f6543a9aac39706e6533ca9c83e909424d5292cc63724b14d569aa93e6aa8319742bd553f85c607caa9cc3972a72533a939c1a724e60692a9ec28d033554ee08380e8aa730fb41b9844b07024d4c3a4553788c2011ca8ac3732a2954d61da953188964e469c892c8aa430114a8b5515800653ce3a9877b29814e869d08e6ea9c339dc0618e0ca27311fc9a3504b89e64e0a077c3b1076e0ed463680b320964bc40509139069603bc0bd54dd8a9a31ba5cbc44904da2e5a9edd3db0a624d1aa67d5050aad525e9459368a8fb15347075465876e50ee1da8c4ea743030c70241258166140400284f3081a0fac825913926fe089c1108125097215e498c810f0c46124c24c80350b8a0b340e8539187f651aa9a8ceed036e3b52980c44f1de14b8613a927782124e426e6d3970aad2d86970838e8e973bf42818f1a8aaf155c6c38da90e96371493b83f71b6e4b446e483f71b6e0dc413580c51aba031c6b984f516c2373c25881ff233a114c148843b08ee3732968c04b221549de2ab8da91b0e1d2c6e2826b018e35cc5b1931f2922373c6db8dc906e22d823a5c5571b52361c3a585051b6e2d7c6e450e9877e06e491950e789e21e843dd87470f4a4194967837ca0b751f42b14b5f84d6112c5a393e709420fa41f69276968f09ac96887708e97155c0258079221636dc1fb8b628aaf2d7c28285010aae2d8c1f68b4721ce1d2c6d38dbb181236e413581b9018a06446ad95210dd11d2e5af855716c60fb45a390e70a02416c874874b06e648b43a487470de21c94a1d84f08e97374460784b1076e1d2c9b450e9a74236b2873c50521d236125afc04b221601e427a8b6307ee36fc6d38d8521ce2d7c17a80c528ee51e46ad86511b82483423491238522448a5afc04b221601e45b183f71b0a36fc13a8da706e6108c2268b5f018654c46b850e78096442c03c8b6307ee36146df82751b7a369ca538dc296c700141f48b63017e4c6c1b590e6a5b30a8c0d3474b8e820fac81993008aaf01e42ab8b4706e6141400284f526a236146dc8da71b7a031c1358d7116c2370c25883eb07f6114c21d845b09224ebc1d081ab25b21d2a9a8c0790aae2d1c1f6837321d2416c9a8922d0e921d1c378872509e24e84a1dc26b09e6064412d81ab03660a040d39464a74336ac258935987d60fec946535186e6140400284f71ba243e46ed94e71aed416e1f6837326a2416c916535186e6140400284f71ba236b487c8ddb1bc209ac5b08d76a1d30dcc2808d891b1a362c06283b51aaa0df43a08747206613c4a1d91590a9636441fd95151b252d1e1f68b4707d60fec1b9850521d236146d38dbd22cb1534135945aa1d30dcc8d4874709e24a3428094dca0b71d1ca3884f0968f0f842508505168e53e46d3850527412d1ea7c8d848aaf0dcc03c85050aae2d1c6c28db91b4e36f4063931f04d635c46e18b6185ce152c82d4b478aae0f9c1fd83e900f214040028b61168e125c089849d26b24c7c9a8807b21d245142e24b478a020f9c1fd8b4707d20dcc002916503ee01ec09c815d21d20c8ca40931f086651c42e2849900761eec9fac1ab23934194a2251658a020f9c1fd8b4706e6459498f826b03264194a675165968e0dcc6e9826b23912d1e1b98dab1b5a4c7c1da9489168d2d861b98d891b1a362c98f83b522ca364a2abc3e9094201e428285010846155c9ac8b611b4e4e866de81ff04d60dcc8ce910503260a042a586ef1b861de4216845b08be43046e05359800a043c24b8113093a032425b813900f64d469d8932d0b892d861f484a1000a4e845b081f700f6053422593e704d64d6406c4b61894200145b081ab00760ec42259350a7e3426421653a188964e825b1c00516c64cfe99f807696c3063c377877927cd155e6c28d8b0896155a03cc07916c202cc5b1913928454f76225826b22354af613780d6a2730f8409f80a096c700141f4813900e92d8603c80c3018e012c9ee8b611b963714a84910b07ee36da5b0c079018e030c9ee923729c200145af913907ee02e41f484a1096e04e403d83d903ee0e3c2228497247606ac0c686ef0ef210aca4b910496bf012c17a910b27ba369c6df8d5b089a11849c9919b0ef20a345b18d9680f3012c5af80791b0e372c8858db707ee5244a848dc496bf13d4059917d29e6542c06492bd27ea04961f094fc80f301e4a9a9237024a0fdca488dab019254e46ea80050a06) (q (ReplayFast.packedGroup 6 0x1ec13781f704ba410c1728f1881df3c54aa88ffe80f303bc03c83731d5e031c74980492a2e3df2757c0ef00f20a747bc4dcd83fe3ef2077c07901de0dcc6e6910d1d5e0124171867f0e465592757c0c5018e13d46fa8ea90a9a09bc82e92d305ca0a4475794791d5944366e680c700f203bc1b98eab29ce3f326e6c07901de0a741b98fbf1f7a15343d38dcd29c63a926e6c3730a9a13c427a905d0cfe0b6c17281df1f8612dc31883e90c6a4c12385c3972a1637321bdc72304b901e6886837b018a031c38580ef072e0dcc03c8dcd07da4bac2279097009237cc73792e118694bae74e951f18e144361bd870b01de0dcc02390a10d6a19fc38786ef209e031c886844f212e0fb41f4931f28be128477a8eef1cde0ba4975510d808e13cc7d18ef103fe15348f0818f03e2443479c5573876a4c4a1bdd5730e1603bc14e839700f237347ca8eeb18d60fb413a844f076e0dec7c95573853a03bc3858f9506e6011c33f86ef2adf3bac87b81ff1f2555b62589422aa1b1534a72531380920dcc9fc9312a9cb0dcc27893fb876a1d443a393faa4ef04bc09484a12842502a5a7c3732a2e3afa39fc0470a9a4b2a385c0ef072e2d3c6e6807907da1cfc06380c52a1a5394227826f24ee0e04171870aaa1b543473d951f18a554361b9826b2a1a012490b9043076e07fc64e550d9d9e55b461f473f81de0e5c5a78dcd07da01e414e83732ade5394789854d0e7e5432a72c26d06e653943a486f10e4a064c82f957183be000aab7cf1519223ffcab6d3690e923a363789550969f2d3c74680c7018a489c1b980470cfe1c8cab6956b25c739b46f7826f25c555b61b9804721421ad433f872326a61d24aa6956b85c65596137825caa9b0014227826f06fe035c93b83b1076a041c8d78e76a44f0dcc13680470cfe410c391905f03c213c2746cb4f018a031c077837309ea3a3473d8e11008e0b8c8b28165209e1c8c3679261025e3ca4250847707d210ec1f692269d1b031406380ef2a9a0dcc02386730cfe408c39183f11bfa3a3414691f8aa9b0dcc02395218cfe555287dc21721f5531e2a681f2969f0a74077952106e65594137844f04fa116427a94c71db6011c9a982170cfe425c34087c9169e1c8c1f6854f0b5e09741f38f190c6a0b6c2bb862ca98f0a74077952104de113c2aa954d1d7e0b8c8b294c6aa9b0a74077952106e6113c13785552aca030caa68e53008e19f4a50556584de113c27a95610e461f1caaa825d0b5e0b6c17182e50c6a39d478c84b70c6155861b980470cfd553676d8047208607fc7ad552186e63c541358047208607fc7ff5511836241b68369444a4ef37bc93b8c30aa1b0a741cb8dcd00f20fb49b48c4ca9cb113c1c054dd8de25112a32c3ed28bd4336227904b84ea1552793c60122711fb625b83ea8aaf13d427985ff0bd1050e14681b120da0642092c2c504ed03be280829d072e43342ab8dcd081a0fb41f580ef0fda04940a184b116b20dcc5b5922d29ca39c25b5c3730e7d2d662a6854f1e4d050e14e8501081a0fb43f68e751df201241da9216824b0a742808397219a155c2068dcd07da0fac07787ed06e6031c06184b7027e050c77c8eeb1e2604947058f19076a15341ef82e5257647dc0718afe8fdb3c4477d80c7018a39dca7e804928ca485a077c0ef072e43342ab840d07d637341f683730fda2d6482580c5096253f4a6e8b6b1ef953761b983b5245a1d243a386f109e253748d381e3242d412e5ac8397219a155c6e680ef0fda0fb414e904b1ef12d661cb90cd0aae373407787ed081a0fac1f6950d09620dcca8895651fa22d64754551186e648b43a4874709e2153c2a693f91da554363f683ed053a0dcca90904b86e648b43a4874709e215349fc8ebe8fdb10341f5829d06e6031c061813f024a029410982270fda530ca578f408fdb1a5485492b11c3a544462e40ef872e43342ab840d07d63734280829d0fda0fb47c88f7b018e03bca258e988fdb1404206904b0ca20a7428083eb2a1a1284aa684b12ac2153c3f655619d9a54dc80747edaac20b9c30f87ed0e4a4f32ab0d55b1d8d553675e95371fed543606384b71fee556c7fe54c58356029c01c50cda19a140414e837309e6553406380c52ac253147738e711dfa381c02282e30a9a41643d3828d0d0a543476b54c5876a5312a86c1f5229e07caa62c373298a543473c5561aa1a3c6aaa6c3732a1a3c4aa90cfbd2abe3a92866c29d06e65534ab59561219a3a4ca908f7ca19b09ac1b9956d22ca1bbc3919555032209740d990ccaadb516c754556b8a020dccab5804522ca1a04ab6854d1f3555b639183f184d60fc2ab5d50d1d8d46360ff918caa9b14041b980c72a9a55847bc8fbd2ad309acab3c04703fe410aab0c37326a6530aaa6cff72a1b1534a84c0470d01531602295392627485c3a983ed26264562a61c3b50ea61d249fdd159262a48b29acc4b107da4d6204ad0c301294d562f8852a853b5314061829d0a0a4afc1fb83fb07d212849aa95611e4639e4777844d04de4fea9aad4c5053a0fdc1cb8dcd257e0fa425083fb0a0a030ca84954d1f463b3c1359165253b1c8c1f84b618ea22d828b2c37325390a76a6280c326aa0dcc8b28ea91efa3bf4135829ca2cb5314061935506e613cc8b28e711dce153417180490f4e416434287250502) (ReplayFast.packedGroup 6 0x47c82581fd1d82031c062826b03261bbc376874720ae09741718dfb16c65662760c1fd04d6064c37786ed0e8e415c12e82e31d822d8ca2dce5301863afa760d59301863b02825cc7900f20dcc82580c7018a330caaf8cd2a09701e408f8c7906e6333c0618ce32abe34ea63cc11f00f20dcc63c904b26260a74024946d1a314c4e13a9304a09731e408f807906e613cc989958d0086528c33f86ef0e1e501c0d581b328b6031ca6285051e72412c7d1545b86e6047c63c931300f25634a5180430cfe1bbca0381b303561c3c27986e72a8a4cbc2828213034a3d72989cc7906e6516c02181fd260a000c98994c328f33e6c2808fa2a6270dcc827869900061d241f99312a8b731e408f807906e60a7468d93f90a02530c68b5313a816018a63cc07906e631e413693052626031c1b9826d260a527ca2d8ce6a62709b408f807906e6516c69d5305808607f48214c7980f20dcc07780c718f2485c1b9930529ce33a42828cdea60b1bbc3919551291e4bae2828d2698f331e41b99217808607f486c4c7981de031c03c8c7927f60ed437d93132a7a54a263cd2170dde31e290bc3730cfe0124674850128f131e69758501260903be08f807906e603bc90b80430cfe13c42a686e79f7a14147ff40ef823e0dcc37380430cfe000c37780ef298631e2077c50101dd1b9e08f80790dce4fec37795511a7537f66fe85051be956666fe85011bf1565e71580c31d2d56567ca85051ef1564e72a85011ca155f668a80c5199153161b9811f294600147498041029e3df4827866f040e1a64832818f234e01740d58c67014e5312aa2c11f1ef1531601c849b0069528ea6285050a0655140638e991f3a528c7cd5545a98a140c7c854c59ef2031c7498f7b008214043378f7d1efe419488654a384ea528a921c3fb24854726a9e81b30de7472437954a38082081c8214d43a94634942828d42a94714042818d28a42f34f42828d2298f30dcc337904d209e1a641bb8397000a3fdc1f98207242e4da4030818f0762531463c53e18a023ffa760cebd0a023b02373cd3d0a0234e2028c275089e03640288380853b33740638d1483870fb498f411f8386551408f807906e633c4021957d0a0a4e847788eef04061534a1f814f0f76128434b83e907da018a0e1d5450386047c03c94a30a0a083caca86e72b26030c13e8275089a4f8414e8e9aab27010c1b995931c5d1b9e1b98d1903fe153437390f6ab2b0dccac68fa30086564e2a6947eab23381c2828e10ab1f19743194ccb99aa1414665558d9a22141468d473584621cd2ac5c1b3280d55263bd9392aa8b11841b99549008619cc00190330ef65512aa4c11f00f20dccaa48d18ab1300fc6b5557d8386047c03c94a386e634447be80432a2d4b3e10392cea0970694109932e8387047ca6f904b03861404225957d2b123bc4a518eeeab13518c9f0854d2b0f09d47d1558583fa43daac1c27527c1551e0fe9546838754d40e15581829e080c1f980628387112c08f81c31f35551e1f990e6a097047caa385012095551e03c811f2a8d465e1519196a857010413a942aaaff0fcc84b557d88964e84abc82750aaa55ee74d80c31c5d55e671880c31d39412e03c844b19e234648258d1aaaeb010400155478896345c970c3b52721443610390f6a133010c9655073a9d642649c9411faaea551c886837300864b84abc827d20e6140c08f50739dfe381c8d6826f018639c4171907304ba55de359871a823f010c970807906e6083c283957b018655dc137844d053a39e4171811f06f50a76226854d053955de0218e7b1e460b8cabb557b9c22383ca3e826f089a0a76101829d287d55e602185051dfa381c2a6820301861e84738902f2a7d55de2a6820320a555d6aa3804324930dcc2259248aa8f443403c83732aea33cc2828cfd19f615342789547198a030c66c844d04de047aabac07906e6112ca428cc501863364ab7c049249155560239248aa17094405e47e98a961fa4a4c47f5817a00d23b6c76d0fe9538e127858ea493425c00183ed0ef649241f454b58a0233e2a47cce7291e3522a48ce611bf6334c949c26d05c607f49e7510d86e65244949910ca95f48b4a27c40d289d4436a48954700f20dcc8868501295e15346a48cd30186527c673510da922551c3a38079221a52d42a694e2a9cf012433f54e380f23524669826d089a030c08f8ce6a96b5244aa38079295d443628294af0a9a349c8868d40a95f0dcc3dd87a720ca538caa88cd30186339aa48c07906e61bbc39184f1295e1404a48854d1a92417c0f090f6a95f539caaa86ef06e613c4a858373295e06cca5a55558dde5242a85c37309e2153403c950aaa53555466d550baaaa342aa73c6ef00f24baca48c1fd04d6064aa3cc373252633929b2c44d27254c16aa88d48a5d755446a051f1840e47c2970c4612a2944361da952896c70fcc916411f8ef21adc1b9811e8e1711249b24387808219fa14ecb3709420e1c1f4407980f2141428183f70e1601f414e949116c53abe04890c30f412d3ea5090712a790a7603c85050a061c2c14e8373169e011c33f86ef2ade3e525a7c07907ee0fa425085050a061c2c14e8373000a011c33f904f0e1e1c8c3678b4f05c604b40a6807b03ee07cc2a6825d1ffe09b47894b4f86e619fc39186ef000a03bc5a784b70272))) (q (ReplayFast.packedGroup 6 0x167ca7a80db00f213cc13a844f04fa0a2c5b4819505ea031c3e3848108623a7c155829516a11f1e1d683b1260606c40d98c35294a566a17ac2f500f21f1c1454b6980f253d4028828b16d2477c06380472b65477e5b4807929ea01441458f33008e575a5b4d4f500a2096417ac44f04ea0dc433f866f2086425c37786b307da0364a2f805b05390a2e74a80c71f090146028825906e2527a028c25916d2477c2cf94f506ee0dc414594a10e461adc3a3867f008e014417a428b84b22da48ef859f29ea0ddc145804727660bd406395cb1ad94ece12c8b6923be0a2c023826d2aa61adc3a393b300a3031c02853b384b253d45b491df05161f1e023859f06ee0bd2145c25904da0dc433f866f20861bbc39187c70d66064412e825b241a08dc17f828b089e52b406b85af0b5a19a487951df86e2527c03c90e7a1ce442e0638eb4a1cf53d403c8fda96d30964a4080c70e422da4873826d23be1adc3a393b300a3167cae5805122155206a7a825916d2439c1bb859f29020bd6ae5804305e9520612c8b6921ce09b4a7a83712b96520482155d38212035a17ac2f5196d439e8739567851a51260ff918aa1cf1c8413694f500f2439c7428eb12aa6529c3a38ebb089e5122873c26d00f2031c7a69553089e529c3a395db07012da613683712acd096603c825916d2439c7c495cb1b5d439e9438b6904b2439c1b880db00f2574c6d4804903fe48fc79881172bbd2da6943825900f23e242a68b68aba73e2c2808f8684b3439cae98049051a0dc433f872304d60b8c12c53f584ba49cc9fa871aaba74a1cae9529f877e4a7aae9d0e701b6574ca9b8079022e3d446e495df844e103454c925caba70dc403c84f3008a19bc850906520ae574c135944503560b8c12c8281034e3d42ae9c04506e219fc38795b58a9a56d2abecfe30a023faa873d0e72afa574c03c95dda50e3a52ae9c079250e3adc28091c91d6555f606390e729ea01e4abe92871f0955f606394f500f24a1c7ee850123923f62873d0e700f255f406392871d0955f6a7a8079250e3d32873d0e700f21404abe92871d6d55f6a7a850100f2031c9438fdca1cf574c87392872af956ceae58d6eaafb53d41b880791d6a3a5475895b309623aec135854b2af9439eae994f5250e031c03c8f8504d63f6ca5390e72bb73f84aecc3ed2ba1575ead48daaaba701e4ae995d5a50e3acaae9d4f500f2031c9438fd88deb1bd48fc55d1896e0fa2aaac4492aa953d694394f4ab9f12dc31954f5ab9e112ca74807929ea3722ae7c44b2aa9463e0ff912ea217442c655469d80820fcc0a7869d07012da60ff837100f213cc8c7804716d23cc2ae6c44b28c552de22594b6ab9713cc9bd55c9881a4e22a5bc04506e24ffca5b55c786e24d4a1d1c3a3294957161b89096ab870b9412f55c187a60eb2adfc34504551fee2f984630ff54dee205937aa48b1dec3a49244ab7b1d1c3bc9245a48a0dfaaaac3712aa956ee9f286ef2aa1477e37791deab730b8c87d55b7842e41d2815d02b09e6453e17194c5229e40faadac1ff2989463e0ff8371008e463aad9c3e907da439e1b8854d03fe439aad8c3d12b5f11ec1d655ad840e4642ad5c3712a1156a62059349091a515aad3ceeb018a3812ad2ce27018a3de2ad1cea90a0a3b3aad0c44d0855567e71880c51f29567671680c51f21566e74c80c71f2148fe0d9923eab33389c0618e92ab2f565c06380c51be5565671680c31d3137beaca80c7018a37baacace750186382a73bce77018e3c42ac9cef9018a381aac6ce07018639c2ac0c767080555fe06380c31c7155f6279811f8f4e4b4c378811e8e431534390555da9ba1e9aaa6cea5018a37d2aa2d55d0a0a140c805472183fe1c82a9fc64f0c591c8617194c50e42417aa8bd5171ced54f602492caaa5311243f255178a0239ea6fcd517018e03146fc55179d7a030c72854c5809254faa2dd42d224b44940864b5786e62d5a6fdd45b018e03146fd54b58d1250b2a51cf630a023daa9f0cf230a023c6a971d3e11fed40ee1b9903b29d5441e1b99106823f475ca2240ef8086012466e4079a5c6047c06380ef00f2010c0248cd8a91f141473852e381de0dcc971948ea9230dcca47d5171ddd51b610181f2a5c7047c1b9867f0e464b8c06380ef28da09bc340825d0a9a0b8c73c546daa2e4c0677e85051e454b8e97180ef00f20dcc67893d11dda140477793012afd4b8e03c80ef023e031c9e883730cfe1c8ca47870f0cde1acc34b80030e920314a36850125c60b8cab295811e454b8e73d954d25c551b673b946d1e35523e66c94b505c6559467e411f81de047c03c948f008633daa47c11f01de0dcca8b8f12a8db0b8c10194c6a7a30dcc00194c2a627113c84b4ec1808a338a665c043000531e678a85011e2103be03c811f18f2332cabe80ef06e64c4a665c0ef18f201e41b9826d1996031c062930504da167c66182e327fa5242667c44f2959332e077826d18f2047c03c8373260a09b466780c319c60b8c9fe8d3a81df31e408f807901de55f402181fd1996031c0628df31c621404282814f1c5a389c71783f316c61a7634e8062999701e408f8c7901de55f4aca959719963e4c0fe804307e62d8c3a18dfd8d324102665cf950a023e42077cc7900f23b0407780c7018a332c6fe81fd20970b8c9e84ec198f2) (q (ReplayFast.packedGroup 6 0x1f34811903308be0a3c8f1924eabdf1134af7509787e6425a343c50d09fd071e0e38686a15b06c48568190a4e7011493953efa7de10aab37d1b108c23c32b36d0db1c2559aeb358f41089a3d1ab35c44f08963d72b34c489091a0eaab33c5810afe14242c7566582f6027a321c5a30c85598e2e98e12acc30dac0ae53bb84aa02f2011c69103624eec011565f8b2a1102b2ec34504920dbab2dc59508aa10fab2cc4f92caf11049f6c48b08850e761de839c938312341c949bd93824fb42ad89bcacab1514b29c53f04a64372b28c607093a040407f964f868e0a9ab26c5c30bda049618d8124ac9709fc1798341028d59261888276ac8f09f44a6564589ee13ec16682d10a89590e4a989570732256ab20c48b0725446688c837cac7f0fdc1c8560b83fe4aaa621c2e5188552de1b881e7851a079cb0594b6a3ff0ccc8ff47b189ae1ec2b1ec3730cfd1dde1ba8776aaff0dcc1ce4b298a9e2ca29ccc1892731509e0c49426aa9b55fcaa6563ba91e39eaa3bc59b28ed088e28c8222a25b153c89655b18a1a56c295bc189256d4ba62a792e8a8871414a21521d8b2a4872241c50d0905529628694a4890f145c24351db801a476ab1cc2db029558de10b804721cd079e3408b6903ce439ab1ac515034958ce18982f0ac631534784562f80b200828b6d16d26f558b62a68f6ea1ff102487f562b87da0fec1f143a38a1e0e8ab14c50f03124842b13c40929f152865778f50a8bb0624005541d88be112ca2e51219c96030c75b4e15a94253e41fd844b283a44849dc95cd0a9a3854afd54a1a772448494395cd0a9a5282b12c28f23f157c672380c31d65554e1da8f9ea9bf0f7498c53e789424f9a33ec0490cfa48baa5cc3fb254d068e83282810346063a5c7c77b0e9211245c74e1580a2002498e8e14a243537c89054b7851a1e7c340905920464f960f2819ca243385406d92870846573406484b707d20fb48c984632be215347f645d9a2421762924c50b219d3856a5b960f27ca3854a5b960f27ca112caa9826b24925734aba86f12971492694394b72c1e4f9492494859d76030c72753e5ac1e4f942259287290a3e3a9f2d4df27c952e60f181928dfb0ed40d986fca7cb583c9438f0f250e583c22594b91eae14549f295f8ac47060c0c280d4a313117c8c4906aac4339cc0618e08a9435284724561f891617b2111c29f044606a2b0ec181030a0392b0dc54f0fc952e6146844b04d652e2b0cc3b129d5585e22f8428a96f52dc0249248ac27428482b93cca96f584c94394f9081a52dc6e756158a9a3fbaabac7490ef62e3a899c511226552661b89574a3bf152ca4c461da0ae1fac30e825c834706ac0d1461da3be1872a13c591284d44b6024912cac270124b08c54f25f5583e2a795ccac1b094405f560b83d607a483a53f584d64fd2b04c44f23a94fd602482e327e9581e392922eac0b0b1c1535603807600dc12881d0a23f0a44231911ea1c3002487056019c06030c736539d9c1e030c73c53578896102c9ab939ca12f010c84b55ff85c60a3cadb55fd821203a2afdced10186398aafcc26b258d57de135825b0e4a4912afad57701ad49ce0b2812e83930724939535584c24d542e355f38efa11c2ab8c6f10e4a064cab8825ca2bb153c172915cabe30144004931cabdf09bca4155ed8e4a57ae172825cabd3093418c505ba0b6063a878d0f10bed4ba602492e8abcf0a8c06455e5852253a2af1c0052a8557862249462a26315340ff80492261577e13694a6abb7170418e82768e33199c38c55d78d7a03b2addce7d0186384aad9c2e518a956a62a6914e9c2b38540618e7eaa8f1644aa3556f82da20163478804aaa738d40618ea0aa8f17f42e3524588964912a73c25f29ce1c8a748c2e51d214dde1379376a9eb123c2e0514f8f4e1a148a754e99bfe0a3474751df8c6a477aa56c59b09fd477e13085c8a1cf0a348244051a50e01e48ef805121cd52860618eb480a301e4028928723be4a7422594a1295a030cadd8e94a95b528403c8051250e477c94e844b2b7638a2a50c079250e477ca5080c31ce5528603c805127674a1c704529da53a030c0628eb0a53b37dc0638e44a3bf01e48ef92871f1201e48ef928700a238a406294e91f09477e8ef80c5250e01e49d9948104d63f6c22593e52539520694380791e11517e1378f0aa767477ca9b80c527664ee622593b8a8571c6c9dec79523a94ee61b8956ea76701e493bd2871e09477e943805100f23924943805100f254dc70451cf83664b92885c3712a8d40ae8858fda85eb0a348e7405185ea0144a7a807906e24a1c78280c71ce63ba402482e316d30a349de47c79b56031c6b745bd842e16f217ac7c705ea014403c8b691b02572c76c4b6980a201e48158b69231f4a1c784502b9dd256a46c14b698a9a031c028807906e22da48158e7296d31534063805106e256a48158d6a8f8f1f1c17a4b51a1421af433f87230e1e0b8c0fa9027042606a414093b901c91f1e9438047018e01441b880791ce63ba4171816527fe19fc82787490e461b3c93b825c8eb717e43ad83c685eb4a1ca7a807900a23c12145c54d231d09660ff81f080a30964028828b0092113c1b8942b089e09d41b880050cfe000c33790970dde1d2435983ed255a0dfc06b945f03560ec4083810900762fca145c05104b2) (ReplayFast.packedGroup 6 0x28320d0c029148215d41f28137068e061451f836f264e0682521c185030e1e3450841a18272068412382450069290609b836902c128fe0998158947b04e40d0c1a1001528365098a1103b2285a2bac137041d0f960148347059203cc15283e5063e0dbc0e082432cf50f960148347059203cc1f2813722960a940ca857506be0d6c0c38013141a2944a2e802b005a12745268a53092e295c2928a550b4a17ec51dc1bd14731c143f14a0d826e1e3621c8bbb03fa2e023b6c0972cf515d601780f305920d1c2ba88b32cf515d607982c9068e0dacb3d8097017904de0148347026e0b2407985750b1306241524575805204dc88883e581e60d1c1f24137801a00a41a38185030e04dc059880d001603e607c83e5826205ea09bc029068e04dc05c83e506de055c0be43e5805204dc8e88067001a0614b4181310272002c81081a1909a0764428413990b2002a09bc00d00520d1c0c281870f1a00d45089431142607648e88a16805306143b68181030e2834014806900ce29ac05981a1001a211c09c813714e215d41f24029830206143b68847034228e451d8a6b087200a451e8315063629c453781d914da16243b0873c947b06843b68181030a28e451d8a6b0052211c09b876d0302061451c8a3b14d610e40c38a0d14e2076453688b3058a0b1c2c48a6e94770c7c1054029830206140c38a0d004e29a40148a73001e001453e9327062a0c6c538814b14de07640c58a6d271629dc51d8a79091629ec1d48399176528ee22584b3176928e60c38181030a1db4506836b049a091c5358a6d03b229c499381a1030206143b68847026d22ce1a295188edb125c51d8a390eda00c40178025116606840c08a3d27e6482ca008ac715b22b5c24e8bcd0a4a2b8a51ec491059206040b08363063e22bc09c8a7f07f2060456f8ad915b62b84b3c8adc94770b24b0e4a39859258743b68031005e22cc2488181147a0c5451d8af315f22bc40ec8ae527162bd41d48a38947b22cc0b04a3b862a10e40c08a3b2cfa2b2a51dc43903b259f40c08acd15922b4c9c583a9159e28e61cc8b7f03fa2eca3b6c8b3092206840c38181148e058418f831506460c6c51c8a3f092e1db251bc1bb273619023b6c181030e28f45258815022e13a41ab8a450b4e28dc09c8a490c2a28ec3b6863e827304e40054a378302061c51e802b087259f451b4a3b89d2139430a84ad884a12b2459c1a1059212445208a43001a061c0c088b3102a1d8409b94db147e1cf40ec8a3a9167068416484911482290c0ab80b3005e00c405c806921ca0dbc1a28181150222cc006828115a2125c53a4ad1830211141bc838f17162b54458876121f22b4256ac2172c6a2f02568cb9b17ae2e2c1ba80470ec9290e0068187030228e44578adf006201a487c800b15b22b6c09c849715c22b741c79678948306840068491030e060403880671486205452391730936125c520838f21f229141bc8b9b17ae118c2308bdf17a6145c1d641a1834206140c3818102b600340598a0d013e2b4416480f10e7a536a568c187030220540054a8195fe07645744a7d96fa07f45d84a759606076457648b395d60764580443983fe080c5bd41a194ea29f40178025267a056c05c81a108720d8c0ae45c59176002a21cc213059243940c0828106de0c6c21c81db03b222ec45e8acb15022bc221cc2c9030222bc00580f12cf5068653e815b00d202e453a84910062009499e818102ba0d8c191831b08722b541159451092e2b741c785c503422f6a21cca7d02b629d401280b902ba0c8c1b182c921ca01a4018802f030222cc21c81df15cd22ce53a8a7d005e00940ad8069017200c40c0828106c60c8c21c8ac9116222cc5728a818016062c0788765173110e61158497092251440c0838f0b8a06845ed8b0715a2517407895e70872062c57b4439976a46c45de41a18342062424882c914fe517421c967509fd171624e85c494ff10f421d859922e929f60ad81870302003499e8a3914ea0b24a6c8a9d06c60dac51f81d9147650c41158be928b929d60c281870302283438a81870302061450684eb06be0d6c1aa84e5002629ac8658a7103b229b4a188345048e08ac534819514ea0dbc191831b14fe29bc0c581bb0e062e943ff87b905d2196499c8a810ade29f253ac181030a29ac1628a6f03162e941718bae8e2b019c8a44575830a06042ba81d914d915d638a81870302061450682472716012c034857514e91c560c38181030a28341b5831f062a0c8c18d80bd14d629c453f8a6f00d2076453a8a6d0abe50c42c4d67d14d115d6275835f06ae06140c09431068a08ac2b8857514d20dbc9da8a7d14de15742c4818b0f821c541045683816659fab40c347026a05ec8a192c88f1b00d4163878c979b2edc1358bccacff0d1c0be567d83162eeab3dc2a5055214640d2567986f210945eb567781e2002a5f4c0f129b52f6e5ed8bd7089e2fa25edc44b089a2f6ab3ac07900a22f4ab0ec31b04ed4b2607c800a8f1b0c7c1b7824b0f19474609990cb862a432a3c6c24d00691d968e8961c883306140c181870302298c0128a2280a706cc1da928d269a59d48ac92c90ea6130485481992afe014c20c83f50eca1efc3c65675a51a15749a65673866e05aa871c2c521c559c61ba867eabeb15340fa51e3889a09bcafa91c28f9b))))) (q (q (q (ReplayFast.packedGroup 6 0x31b236cc2c10a4217e2276c1850196033459d8b2f166e2cc459e84cd0242125433684ed0f1e2cfc36c86cb0d121d64161851f02aa50dc0258aab021a11a41e340af848202ba555c0130182032c598801714a12aa60b780fe954f07f40c94aa5801201e427f4aa3828e0c541794aa1851a1be60ce86f901d92a5638e877323891c461748710944f117c03c80050e3a1c8c8198779144d2a0684992bf088a52e253fc1c1038a0dba53ec32302b929ee53c8c4704de314a53cc26b04ea31c253bcc97189e09b46364a758b2e563a539c2812b8529c62ca845514d529be76282e51d2d29b64b8800a94d7270421f4a698332299685183a094c706dc9cf4a5789160ea2529c497235d293628294268f3318443cc4a4b89620faa524c59b0875291e875864e948748241c74a41801e51721c4c005071128fe22290729477085c82891e0946f0dc40014a35876e55fa519c16524bd28c62308776945b1c3c369908a94570ed4abf4a27a396493a512c0cb1541288e1368b6e943f01043944a1da0ca4ab250bc44b274528360d881909417165421f4877833a428c1cf480186e61fe681c81988fbb42ac85747d38e9e1f4c8b5418d83620632275c4eb215d1f0655d8a65019e2af23dbd08b0d9e413a3c6c1fd20a51db611585808ecb1f6c38e472f84d62dba394c3730fb90e261c484408e2f024c86281988e0b06c4823470188922e5237fc217216d179e2f38b6701be2bf22f3c0e101ba2c122bad1e109d740948fc44e9842e4aaa037c06f001513961b893128873095c0ce44198b2e2a52202c21703310f962a681f086bf1ca42fc435b8a0615121abc6b32ba50d5624b8102855b123c10dc495087d06fe2488497087d06f612880c08343143c0d4413d85d20b94737412586ca0d8c13b40f9868e04040bc40f1863a192a05bc10102f5023e85a866480631894332402d8c4a5152015c4d70c22195c3fc863e80531e1c257402581f20b24047834701e60a9407c808f01e60d1c01882c9004a00bc3b6402581f2023c07982c9030e060c1ad835f005206541a382a90b9a0094a6d802901f2023c07982c9030e060c1ad835f032a0d1c15485cd004a16240058497145e204c140819f144e05ec87c813d027e12445158a3314620794212876517410096009802b005a009424e8a25145a28d42928a3b0bf1023e01880f90052060c0c381811446106443b802f011e002c8cf80b681d70e641e340b781e20d1416482a4811f060c014818101f2061c511802f154600c405b887715561064009808f156a049407585cd233e002c07882aa82b30e6420240eb8302060c014801301f200c45558187144602cc275835b092e2ac407583c906ee0de41fc8aac81d71cbc3f080ea824b14742c740eb8bf2127455b408f83060604553887709d60d7c1ad835509ca148c09281bd0b161edc3df87b921aa1cbc34483c70016065443c82c901e2023c55c8659217e153c2e682ad28fe0cf40f28aa8811f0d2415685cd0bbe50dc55b403181f200a40c181870302004c018815914462aac01793bb15462ad4291808f155e02f49c5824d154e2a9407581258e061ee480f40eb86be0d6c0de81bf042e07f45bb408f8a4606040c184eb06be0d6c0478ab9203e0d2416487bf0f821cbc38283c7037a0e640ca8ab301ee179c156408f8a4606040c1887909d60d7c1ad81850502023c2c5854f0f7e1f043978705078e06f41cc90690f4e2acc35e90a901ee03ac8fc8b82811f13ac1af835509ca162c4008658806303e409b80f90052060c0c3818114462aac01780b9154600c428e85230b1e2ad2018c1830052060407c8187144600bc05c80311556023c0068013024a0654adf8aa7042e2e4c0d08b8b0a0658fa0d0c183030221dc0d0804900162e1470a90f9172106860c1818110ee21e4140800b01e21d945c1412583060604551835f06b606f437f870321aa1c5c3dc818303022a8c43c83fb06be0d542728187203e2ad42b8856d154e2ae410d8659008e153c757408f811e060c0c0802901f204dc2488ab2811f116c09280f90052060c0c0815915562abc1cc8b8d01f2061c01481810306288c01781a1008e21dc140808f0d4a1af4368835722e62eac5e582e302510d5e0c2818101ca2e7a0d0c213042e58d45e2415981f204de1a380f302fd049607c82c900520ea41d794570762145c555834701e60ab207cc029030a060c0c08a63068e03e40bf8029030606140c08a63024a210c964412583060614006820f0f1a299207cc183030a00a40c38a0b01f22994059878c81f3060c0c28029030e282c059820e805300a41a380f9024a0f9409b802909d20d7c1ad8357030a061c009857502b206540c481a1062a0c8c5068a37142a284450b8a0f143e10e40c59681037628743808615282d28de5068a3703420c541b48029068e025cb3d816f148d28360d0831502b215d41f28185030e067c5064a3783420c8c18a836b0aea05640c4819507ca06140c38a37286228365068027147928de01483e5026e13a41af835b06ae06140c380132d0202f450a8a11142e28745078a1f0872062c30a8a3682b304dc0148347148228fc521815902de0a92521ca3f148215d41f2813700520d1c18a82a502de290c523c57507ca00a40c28097228628f251fc57507ca04dc0c2818703420dac18a95bf017a) (q (ReplayFast.packedGroup 6 0xc8c55d831705f60dac2458b39092e13b454742c18a5a0c8418e92c916620c8c55d818306d60b045a1856f0ada2cac59a86210b1e14741e38b09a55e2ce21e3c411073213543c787370eb21d9c1e38159002601f4042936c8c430c8418e92c916620b045a1933d167e14b41b5848b1672125c54782c30b1e0c8c190831d1576060c4838317165e0bec2b3856f0ada16cc5958b350c8e0caca018621230a13fc118853316110b06190831d267a2cfc18b8b2f06d60cbc2c7851d0582122c24b8b39151e135c2e790bf23f650b2160c36b06420c749a88b330b1e147499c8317165e0cbc9648b31267a2cfc29683231576060c483836906c64e6c59c849f09ae173c87690bf083e1ffc52886890bf20adc1608b2d161200bc0de82a900ca59da9cdc321063a0c8c9578abaa6db451c528535186420c741918abb26da135c9a8536d86420c749648b31082e0c5c597832f267a2cfc29683231576060c39b90d5217e173c9a8cb3909164aba99cc651267a0c7499c850b26a21404aa38591091617a29a8c50b0a3a17341908317063a2cbc1978651167e191c306907d0caa12443ff94b5151d4cf6190831d06462aec24e8495152114b618e8321120e0dac1b1866d0cce19ac59e8b43167e14c499c852d0c02199431084fea6730dac2c745318a62163a993c8030cb14b261918321063a4b2455d5313865a05aa964c49309362a42957c49115212ade2e7865695232a4454780cd166d2a4606880cb15212ace5598ab68d5b060420a80830d594a0e21284cd28291ab626e86aca4bf0d040bf40f381e605ea87ed0fd0ec148962ea865682b313540ac51a38cda468a018c343006102be21080aea257448c784820319e9448e0ff81fd1a65445e03c800a8e6744f4389c0df0219082639987130411432e86f83e8a08f0dcc88b924e98570a5423480e8912f0104ac44609a2464982303c667030a0cec06f912a8c07065c49842d7a08e432c40642d5912e00240c482cb05ae181c3048c2b05aa33b4301848f235e04048cf42d5800e0b5416b922498570b5c00382d51856489624c803aa4170db42c74c2b85960b444a686071855478653d894c976b2ed49128c2ca28708fc11b8922947b00240038a3c976b06248d7829518e52e865d088548c0f478444b860709fa002400384f705960b5c301848f093212543048393087e450c00d8bb4a2870624884885510c2450cb35520985fa0c244cd51e1912e0b4416b8853003612644a94bbb90ba006c4d04897912e0b4416a88e30c0e001c16582d7091e126401d8bba9857181c53d4bbb909600240808bbb1836307c1368c2a9c7738a422f8e2a912f004c16a82d71096002400384f709f60b2c2478499092a18240808bbb11d20eb41c98897076e0ef471d51d19c66384c1368e66a397005c47451c584d6313a8d7c291051a318a8cfc189233e309a8bac18922ea2aac8cfcc1b036630728bac1892212450c701916b8372387a8a1c1b1036e0a3c78f5109a6a206c40dc8f34a197006442d50c591c642d606788f0a147033c4b9508b98ce0ed46344aab83122aaa839c1b318b20ed462d5053989650ec6244ced99da311a828c8ef11d20e644795047802a006c4144eaf9d5e4094676503983120b946324ced831233b2812d36d203f0ef41df8f769d5f311c77483bd1dd933b662b81b318d9314ead98c4697d3046c6f94bd791ca006c4b64bcd89f64e0a5e5cbb512a5225e0c488971776006c62d8c69189647246424bbb91ca03844794bb5819e26922f3c4891762225c2f34bb1976225dc06e88ca9763037c07088b8912f38dc72383bf1845179e24481890bce23a44d38bab1c1206c4611488f911e22741cc8896975f026c8104bab9c36388c22f8e1c974b033c42a4ba19096065c4284b9f9216019c4434b99973225645cdc8610196226a5cccb9915fa220a5ccc0cd15fa214a5cac0fd09112e4616e84df17212e4e0c4960497230b8c172880582d2201432b4b8d89b2137c4f84b8b8b4a0af42fb4b85867a4a02551c00904fe0cfc5514b83a8de15e25bfc2e31d852df640290be96f713f40048b0688cf13ec2334b77891611e4942817a96df25dc1cc896c96cf09141154b0789262c16246843e960700240c480ff25060412580c4a102911aa60d888008c8307f495744c7831214ec0e940ad8836131c05686410fe21aa257fc19322120dfa57ec0d1019e210a57cca0113be16944b14af789fa13dc13e82cf2bb52bd60048007132604742e24af38312074c27b84fb09360b4cb294af1801204044ee89d710c225cc070966287bf0f7c5758af11892312c1da8aec95e3062457581b71dae0efc576c9af0a4226aa575c8f711f6147c4744ae984964372573c9cf073226ba07cc0f902f92b9618b82f295c73bbc1378f2295c351541a7848502f52ade55b8cd895bb04f456e4adfa35a3be42278f1495bb3bd41718e7e95b71c3c369812c95b3092c56ac313041501d6169800700f601d4125802f21b92b4e13582751f392b461908acf849e0832566c26b2b0d2b2e004964a9593238c43d80d111e12b1e0fe8d0a956f012c1018ab6957b0024188964a95732ae468f82e319d92ae617482e519b92ade5598e78956b266c4cb85a113192ace0fe81ff19cd2ac602a805712252abe127820a955b001c03a95e900f52aae62f8c99051e) (ReplayFast.packedGroup 6 0x2f42168c1890556001c27b839315a2061416889731236275c4ac89e3127e0c1411787b085a313ec1d682d1019e256a168c1890556160c16880e10a610b460c482ab17560b44298c0cf12990b460678965126217540cb8e411cbe4d3472640318a6200c42c7424f838e414c1df83b71e0d0926118801524e9071e6248efb036e3b5a0acc37306e23bda018c4990a221254168849d06d600c42da815916ba2a5c0668abe82b3056456280cf14cd05660688a24806314441b6860b093246ac24e8255007a0b44127848f02b212540188019038e092427c84f30a2648b40c5905318a20e4c008820317dd09261b585b4838f0564288849d05a2125424c836d091e46ac12a803d0c1600c400c836704920dac0e385b50acd071e2798393000a19342b485150fda028c07c82a701fe071c60f8c1918522bbc60d45678032093c27c84f30a2614548299073192a07fc91644db97de2fe45fa81b3076a2fc4a238bf68063093c12a84db04920dac1168567003616c40188a5b019a28a42daca7d0c9a15a43f645b194aa033c5284031857e0c140678a59019628bc53e81d914ba00c40998a61148a181c52f456784aa0924127836b045a286c50a8a1114260ae418285671442193426b83390c1a16e226dc187030a28545088a1903162edc5b883bd036e2ecca288bac82b312648d58511092a0b4424e84db0b1e09542478159030e06145074159845a0dac12782490b6a056454580cf1635056612a824906d619342b385690c1a16c43248b0f162e2c740ac8a4e8c93183406785b1150e2a345418a0f02b31044042833902b24a4432c45b98cce435a2daca8916262c645868b2505760c1432685670ad2183459385b10cce49322d8c4d509ae2c8a26dc51105a212745428b15030a0aec2c7937f045a0dac1278b110ace15a45858b21163e0c143338339230e435432684db0c1a1962168c2d10b72182a2d5c26d0b5514c6298836b0b6a193a298c6490b6214c498e54b595be2b4c0d981a72cd5196e19a865aa95749a4237547f99fa09ac68d46498b6a163c1b586488b6b16c42da91328b6351fc905860b0b6213faa3fc5b50a620db4305541785a216e413c46578676195a916ca91282d443e916910f23b951be13a91d5036652ac3e44a17876a285aa2bc457212550f61da88e8a8770dd43dd543386ea548aa16c37309e14ad695a91d4a85701043db52a9a5524772a0bc5c7093a1f02a09c45125094f0627984f90b8d434602884f5076a43448ee51f5a3ea0eb21c4c50508aa16541c6838907254ae60628479021e04028bdd3c1003d44ee87e92b922f5445e27b9116947313ec99483ac857b149415e8a392275500e869953a84471464111943d06dd08961129345069206a29f4c3b5249d4ed62cd850909fd4eb602083730f6d4e8e1358f9508963dfa999c2fd04ae4ccc39682eaa73f59ac0d88ade86c308dc1828360a1c70c44871529b892a587a33dc26b253510a633d8428a73709bca159256a6db096cabb95d294a70f6c0078a5324014d461b1836b04554cf62889540a2e345bc8b89260a673166423b843e8eeb01140b284610ee94b260a5814725730c540b052af8136532a28dc51b034d48e61de9239234d49a63bf87fea44b081ca4a51fb828e497c0a45119a61e0e02868c45b24d20dfa5a1c3b70362446259ec47d2b812cee3a887471673456459ad31506f92cce782826d1fb92cc625b865d24792cb627a84b3088613d425993e8965712c42204b0986ea01048504ad7869e05ea55bc4d7156d2aee26b9224951f094c163836e8f7f05fc3b0817c8f7310440ac46af8132514a346c33309ba05b2310c2470179162e1a686648a5b09ac1378e7a89db06c4270c28f20d912b66fb8e731d663a548e48e84878f0e3c1c6800509ea11021acd3ad0d5e02ba190c3d721a10af615e85fa85830c74190832315760b042628b3706b2125459f435986420c5c18e8b2f06b22d0c197832315760b042628b3709162ce4270890706d6173c2498497151e12b459e858f078e147430692b9285912b61618b311672173c597832f299a50da1e3c58f0c8e14242d9435985820d8c190831d06462aec25f8b3b0c46199428884c5166e241c2d9864685830c8418e862116864b2459882c1167a10741918abb062e0bec1b5836306b2123c24e8b39151e13b431186650bfe191a1acc321063a0f1c59b862116864b2459882c1167a107429683231576060c1b18b3f0a3e1ee434687370fc21efc3c2939b167212b433285cd0b160d642fc44ad86460c8418e8abb062e2cbc30686231676048425647b986420c7496482c1167a0f1c3108b4306462aec5848321063a2cc459f851f083a133426a84d916762cd456b862328aa17342bb8b2b28661ee43448b2d0be90f1e190831d0c422d0c9648b3105822cf420e8363091612541e3849716722cfc3118a8f0a3e19942e692ef282608d426a8b2b0aee2cd2310c321063a0b0459e92c916622ccc24a8b3f0a3e1882599c321063a4b2459882c1167a0c8c55d91fb167e147c59951fb893a2a42599c321063a188418b8b2f065e4b2459882c1167a107429683231576060c58484d70b9e1a3440187e10cae17d43068b2d8b3e191a310c321063a4b2459882c1167a10742458b39092e135c2e79413151d0f1e190831d25922cc41608b3d083a))) (q (ReplayFast.packedGroup 6 0x37fc581894a8fe313f431984b70bfa00240ea843f1d86062474784a10c4e2e3427d860d1afa4dec75c87f126261b8c401865713060aac5818a61881a02923f8c99d2102201231ec2e329cd075631381d50fe229844c1897712d218f45c84b2384da17da530c5fd00120624155849701fd297e1718655933a24d410b86548fe317f400487f111af2c9408247f183aa189c2fe860d061a07542fe81890556189c4bb863d892e2afa186cb8d03120aac4c1865710061b8c19d8e23100a05b408b807d042e2d6c49941d58c4e06042fe800903120a04199810514c227c40718e230506235c0ea811714be24bc18691d116462592186ce1303fe07e45d1860d0b3e1fc4503830d24f218f252fc1891c460c4cb19836506ce0cfc105894b032e085c4808d6722f243723f8ce13062e0bc4731836703fe47aa0eac2db088a2e346ff816924ca1b7436f8e570fe21a2452f859f03aa16dc2fb8a0483ab13f4306862b140e04ec0ea88a894bf384c27e8e6723a24a5452f84a12a05235e27e862d133a095c46b896494c311145c684fd0312183432b87ff0d122db47118e13100a2d741418b910c5a18d45308e670b6e17dc4cb4b6d81ba038c24b886296bb2e3432b88030dc60ccc0c48e231c2620140b6811700fa085c5918b5b04d624c25adc189067e4d441784b2386222aee17888af86ca09da313c5fd0312183446588d90c4e232445782ab11720cd42ea8abb0ffe1b145918b5b16ba211c5d882b5021a388c70981b104d622b445a82cd2c912d76313849711912d6e4658189055622e42ea8b5b1c652c8e46588d90bfa062445782ab1172175431388c909fa18b45918b5b9762125c4234b238012001c2e28189055622e47198257116a235e2df827c915f17f427e8009000e13ec581810501fe22c41648b0b0c5a17140ec88af119f2b442bd462791b2232c2fe84fd00120624222843f11ae189c31988cf084a2c8c1558b25a3ce2c2a591c8cb0012062408288b90baa3e5c55bcf5f051a395a46bc8d9119617f427e80090c5a235c55b82d51616041445c85d51646167c2d394a911692c8e22284fd09ee2c8cb2485c8961706245854ab791ae111446584fd001213dc0c485c111aa16842e78ab716462e140824b239f5206247b882ab1cce0a3445c4ab78012062407f884705562ec47334627801213f4222843f119623642fe80070312183431385c5065e2c8c46a85cf156e1ffc3448b8b116a2c9407f884705562ec49d4844d1cad2c962228af69647236400480070c4e171446585fd03120b5459285d5164622e2592c2d1116a002400386270b8a17f459281051172095c7198bb1093a211a592c009000e189c2e282d50bfa0624591c2ab054e2c0c1b18367116208340ec88ae8bfb13ec83e82d509fa17bc00485fd068a2c8a2fec4fb20fa0b5427e85ef001217f41b18b228bfb13ec83e8b250a6313ecaa085310bfa193a5a1ca7d11512cbe4978b2783b2252a592c4fb20fa0b5427e85ef001218b419e8b238b12127407f4b1f82762c7a590c399082257cc39b4805971a0cec40249fd8aba157c4fe4ae3959a2b8a2dac18911ee26ac49185b512bd2c7e18a82f095eb2bd4090811b119d2c76336866b13f12c6e57b85c6962f06241278b17037206c47a14b1783122c4c63d4b15869a0cfc3164b13a0e6414a588c41f084210545b64b0f868205040be4b0d81061a32585c33d054d2b1616b919e957f058c22d8bb101c6215232ac4df2ade195254bc463052a25da546cd6d2772365a519c04914652a2e7228e3916863092544c5d52956196a543c01b150b071c63d81b318b12a0e10191b894e346ec12e429fa282417a14cc29f05320dba1f1c4b107c5299e65682031b1929861718a5f84da46ec82f4a5d99c234d46898d330e4233d252dc26f28fd29662ef938494ab16642214a51a25a0ba456d4a4fa60e43da522c697248d28be22b839484b3011c12c439d86e60e721e6c3cd23e928a69ac931e944b0284a7d80a2944314145384a1b9e2a09bc7754a19943238fc2258e54943311342278e38942b06e45694a139c2209bc702465b8baa196a508c09902fd283e5078b4105fe2d6a507c30d06120c0c5974873873210441ff460789ae181a32cc0972511192613582751c61182e9cf8a7a8c0f199c876453180620b4618e9416806300c40c482d50ace2b4400384f709f60b44298848f092a127424c8853109a212c1d6839310b600ec2da453183120b542b38ad1092a43140838007093200ec27b84950726123c27d83ad031214c44d2891b12b216d60c5824e8a63041c003849900761254247800905aa0624298860b2ca216d400d8bca8b6b06241558ced233e033c8d7894c8a63041c0038499007613dc24a8393001213f4247843f031213ec2ef85ff020252d42da966b233e25341468cec85a300c40c482d50ace13f4004800709ee13ec1688531020e123c24a84990bfe10fc1d68393007643142da8a7b12b2254c56f907318f6112c64645b5800e13dc1c9818900364e7c4d245b1819603344ac4531893a00c40c482d50ace001c429884b0b1e095401a853114f6126416b456989f64daa2b3c25303a114c62ff82d195a20b5427e80090312127424a848f0c161264156965105562f341fd857105a2218c429885510e6213442885d5060a08bc3d88bbd04d6) (q (ReplayFast.packedGroup 6 0x4744c7832d0302075427e800709ee13ec1b6836905620b544f584bd10c618fc4ad82c5059a25dc5d885ed11e61fbc3f1830105fe0c0c44e891f13da082c0338ad1006a15048ba47ef846208fc4a0856f13d11f8e33591850e721f8c00991750a3a09f42cf85fa8c7f07540c485bb04c212f443182d513d604744c781d509fa13dc27d8977176217b412b83090c4627b42fec5c3271912f616a89eb023a263c0ea84fd09ee062427d82c9059e25dc2f6895b04ae0c2431189ed0b86168c71883279e720a547d44309931e232c004818913ce052c0938e9f1be60a54740411d83aa18944f68327023a20145d8886306120b5416787f086130c9c0ea862513da04744028bb110c6167ca54895b0b4e0bae24b89d6823b232c0ea83430c52279c08e84d30c4a27b425e860d0bfa27ac16a858912ee0cccb24895b06120acc17545fd864e232c0ea83430c52279c08e84d30c4a27b425e860d0bfa25dc5d88333056e218c50282eb05f60c2413b895a85d719a40c081890c7e1fbc3fb86db230a05ac116807d042a0baa502c6690302062416782d312b623cc184863f0fde1fdc36d918502d608c411b807d128250d448f48d797621274431480583120aaca2085df21c61fc64f585a312b50c9e46581d5068618a44f3811d0c4a27b42fe832712ed047608b811d05e20c5444e43278666134c25e860d064d189e3248e048bfb06242ddc65d05550c9e0b4802980521b72175c36f26a225020eac4fd001206242fe81d505d60c9c4f88627055625dc14782910ba227ac16a87f112b60b44316862b05b652a425085bb087e387483f825c8fe30624155897705220a3c40246278c4e0c9c4f8833b05d62e342fe80090c1a036c08280ff05922c2c3f8898e8f0f252c2e789448b7326742e78996864f0bac0ea86270bfa062419382ab0caa18f43c388d70baa28142dc8b250b6e25cc067849d10a92c960c482ab0caa18f446b85d5140a09842dc84fd09ee12542e44a058baa195431e82d52c92253246bc1890556195431e82d509fa00244c1828f0522235c4b294a90b7610fc2578baa91af0624402c26b1c051e1e0ea85fd03120c9c15586550c7a0bac27e862d05a21e1c4c1899d04ae25923c3c1d50bfa062419382ab0caa18f427e862d05a2189c2ea85b90b6e127432bc189055625cc5d2894c8b73062415584fd0012001c27b849d09322afc24a8393087e28644b9432785d607543138b8d0bfa13f400481890c1a036c581810501fe0b2458582a70c5a0c9c1b18367041a195c3c385b905a21fc44a745b98f0e06043f88935121a08bc18292f70b72200c15c86e311ce4eac86e802f104d1fc617181690dc64c9a3c3cb2f1339195e32b872d0b9e2c9c4ce472d932e07644a2460b84d6517a186c9650b9e2582175c5fd03aa0bac186860b001203fc08282c903120a9c1b18367093a117c1068657001203fc27e872d037e3e4a396c00901fe13f40ff81bf1dd5195e49785cf124d182e22f846900124d8c715430d85d6075431385fd031213ec18682ab0c160eb432a84990c7919562e785d3130518f650285d512f9182e0c482ab1c52182c55f89830b9e12744be430d8bfa00240c48b03020a03fc16482a706c60d9c3f88ee9061a3e2410681ff12050c360c48f3109f6085c3fe8da885d707542fe84fd001213ec175830d1606041407f894105922c2c316898f03b2233c48f430d93e2062427d82ab12ee1744305830d13d5182e0c48e29052a3cc2257c4fb061b12641d642eb8c4e27c40ea85fd00124d8c00384f703120bac15589770ba227ac24a849d0932275c43189a70726037471382f7076a38c43028e2c85d713f4004800709ee062407f84970936043c24e8af713ae0e4c579895b0b8e182c47942858312498c6ca41d58c4e2e342fe8009031218340ea8f3b05d604147198bb1061a038c142886313e2195c3ff8689000e13dc27d8497093612741d68393134e27ac7c68f81076a17e2186c5fd0c4e07541758009020a38cc4bb8abf09fa1fc47c68461037e3e5a175c5fd03aa062479d862709fa002430682ab01b62c0c07f82c916160a9c316832705d6045c32a811b1606036c0c48f3b171a2d0c32b88030dc605b410b8a7d11010bae0c48009055603fc16482a706c60c9c58580db171a20140b4899d0dba09dc396896505fa0baa0eac6270bfa00240ea863d095e235c16d800909fa10fc5c681890c1a0aac186898312ee2afc32b88030dc61e1c9e38b2508c21fc4adb8f548fe313ec3f84b25831256dc7af47878c1a062418682db001213f421f84fb02ca1e1c7af8dd720ea2ade10987fd881a16023c3c04905b6097cb388722895f002427e81d5087e189c2fe800709ee06241408105156e2c9406e80e3051a218c25793b91e92126c1c944af8c4e2e3430685fd03aa00241408105164a038c4f886570ffa1e1c0c489d729d2183425b89e7097612ba592c189001213f421f8ab70c1a2c94a748805096e27c44f1842513ed2c965ae8a5f80921ed231ec00909fa075421f86270bfa0624306863d05020ccc0828ab7164a0dd4a748b5b1c46297c1718049042640c45aec54d1cc52d6e07182e3131d2c9627e95ce8fe3126c1d6463d89fa18cc00481d5087e17f425b863d06ea2dfc405463d89fa18cc25b86270bfa0624306863d1d1e1fc4b1b8217100a) (ReplayFast.packedGroup 6 0x4742dd8009020a13dc27d82f70a8a14fc12986570bf2195c32484f7006613ec17b853f03aa0c9c0d7811d0b76002408281890d9217f431f46c980660c9c0d7811d0b7600240828e3326c638ea2fec28f1c9a15b457345f9835606242e982b71c66388c7098e4d0bf20a243eb86db0bfa211c42d84d9073205b43f88047042e1c5a2fec5f90fc21b243eb8189021a09ac00985fd039e0b3445a4657864e192408e82f712da00cc27b84fb0a8a14fc0d581d50b76002408286570ada25c232bc3991c521cbc70442f78c9207541938033035e147408e85bb00120414003860d16f6195c311862909260c841ee82f710aa25f44b9897f12d20b0c18184c30d8716843ec42f789fa13dc2e0818917561a345da86c305ee277457889df0ba606c42d18e4d0e02390217bc68d05ee11241478e408d8738c41478e668caf047419385bb0312075401981af001204145bd8bab0c92001c1f583e909260c841ee857707da195c3468bb50e6610944f989430ba6065c71986c31c251cce4ee8af10ba606c471986c3a7ba390232bc189175625e44b98657084a09845458e0a8d1b395c1478e2a8c930c9c019811d0b76002408284fd0012001c24a83210c0a10fc13e8a1912b20ab63248a12835f13f427d86010bd900ce08e83270b76002408284fd000e13dc0c484fb00660b540d785ff2536126421f83930bce28640e9832d11e106be16a85bb0012041427e800709ee062427d8499055a0eb424a8bab0726179c0e9832d035e23a48128c1e8bcf001c0c49602835f06240e9832d11ca212c4748bb5051e179c1db8e408067047419385bb0012041427e818909f617b40d7803303a6239445688fb0666174c15b8c2d1c66388c70985fd0fae17dc135859f04fa238a2fec4d90db61df40b68471008e085c354403389f613f419385ed023a16ec0048105031200cc2fe83ad0c7f4d8c5d54033802606bc27d84fd064e17b408e85bb0012041400381890d1a1fbc7198033007600dc12881d106ca0ac416686c3021a1b243f087330c7e25f4591894c8e67235459188b48d8738cc13588528c7f136414481890e261b0c36d816d00fa085c399822b128900ce27d84fd064e17b40048105023a16ec3f78e5f1c6606bc346801303aa2dec1e98e571c9a117401988e5115a23ec42582830e661c4a019c45d0762004c0c480330c7e0a0c40288d5108e043436487e10bee167c13687f711692016141845d100a14ac436883f0f5a1c4c3a886c322b21b6c586480585060a240c487330e2620343f886df0d1217dc2cf826d10a61fde166827b03a11fc60b693ab010621442bb885c8e670a0c14486c30d921b6c3f0816d02d217dc10b82e304da0664838825c8c7f22e442a897d0c7e0b0c39947ef802606bc193811d0b76002408281d50fde2dec1e98e3b051e22e442a897d11ca13641618713006644f431f47ef864e06bc346811d0b76002408281d509fa001c27b818909f60eb401d803704a2074416687ef1c5238b422f8e2b243610fc31184450b8651bc71847ef851e1f8e135894c8d1b004c27d84fd0bda04742dd8009020a075427b81891c263814706828f117221544be88e509b20b0c38985f30d86384436d863f04a200cc0e883ad059a46c42e18e0b0c46486a31fc8b9031220949d58933069a15dc12280a1045506be27d84fd064e17b408e85bb001204140ea800703560cb401d85fd035e384c7028e0d051e25f4290897b0ada15bc49980a5042e35520d7c009020a16ec196801309f613f42f681b3035e397c716828f117221544be87130d921f842fd859f04da591a2fec009064e041408e818907a62dec5d5432d8312467c2fe832c8b772afc5d88846864f07540048189064e0b2407f85ba8bfb06c48b544af9162037c428432d8312467c70181b71c190c9e0ea834909fa002400384f7031213ec15282a701fe177c24d81bf092e043c1d6830995ee0e4c57985c70a8a0c0447d88e311e22b7c2d293a2860313dc27e85c7000e0e4c0c4830115be093c4d2430189ee13f42e3800707260c044a98a1514f50c0627b84fd0b8e3abc58b826b12b22584227844b0a4a3fe208ec1d5001204740828189069203fc16482878cba0a9a0fcc18903f206dc0dc8d8083f306246c581b11b3904760ea865d060204744c7800903120aac4bb832713d617f40fc825712b60b8c25e961d028907e608e832713d6075418486230bfa263c4f683030cd212bc0c482ab12ee232c19681811c66381470b8e29050e18fc08d889d0fc61a3436d9187045a07e4915891e8fc7062403e821712820d342bb822b048e271c04188388d1b01240c482ab12ee232c346903c8c7f12dc6f945fd83120aac46b430983120aac4bb898f119600244f3814b06121f8c31f432783120aac4bb8301023a263c46581d5001217f4193862313ce052c18487e3824e5792193c5f103120aac4bb898f09fa13dc4f687e312b6170c12b85a3064d1f8e4f688cb03120aac4bb80dd10c617c44c784fd001213dc24b961d13ae17040a2889d0b42046caf28e9c8bfb0c0408e898f11960754004863f0c461f8c2fe961d028a2fa444e45fd93da17c427e84f70bfa256a3f1c189055625dc4c788cb0012095c4ad961d028a227408d84bc8c7f06241558977131e232c00489e702960c2409384bd9be20a3c6ff43019196)))) (q (q (ReplayFast.packedGroup 6 0x59ac569923703660f7e10b88de861713dc27d8545000e00ec42588e311d22bac40c801714ed0af6004810109f613f42f682bd06161fdc429430b8616428c4a6430b81c24744178c5b111050af64eb8afd12b503ae20687ec80a739348e896428033006402980ea847713ec1d781890bfa17e40708e4d1c2627f471940eb80661a8c178405380a600642b687ed06d20572029c01906d200cc029864f105a0572029c01906ca00cc0048053058e03ac50280b681d713dc27e82d5059a171c00482c702020da4019818909f6514c24981610a7e4bc40e9405380320da4019800900a60b14080815d140a04d4a119452815b27ac29089e880a70b54990859f06d20db410684fd000e13dc2e38053092600ec05689f322860b5415882bd047617ec4f489ab139621ac3ef801b0822172c07542bd89f60ebc4f589af10da2b9c00d8c84847708ec4d08957122e2eec0c582bc84770ac42098804815b0b5415888ef11b623ec47b8aeb082608ec402405389ee13f416a85c7088a4c8400c836906da0834019800709f6115c9d2849302c200ec476807707da014c42588e315d623a440c801720a609ac6364053800e00ec99082d700a631ec64a854d2225014e990818907be41cc576401986d20db410682d5006613f400384f7031213ec36b8019058a1b0c1fd80ad05e2193c2e38457274a124c01d854511da163c03989c705ae0fe418784db17ea2fdc5f88bef17f2014c48740ad8d86006416286d700661834312856d015a124c1b4864f06da083416a82b10fee241c4b0888311c6258c4ac895f06161484262464390d621342ad886e815b0da4327800706da083416a84f709f600ec2a2858f0c8623b405682d714f523b604c923a8c870b5415888fb11c621ec47f8aeb25f2190a312c0330d86006416282d506ca13f427b85c30c4a1f66206817c8d87006416286d705aa13f427b86c30b86171c24987d91137188c1f547d985aa13dc27d854527051b0e01983690fda49bc00c82c50dae0db410682d5056213dc27d860d0c9e0bc49c788ed0b1e14742a283dd07ae2dec24987d912c2220c4b18a0f12b2131626286c28fb30da4327836d041a0624571920914f61f649cf8adf03fe236a3ecc2d50562226c4ef89dd0996168c3ec48ed800e13ec2be8097006a02b45718a7b25f20b5c40dc4930fef2bf45cd40ad800e01cc483888311c6257c4b1882100aa156c40d402d821229ea00cc3650066002405b87ed0dae001c004810106ca00cc0bf8099006a0da41b6820d00e601f416a82d909f613f427b860d04fa00b417885c10926115c2b6854507f21fdc1878019015a23b2016c6d705aa001c004810106ca00cc0bf8099006a0da41b6820d00e6027405b84fb09fa17b40c4802d0c7a2afc1fc830f1a1a335c5fe810917412afe1b682d509f64c8c508c58f0af51b5e1b2803300120b1c08086d7142200cc00482c706ca1fb405b4a978312284c55f8ed5152e3baa578c18912b625342fc85fc957f062450d8a1304de2a5c7704a8b83fe416a36bc00700120b34163810109f613f416a85ed03560da41b6820d06ca00cc0c48073151605fc558830f0dae18f468e8cff1a1a335c146872e95630f84a114a8b86ca00cc3f6817a8daf13f427b860d15ae045c01686d70b86296e52d947f04ea33c2489cbf124462fba178c36906ca13f4316862b02820bc2351ca0514f90c3e351830f1225281627e8135026618ca32ac189068e4a0231ec6550c7a27aa4fec26b2c85195632a89f10ba225da4fcc347172527ce4f989f90a4626ba4f9c5210a4a26aa4e3d32109f613f42f4890111f62064479884b15d623a42e78017193124ae29092ee8c4b002431186250291224e00a912690fb21f448380cb10990c3e351830f10f920460ff8cf68d47204402a86a29023204402c88929173209412b8826905b13f409a88b88d470c3c41640198356001c01c84fb09ee150c1c884fd103620fc3518019105920fe4fe883e903706246858cfb03622fea187cab100b6206a056c87b11fe236c558830f047227f405648d783b2206c00b884c91ab0624128802f039d22b60038189115922e60998630915b0b4c01b81d2907f248c2ac892a902b117c6a548058a9217ea3fbc009020220e44128819101a0384196402d801200b431181488daf258c4aa89070dae220a3f8c32926651fbe1468ef303663e7a3f0cf8d08c23e5a399c93301c622c238bc4fb0af9021638b88b1010a205238bc08d0106207a364c1891c3638240d98e468a730b540c485390acd195e6ef821712650c9e77181b91ecd07560c48e23042e359a00cc01909b506be0049362823b091c1154033823a075427e8009031213ec1938105006606bc1d6849d037e17b42fe863f0bf220243248a9708d2079c7c2464989fa00240df81890bfa17e44b6800709ee125c1c9849d09f638ec3248e0b1c8a38e41da8e510a8a06ac836464992e613f427b845f084a38dc4bc84490c461704725463f89f613f424e85ed031200240df83ad0bfa001c27b8497072618fc7198e131cae390457b844b04d6256231fc00709ee125c1c9863f1f6e52dc7c6463f89fa00240df837308c2079c7cb45fd975617f47aa84611ebd17f623184691e9917e614782951c7506be24d803389f600cc0d782f787a20eb20d7c64903aa0c9c01981af0a3a) (q (ReplayFast.packedGroup 6 0x57c27e817d271e0d04319415f80e602642df889b02bd0d3e1468a1912b2095c4c6415f8032122c27e848f09ee1704248848d02be4bc42df834f16ee01cc04c84fb075609f42e485f50a8a00c22e4c019091613f424784f70b8209f424883690b9205bc314c15d1731172600c84fb00e616fc1a78b7701321974b34415f841e006424584fd091e13dc2e485c10b7e01cc04c815f04fa1f14192862907d5057e00c848b091e17242488649105a057a324c927173117262df80730132226a2dfc073013213ec04b8580863313ec2c0407380e6124400c4073803201cc2e485bf091e0c622dfc31b02ba09f42df882c86331724039831b115e00645bb800709ee19241c98189006e172426281d30fbe098427e887b0b8218d418c8c6f18ce33b462381ff11d223c44f4c54d06f25252262c4f709f65914b2a431980e6172418d8649098a0c6413b49c78a9a441a18cc189000e00dc0e9801908b60db415883190b1e452c03b83ed138e212c47288fb15d6244c62f49c793e631ec8c98c8c90f709f42e4c073003213f427b85c90646272c24789fc8c07180c4a645c980e6192400c882d0916001c01b801909fa13dc0c485c902ba2a741b58369039e123c4024073938e001c43d8073285e0c62493c4fd09ee170413e487b938e09f44e38649000e00dc49384c509ee13ec4f482d110f61514a17858e93d3006427e84f7091e122c2e049cb891600624e3c019134b122c5cc492783120b34a1781ce9247062462281fd17e1244e146828f28b523de4be852512d921ee0c48007006e13dc27d853f03a6083c47b88e91096236c40c8aeb10f6005c02a8bf891ef083c27b84fb0a7e001c01b818905ae450c67688f713d227cc62f8c950406249c48789231216107414792ee91ef062448947c582b6271c0b04649891a0062262c019091a006407d818905560d1c15282c9000e0b1416393af0bc206be27b84fb0a8a13f4245847b08ee00ce2e3803186020bb44714019800e13dc0c484fb006600640d78649093a126424a8031075a0e4c1a382a70c0217fc2624031806200cc00480f9020223da324c03300324d1c167803100121f14324849b265203e447bc40d10691f160198019268e0b3c0d7803109fa002427b87c511ee191413b85c7092e103407c48f789fa002427b85c10b86125c13b8363016d1f1627e800909ee20d4080886b092e29f42e04649806600649a382cf035e00c4324883510d6057453e83150f8920d627d8ad7152605ea3e2c64904fa13ec1d6803300324d1c16781af006213f400484f70c5a0d3c56b938f016e043c43588ff272e125c579815b00e21514180858f11d91926018803309fa19243e2862d0fb310349c747c5806600c41a087d88c9300c40198a7d0c920d043e2464984fa13ec1d6803300324d1c16781af0062001c27b8835093e0e4c324810f15e6151436183010d462394473825711c520d60d78031006613f4004800709ee125c22c810107222b5c1f086329037182c7c582751dd11fde13e886310da214c42d886f10ba168c1cc866d8c163e2a32fd1c519d917d627b818909f643740e982530a7d16d62fa82c3224914c61a7849d0bbe02da262c5e704fa074c176895312b2238c429966b15be2a1c0d9844b089e3fe2176c18903a609f400384f7072629ec351860b05da269436b88f085db062456f939f15a60ef4474403180620bb4a0095d085db0bb42628495140a00640198009031205c40809347054d1316018801905da4ec45cc42ed806200649d884fb09360eb424e803124ca00cc32f849709ee13f424e85c7000e126c1c9818909f605c40b7810f286a2bcc2a2830111e213144714031a4ca13dc27d89cb142a206c018849d093620d2018c9cb001200cc50a816f103612dc0a482ed02e2036c00c800709ee062408082a70b9a4d1c20c85310932125430082d1006250c44598037072616d44ed866d0fee256c4a9895912ba208420f88f69037272c00c84fb075a4e9424d8499141e206c1784a0f89fa13dc5074a1593962812507c27d04ee19142e04a0581d6002425b91fa93d3210c42680551019197e324801909fa062427d907d0cbe0a942f64649892e13dc27e849d15ee171c0038393003200cc0c482cf140a17f431f89e90c92044a502c89d13ae03444ad49cb803200cc27e84f7105a271c4e5849d092e09dc4fec5c70c9d27a65788a97052a09d49d18972939700cc5028133026a03ac4e549ab935617f24edc187030a20324e5c01900660024a298a75059e04024e3c323105926ae2fc895f99ae0a3468e4917851a1f8247fc4fb0442492a47bc4bb250523b647192f915c5220e2e382bc90d713ec1d7800909ee0404994849d106b125c0878af315ee15141808ac8859f0624b2741138b9a127432a863c8033006424d883524ca0064435811305aa13dc16984fb0a8a0eb41678497060121ae00c82d311e60b2447282d511f6174c088863e906b00641b28033022205ea402c6c30fbf0b5c40c91cb10951b5e0c4801b049e285442946c389ee13ec2a28a7b12c2238c4a9894f19da14941718c3c8d470624812910911d118964a7890703b224c22fdc1892cd6263448d81d9127d16c643088f1002a20d2178c2f110a5109e10b84271b75136e9908189098a23c44ee893f13b614845698edd042e362a262c18915be) (ReplayFast.packedGroup 6 0x170424880730012062427d857b267a1984311965f091203f416282a6810b00c427e8019091e13dc24585c10c8a171c0428007092201cc27d82fb02be01f4100824f275e451c2be424f8402006403980850062123c27b84fd0916171c2e0864505f60b34128836f0cc2599a100c0190062123c27b84fd0916171c2e0864502be01f4177415f803201cc0428031091e13dc27e848b0b8e170431a864505f61234248815f2c8a09da0fdc04905c62b6c81f415f84c2001c27b964108b6057c9d782cd0bcd057e27d83ab0312074c0af80a504264dfc58e824303f632547b190ad1e3507ee0c481d309f60eac0fd88db121e246c58b89e9049d07ee27d83ab031207fc7838c4f1dba3bec10081fb076e22fc4d0885b10ee13748ff415f8312074c8a3815f0486376c0ff8d8a85f7123427d83ab000e13dcb208491091e06240508037098a074c3ef82ef0102057c60881ff18050bbe810827683f3299c0fe81ff1975057e0c488db121e057c0fc8b12845f0b8c81840b9995a09ac658403184fa00c403980190012001c0c484fb091612442468b990172198432e8b9301fa18b401b8251045e15dc115966901664a140ad422f810a09f400c848b09221b5c039862d002602e432e80310cc22e4c5cc800709ee12341c982ef045e27f417d830a8daf241c42680cf1235193e0c08185108d18b600480730032124405c865d006219845c980fd04fa122c5cc848d091e13dc0c484fb0bea074c1b4853f02ba15b49429668845f02e432e80310cc22e4c00c8491091e09f403982ef116a25344b0885312620ccc06e866b045e1ce2177c00900e6006424880b90cba00c43308b9301fa122c246848f010a001c53d8037297a094413e8b9909ee062427d9669091215b4207853f017a074403483690c9e2b8c321883f019e26e205cc27d0032122c2488b9905de02e41b288ee817313ec00484fd003201cc245827d09222e64177815d250a18b445d8161091a123c018800709ee17d42f38037017214fc1b791c10ae20d42316ca15006213f41638b0b0dae18b250ac27d0032122c2488b9905de123c01884fd031244e416c9441058e4394a9f42ef86c60bba143c28715f216844b049cb83a215b429f48cf83120cfc5b346d797260d8c32746c38b7e00da018c27d00610d06334866b140100c600c848d00610a1e2d38af8806301cc00c800709ee00c4143836b0d86095401c9641091612441a087df14f627f2361c28706d600c40398019000e13dcb20848b09220d044fe848f000e00ec0048a7b00e603f427d801909ee150c16c8243091259a42078ad309b62b7c12385b08683006424588cf06174a140ae42878032124414342d989fa13ec986428780620b640038073003213dc14389cb07260dbc24788cf05de0c2c92d8475081e15dc2b684db13f90c2e143803105b20dbc00c8073001203f44678315064613dc27d848f0a8a001c01d81af13960e4c0428489250a1b0c2c788ed065a1b5c084885a85df0c8c1a042d985aa0b62143c03100321984177848b050d0bbe003803b09fa13ec2bc848f2642090c2bd92af0bd61f7c185865f15562532143c661006213f427d936b0cc20d8c0048073006203f400c84fb17320574177928506a215c4b3440318032001c27b84fb091e151450a828706c6122c2488b99007605749428030850f006424580070032124401d84f709f6123c2a2828714eb238c85a884a850f00642488a1503120c045cc928514fa05741a08369050d28560c4847b08fa0aaa502c4df02d9232613a93a290c3246c49f88c912e621844ee89e3060a08bc19985d10cd643ca4fec00901fa22d44a6895910a624f606e8a1891df193c1a048cf89161244462c27d173122ee24784910bd603f4b344085841e0214033806b0032122c2488831955a2e62042c073010a084c04f8019091a001c248803709ee123c27d882d0a8a1f7c41888af29c6090a457c217181d20c600c8491091a001c01b882d0fbe13dc24784fb0a8a062462f82430032123427b848f09f6001c2488037105a1514a71424393e62baa042c019091a001c2488037091e01cc4168085048620c444d89f30ae202844574243803212442468007006e20b43ef84f7091e13ec2a29641091607dc0398c7b06e222ec9e1824303124d4410648bb89ee13ec2a287df000e00dc627809f127e21446078047019e410a042c019091a13dc24784fb000e124401b882d0a8a01cc1fd80a1115e237c042889b02bd22be27e818909f650d458a866115a215e244dc939128a149446f483191de237c2b88aea905b123424784f7031213ec0e98ae90a7e0da4567434189fa18ac58f862c810302144628831010224f2178c8bb104e020449a415f83f2303a039c34105e2057c03984fb0cb24e3c2c042f182be0bc45878073003213f400384fb0b7e0d0432c817d271e0d8c316815d07c2233c03d4341896e0bc60af8073003213f400484f709f60d04246848b091e1244220889b23f620b423e80bf228e50bc29f85c705da0bc244dc007003201cc0af85bf00d20fa2416c007003201cc0af85bf017220b424893af091e122c1a084fd001213dc0a4831723820b344fe482d8032122c1a08491091e20b432445bf892216fa43dc1cd0b1d1f16226844f1ef1172622585528b7f02f405d8251275d04760c4811c8683))) (q (ReplayFast.packedGroup 6 0x6865028155034129de8d095a094e3116ca464a6780a201e471b80c31d45034eae580d28243153409040d380a201e40698ef68c5f13cc20680a515ae1602069c05100f2299c75180c31c6e18bc0aa91c91e7e1034a11813f01a5299e29b805100f2295e1358aef1f65293e27992da942b01e402886bba50e36da317c05100f2572c7bb462da50e3bda29bd28700a201e47bb4535a50e3dda28dc05100f20f569438ea28243113413a804903fe43dc31686ef0dd61adc81780d9024207ca1d1c7211c790be683791ec843b1bb482b86ef0d6e11349f780d88343140402880791c6e3ecc7da80c305f10556502850100a201e40aa80c7034208747d98fb505f31c84751421d940a0f44502815503421404063805109e60eb422d8481043a0be41d182911d5a1c847e743a3940a05540d080510a0213cc1d6845b0902087417c80c723da1c74869850100a257f452b8c3685f331fc7e98109052209ac3e1421d82aa13cc1d68481140a068402883a3003e0874533401f851a007a10ec4f3075a116c8f683d50e5d0686280805100f213cc0028ef71dfe087476b828d23861c74869902307a20eb422d8481034203a47808c49020e4664936421d80a201e49208ef68343042422d84811e020a4435d91c282ab01440aa8a05142a01e477b82912b623c020aaca1505220a341408a0500a201e427a84f302aa3ecc7a285351f9d05565278a1505220a341408a050a02014403c81551f6a56c47e9415580a201e4279826d0a363edc79f81550e4207fc9fe82e505f206840238ea305b63ee46db821d096e1fb4160c2c10c5d146e028851b2b623d2228dc26d09e6146c0d58537075a116c0c886ef0ef2484a527ca1505220a341408a0500a201e427a84f31f5e3d047e085358a36068429a85370bd615dc9a44a15940a14040288a4f142a3ef4a248fbe942b293c502805100f22852533c50100a201e47da94a504d61cbc22d825b07ab06ac38e940307a928562808a152a6655145668c7d089a4db250ad5332a8a28547d94a5798fe1c8463e4a5182c6027a527ca050a02014477c8a4f18923bfc56f826f26d9293e02885011dfe01e477b8a15a5e65292507d0a10d6a574a502c05100f24a1c7d846a78d4e1c8a4f4c4f3075613cc9bc49a19c2a37ea3fdc26d0ff5246e1de81b70f364d02487c347252d241e65b81fd1b110a661cc83c2844709149db421d843a0a6411148ef85ca18dc53847fb83720642320c59716610c0e0218640852f0ad414b402b860600aa3f7c3750ff519c614a87ee897b19c425e487789ae2a22439c04914a121362889380844b1454112436185720d823e0ca910f81211e226939a8e23012438847dba03e422a395c40b14ad1b7606d966e8ce3036caf2466186e219c2143c445050d191626a887284b3153412c4249882a0922316c44d149d188e19d8a0489cf166c59540f3868e03ca214c0c315510f3619e927a87770044b1f430b8a02551a183c0c71659092e0628a9a836b15348c6415583fe51620a9c0c301fd0496107824b246904661b8810922f502e61b89096810b0dd4214407f83fe1bbc387818f032607cc1f282b9046209b4139832b0e55013628683cc803f0a447a4401d8ee6434c230801d02c60424073401d810a007c08c877b06ea000c3b984610ee21acc869869300f2001408480e901ce0a043ed83b10726049422280d52ba614540d381ab003a029c03f804d014202e2092c079000a58fa08cc7732066533a042c7732066533c00f877b06ea000c3b9903308c2476486986931c2a042407480e702320214044950e810b1dcc230903323b21dc483280131c2a36ec2878d85010a4944aa88dbc82330a0405080a7003a06ac0d3850f0a323f241488f7a81a7089c052401f803e1dec1ba80030ee640cc23091d921a63854211810901d2054c2228447089a034c7a1966b1c2a00247978291226e3d22069c77321a6118408480e901ce0ccc0c0877b06ea000c81991d90ee21acc03c8e15073e30ac14683a10776049426e815504c2034c08c816b0db60c1a0aac1810ef638541ba81550e6e1b6c9fc816a82ab2f645f0954717b9054e3b990d3021203a40738333030240cc3b886b300f20354ae98119056606d41cf828d07420eec09284dd02d6055436d8153060f2f2439b41b580123cbc13782911e8e44cc7a4401f8ee640cc00f950e82ab1dc435987732046434c349810901aa574cb1180e7060e05ac36e86db217a05542739187036a0664119801c824b408c86980890116039c00d8198803f1dec1ba800308c21dcc8698693021203a407384dd0112049420183bb082a007a092c3330ee21acc3b9903300f200143b7868f02d6046406a844523690216084869321a64d9c8eb80e880e7081c901403186960d1407e401989f6062427b800709fa006422d80310916123c248848d0b8e02141fd8073042650bc0928a0f0aee15c411582cd175e591416285eb0486103c9d787df1932317c63692b319090bee27b84fb0bce0b662b8853e849f004c00b801b255e17d440c4073806213f400c848f09ee122c2e086450b8e01cc1668276840301a41fc415f856a0b0c4be4073a50e006424784f7091a13ec2a2849100e600240af858f297a080416c8b9484030db41b38019091e0624a209139054d057e00c848f09ee13f4018848b0b8e) (q (ReplayFast.packedGroup 6 0xbe410a84e30a1612b467f44e385f2085467c84ad80824f14abf877b262d087617c8215250e01440028393088a0e8c10e845f095a142467c44ad8082021217cc2f90a123bb2255c05128210f3e783850f1db10be694382f90747142478342f985f2142478842f983d60be41c2c5091df50be610a84f900a2001422883932126123421d84a109620f5c7908cf905ce4eb210ec5110a123c7a10ac21506ea07ac94380510a123bec78394e108c253cc5408ccb19f107ae70a81eb042b142473b41eb8a120dc477685150a223b7433e8f1e8253114c23b843a81d30b6c8b840d38d7e01e654a80e880a307ac2a68079250e034c02881291c12031478296210a0a3c2c77495ef1e1e182c1ba85031e0e13cc10a914f1db108561ba884725ea08547864129a50e01e402881291dd108661ba84f509e609bc22692f52926484a094c079250e034c02882191e0a141478585031e0e07ac2a687ef1e1a04a4137844d155223bc787412983d6034c02880790a0a0a04785860b089a470c47787230e363c3c3bc87950251086602880d300f214149438f0b01b607ac28184f3018e39cc10c8ed9044a1534171956b0e3e40bc85c903f0426552c0d493450552194432e861b1e1d08660288079250e034c06385051e160a348e1871d20460674109807900a24a1c73980db0c5e56e46c3421585022aa20f5d48100a34a1c069807900a23e242a681ff0a0a3e2c13a81eb0f7a3e120f5d28701a601e40288f8903fe14147c590f70dd640bc13e82750a9a031c74a912d1f1e4414484820f07ee4c7a0ddc049008633820d0c1a103762d242d38b4c837716942d18b4a83432d0459f85a1166d042e1e595ae80a3042c02840d78be6118c14885d92419014694381bb01ae06845a7826d00a201e40ff854d0e4244141ba929c8377035c0d080510e42068413680d30a0a140c03c84f3037657c46fc844d04fa0854909845b075a0f3c1c281d303d62c6406181b1187908565a3805083d7034c2828503037609f40d08df9089a01e4af8826d09e6074c61381b1288a2c6437783850ef22b441d641bb8342559c02841a180a2034c282850300f213cc0d08f651fca06ec76480c31cba2b4c146825b0e3a1cbc86981ab0362325c1e7878908b654ea0ddc0d30a0a140c5698aee8343035c069850500f206848e4928722410686a9b805082ab0a3c898405180a2034c2828079250e3faa028c0510342035c5a781b305f20a04147826d09ea13cc22694450dde1bb43bc87a9043a484c2d68a712bf501460f580d30a06035c028826d03763fdc06380c51d8e396c17a804502a906ee0dd805181a614142818051042907ae06985050a0601441ba80d703d6085680586e7018a472473041eb86ea06840ddcb4f036637eca2290672ad50686069850300f24a1c7f1418387ee574206bc10b01ad05de00081510f4d0556069850300f23f8cae58dda82a307ac0f193ce82174a1c0854129889a484c2d6845b2965042e135807909e6042c094854f2ab611949fa8eb5018e3f6c1ba87a68253034c28280791fde3fcc0ff854d23160a049b78a4f008e373a085c0d30a0601e4279810b02523fb432e9345044e3724023952109de0dd49fa902a825313cc13580d30a0a01e47f584650f92140c7f191d5089a3f6c0638eb527ea0124277952082175544832854d03fe46741408a4f00021eea06bc26b01a614142818079250e3d4c7a88f4f01ae042c3e481291e9a031c06284ad04d601e4a504129889a568425091d50b5e3d5431a863708323d5a085c0791d1a3d4206bc079168e3d42069c05100f2068406285371532055456491c9155a034c5648537021613bc54440d381ae068429b80c501a62854028815102520b8cadb828d1c7a557cac8415181ae068429b80c70846034c50a8051152255a4b1d41298342014406385370252034c50a80450342035c29b80c500a213cc0a89591260205942a68b5082a314dc0698a15008a5482094ce831e8a557c76b40d7834214dc137859f018a031c0698a1515b6035c13e810b02ca0b8ca4f88b702ee2542085c1a1018e146a06bc1a1018e014403c83d501a6285456d83a3008e068429b842300a201e427a816505c655acadc871d0e461c6c38f90d30f361adc3698795205e2afc09484a1030612fc0a88a972bea531c10a821901ae1114066843b08b6039a06bc26f11de574c2d780d70cd2156c085918722521e143818759095606ec27183c30a512b6e0d080c515310e8e0d08537018a108c02881552a9a0e8cac94ad188b6484a4f4cea9018638f20d0c9e9159214dc94381a09593014403c862c93d327a429b4a9780a201e4533d2871f6527a64f48ac9152e0dd40288079250e3bdc0698a15239228140228a66940b06cc5024ac980a201e4556d2871e7d2aa622690c1239a116c2f8948724252a660288079250e38da4f4c9e9081214dc03c80511f5e3bdc0698a15008e2b224f4c05100f213cc556821313d23ebc1ba8a9901b62aa45334a9989e6160454c81a92a9614dc328807900a20a04154865d1f72153c17295c30e3e42e4a04861e95930dd4a904aad955a2a5a55fc2e324e52ab61ba80d3142a014403c89e9008e3ecc77b90ab04b12aa629b95a91f652a5e028807915274a1c7d74a9180a21b9c06395a2951313cc9fa4a87807e4282502d0452889) (ReplayFast.packedGroup 6 0x122c2cb848d10ae12222ebc7cb00a2175a3e5c37306ea0dc47d7848b1381175e00c800a874b0f341b8837506e613bc22d86510cba0e947ed8faf09163f747ef848d0912123c78288570a063f642f985d713621f3c3e587a520ca25d41c783ed07ee4b3c697497586e20dcc1ba8faf00224434697485786e60dd41b88faf1e0a0064000909307260e34697800f07da081c641910d0dde1a6c82091b91d62371425b913a886300140288392874b0064a5e800500a2031c218848d07260e94a5643cda50e0f3424592850b2600641b8837506e62b421e6c3cd00a252f41e685050bc90f362c9801906ea0dcc27f83cd0bca515c9438abf1a5d17961b8837506e62a4a1e6c0190b2613fc1e684b10712122c1d2c4b10bca19441b8837308b6139c06283eb074a3a8c7db8f771c6e0b8c30443cd8b2600641b8837315b62b9c25894bd0c5618cc02880c5018e10c41f58a7d295a0e94247849102523edc7bb8e370b8e0a441e6885712ea03344444ae795922b9a575c15b041e053c43f4ae795b64c7c56d84b107f20e26246838895b7164c00c837106ea0dcc9438ad195a23ebc6978abf21d52b461b8837506e64a1c7d78ac98a0a515a55fc37106e60dd47d785051fb613bc246848f09160e342e093c107da18d413092251e09225651280c124fe0d9c92e46d1852a1b4202bc1b309c1015644a805500ae245244ac89500b221fa4f2d33128aa03f24b3c9e5019e03344b3914b115521c6438860f10e9288e1b883730a8a06ac5118ef6955b102c23e83a895531f948f290469537514c9b542f78a1a0bda54cc4b32cb12a1663a854b18dd071e54281c70f7a06e47a144098812144c1e583aa8bc7178c9c24a978a9e42da54ad0b70f76076c8164a9187f20f9a546cf5b1f263afc33e9000951315342a790028a534bb48ca85288edb19943b64a818a9a080ca624a47948e4e0a538d559149f0ba41728e92948f162c332857d06ce163a50fc2e521f5286e22595c4942f163ca71836b29b1285613a8a1a92a3011c02487f9151a35bca5b8d52916f011ca9747f9808e51ea3e9c047009235aa3dec1b1038d1ede6d382171e5d14a60db85288f13301c10b8c568f0b0f9439dc20303fe33ca38fc50f03490d6638787070d361ebc03083590ac51c6e0fe80430de21a1489747038586043237fc4dd07fd0d5624583548dfb091480e46f9a9d647949c946e7a846103485384b88da3059410b86f88d5b014427a8b068cf7011465746318a9a121e0ff867889030a5423487d323b90f3e329873a874706cc37f424b84963462198c45b23b9092e19883a30e364194125805109ee0f3c67d8d2704da140c0c88d410372427c5fd43cf87461c9439183710cfe092c0248ce7060e2e3c69d43a3aaca092e33d824b1a910cc602884f709ea13cc16d82e305ca339c6a695d1096e18c40a48323148e0fe2131c4f700a2002a125c3cf1a32098c699859f05f233ec13583310496342c0d991c9051e4c0c6698d4b0762121a125c331050234641318d3319f613cc24081a7049606ac1d18d3a8663346467d82631a66014427995f70661120668c8cfb04d60f3c1318d3309e60a0414881a71a9606aca2293030dde0ec4ade83ad090234ea1e7c2631a6601442258331953634ea131ccfb0b3e0be402884f5076a098c69d833108b610fc222837f0e821d2481986f10e4a1ab468583cf1a310cc62cf82f9076a0cc422292a8866333ec198826b1a310cc62cf82631a760cc468586d105f233ec27981910356069c14091dd0e9e415c12d8d188da3167c17c83b522ed0cc62cf82f919f61bf468c828d051e334c99a8d4a84c7167c17c8a170da2342c22f844b0b3e0be467d81b3076a2e04984837f24621d0418290230f363464958819b0a5614a4131833123461a242fb46d18b3e0be467d94ef19a60ed42798d190da2117c6a592d90356112c13593028da3167c50b82f88d5b33ec2cf82f91a3206cc86894dd0e9119ee9758d488497334c1258d328cd3117c317c44d010913ae2a7828f05ca13aa30fcd172c4a558437d461b818e52f22ecc45f29e516b60b2853788c203b2297c3712ae1146e00c931c86bf0edc96a43298b5a0ca415b835e888f19a433585a8874751143789244870b041c01e42f9888e0e8c02884f7070a444417c4385a7c255141b88385260912b60fe92dc888f12b4abe84472a8a13cc28d924525c5146e0288a9a89c7112caba44ad888e1d243a99545076e2ce2223d3e12a8a0dc437890a9088e528c25683a3240606c40cc81db000512b602884f722220be40218a372a89111ea3c87250de24f841e7c4f30cf50e8e64e850119290e16135947885f335242808d40805f009c0178853001501ae035914885eb0b946d74223858e088a16fc3d9001e0e4c028945c843b09ac7c24215808e0bd20f5c047042e1fe2045c54f0c3d02260218680810f0dcc04386f901da1b0435e808b2141021e1b980870ea60e8404680892091021e85493c5010e067202fc1eb070a0144002805f02570eec1fb90cb257d017e00282f9042a4a1c028821d07620e8c222839507da11341e78509177233e477680412076053c2238375143e55fc850866f084a1b4434b87b70256017c16f86ac879f3c1c67a83cf1e16142c29793c11e1a0984584905724ae3ba21d1d287074608741d882f923a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2402880c5018e38dc751817902ca072445e8091276a09fa0e4d28706e20dcc75182e31eed02469438373007a0dc47d880ed15620dd47d780c5018e05e471b8db71d46059446683e111a2133400680131f663ddc5ea8bd307f6000445e8a9d10f212fc0a78d210392234c2c385850f221cdc345877d016211ac04886a724c107262c78255142d06f628781c8822b44d4221400d801a0fe201ed28707c203b41f6837506e60fdc0de8fdb1a5e04547ec81d71e0a0e2c641800f07b200f413d835b092e10c201ed28706ea0dcc07683e107ee06f41f68fdb1a5e04547ec81d71e0a0e2c64183d9001e081c2778dc5074a3d340d986f7090e237424e806b00790e960c482250f7d075e94380ed07c20fdc0de837506e604547ec8d2f1fb60fb40eb8c831e0a0e2e1ba8373040e469c377869b237210346e241d7a50e0fdc00783d903ae0d6e1b9800b2256083c40341d781da0f8494383f7037a075a08ac0ed07c24a1c1fb81bd07ae0454900849528460dd41b98a531e9a13bc6e285090dee0d6a13dc099006d045607683e1250e0fdc0de837506e634bc7ed83fb07da320c08a816304f6508c6e2427b800202a40488a450d3d04561eb80ed07c24a1c1fb81bd03ae09ec964811483af0fdc218845703ad04561ba83731906042406d8d2f1d62056c0a7889f10f221140718115059222221aac37506e606cc0dc8f4d1482320a13dc37306ea34bc1b8851d07ae4b24758815b029e227c4508891099a11b43c085cb078a0f04009841d083e228c995881283af4a1c1b983751fba125c249844507c203b40eb8117253a3e1413d8865257a212435b80e30e46470a13dc37306ea4a1c94e800507c20424641803b006e508ca8541d786e60dd47ee84971a5e3ac40ad814f108a227c450887901be049c722888d06aa3e14137888504f6438a0dec3a508a20f6424c849b07ae10f4524843b018a031c27c85990b2a191c2068179037a4e142bb856d0cca06a41b1836506ce075c13b838a837b056c1b984350bae227c43c81bd108a037c72645d786e61cac2eb80cd13c2183c4ec472b9a6e053c75d45d790e221a22a3c28d26d910d64b38874874b1144218843c837b227c45585cf114d03b694381bd01da0dc41b9848d091e0e942c18546874b06f421a837306e20e947dc85d707da000427785630f661a140cf94c68a8f1cac2a38fb08c13202438745d7837a0dc41b98a66886b4a1c0de837106e618247d943c787ee031c96441bd891a06f21c5c373041e44ac0d085d71fc906f624583c707da03b41d283f711fa11d447c83eb09661244247838b0726056c28281bd12210e2e47e83c707d6123c248843509660fdc47c847507da03b41d2838b02b6244499694f5037924461b9912b109f247442780cd10fd23f61fb83c707da03b41d2837506e613bc47e92051fc23f6c7828d2f040e123c991821d09f22afca4a86371fb923f61fb83ed11f9121e1ba8373090d23f6076837506e6123c94384879fb623f478243c786ea0dcc1e39277091e121c1fb83ed01da23e494388fd86ea0dcc2778d2f1fb2081c395858329c6416c4888525125123e624780ed0a124c8a243c37506e64a1c7ed43c788ea1244247843107da03b41d2837307ee0f841c4965908824c8c27a9641001e09f40de912b11ba24444278909003629ea0dec37309de07dca71872b1fd23f8c7f28f070c6e23e2076c3a501da121c23a88fd09160f1c1fb83e1091a0e2424784910862191c22084f52c82003c13e81bd06e6083c89581a112222074427801719110f1e245848d01da121c23a83a506e60e3c1e3838d27e600442598505037a123c0ad8647041e44ac496891d103a24a42d080551a6923f61d280ed090e23f428184f308ee291a47ec48701da122c1f584351382001c00784ff11fa14540e948fd81da122c24383eb1382001c21a91ee8ab315644924811902234ec0fe8f129023080c40848578dde202634d90408def34bc7ed81ab1e0a081c51d4487a50e0dcc1ba8f05250e0dcc1ba8fdb074a3f840d5837506e6121c1728f848d7f12ac83b40eda50e03b2243c00109de121a304c1ff1ded03b61b8837306ea3ebc07684791c6d15fe0638a988a6709fc45e419f85ca3dda076d28706e60dc4076837508ee3eba076c37106e603b49438fb681db0e941b8837301da4a1c7dc40ed81b603b4943848904a60e941b88373091a123c2c785090a66067c0c484ff0b2a3ed47bb82911445067e06d837106e63cfc14a819f09fe0aac404419f86e60dc47d985950c8e3ed41558637130103b61b8837308b64a1c07686511eee0b9430440ed86e60dc49438fb301b612240d583a508b615fc2068db701da3cfc28a857b033e215c77b40eda50e49b414a86fb0d7e03b40b181651d464b0c06384b31532051c0a583f90af6055c19f82f28aff4a1c1b8837322c615e42bf8ea30a2a084c79f926d0dee40bc97448f984ea5252475c18903a5215e00084ef25b51f3e0ff8a3a8f97085cb05472b8e5627ec4d8852311f91cae39588eb0a3e23e2395c5250a4226b22ebc9251252148446e43a5a50e0e921e6c6e508164dec246872b096e4afc2798aad240e22521d2c5d70b360e941e6923d0962175e1b8837506e63f6c7d785d7002234bc78282070f9612dc5758eb08f970dcc1ba8fdb079a3f741d2923d2916) (q (ReplayFast.packedGroup 6 0x156c2af89be82b300344e1855d13fd04be173825c81db003449685591229015602a882f1026016c40e408b81160dc49438373001a084c7bb93971b6e03b428a81a5035205640d582810e5d03b610b8f3e8117003494380ed272e04bc0458505071a424c0eb848d2439075e05d837506e637146418f051a5e02a441b837506e6126c10e880f104603348a5881281174a1c076812f0116059e006816700224b0c0ad83732256083c48e887f01a209f44844167871e0e5427a80511609022e097837306ea3f6c0068f0503fe320c9cb83e902ce424c2818fd9234e1bac817808b1f09059e1b983751fb63c140ff8c831b8a34bc10780bb01522072097c00d272e0dd41b9812f08aa37147ed82171e9a062428a90eb1fc23e14aad8f04825f00341ba8373025e57440818eb11fb63f747c2837506e61c84782412f86ea0dcc09784511fb904be228837506e63f6c7c28fe12bbe3c1208dc00500a20e42081c00d263d03b61ec80c1801e00341318390815f00341f440ab851e2ca2049c019276902360fe8114810713e49e0806183ae1702013c25100ca009c060400d810600341ad8a4b22c601841b88093015629c413f837106e622f449b898b011a1aea055c093001a03b41ad8a4b22c601841b880ab04fe29c406d938f015e59fc4b540af86ea0dcc4cf898b1322175426a865b24d211ca055c093001a0d6c8b181788127020c00680a500fa020c00680ed06b6292c8b180610126036c13f837106ea0dcc538898b1322135423687810ed6101a049c37106e62b5c13f8a71126e267c4c5899106721354203875d100642fc32d85cd0b9e25ac4cc834705960aa2041c00d01da0d6c525916300c20dc41b98093250e3a8c7dc8083020649fc04b80651eee0b9c05580af1322202c45e80e30016031471b410381060184006835b14960dc41b992871f72458c751821300023ddc17380a102c64ba438786d3281204ba055ca4b22c609fa041c061001a03b41ad837106e64a1c8b18ea3012636dca65808309364a24055881702ca38dc06280fe815703b40068093299601841b8928706e636dc1ad916301064a241598ea314963ee47bb82e70936059c057837106e60a0407081031c6d020e055800d06b6458c9448093299601841b8928706e636dc63b849d0236059c00b89a3010623020b3c8490106217a055c093299603b4006835b00c20dc494383731b6e458c944809318ee292c7dc8ea30566046c05581671eee0b9c299416786e20dd41b981670106059423689a313a21e042e583c10a3a147c9bf89cc82374a1c1b8806106e600340768db705660d6c8b18ea306ea20ac419881709aa059423687810ed61912049d287012600341ad8a4b22c601841b883731d463ee408d849b16f63ddc17380af07160a046db9289257238dc0b280e11091046e1b8837300c20034076835b14963ee48b18ea31eee0b9c13f89908127004c076800d06b6458c1b88373012627244d4841107861d543b384010dfe01f494488cc812703b4006835b07520dc41b9806114963ee48b18ea3012615bc2b58f7705ce02bc14092b91c6e0a449e58fb6815f084c00084ef2191024e076800d07520dc41b9806106b6292c7dc91631d46024c1b8837304260dd4a11822709423cfc97487110e1219448119101033a3edc14a8876812703b4006835b22c6004c030837106e60ea475180af0cb2029c5258fb9042600042778db70c4201ac0348fb307d6128414c89cd118e024c48c88990d4a156c08d916085330dc414c84d506ea0dcc4d688c108261bfc0b29168815f0dc41b983d716220f2c26a83ff0ed21dbc3ac86b1074a26b4057807d25120f3a1ebc371105620cc14cc411053219121e7c37106e62c441e584d501060ffc46082998ed21d6414c43cb86e20dd41b989c91346273441983c30eaa1d7c3be86b1015e01f494488c702ce059423643a588220a621c5c3f922220314a7e435b8bca01869438060856720ec4e48083119903961e583a88123024417182e91f1d024674a82e51d750186006806122c60fdc0ad809108a20394218849b041e213a0ebc31d0c99039600680ed00c2292c8b1845107ee056c048965b0c8e0394107827d0f8103961b9849d041e09f40d0866d121102461fb8373225501861fb837506e63f6c697820301220fdc1b983751a5e3f6c00683ed000213bc7c2808b0e1e1c1c34d87af0aca0184072408b80020dd41b984ef298e53141728eb1096e3f82030c3f706e60dd4697809108ae14147c284a117ca2f8c7ed83ed000213bc0eb8eb1096e3f8431c82e5165218ec0f9870f0e0e1c3434d87af20ae1fac30e80610ac609740458591084209041598335079e3f7a0ebc00109de1824a624115829e21ca072cfdd0c6e3f843f690411d61024600683ea807b11542ca843a801b0dc41b99287007a03b41f083751f5e3ddc0068c770122002402880c5018e38dc75181151f6e03941488a49088a4db413781c988a63ed208ac37306e20dd47d78599218d03961b883731f720b9c63b8e3702123edc14892610e3a434c0728165284636da048d28706e200f41b98fb306ea3ebc1f080ed26c62954221843d1f723edc2ca8fb50c8e18dc24a89ef1406174c2e789810bc62822006c37106e64a1c01e80ed07c20dd47d7800d022a4a1c558803d06e20dcc6db83751f5e) (ReplayFast.packedGroup 6 0x1c5358159091a06fc23a939702b60e3447585e706d20b34314438d800e06249d786a30f11056e9cb835b003212e427e8009037e1234247842f000e13dc27d853f0a8a16341c684c5105a02fc03b815b17310e3600c827f06b612e4217800902b24ce40c484790556084c9cb817907ce13dc27d848d091e14fc2b683510b1a151427e8007037e073401b836f0b7e20c438a831b07171b5c10981d9147a0dd64c680cf129d0b2e27b84fb0a7e001c0c4803703a6090c3ef8c6c82b30dd424782cb003209fc4cb800106b60dd400c84b904fe0b2c49a8159031211dc23c858b055626744b485d11d3e153c858438383fe07f468c437586b60dd400c84fd0012086c25c4375803209fc165898f126a0d6c27e800909ee13ec4cb83750aee15bc25c83af1312265421f8493130a14fc1cc851f1f0d0dd600c827f0596263c49a835b02b213f400484fb0bd216e474f92e90e121c3c811874706ea12e421f845116f64e947c0898505b2554c7c6437583123cec779898f09f60f9c1d7898907da3e341cc8199256226141be81b11f3e3e04639838324010b2e1c582cb06e20f9a165c38b06ea0d6c0ac801909fa002425c843f0596252c3088947071a16dc323438d871625041ba815909fa13ec2f4878705d23a7a165c15900320d6c1f084f7000e002427e84b9087e124c1c88a4f09f64e94048849508a60b6413e821d05960ed44a9438b86ea0d6c0ac801909fa002400384f70312116c25c842f14d6293c1c683fb07c212341c5933908ea11e4247809105560b641658571076a27cc4db896d135e29a42e88f3a85b313dc27d82d8871b006427d835b07ce12341d5809107da056427e84b9001213dc003842f14d6293c22d910f0532056400c84f707ce123424784fb07da0b2c29f85450b0606ac060854b15150dd61ad8019001212e41ba842f071a4ce42c5438d82b213f41ad80190972002427b800706ea10bc5358a4f071a0f9c57080a5127e0ba46b780810b7e01a42488881019a21421c6c019097210bc1f08577091a0e2e49d893f06f224e21bac35b003212e40ac84fd00120dc41f385770fb20ba40df8941001212bc07f8df286e300641ad84b9001213f421f83e10926006427d800909fa10fc9d2809108a609f410e964286b7056400c827f06b6264c174801904fe0d6c4c9829907d605640c48e8106e6248499689f50c2227dc2bb8943081a085c6b7435b803209fc0ac83eb06ea0d6c1098577133a183c4cd932d121a0dc473781ff1d350dc6000854f20690d6e1ba835507d6056400c827f031224d41ad84a91e66085c2068daa86b70dd400c827f126a0dc44c7835521fe0d6c0c48e971d02118410b8df30dce35ba1bac3eb02b200640c482990c2e18541748e8106e60dd42bb840d1ade085c4a3932d12050dd600c8a07265a24ba1b9c01903fe03021b8c371250e0d6a1b8c00107d6116c1fd81590a9e40da1adc35502b2006413f8e9501223e14254899286ab13f40049656859705641748e98856726244ea861113a50aa600384f71381087614c815905d2087214cc01915b9098e13e8009000e253c2e2898f0272037c313421d84ea3a720fac27d003209fc04881d79036253a095c00709ee04aa0acc01902b23e9a0e4c4fd001206fc23c816781f203fa0acc01902b2347c75081c91f32000400c8ef503fe15340c48f3d02ce50946da41678002006402481891e7a3bd427e800916f606fc97881668393000400c8ef503fe15340ac8d1f1d4201240c48f3d284a4b746da8c750166000400c854d03123cf477a81ff284a36d402496710e1e07c4109840d0145059e96e8c7482b3006475081671f060724000800709ee0e4400c81590092062479e8ef525ba31d41ed8fa1208a562a0e4c01902b23a8402483ed033f37f4000867682cf000400c81591d4201240b38dfd209d059e00c83f31f4d05660fe8ef481db0ef49ea92ec8183030417282e31da503067d382e91d35022e000868080ab00042a686f4801b081c8ce400180020304107400180024a1c1b98375018234bc0ac8055237e0004943837306ea022c0068fdb01da15c41f34055801a01520acc00d011603049c583e681170004943837306ea3f6c000928706e60dd40608d2f01163c14103820f12090306000837106e60dd49438faf0022003406095d11fc23f6c5648fdd0c8e056431b8167092612541c889b51406140c95f8fd90ae2147c4ff4167a50e00041b9837506e23ebc0608fdb001a57447f08ac91fba18dc0ac864700220e3c95f909306421264246857709e613d47ec8a030bd217cc7ef4159a50e00041b983751fb63f840458fdd0c8e18dc4a440c1801a0fa4000837106e60dd49438faf00224afc060826321bd0306000837106e60dd49438faf257e3c1400693970022022c08d83910a063f640cf835501824abcb0688e08207006435f40af98ba32340d98c4c80034a1c00692c3000200341f34001801a02bc000815902cd02be1fd8103011600341b883731f723a8c97487090d4202bc71b92a3272e36da057c10306e20dcc7dc808b1d464ba438687eb05d23ecc00080c5015e12848ef847914163ed20cfc011267d0006228810306e20dcc7dc819f06e60dc47d981031f72022c00084ef03ea1c343f580af0942477c0e441598a0a115490e848d071903b600680ed02b2))) (q (ReplayFast.packedGroup 6 0x6240ae816b12d20aac06d86230dbe1b14371833b0cce06041a28b0304420a9c5c980f706d20b5416288e70272265c4a7870306c2032c00a890d1116209c033820a82d7006413f85d50ba2263c247899682bb002400c827f000e171419d84df006201f40ac8189217e200c371862302d6036c155896901ba2d6c2488858825b125c57b41278cd609b413290f0822700240c491e9055503e60c482ab09fa13ec56b83470bd20b54152406181b6056400c827f031211f423f84790916123c24684b90552265c4c289930ba2018408980f91d5a3f5c2548fc082273ae47fa84a91fbd03e615a83b7076a244a030c2971e920edc7aa40318226006413f80070012049c09c803101f205e42e2812d12d20374030848d130a13f40c484fb091e057449a90210aee0bec12785eb176a30720aec01904fe049c07c80610916263424784f7091a001cb2092870226002409c803102f21714096896901ba26140ac818902ba12240ea8355051e0f8470c8379130d05764cb84fd09f617342f5856d132a08d40fa412d8226006413f80070012049c09c80f9006205e42e2818926620d6c15585e1133a24d42e689970672137c16190bf0ffe122c344898d0bee2e2c2cf8ab501e2253a093c0f908b600c403083fb02b200641c682e302ba0f5c1469055250e024207cc031022601840ac801904fe13f4004800709ee062407c864f21fe049c2118355087e12841f0849307220bc44c785c5130e037c4c284d9082e04b47218df51c32356c5ce854f042e07ecaff8370825b0004089801904fe001c0048139006205640c4812d1aa638046f880470a9e1f72096c001003206240968d5d1c9e457470d412d8002012420b801903120edc33f904f0e461b3c09684c906ba41ac278854f1c490d7626c846f282a1e0c1ae86cb0e250dc6264941485e3002408980f900620e34035835b06e205760ac801905c60dca093d0ff0012044c07c803102b2006413f84b902ba05f41ad82f106e2037c04883a908c2279c465812706e50ea60ac80190795037e004800701be04e2178c18900620184089800901f243fc0ae817d28820d6c00c84b907d209fc1c6893507520fdc05e820f05e207e448643a9800e002409c85cd09fa13dc0c484fb039217a44cb856d0cc626541528235058a07d44c28493131a171c50c41f5883a147c97741c9892a17fc50c898c82fb13f400384f709f64a6c2f682d5093218042ff83930bce09f40b3c2ed13f9057600c84b921fe002408980f90062056413f8189055601ac1c6899312d2263c25e85fd0d1a0a3c2548e6a80d72ec42dd88628063044c00481670226002401880fd02fa0d941b1827702ba2692018c48d0062044c1d4801904fe13f400384f709f6072423e847f0916123c2bd806b06da0b1416385c7247600d4402406b80c2006425c83e9091e122c27b848d000e5904140845b02260fec13f84fd03120a9c1b18367078601ac91d81ab04ee171c0fa85fb07b729940cd43c38226001c27b818909f600dc0e785450b1d00c6089800903124084018817d01fe03f423f82a681bf263c06f85c4874b04e44c28017104d0dce1ed83d682270dcc9c784fd02f203d427d81370bde002451c83a5000e13dc203804707860fa424b849b0226043c1f683931d723ab457d8c4086e70dcc1d2806102b213f427b818909f615dc2b884910936127429f85e916060d6c25e897d0c7a25ec4b6851f1d950dce1d281590032101c20083d707b622c4000815905ba006456e83d707860dcc4a1890309a64cb44a3941f0f161a3cb1b81688803006413f8189126a085c1e1835513263a1c24884970801101e1d28159003209fc6bf82e507860d544c98491092e35d4200c98f084a26321ffd21528590f6e17282171afd0f5e0ac801903123a421d2c4fd001206fc000815905c6006413f84fd09ee062425c89930922125c24e898f131a265c21283a515ea222c87783d70b8e16946ea900722ba3d721d2c15905c6006413f938f02f204dc4ce80db07490f5e4a788b5024e2572177c18926a20bba1e7c159003209fc27e8009031213ec2f78105071a0f3c4bb84bd16b6232a1e7c159003211841e5c2e314dd01861f580610787002400c84fd037e12e21e0c009031213ec0188b8287530064004938f01fe4cc407e43a590ee25a21adc18906b50e360ac82e302b200641728e0086e312bc4a0435ba88256fa030c01907d6018425c421d97620a342dd8a9e82b71f7c5ff4061803213f400484f702b6114c21f848f00c2171a0adc4fb16f60eac00c81c902b602440ac84fd0012001c0c4827d043a10fcb21849504ae098c15594410bd20d2415282c7007648ec3ef8a7a84c72dbc4b8421d84fa0fac00c818909f610bc23b8b9902ba0d8c1b5876c82b713ec5bd83ab07d6006413f8009000e261409c898902b609f40fa894f0732263c21780cf1319056e00c827f09fa002427b8453087e263424785c114fa0334445415982b20dc40ad835b003209fc27e8009031212e421f81bf08a6072407c827d04c608744ad8853116a037c70b82171ab10dc6206815b001213f41ad8019097210fc003916d04fe0f9c1b88493130a26244c7839908a607d20adc35b02b60f840ac8019097210bc109800909f6160424893390cca0d8c1b282770c51056e27e835b003212e4217800909ee) (q (ReplayFast.packedGroup 6 0x5d64b688e50a4625ea0b6c00119da00640c48c5f2936326a06ec01b065a037445f416b97ae215207fc189176a03fc62b415d827209da0acc15706dd03fe0c48bb5235e307207ac0f50032062481c82e50212389207ac1891c2e042462b40f380c20cf42c440b7831223ac12282d905aa073a04fc1fd1651018600c836506d20bca018c0191c520b9472740158032001c0c481590062018407a809f042602dc1fd809b01fe0e34146815d002a116c82a809108f612441558037104a25b442a801701e500560ae80f502b2018407f838d051a00c404f80b7013602741fd8213003213f400484fb075a024482a8461075210fc24b80150e7a01aa0aec0f502b2018407f838d051a027c01880b707f6084c00c83b12166103c04840ff813e00c405b809d001203fc246820a81ff00c404f80b701360fec0ae821301ea018400c800708ce024407f845b14d206ac0d8803901e503fe018809f016e02742bb84fd001213ec07f8b03024712742f440b782ba027c10980f502b202dc09181b30de64ac20aec29900c1048e030815900320b8c1728ecc802b001c01a80f30fbe018400c849316f616c41d484b9084a23d44338015107903ce030815900320b8c62140b7816e06ac04f8031045203d403081590032002427d80f3075602440ae856f0a7205ac5c9812304c6095c1469643071a04b408041238032018404f821301ea13ec1d5809103321bec3a8845b073e29a4091847922bd048e000841108b603d4030809f042600c403e8159071a0a34550898309ba439c20181230ede1a3c9e3416b89fa13ec2f485eb08fe1cf20aec01909ee13ec2bc853f01f3180433240f3803213f427d84990a760f7424685790446023a05bc01909ee13ec05b82d50a8a2dec8af40b781e620d404f80310452002427b818909f603e42a2848f0c02127415380b681f313f400484fb09324ca42469321059e15bc2f440f3813e00c4114800909ee062427d80f3054e0a9423f860101fe126c2a240f3813e03d4030815901e6123c300849d160608741c640f3813e018400c84f709f64c842a2856f07a212345bd83cf0121027e0308031003213f427d809f01f20e340bd80a502ea05742c0808f01e605ac24f86e700c2006427d83af01220564229827d2c860b8c296416b8062018407c838d003207d20aec03102f6018407c838d014a006427d847f28aa160209cc31d124d03e6018806100320024003813907f603e48b680908273036c0188835014903e607a8159051a036c0188009000e04e422d817b014a03e4536413981ea056414686c102c6057207ac06102b20b8c1eb409f8062006427e8009092a123c21f80f680c300c400c827f09fa0024030809f01ea198c09c816b132a15b40528ad708fe14c4047416b89f600c409c8583081a15f209cc06101ea198c00c809f09fa002409c808f0a62006413f80f50aee262409c898f09aa018427e809f0cc6023c4b4803100fa002400385c50666038c0b686e10ed61ee424c89848273006413f80f50aee26242b789950826018404f89690b9a00c403e8009000e17744cb82b70272171426e848d130a50dcac087d68273006407a857715c2457a07ac09f09fa15a4030409f80c21734018807d02b2006413f8009000e062404f835302d6265c0bc9331280a26742e280f509be24d485f82290ffe200c34486e30c46036c15282c9058a04e44a7826f275105e604f8061003209fc27e84fb0be217a40bc85770ada24d411a899482f3018427d84fd0be217a4331809f0062006413f818902f203e415280a5058e15bc473823f132905e600c827f1312018427d84fd0be217a44c7809f0b9a00c403e800901b60a6c0c0898503f605e4105c49b01fd07ee116818909f624d42be823111ce14ec0e841798062006413f856f012e26541208826813f01842e6801904fe00240038179133a4cc42ef898f132e027c0798ad702720a6c0fd85770ade26244ca841325de147429086fd11cd07ee56b80db00c21734018807d003209fc0bd8989030226140facb7b0dcd060626a83990f72459c238417b881a00c204fc01904fe01840bc899d0bbe265c99880312302198c27e800902f6162407f8181014a027c2b688d5037e125c24d810f025a239c9908300830301842e68031003209fc2bb856f131202844ca88d50826239c36c85210a9105ee004801904fe001c2e2806102f226742ef89970cd64cc44c785cd006201f40ac82b105920b14163813901be253c473817b066e24d42bb856f13122654209892a82f713640c0816d0db6099c8c3417980c21734018807d02b2006413f84fd0012001c0c484fb0ca2199c07a8935045205ac4cb85e9280a17140c084df067642fc3ff880321aa1a24371862301b60a9415882c9058a461c09c894f04d24ea20b5c0610bc213f4004821b0062006407bc4b9284503d6328803109f62ada030c031003213ec07b94550ffa03dc1a5806101b605ea030c01904fe03dc018809d1312025c413841500fa002400380610caa0b3c4fc813905aa239c4cb823d1125018600c827f01ee00c404e8989012e51544ce807d001225a45129329130a01844c7865b25221ee2030c01904fe03dca2a899d066a002400380f500c204e207bc01904fe03dc4ce858b02bb298401840f780622984004801904fe001c2e2803100fa) (ReplayFast.packedGroup 6 0x13041bc814b024a247a0a5c667030e00640c4805904720bfc6958d051a5a194c149412b802e026c27d802f09fa0624091c123055503e604d802f002e037627e8009000e13dc0c484fb093a06fc24b85450bd20e4c155863d0c7e23cc4f589a713ae2bdc29285c712b6232478f409b802e00bc04d80dd06c60d941b38349068609dc24e800709ee125c1c98019001213f40df85770ada171c206864b041a13dc27e85c709b623b430185fa81bb006427e849d011e0b242c4409b802e00bc00c84fd03120b4c24e809b054a023a04dc4f7031213ec1b389ca802f00bc0c48175002e037412881d1013604ac1a180f88257026c07984fd005e13ec2f782db0312005c0ba80dd04a207440c081ab0256497c035817b0c7a398c7098d67008e18c2095c001013603cc27e802f09f617bc16d8189002e05d406e825103a2073c0c08019000e4bc413d806b02f618f47358e1319ae010c2a7878c8137062400b817501ba09440e8802f029604ac155809b081a05620bdc18902560aac035800709ee1254302839304fa05f20acc251031205fca85822b02b104ae27e84fb28cd026e1b1814b01ba062400b817504a207440e7818109f600bc00a801909fa13dc155809b05f614fc24f835102e64eec095864d20c2116204dc18905560d8c0a580dd002e05d412881d1030200bc00384f70a721254302839304f205ec04d94d300d605f64fe8a1923a2275c4b985d513c505ee27d857a829703740c4801702ea09440e8818109f600bc1d680150012001c27b85770d5e052c0a283e1072203e41b1834902fa01ac2b6853f081a1254302871504f228642fd89fd13ae25cc2fc91d081f3006427e8189054a03e404740dd802e05d4003803711d617d4300801702ea001c01b90dd06ce00641b582f303125104129822d11d6147457480b7005e199406e942f0395037600380370012037407f81f5074a001c01b80ff13b60bf446b89b70f62269a06ec9db126625b442a8969104a25ec20f82bb06560bf485d401782ea00bc00c84fd000e13ec1b282d5058e018416685ed0cca18f406e857102f600dc456851d0396005c07f8c73194e0b944b4401783ea07344b68855002e20920e6c9db039a218c406886d10b208cc0fd41cd89f613f42f681cd002e08cc4d389af130a07ee17e90f4839b20e445c80e11c65072e0038037129a254c4298821002e03fa0bdc175005e0b54163801906ca018427d84fd0bda199431e82cd06da072c0e680bf013201ac7198e6b1c2609ac0bd41cba416037601782d502ea0b1c1b284fb09ee14fc4568baf01b90606004802f09fa110c259801482f70b944a74175881a05d200dc8f310c6006c4d34175800e00ec01784fd09ee13ec0fd87df02f615dc1ad85710bde150c07f8175030105ee0008007007607ec3ef84fb005e006427b818902f6072c2a2820b00d6307c6178c1d22ba2ffa105c4fd09f6514c2f7860501fe09f48f041cb82f6001c01d81fb0fbe13ec01783ad09ee06240c081cb042a03fc47288f712da12541c98b1283971f7c003803b03122b1460e83df17fd05ee0e58007007607ec3ef818909f600bc1d684fd09ee0aac079856d0bd20b5430084950bfe16240c0839304fa29ec1a3820b086e238c49881d902f5085627e84fb0bde514c035420b8fbe001c01d8ac5184650f461041cb800e00ec0fd87df09ee13ec2a18181039600bc1d6801909fa002424a857b087e514c52c817d01fe05d20fdc4fb005e0eb400a80190012062495780bf228e0d9c1b5944105e605fc2bd814b0cca12cc0be40dd803213f427d808f0af500be00c84fd000e13dc0c484fb081a00bc24784910916151401d81fb255e02fc8a3836706d60934a20942f048605fc1798a3d0b8e0604325816b01ba23b20fdc40d005e001c248803b09f613dc24785452c821f7c0e585710302226c0c4801903f630146328c59008e58420fdc00103121e2410b81e717fd060600c8189181e317c0c08c6c83971f7c003803b09f613dc2a2801903120b2c1218c0f18be060664d8a1f184d05ee6768001003205ec0c0828d03664aec62a4181800206246028c45008e43620bdc0010312303c62f865f042900be248802e828f20fc4de402f8916123c20684f7000e005400484fb02f617d42f3803705f614fc2df802f24be05fc1b18277028e47ec1f08acf00f5051e38a80cf871628f449f80cf126100be27b84fb091e05ec2fa85e70a7e15b4003840d006e16fc0e5851d05f6122c017964109fa00240ac814706c609dc2e389a526c21c5422089fd10c2232456f4147802a0024003836f26b60c540a383e100f5056600a8009028a0d440ac417b82f610340038015003200241b2836d06d201840bf8665029605140b08181017e20b41f0807683eb24e44288017103d0606810836d09f60734508417b8916123c01781ab081a13dc003964108b60fec00a801909fa00240c484fb08ee11ec2f58a9b0aee15b429f81d30bce00dc1b48061059a16fc0a285c700ce01a432585fb13fa206c57183db107e190c461893d137100be0d5840d09ee001cb20845b07f6005400c84fd00120624140835b26be0aaca2085e101e60b1c0a581450b9a073c0e880130a3a11ec245849108ee0f8401b8715228a1704b0e85fb07b6206c4a9802f12c2255420b82c30eb505e6003803b035d)))) (q (q (ReplayFast.packedGroup 6 0x5427e8009000e17b4150840d02b200ec91d815301760dac12682f300f60f84034814880f7005400383e9026a01ea0acc4f709f614fc27e8009000e043c0df8497025a0e4c2e3830109b6238a0a5c4fb2676005c27d8159021e052a0acc0170056049409584f709f614fc2f3814ba55e15ea095c36d022248ea092c4f709f600ac29f801700320024003818903a6043c01b85e7175e0b1c07e810108fe51542bd40ad89ee13ec29f8019000e062401b82cb11d6090c3ef8c5f1936303c457854f05ca483a017c36706d60bca015c015002e123424d84290056124c0a9800926520b1c0b8802f031202b409583dd024a0742095c49309364374092d42f173102b600a8133026a0fa4a0084930936062409283dd015a0742092c49309364374056d42f019d00ae00b80092652124c015809d858a057202cc01906220bca015c48d0012005c9948015093610a40a98171005e124c0158133173100be27e818909f615dc81085e9054d00ae27b849309fa171c00b8015091a126c0a9800926520a04214801909f600bc2b685e9059e0da4325802b00b2026e1438af90b46277202cc4fb09fa17a427b85c700ea00d402c8787128101d61ba885880b306240ec80591e72085c6d8405980320b948ce8f2a806b00647d482e5203500ae4ad894f12b224c4186896512c60a1c19584c3005500be27b849309fa171c24d8015002e12342148b7b09f6150453a802f09b624c44ac818915be59ac0d98426805f124c00480070936005427b90df072a0524a0080ce802f00bc27d8189055613f400b848d01e612642f483490b120da424982c5093615dca20820d019d00be00b848d09fa13ec01784990bd900be0178017091a005400c8009000e13dc0c484fb00b206ac03a849b16f6126431e86650ada51541b383430a8201ac0a2832d029a43fc20680350bfa1b243fa85f908be2e7c70581ff1ca501d600b849900b200bc00b848d031201d45bd809b01c60bdc1e98671064e03fa04dc1891c46384c04e81b307ba397a03ac07500b206ac017801707620fec003818909362dec1ee83d3006a17f4056809b21663932056c02f031217f402c8017091a16ec86d80990366534c32b407580b200bc00b848d002a006403a885509262dec4b9809d0b7651544c180ad12d204944bc8135024f033444341258c2e109480440ad802a006427e84f7028204cc55e8882813b06247118e13036230b203ac49b002d016600b848d00ea239424c80ad0c7a04944c1802f12fa062424d8b7b00b221542dd818502be05fc03e8099013a20944998233067204ac00983dd07a617f486d87e1024e253412d82cd0e3a159c811897b20f64b9a095c23311d6131c28e897b08424bba056c01900b2199203ac02f002e123400c80ad28aa01d4095812581360492095cb7b09360624070884b01c60bdc1e981d281c7062448b85fc815b00bc00b848d015a038c2bb8075024a126c0354125803206247118e6b0a9e03e600090b681c7000400c81890e6612644a285d31c462a5c73540ad805e005c24680190932126c2dd809b0c7a174c332805911f5026e20681d480b306241b2836700b100be00b848d003213f40c484fb12ee00bc4f885770932250424d85ed011e218c2b6945506ca0d9c5d8809b00b223ca04dc4f7031206ac0cb80ad222a387a017c017091a19440178075893218f2017c017091a01d4479802f09fa13ec32885ef0136279c00a80190012052455e8acb12b60c4c18b891f13da062c3078f2c80eb00bc00b848d0ca201d424c863d0137126c4f384fd09f619442f789770032062404d898f0c2e3eb47ba828d1cd5026e4f384d112ee0cd400a8117026601ac4658b7d02d101d600a8019001206240a48acb00c20dac02cc1cf07ba0742017c017091a194424c863d0936124c43189d7005e033444e402f89fa13ec32885ef002a04ec09a898f00d6232c5c88e32802f005408b802f002e026c07c82d311aa04ac092807515b2056402c883913e226ec48f841b0cce0fa40a0813b119622745c686d480b32b6427e84fb0bde0b4c46a83ad001206240a58983138a26dc420892f082e016407184431355038e00a8117028204ec46c88a909b2038c5bc86d482972b6427e84fb0bde0b4c46a80150312052c2ea83e902760c3c4af8d0c8297135c3338015022e25b44b7890b082e1b540a5888680eb01d40acc12b002e03e416988d5013600bc24e84970c7a0f8457b863f134e20e44f889eb13ae256c4f3841f030e199c5c584bb09a24b5a03ac125002e03e400a8075029704ec1f44125802e03e416988d5000e05640a5812500ed0566095801701f20b4c46a809b005e13f4004800709ee12740df84970c7a0f841c98af70c7e279c2e389a7107227c44c789d717b6107c3d5414b813613f401784fb025617bc00b80f905a623541d68009000e13dc1c8814b02ea111421f8159098206040be8829104a105c1bc85d5066a2f7c3034181831217f44c189b70bf20de47c0828d1c8105f60c08969066a05f20c0c32f02fb106c0c384c1093a18f43034159813600bc095801712de05644e24175802e026c0ba849713c505d6095801702ea125c4b94175829600bc095801702b3175431f414b813613f401784fb025617bc00b80f905a623544bb89f1131e0bac41c89a7083e26ec27b80070722) (q (ReplayFast.packedGroup 6 0x5c27d83af11c6414440d4031805601c400a8153002e13ec1d784fd001201ac2f68031028a01849c3863d1c9a38cc709849304d65924b21403189f613f4035802b00e200540a98017075e006427b813b02ae026c249808f06ca09dc2e180ad0062075a056c017055a590a029c01709f60ebc029409b89f613f42f6806b002a054c00b83af0056006431e8e4d1cd638cc24982e5056626141cc898e80e300540a984fd001213dc27d85c1087e09f4056807100d617b4078809b0c7a395c8e88e67089a256204dc27d002e00642c583e7257e029403489fd010248dc509407189ee13f42e0827d0012005c00a818909f603cc1559441028a17a40ab834906de0f9c0388069014240840408625013648dc6c740ad802a054c27e8009031213ec056813781e60aac0a285e902c20d241b482a4815b00540a9801909fa13ec03585ed01e2058409d8363063e02b2078c4fb09fa17b413e80150012051415e93870c7902b605686650c7902ee00c818917d6301c6018c17180a303c0fe80430366153c1728678816f005c05d927f014902b600c8e6b1c66384c66b82e503fa2432033cbf9189e31ec0fe83a68057006405b816d002a00240159145029100ae01580b7015a00643328171002a13f427b818909f6019c1b4831d01e205bc152929b0b8e191a078c067063a0dac00c8017265a02dc0568015005619940b881350b9a05b427e84f7031213ec0bf822b01b611fc2be85ed026e191c2c7859f0b8e14742498545024a004c51e887d0b6a1cb2056c02b002e005427d8175015a03c4248813902de06061e08580827313ec00b84fd0bd600548b1966881e302b4015863d030213f427b818701e2171c00c81390c9903c600c864b01e20c8c15e4187803202743234181815a00242458181092e04020c0c0ad0056122c31e84fb003244fc27e85eb016e05b40c38e6b1c660b944a7818123a1061e056802b091618f400b84fb075e006489f84fd0bd602dc0b681890302124c095817d2c86061c79d8ee304da3dc20c3c28d1f5209d47794185802e13ec1d78019031217f479d8f7505ca263a0c0c01709f60ebc22280190012124c2298497020204ac0be9643030238cc7cb8fad0fc2586a0c0c01709f60ebc12b826b2cda263a0bec1891c9a3d541468f8c8257005c27d83af129a098c7c6826b1e1902b60ba80b702da00ac00b8015003213f4003818909f60a040c08369058e0b240be864b088a122c2f482ab02de0f0422b849308a600ec09587df0159060627e818909f60a9c2c480fb0bd105f600c84fd09ee0da416285c70c9505c600c800902e200520bac0190012005405b817182da45140a2416d80322b920b4c2910fc5056625082e5211102de00c83630c99027627e84f7092e2c6a033c0190c9900ae00c802b0c9900e627d8017075603fc1318c22805700ac2db82d1064612745cc402b8032191a00bc067007200ac16a8017002a0024247849502a6040404cc2cf00f717fc462406780ce123c015406780ce00e401582d5002e005400c84fd0012001c27b84fb075a054c0808133026a0b3c2ef84430b9a180424a85ff072601ec2f382ed04f2192c475895b12a6253c4b1895d12b2238c4b28eaf05ba10948ab407b800e019c0158015002e00e40a98135092a0b540048101059e17fc30084fd088604cc21484fb075a06241b58157063e0c6c9a880bd006e0bb43124067893200aa01cc49d005713ec015803909220eb403d4039807202dc12a802b000e026401d887b002e0264003802b007600e405b8255002a0024033817102de15b41b7950b02ae0274080848b02722e620a5c2870136256204ec4fd09f64d7c2f489f880cf02dc00b80070056026401d82fb035613ec59e83fb002a13f400484f702a603f422d9641091611fc23c828117262c2c1b1814504ee171c0b080670bf618941ed881a813302dc01c802b002e005400491470132119c21480fd091611e4092809d0065049616385f4816f00ac27e800709ee06240928491091600dc0a581d3016e17d4b2280610b8e20b43128a7b071607d20a5c001002e049423f801908f200e42b6802b000e124401b847d091613dcb20845b01b60fec0c484fb0a8a1f7c2b880330272052c0e3816902b2312c9508c5482d3062462f8c85155605b482a4159800206246768019162606cc4d789b718ca318c2e892ba82971f7c27d84f70a8a001c01b88e911f6212c40c88df12021e5c8298703083e08cc19c86c70e721a2c058804b040a2abc46d403389f613dc2a284fd0065049601c802b002e005427e800909ee13ec1d6807b02a604042b685e913f20b3c2a2920a815b13ec27b854509fa17a41d68019031202b462f8c9b18da321464c8c8d05ca4622056c18911361e240568c03042e3112056c4fb09ee15141d6801903121cbc58981b32072261203dc02b002e13f4004800709ee13ec08781bf092e0c2201cc02b09fa002400384f709f614fc092824300f600e40a583ad015a06fc24b812d0726171c18088f111c62b4c56f40ad829601ec015801707f60054214815302c602b20a5c0010056001c092807b0072090c27b84fb0a7e005c00c849108fe0b2c3ef8c9b15564aea03dc017003200240a5807b092211fc4f2407b8296005c00c800900f64e14a2a810480f713ec01583ad0032052c2bb8125002e) (ReplayFast.packedGroup 6 0x18f4017403180321992017c02b002a454c0178025003613f427b8031131e27ac24b85c113ae168401a4031802a454c31f801a805f005c27d83af13a627b44d9897f14020e642e9817c804b005c00a8059002e13ec27e8025005e03cc2f6803100c2006c05088d501b900c600b801928aa4e1c55180a4805f00940178061002e13ec1d7801b0056005427e800909ee454c0b790a71606460c87185e911aa170c2b78543037e125c087802d860202b2012c49d003700ac00b8015000e062401282d5005a00cc00d8539005e073c0e8853d042200e49788ad5091e125430283210c0210a401894a907f22c2c0a38ae315e2405201cc033004a006c29c88cf007101660a083ea8073005c38b402f803200ba00dc033004a0b5400b8015000e13dc27d8067075600ec247849500620e4c01c805902a60294079801b0bfe1804a54816680b300e400a8019067e2a8c02c813b173100e600a80190266050455e8b9880370024012848f00660b545858101092a00c40038067007613ec00b83ab0312497c03580390fbe006c0b580bf0bfa091c5d0942f0475019e24c80248067005c1f5802505aa005c00a848f006604d424a803100ce02644354067802a00cc09a8025092a005c27d801900ce160403d945480cf001c24a849905aa005c0c4834b29a6025c2c488ff006e073c3ef8b9904fa17fc07f8855024e25ca019c025091e00540a982d500661624035802d002e006427d8499092a00c403386650b0215e40bd937e8067005400481450066005c0508025000e13dc24c8495072608041f3403386ce0054012848f02a6005c00384fb00660d241a6806b093215f429c923b007602040ad4067800e126427b8495072600642ff81c91cd20b94718403386ce0054012848f02a6005c27d8033068a15e4012853909fa001c27d85ef00d6126491d803b0fbe00e2019c017063100b62cf80250056006413e8495005a277c4ac826f04ea3bd431b8ae2805b00942cf8495006209f4227844d142a0094016803189fa0024247843e805b005c00384f709f6126424783ab0726590c7d740258056005c27e800709ee062427d803100660a041a3802501e60aac15285cd06d20b1c16285c300e2019c0a5848b09264e942a2803b015a1fdc1968109005a25844a98525019d019e27b84fd0b86005c00384fb00ce122c24993a50a8a00ec05687f7065a042401696431911019e00a84fd00122e6403a813502c211040478067091a06ba047c0072a85019e04780670032026ca8882e51949026e00b84fb075e38c47c58f9518e211840848862811f006477882e51e5501c60c482ab09fa13ec9af94530bd100960198031002e005404d829b004a05740388b9880cf00640c4808f1ee500960188033002a13ec07d809b0536173400b816f01b600ac1a08445092602f413e942f05de58749d8859f08ae15f41f383ed00ce004c01285e70a3a032c2da886310ba216c43780bb1085032e1a08017139e22944f589af140202ee26a84cb1641019e87182610032001c0c48125098a451ca6b87df0176019c44d8789042e248c81c890c817b00cc04d829b0b9a0054018801709f603ec1d7816f068e00ac27e800709ee06242e187f7017a4d4408e965d286200dc3ef824314f6033a05ec01709f600cc01880fb075e00ac27b84fd0b861fdc00a816f01b6001c2be80bd007602b48a382bf05ae043453d86c712ae24c4410868b049102f600b84fb006600c407d83af005613dc27e85c30fee026c14d85cd002a05bc1a380070312049454782530ace004c01b851d017a055c067881b0196223a067c0172c86255c4b08953058610443ad409b802a00c40b78017003213eca2a8180806700c40158017002a0024019810109161924038c13507d500ce018801509fa13ec019813500e2026c94d8b98813701c40188033002a04d49a1802b003251544d284f709fa170c00b84fb075e18f415e84930fee014c09580e1131e27ac4f6895b0b4600d2038c0310066005409a93430056005c00c84fd09f609f4493859f08ae114c222848b274a4a6ca2a863d030a01c404d868d28d6390204dc1850032038c146898f13da27c43088fac80e321544be897f130625a4443815f0f3100ce00b83ea8063005c1f5802b002e005427e800709ee13ec018848b091a17041d5827d00e22e6409d809b08fe11e41f39401019e0d145c9803b0065033e13e80ce813713dc27e802b0062122c2e0827d000e12340388b99002e0624155944102f21cf409280a5006e0f9c03480bc80e300ac018848b091a026c00480fd09ee13f42e08007138209f40a584fb002e0eac22d801503122e6409d807500e205e41f39401019e09141a6822b04020282038c27d002e00642c58035014a01c404782e51c623e2c6d88295010d023e0c4808e8137002427e8017002a13ec8b188ba811f0b9479c407180323eac73481691e5500c6000802b002a13f427d815300e200c406f806b0bda023c31e809b19ae38cc70982db0086584a047c4fb09fa17b400a801900124e1c0a2808f01e30d8c0b040df802a13f4004818909f604da018c02b00e200540a9801709f60ebc00c84fd0012001c27b8189006203cc1559441028a17a4b2681570692124c13e87f706de0b1c2a2803b015a0cb406f802d021203d46299643190a472467640ad84fa))) (q (ReplayFast.packedGroup 6 0xbbc099823922560554188918b051e04847f6431182423e220aacff11f1605547f5430f9f120b2c6d4430d9b6e0b2c7d94301889252643bd87490f9210ac1c092d5088e129c25283ef07e62f9c8e342ff84da03d2177c2ef04720bdc89583010a12508c25082350612385417f830f0366063c37790650ef2044c2158445004a0c32187c3031fc50c2617b8235081a53e418481b3031e419408982ff03960c362a68c8685ff0bdc17f8d20861332140e58fb086071534045430185ee14240b38fe30596371a17fcfb105f707f40b342f7822e06ea121c54d04850bbe11c82ef04ee142417b9537035e14447f642f79f0e3ddc0d993971c2a3e241f6802d03fe1f6c91942f3aa6e321a177c50905da0124178851105dd0bc6a9b8dc885df59c439182eb245e3f9a176cf8705d636a213bc4f32052124c84942398472144c13b42d99f2234540048daa84ef0b6411c8fdb0a123f64024827685d706cc0f542d9847212c416c83eb09f2045c2b986330c560c5c229843b091e2aec9e0403d871200f216cc4b1283251da16bc431091a10ea00cc4b100310b56024808a85a734547ca87c52b050b367c98c6b03621f3a11cc23905924a1c16642d18a9a07fc0b942cd82663f747ed87211f090b2e2a6817284734a1c16581b3059208e402881751fbe13847c24239847237149cb83ed059a34bca7b802d1f5e3f6c64182cf83fe43a2166c0492b1607f442b4239847215347ed42cba50e3f64164c17900a252f2163c1c90e1d0b162898e728587117c1ff42bf8a2a3a2215ec26b2bd50aee28a85131d090ade056870e84470a3c11141d1815a074215ac29100710ace0ab8eb28563182c0af42a185ca0a8401b42ad85220372154c27501e90a9e13682a5815a4b1a150d1a503a50a6e136815e80b309ac02c429984ae2ea45d387f085270b940e9428b815a1c8a143c26b02bd0a160ff815e84f714140be4279a04640cc32e819b03320a0410990c12486160213bc1ff02cd09a63fd82678de2047a132c1ff04c7047c12ac685298d094e135825185ca093e056837a849b1a1408f424984d6096a123d04d0225091600187488487044c83292e48003000454a424180024ad211fc001242d08f600092a4800f001c35f423b80021cc2044c001011108e600083a2846b000496e423380022a32117c00128e908b60008a048457000454341eb800207aa111c0010de90876000955c84370004a9542158002283a108c001095908360008ac0841700041174205800216aa100c001285507ee003913a83eb00043f441e7800e1a1a0ecc0010605075e00390fc80df001c03741d5800e47ba0e9c0012061074600093d8839f000451941cd800252720e5c007213d07260008386837f000498841af800219f20c4c00121cd061e000914c830b001c924418180022da20bec007226505ee000914e82f3001ca564175800e433a0b9c001284905c6000915c82db0004ad6416b800253520b4c00125e9059e000923e82c300042de415f8002410a0aec0012609056e000949e82af0004a8d415380024fe20a5c00127fd052600093c8828f00049fb4145800248820a0c00727bd04ee00393368273001c8b9413780024d4a09ac00721f104ce0039210825b001c3b0412b800219ca093c0010cdd0496000904e82470004850411f80021e9a08ec00120d1044e00087ba821f00043d0410d800213c207fc0010f3d000e000800281fb00048c840fb800e43aa07ac001220903ce00385b281c7000481340e18002417206fc00720ed002e003800a81bb000482c40cf800241e2065c00709fd02f60ff821704b2423c90140bb88be1dda05bc0010e09026e003809a815b000433f409d800e0272050c00120c5027661c911119c1026e61a911119b9026608081ab2991025e00082e5008e5272047c3570ee1020622f8aa880671644019407b80021e9c3dd92990de21e4c2229355032101d6000950880e3117c8d9406b8002079a034d34b249d019e1db944c8067001c0194061820e30aa02cc001023d014e003913680730004969403780024aea01ac047051500ce280868680630004a4792871ce6167ca8b83b51cf22ceca34402f88a64ce2016c007222100ae1fd8528804b001c00783d90862002a00dc495268d00661fc83e8802f125c2498036802b11441fc400983fa13a2003c01b005a043c018801709f600bc1d780250036005400c84fd0012001c27b849d0bda00cc01a94530cca06fc24b849b013a00ac1b1834315ee0e4c578814507ce206c0b0940100d2098c2fd8081051e0a1201ac02f0062006c24e863d005700bc27d84fd0062006c24e85ed0056062424b849b013a2bdc0a5805302563dc41468fa8806700bc27d84fd0062006c24e85ed004a00ac00c8009000e13dc1778497037e170c24d814b0b1603741c9863d119e0614095834f1f5100c6017801b09fa062427d8031024600b4087801a8063006c164802d03120d2408782a4805b006c24b801b093600bc00484fd087e005c27d83af003600ac27b849d025a2bcc2a285c1005900be248801a804b006c248801b0936006c24e80250036005c00a84fd0012062427d802f0bda17a41648349054a05bc8539183028a22cc0ab810f016d00be00b8015006200bc0b980a4805f00c41a2834d005d00c600d8031005e0b241678112805f) (q (ReplayFast.packedGroup 6 0x38f20aace3d02aa356a19ac019000e0ce419a93b9016e054c2ec83331f010cd619c80b727720cd402483371f010ce619c80b72772369c8b286fb042e4ac47bd433b9f920bac6e04339816e0ce4230833a867b459410b870f04b10cee0a994f2867302dc19c81850676014400c80b7032a52fc6d387b718ce0114354433b830a014c00c80b71e4e38c45c7953925a10ce619a93b91f010cd60a985d8865b3e440e38f7a81ab31cc0298c7080330cb400c80b701aa012419a81d91a2a08b469c43358092140c0c280ad03b21c8c68a922f1a7d00661968019016e0cd405b80d5065a140c0c2804902a659c42ec872307e2347219ac04902a659c42ec86ef066635148e78d4a83b352f402890a503b10cb60208019024a1a640fe833c81ab006406a832d066a55b469143358032035419680b70092054c0e387491a2a056c0d794af1a7a34fc0298d38865b03549dc8d1114be06bc2a683351a550b4e68e80531a35035600c80b701aa0b4a186c3b724062cec37742d3808202b4377870f0e460b4c0fe830d0602501a186d56d1ef10b4e02080ad0e461c3c37781c703fa562ca03830105a63e42180c2e306190b4e09d82d2838f12c42cd931f06020faa06ac041003202dc0ca96710dde035419c832d038e501a196c041278a1764b38870f03fa08d4633815b06590ce606a8041278a1764b38870f0dde0cec5c7832d2b163264199c40d10990cb628e833300a6061463895b505f1035602093c50bb259c438786ef01aa0cb419c958b1ef6056cada95450a350cb602093c50bb259c438786ef0a3a56141968053030a3dfcada954481ab01049e287490082048c35a81250d3259c437781fd280e06ac0a7844b00ba0dfc06a80a707620e1219ed44f20810cee095869303620edc11a962f15f50ce6ac58fc8866f06149e294f308b610349ed43338276328a196d58502763f4a184c4b100790abe3a88779065d0766258859b263e005415740198032012419681d906660c2465c822d19610c2602480ad0dde562c6d6830902b609ec6ee4333809236ec17d8cb283b30cb40248019016e076417583331a2e146c12587211a85076610b800903fa06fc0ec870f0a9a07b41718f9a866b092c28d43338c3e3512197d61723ca493a196c019065a0cbc2818185066632c465f828f226232ea199c019065a0cbc2818185009207f419982f7096200f491b815e8667006419681fd065e140c0c280492ce20494377813b0d320ccc03981af02b637a2039cc0700e636ba199c33322390cbe6d381af02b637040298dbe865b012405b832d065e0cdc2818185042e1aa419c8335223a005490043399a7e57fc68a4337809208440fe8503042e06fc092870f0d3207b41718333223a024c635433387da4102197c32d0a060614024832f06650cd65f995ff17f90cce19995ff05a2352a199c3031a310cbe05b821700920cb40fe81bf03b21c3c2a681ed05c6140c0c283231f490cb60248019065a3444aff8d2b00a60614694872104950cb610b81fd037e0764387854d03da0b8c7be43278a9a0932191d3c50bb10c76483823518190c061f683fb05db5714933903c846711a43684019816e0124176823300320c0418f82f28603012416c815b015a1bbc37d870f06020c7218fc0510a35006611982ed016e006402482f705b2085caff880103663fea18ecdd12b1632da119c2ed009202dc11985970a16014c0c28aa505e60c6c0568318863736ac0ad8dd486331c3c37d821705de09640ad8f9284670bb402480b704660bdc179831180a2024a179d36309ce116c22282f285ef36ac0d78dd6846708cc00cc377003108ce17682170092065408b80ad0e1e096411942f3a07a57141fd83ed07c50bb602496710dde1c3c39182f305ee0c440d982ec862336b465c82e3280e07f4186c25f032e07b2184cdad035e377a17bc0b700924f143bd96710e1e1bec17b91f90502430422d87f306030bbc28d42f785e60124b38870f0df6101410b81b304b20bdcaff8f9a85ef3e7c6a282e303fa07b2179c2f30092142409992fb0a9a36bc0ad8de285e702dc02493c50a1204cc17993c50ef659c4387821704b20bdc0ad84492c2e3e9217bcfa32bfe4052179c50b02ea0124b38870f0df62e3c177c21704b24ac417c40e588160f3407240b7a50e02da176c0492ce21bbc0fc818e84731bec9384155842e0962081cdb71f621f2c7d940b785ee0bbc11c82ed0612012405b8051005a0bcc11a967103fe1bec7f192b103ba022a05bc049019605d42c98155016e0bcc0168e1502060c0205bd4f7016d0c2617b82ed05de08e408b83090196164c1868a5d0622562c37794230ef21284ad0430985ee08e489582ed00a20c22188cd3125263e1a186cd351f163f94171958b0dda415c178c81b04b90bb617b82ed05e20baca9b8fe285ef0bdc177813304720c442cb814102ea0144016830d05e6012405bc0b7000609b45c78f7685e70bcc63443139fd607fc189431185ee0bbc099823902aa012418c83110636295c13692fd016e0bca18dd4f71eed0c660248311062a295c18bc01107ee4afc1f48503281d0c567c481ff061d0c460018b8e861b3fac64481ff009208d217bc2ef0266147411c83110b2e050417b95050603295c7bb42f785ee44ac11a811706260c341808a5c8627372c1658fea8623) (ReplayFast.packedGroup 6 0x85c0f591f903da06b414c815c832300840c8828304c60c149438d3322560b2c65a4305a50e44ac182830f0086095c6ae828d02ce462c6e3813b1b950c3e06181ca860b010c12b82351815095e02181fd037e085c37d870f033a07b412b815e85074a1c895830e83230c0401083d50506064401094b7250e37da141c28306030fe4ae84289808606fc10b80950e1e058cb1c81ec85070084aee4191804206441ea84b70fda0fec94380c31b6e02540b192c884c7098c13cd28719c1098e9438d7304c600241368eb302763ada0c8c19104f21fb4ae884b707f60fb470a92c902c602541419287196902560238094850707f4225826b074d025610b8095024909e6010928704d6098e0ae8ce083234a1c18a4141808632aa010c021000e0502010c4230042064400c804905c6098c19b93c5015a53cc391845b04be0a041a183492a6a0d3a131c4230322006494395068413080c13141418282108c010801900920b8c0d78153015a1c8c12f8281060609e20a0c4230042064400c820901ca06bc786859702820cca104c019250e33d477b844b1e1244ac34e41918412064400c811705060c5c00883f7257e0fa41fd84a10512362c08d8c030fa60e72144c04502960c9a141c0210322006401193c52ce21c3c39181af067a0084171825f050200640118191042e57d413cd4f3258a3c92104c1910042082413c42378a36430424791cc8413012c00c804905c60cdc0a9967129e61c3c391845b04be0974140828905060c041ad8049042e07ac85795f503da1b3411b830504110c068608bbe84f300841718019004606449e29671035e1d4c391825f050209e41808d851b220cc46c54301ace21c3c9e28753215e15341808efd278a1d4c78d833186624302180cf01066a3c7a13cc2e3004659c4391825f05021c3c9e2877b035e04ac1ae8d910a1209e40fc830086bb1474857854d06ba3c043a5818486bb1474792818527c24b143f9435ba18236421a1d0c11e0204ec5c78f2883230644010411b87ee046a0c8c019009259c4387834100320b8c10b95f5231d05d628b8174804701040228cac804300641a18eeb0042008c0038ee68047006470a802d0622311a010c0191dd60d0c0118cf1008206447738021188e003c88b94230a36128405d8ef2804300640c88ee700820654b1e93c5024e1bec2ec86911de6165c0a08eed22120ef41ce92ed00420fec109935c832301040c893d11dd90d5e20694fc86ab15341a9d42d06a31de43a8845f29810d3e1998f00869b0fec515434b876e2cea1a4c3331e3d0d0e011834300320d2494380071ded0d26943801919ea01041818f0886870064a829276867f14349bd40238032360c19f802300323bac1a18ee700220fdc95f83e907f6128484e909b1de6116c00d934709320e3a1a1c019008a385418c802d188d0d069438d86867f0064196d2871dd1008e00c80230032360c6788217008a0064b38832c867b022c2a68d8c867715341018172866b4fa47924191a9321764779805303223bc2011cd8919ee085c0e4802280bf017c55240238032008a196c70f265e3bba18dd287003258c46c3912b02e50646a4c8b8e816f1e1477e40af9b1233dc10b81bf00471c3c9978f12803302bcab68023003202bc19a80b70322001c196831b062201241a0431b822e00b48be80c907da4c641d8944a83230644003815b035e3efc0298fc08323045c059831102b606bc0c840b3805a537c0644023815e55b401140178166005a011c019015e0cd405b80230636001c196cfbb009206cc05686ef1b9a063a18dc0232ae63e42011c023000e3de218cc3b715f64c54abf402380460c4618883fb07ce0fb4a8f4311876e0124abf40238046045c9cb840d02760fb4a7e8c910092139217bc29508d20f6a011d4df05ee0edc0118049024d0bde024939702760fb42728c90832332440298c92815f02bc19a8019032202da0e3c3fb073906460c882f7263e0fdca5e80c5038e0cf46dd91c91ab5071ea5e8051008a071c28d81af06750bde0c8834305ee02b438781eb2b6a06cc7fb42f7845a37420c8c191062252f20c8c343015a064417b831903090bde0ad81af027640120c8c2f700a60c6a057c191066a006405b832d015e0cfc258931f018a0fac1fb8da71c4e0fec0b0433f815e02dc00c833503220d0c1968117015a1bbc19f80db01910cfeace95a5036609dc07d92ad2b3d02be19a8019297a0d0c05b8191065a02bc05686ef067e36e46e8827701f606cc9568dd4867f0d0c05686fb02c2085c1fd92b1257e3eea057c019297a02dc19a8191065a045c0578d5f067e36e2057c343042e1aa40f58195005a02ba19fc01107ee0cfc05fc0bf267d0cb619e837706864f14a61832c8687045c3fc4341a7a23232058c0b108de1dfc355419180320cd405b8191062e142409d83471f7e09d40b58fbc83230c5c0c883410a1204ec1a183478b360d1655294bc8687065408b8dab12a23e540b0931509c90d060c88e2b067b01240e34191867a06c41db8b3b0dde1bec0c881990276085c91b433d867e0d04a5e8c0d067a323a1a0c0c518d50cfe01680c51b56459410b870f04b23e4a19ccd6500a6359a19bd6070bb1046e1ec83bb023652fa05fd31b2cc202fa19ac33505c60124b38872327990c9eabf877b0762290a0aac155064e))))) (q (q (q (ReplayFast.packedGroup 6 0xa667182631ae90026004816304ae09e2004c02902c609e42cd8009297a0144acd81e71d29018e031809daba20ddc1fc40638032008404e8063018a52f2031c0631ae9027606d80190042565c55994bd1aea0b2c75f406384ae338a014d2871d61008604e80eb00520084031809d2ba20fdc3f683fb017a3614773821728360c9c7808e07027231240768f271df502f601080bd02aa52dc6aa947d00e90556010809d017a00a43f683fb1b0638140239154817b018c04e8029004257441f687ed07f604e405e854d2432047c09b8c02817b36346288047146900a60108063013a57441fb84b70fda00a420581031dee3ba4a5b8e0880530084031809d2ba20fdc3168021005202f4a5b93b2817b00841964029832a018c04e80212ba20fdc09c80291dee361477e8c490906085c2a687bd01f100a60108063013a04e4ae883ed231e1534086811f0e8e04dc1be8d8718060efc2418d8a8043018c04e8021017a03acae883f707da1fb41fd860d032a075c0ed821d02aa1184146934f0cea0c9c36084d30976085c0149672843b369c71387b71efa543c8ad825883b74a340ed94b7043a358c6b0854d172e04341a88338843b011c09b8303171e396c09d8e6083b7076c6ac8daf0a9a50ca0edc04722aa0b4471741d7aba20fdc09c81d703b606c40f58dbd0a9a000418141db98120b4463e41d7aba20fb43f683fb24324a340eb81db1822303c5cb813b1825076e10b8047026e506c1818b8f05f2327c0c28c9483af486460382d118dd02f604e80eb0179040e096806d03ad02f6031809d2ba20fdc05e8103250e3ecc7bb8e3703fe0a348ce4103a50e0c54a5b8d5d05a2392205ec063013a57441fb80bd03b64a1c08141db817a04e4ae883ed250e076c0d881eb1b920b3c6e340bd827257441fb8483043a36dc63b80bd1f650876241813b03b606c418a81eb06262e5c6e441db9816321c0bac047060502760318021013a05d40038e7082eb008404e92871ce6018c70a802d18620edca98409d80c6001c010806302ea541404e8357186e06c475481ff0a9a000411a409d8042018c0ba809d2a0a076c61b821d1d4e0a0c374891b06663ab2141d1b71d510876a82942302763aa425094f11d55076e06d802d29be5664753819984d606cc10e410583620c3418c81e30001027601083d500c605d402580211c2a4d5c04e840d1d6a4e240ff8eb7020a04ecaea4175804205d445b8d71015a085c38782591d5105d6010806302ea3854141802d24a6300459d81b1061a0c6437d81db03310a0e70a8047026e0c64a618b8f005a30f409d8c3e82eb57741ea8163008e085c09b812b015a2e3c811870f2c4a09641778ed102ea3ad20b1d2871ae5018e0b180eb00c5092e2a6808880c700840318cd90086022c0c6c54d1cf1058e0b180630042092c0c68cad19b2085c3f683fb19e2506c1698cfe831b018c021833d031a1fb41fd816300c6085c0218283283640f4b1e845b0df61c3c8fc932f05024304792428386763bba0c6c02100c635ac10b80430319092e1808063004235ac0318021042e336401f818d82c658f4387932f1cf1058e0b180eb0319058e0b1806306821024784912b0595058e0318021031a1fb425b83fb049632b4678804702c5092e031818d0fda12dc196804307f600841a08163842e02540c48163259208b670a958c831b018c01092871ce5018e03180eb031906ee2a6811e831b06ec1258021031a003c88b8ab3045a3374673826b0a9a03d2116c043050605742c9830315990636182818d19ba2fb4672826b036208761168151043906360fe8043024e4194ac58e99187a09ac0c643058a0606141828cdd17da13b467543058a06061402193c5060653cc22f8ed08507010c9e281270ea61dec832832f2b16075428d8eca8377018c12580e5004206ec1818eb48497018c075806300420a0c66f935719c2112ca0e8ceb049633941da81b3298648c485493c505d7076c958424b830a014c12590cd19d10a0e031802100860a0c091908327ce508a141c043015a1bbcac595851d4e04ec75541918de2530a082d397250e0fb48748ea280c7064403182830fda0fec082830505d6011c65d854d00d6000465481b1061e2faa175c331060632ec1758d408663140c0c28303102a40f2182ccb107060b2c68c42d384f61902082c2832ba20fb43f683fb00c606441698105008e32cc225826b0a5e55d2082c305020a32cc9468cb8820b40f4230845b015a1bec10b809523f24ac40b182811a4a334470a8104864f0a342309054860b000c81e830308be092c0c284e31a550b4e6588d11008e4a34001903d1a2e2e3c22f82d28533011c10b80ad0e1e096467342838042018c6558047042e07ac05681b30df61c3c67291f904b2092c0c28ceb051e3372031c19100c60a0c02187ed07f602b481e86ef08be095cac583031bb6379409d86408507018c010807383fa010c12b80ad0dde562c6bb813b053635ea031c19105061fb425b83fb00c6010c056903d0dde117c230958b00e638cc71682898a060612039c1fd01860c3c144807280c70a0c0c887ed07f612dc0fe8043207a11840318d591c4e3854144406383fa010cae883ed024a1a6403180ad0dde000c3a487ed07f612dc06182891b4e502c0c94283804235bc131c043015a1c3c37d81fd0c1a) (q (ReplayFast.packedGroup 6 0x44b219cccad008658f2015c02b0672153476f4339837e00aa197c77b065d098e1da844b23a506fe0048b5880573ba41318eed1daa06fc7738e15076a50ec086811f208e41343c9875121523bcc288802b188e00b46788b631ddd06fe77681bf1da900ae1de802a837f002477a81bf00a20cec19b817d27420ce477841bf823e42a4a1d8793037e360c1a9840d03963bcc6238511077a14a20dfc10d037e037c678433b821a0d447794339895250fa19bc10d0ef211848f9943284c73bac1318eed021a4fec7734263821a047c1318d83284653dc2598cf1039239ba131c263018e0cda131c75104c60cde0a58e6e84c712cc8b183fb08a2098c1d0433589420802015c02b22b10cce93f918286632cec086432794f2097218fc1fd01f90c76135821a854b09ac152431b8e360fcc3a491a8862b01d46d34241889a0902189c0ad036907ce0fe81f2861b09b40ae424184de0902182c4910d850bee8de825c853309ac14c42f7809202b2177c1fd05db02b437791a685d7575c09142d983fe44b213cc279023d0b5e96f811e836f153488540f9836e03e2169c2e505c6380211cc26b04710b3e0ef808a83a300fc0e842938a9e0a4a166c2e50a9e0282165d32527a500d6378868500690b1e2a7808a858b0a3401b429f84d604ba14cc25d0507415c08e42798d0a44b2131c45b0879095e2a781dc847b153c150423b8a9e01d211cc26f1dc108de1478036846b0b9406740bd86ee02f2041c4f3010508ce13a8cce8217145c085422d845a37ba10ec4b3078d08464d089e88253166409441fb80a243820f5c51925b101fe2a6807e83d313cc51741e78092082a0f1c26d258d077638d811e802f001400b40798e9e40cc35e807883b734440168c6683b312d40fd41d79a2606be0168c68835b32640168d4483130124171817784d6093a0b1c1b30002078c0f492aa82c309ac22594d082ab010c17d4105836608ea076c509019502f63e2844b1f2901ce0598072816f010c10840b3836200040f481e3243d02c61818f7c815f02b40af81e106f502762978176812b10fc22d91b280e7022c11a81dd0d51018e136829e80c302b411c405f944e495a01dc5030125008628593be8013002401084b100be4a1ca5e83e9018e0fdc031803b00c1018eab6802080770084258805f07d20fdca5e80c500a20024031803b1b0a381c119851b1e01018e01094bd09620fac1fd80c5250e00246c381611c110186739803b1ce1017e01084b12846017c010800900c20144063801502f239c401d82c480c352f4010405f86360024011802103b2017c18d8009004606bc0108061063e00ec78040618042166c2588009088601846c28f01042e12140c48e0680c30bcc01040158b3612c40028051263e00544e0843a80bf0084030805f0012008c0ec40618012008c02f80611b0a085c056870f016d0186010800905e600ee2cd803a80bf4a1c0048ee8807728a402f402180120084031809500120084031803b05c601841998f131e2e1534067406180c2018c0048021062e3be404a802100120184031811701663134024833f06323c12031c061001200840318f1100e639d43f695d107f60fdc7898ef90a9a4a1c11e8f0480c700240108d89008e085c01d8061062e3be49438f0500e639d43f695d107f60fb490c8c4d0272018a039c0090042362401d821705c641d4aff8281046e3c5a030c06100420024039809581d639d2039c021001200ec67b804305c63c4c40882c7298d018e0c48e0a80c3002401080ae807700240108eea80334e540934009801203ac004956d003100a60218cc280330064010803b1d4a00a402183031d7d00ee01d80090032008411f8ce3250e3ac40828c3b01663af40d994c30de242a400182eb031d00ee00480eb0012006401080630962166ca5e931f07d61b9400280512b2e00ec749845105ad00ee74a83fb07da48649468c351d32061474f916f05ee0f743a781ab00761af403040638032008474b4029800e338a004c019001200a425894bd263e0fac02880c707da0fdc1fd928700c635cc6b8928d012635da031c021001200a49438063297a006425880c7263e0fdc1f583fb07da03142cd8217008e01cc0c4954c80e70bb40c48df680c70024014931f07ee52f4063805100323a4c9438e951452024c74c4029801200640108063005235d43f695d107f60fb41fb8db9250e371490c8c0d02720552014c0210032002403180292ba20fdc0398fbd03fe085c02380bd07c901ce0108019001200a43f683fb00c6012c943809d00e6011c10b818903d6025405681252afe40f40d686fb21860ecc26c962501624b3204ec2d11fb501ce1db81b116761bec20240639b560b447c94029808e085c092902f04b23afa004c021001200a425b806300e602746dc80ed061e05560358d5e81db32dc021831c813b0084004802900e612dc0318217013a34ec12c80bd8e0e4194aa8409d80420024014825700e712dc0318f7905b236ac68a8503030a07f47c98f970a9a0b342ba830f052a1a32014c019004200a40768021003200a40398298805300a4258859b013a1f1cb2b409d84c60a74a5e4009813a0022031c0c727d5002603180190042002405e80ed80e632aa05ec217008e062412b8cc28013002401480bd0f8e32ac02182f2817b011c131829d05e5) (ReplayFast.packedGroup 6 0x372153d6291aee06e41218d78839b09b40e6815105fe07fc6bc41c3854a005417d830d054e01242589629007a0c4c0248125205e56d460881c315f50c4e6dd831d18110c3617d82a5061a0a9e0248125015a40bcada82a71bcd0c361868049024a40bcada93b91ba50c360248125205e56d41598dbc85f70a94024815b024a40bcada8de283c3153ca1641cd84da07340af81e1011505b628a859b154a05b217cc51501950bbe2a783aa854f153c08642a5808e145415241a985f2530c7e2839d18f901166ba8041196d005602292871dd200547878d8705ca153c02381d30246084c82b851503510a8615182a0808b4a1c02280151f1e153c03a8da8808b4a1c00a80451b9e0a66172854f0531094e1d581fd212105360238252808b4a1c00a82a7029a011425980c7051716549f6965e808b09ac04883a704ba011414542db8a0a115484942b18a9e0d0a12bcfe11c2a3ee20a6c257250e0054003826b07160ac41c8844b2906153c70a83a7029a153c08f414d84d61ae439280d9279a053416d8b0121090ac61438fee854f005494382a7012e0ac2164c3f725850ac62a78feb008e09961728264854f3fcc023826d050a3fba12bc015250e011c12b854f0a2a0a8212bc23f1a6d086e12b8cb0836f011c17683a8835f00fc10382ec802b06bc00a832c835f4a1c00a8da904363ddc0db81ae80ff0e043a3807e836f143c0db82c91f0906deb1495551f1506be00a928704363e240d78f85297a05847c241af9f0e3ddc70a81b70486344c0dc81ae84374a1c00a8f8905663e2c104c1ff03761bc487b4157808e055a0dec26d050903f628a8312802b4a1c00a8d87075a372206bc52f171d005694380fd01ae05847828e151dee12ac00a82b31e15058602883c6802b33d402893991e1a086c00a8f071e123c142a682090fde0b8cb1040d781ae0f0c07e40d781fa01449cc8047250e058425580d7037a143c0bc82a71fb906f602893990956035c28a81bc81af011c70a8fb51f6e035c7d8850f054d035e1368e150be6035c71b80c31d46113417182fa837b01449cc81791f5e2ccc7ee8fdf1fb211943e4960882c34a1c8918047056103f6023928702c203f4b148f07037a52f4564802d1e0a3bdc625844b0cc106f628a82b31e1206f41808e72837b15340bd40fd9e1652f4782830d01be14541778ef719ea011c18d8f050c3639cc171837b1e1244ac2a683f3037a03f4625437b86363c140bc82ef0a0d0c6e78582ef061b555477b421b99ea294c625830d043639ca186c30d19e90bbe7858a4105dd0c36171835b1e110bbe67a8047189602b439182ef043757441bd821a85df55ac7394161a50e0584a5e8fdb050f07fc023828682db11442734161a50e05b40b0802d0566145418683011d6a1534177430da246412a177cea319c20c6c75a4161ac52164c2cf804705661454065816105de02b409b86ef0e920c3475a82f91f664a7cae8430da36e0e32177cc7716be321a0b0d53705f23ecc0b08c868567145407d416d82da4a1c28a82b305de09b40168465061a2e3c690430d861a0bbe1ca8fb4856729040b6421583fa0a6a0b6d287008e08540b68137056609b45c7952d02bd0ace2718fb484370fb407e416d808e0c5c891821b05363adcaec816c84370b8c17780631fd508560238215015a04dc37784e307a90856023821b05de08541fb95d1056630e210ac1ff008e0a6c10a42ef808e0f2a10dc2ef190e086c1fb95d11d69086e023821504da086c0ae8d3085df011c17181cd1fd508560238fe519120bbc69a410784de11348e19213257a0854140845b020e040470943df84de1f9a1eecdab1c2a369a1edc45b0c5d05b669a8c8902da3faa1ebc03f1d8100660dc801887ab31dc7d887fb1f690f4e0fe81ff19a50f4611f8d4c879f40948ac43cd870643dc7d143cb85c609521e3c51502f10f0e28a81fa848f091c9b843c183fe15920a2c1ff02890efea1c8e2e832306448d3439590360e5206ec2e501b90eee021815e84ab07fc12a81ba8767012418143af84ca3df206ec1ff03761a140f7821301b90eb674681ba844f0b942a783a2804f009c113936f28461034052813f121d0eae17281f28753022468b41a38a9e022206ec113034603721d1c04307450bae234915123fa0baa1d3cebb2ab63ad21d2c45f00e247647e241f3808607ca1d1c1fd05ad0e7e087902f03fe090c0d581a504264a3c55c81ee804f009ca2e42cb859643da013c515004d0e66135839588961194aba4027881a089c013939687233ee4a538fb2871b55447c3438b9f0a3f84aad8fda8713010c51840278146009c0d24387a97a12ac00a42419b1e362c1208d90870b002476d437baba20fdc895437980123b6208accf5225604521bac44b1dad0cce19990a68047008c44b8cd88297052c73643739b0200fc6774371876a05ba1b6c3b702df03fc819839f24d64a62081c10302dd0daeb1583a086d312ccb2b4367876e0cc20b7c4b302de4b22081c4b302064b0a151c047008632b204cc2a3013207aa1b2c7ed2ba20fec1f6921886c3121452a41a994e606a21aec2e506b71534104434f808651b219cc339021908260218208856f010c15b434985ca03821a1d5ed023d0d0614694eb08c201e219fc44d26ed0cf61dd9093076228fa15bc2b7265d0cee0e482030e1e))) (q (ReplayFast.packedGroup 6 0x152c122809681bb011c09b8a310f661284a10816a812f29e407a406980ce006400a809700d23e4c2a695d107da0fdc68a942d0d362a0a034c04700d203740ba86691f45037606e85032732574418b83ed063e347206ec6411f3d01a61de81b902ae3e8c32080691f49025e6358c6f0fda19042a683fb058631ca033c067037a025c0338019002a070c06e8c0d1b7206446ec81e18a9e0d9a0c8d6291ba637440ff819081bb07840f180dd0a9e370c18c823184d6027206ec3671b7a03746e141e38532305a0f0d629096e1fb4ae883fb07da07840f1854d03fe0d4c91c8dbb1bbe4da420c87430c6a1e940b541e39bb64a346de41e19812303c4e38c108387025c03381c305663764aad8dd28387019c04b8015056651c452683531bda03746f2409780ce025c0dec0190353165418382f8812f00540338019012e06a402381370606047c2a78ca105fe3f420d4c047026e164c3d9859f2c5212dc3f695d107f60fb417c81a90a9a07fc0b5879d05ad05ae2a683c0812f00540338097056604dc544811e812f011c09b8303056614140be85d9058e4062033c019002a025c033861b02d6078413681bd0386035c297874883c3186c6098deb1b7e035c2a78b6a838f2dac06b416b808e071c02381e10c3604dc0b5874901ad078630d8fd502c23f320e3c57f2c7a078a06bc3b706fa0fb496140c187f60fb4a4b4067812e006400a80c101ae065413281bd00ce0b346ec406780ce070a0decdc32bbe36f206bd5d107da071c13681bd01ae30341db852f0e920df206bc26d01ad06f625b8db91b7a06f42a683531b81071eae883ed096e304c6ea8dbf076e0df43a09033249e06f46f440c1802a489c060406784da1c041af84492a4e019c0dc87490e8a1c943d4905f065247b2060c0470182005404b81372c7a1d2439181c703c2186422582bd200d0786023963d0e4632941728326838f0b1c7ea40c1802a489c06041bd96aa4e62060c0192ba20fb404b8015008e03047e68afb1939030639f8014812f0064060861b0592025ca389237038e06f46f38253197506f6aef8cc1008606f20e3cde3294e37aa04bc0190182186c16481c7008e06f404b83d0838f186c0f040c1838e005400c80c1046251c4132826d04d2057413394a719760c5c6ed42679bc20c5c66042659bc637ac91b94a6846357441fb81f9046209b40af819302a2099a118cde3049632f20e3c0150032030402381c704622a24132826d04d206f48018ff704a60c5c69d4265802a006406081c703c208c602395d107da0fdc408829b1ffe34f42a68a830d2e044a0e3c047002a006406080ad0dde071c0f0826d012e1fec0ae819303fe403c18b8d4c83c3011c0568723050e0af480b41c7808e02b437781372ba217641f683f7063e071c136819303fe19046a541c7aba20fdc3208d4e818303040b58c1303873044aef8c1682d7011cb1e86ef0e4605ac136905f03260b940ff8ca082d7329464e81618a9e0992060d5d107ee030460981f917d609b41dd40c1aba20fdc02380c11922204414d40c1808e57441fb80030bb20304136815d02be07fc5fd40c18c82328a00cc1c3003235bc0238071800606ec74d4019838601c400c80150182301c0248127024a02b4832902f02c2369c57d83ed263e07846da416185b636bc0fc91b7225a36b4b148db48183301c0248dab2ce2000c37787530e9203049288da7249e0dfc6d984451b5e05ac8db8261061636b2060c0491b56000c3bd850502c20acc6da82e9274e0e8c2229093196101c603880150032070c06081c70462459412c942c846354e43a99629072e0f3c1fd8a4a838f459438781c718ea091489641c798ce58a4ab98c6c8183165428282f880e300640e1801522ca1bbc387831b038e08c403882731f4e03047c992e90eea084c1df427383fe46dc89680531f4109662a7854d1f4d01c600a95390ea601241638f831f3201c47d64231802a070c00c81c706360124a9c8753011658a41cb854d079e0fec1189513284d08c67d283a51f25071e16a81618a9e15341598fa68033070c0ca80191b622e1c5c48049024e0494832902f046100660e381c3002a00648b28077807607847d3403b82c252f200cc0150386071c00c831b03fe1534024916505da0b5c377870f05d2063c12c81ab04261c7c28383c71f41006600a81c7038609cc8b286ef007600647d190f703fa0c5c68c401980764594387804900320bb48968288803301240fb81fd1a320fdc00880771f36029c1de80188077459438786ef03fe46dc89690f700750a260b68fa080773e7401d8faa84e70124153824583fe31ba0e3c049038600540e382731b6236ac92882451b4d09ce0e181c7002a09cc7bc82fb18d509cea9c8749063609cc7be835f1f4509ce02496710e1e1bbc0ff8259031e084c0d59634838f01240e18195038e2e245c38db11b5659c4377870f046336bc02481ff02d6531c1f2818f057209cc17082310d05071e0e181c7002a54e40dd8f92838f005418d83b3009259c438795390bb23e941448383062e4afc0e38f9a85130124176912d1f360a247d3431b876631ba189c03f19b90c367c1813b1ef50bfe1db87530e922cd4a924245848a4b5217dc2fb2a721d2217dc0bd0c310a9e53c815e839b29e40c941c3854a070c60081cd1af60a9c6bf8d790a9e) (q (ReplayFast.packedGroup 6 0x6617482d6802b153cb0a4003802a00640018d83008e5242001c0190046145400180351b26153c04b80991b12006c95b82a0813300642a785151c2a00b415040978046006400a80351b26153c0018c030036071c0118019006a364c0018c030a9e362400c8015076e112ca768d551c2a55d41a994f90d2a36441fd8096806b008c00c80150a2a00d41a38d88806b006400a80030046145401a87ed2ba20fec1f6928d1b1604cc6c780bb0fa2117c6c840358006008c00c93b91ad5006e00c85150fa608f2001c0230032000c6c98d850a2a08f400382a28007008c00c8d85002a0acc0b68d890006294c00d8d8d0a9a0902001c019002a05b40118d890566363c0ca8035054658f4391956b000501fe1da807e812f06dc04c407f88d21d9493040238032009400a807f008e008c28a859b154a0bca011c07f0032145430d80231ce205ec2a68efc80ff005400c802300fe025c05f96291e2a035473a95d107da011c27240d5a2ca555c78940bfac5202fc05d81912aaa3ca205fd3b9031a56aa04bd6291df2025c73887ed07f602ec780845f15be4a9a05dc4b716aa061204bd1652aae3bf203fc075002a006401180470a9a3bf49e88f1a80470064011802596b201d2011c01502da008c00a80190036011c159808b004a153479240258a9a3c4c3348f228037046c007801a8047001c012807f018a008c259845127c501fe0128023018e12cc961821d23f603c40bf402380fe005400c80232c7a2d64a16407f804a05b400a4025800e009201ac01107ee574405f4025804a011c01a405999fe3cb41ae8f24806b00645ac808a804b011c00c8015056658f409287230d3200946268f1519ee55ac73a95d107da20448dc4025802a0064b1e87230566065401280038246420c35a8003006a503422691c326ca09bc90992bd0502097422d82dd21820a5cadd8106806b39ec2ec86411e510096171956b19fa0d6c7914019806a016403f8019004a36d404b8d6f256e15fc10d409780920ba412a8dae80b301fc01a947100b101fe01280150b3614541a24025806a009400c80bb07ba01fc6da85150a9e00b40ee8cb080ff00d405d8097003201fc6d5802507ba1454ae8802d07da32c4225804307021d1c0da8dae817700d403f8515073251cc02cc51500b102c6135852e812f01fc01a80971ade012497d854d1b5d025e00c803500fe145404b8d7528e605ea04bc5151c2a00b4058809703ba32aa058c0970a9a35e204bce15005a07e4825407f804a00d46d383ad1b7901de7bf8d111f0607f42a782a8806b00d403f80150e7e011cb1e807680ff00d40128019002a01fc06a807480ff011c0588e15005a58f4001812b0dde1c3c3ea875321a603f45e78d1907060224a0382590a9e06ac28a81a5034e084c14081ed06023a6c2d682e11c5e07ac7d2845f017649f42ed84a7094a0ff438c40358a2a0054023963d2bf1009601280351b5e006428a81bb04861a140d581a504264cbc08d8cb0804b00d400c8025002a003c09a911700ea035409b8096804b00d400c8025002a046c0b6825900fd009601a8019002a00941598259023601fa012c0350032005408d807f004a03562a68f92804b046c02380d480370f64182801b00490356b3886ef000606ec1e6409784b2146c04b854d1f4901fe086808b22ca0c4a034d237032500d603482a50032294c0078015061e046c88b81f9006a08940d581c5038229fc0c786f100fe51c408f407f8a2a0acc25b87ed0a36470491b82c116a501a600c811b054a14540348cab1af21534021839f042a0acc6bd406983f21454171953702f6018ca3882b31bc5019e0248140806b145400781a5043e1fd424b82de803300540338035180e0064034916307f601fc92880d71b4d01fe06384b3051636c430d816a80d3019c01a8019002a301c03f92511b4e01a40f08db480d301a46d3407f80ce00d46d58019002a01fc00a948901aa0cdc6ac40d58186037c060c089196101fe15987ed0c8236bc1fd8db30a9a0b0a034c7ed0182574201ac01900fe06a403f859f00d2019c00a801901ba00d40dc8c6b150a5394636835301a900d628a8f7d006a06ea06ec60d02761fb4ae883fb07da03749468c6d008e2bea06ecc671efa055c186407f80d2019c00c801500fe037430d916325860fec1f68145076e035e94580d6828b3e0c7be8f7f0a96051206ec0150032019c034807f02ea03740dcc25906cd037628a8f831efa3dfc7bc854b0c6e011c0ff80dd1c4e465c3348f8082eb00543f695d107f60fb490c81751ef901fe6388c6f00fe186c9618a8518ea0fb40a2c637028901fe6378c7118ce31ac224807f150a56aa03fcb7316ea045c30695d107da011c03f41b788b60e6a0d0cc7118de547463a406980d201d20c8c1370bb101a6034806704b1025e3a9832e80d30acc033801900d2186c04b816b859209f41078383018e12cc228843d0c8e123c0d040979f460b240c84069802a019c00c811700d2025c7c9804704b20cdcabd80df159a0e0c0af409780ce025c0b581571f220c5c1258d1482d7025c034851500ce006400a816b02ae011c12c81ff036e075418b859d232e092c66441b7822e565406f81b68323092c68d416b82d6011c0ff80dd026e057c2d3954882d73eac023825903fe037416b86151461025e034806718ea) (ReplayFast.packedGroup 6 0x3a7422794650205043e0a98c34820b031c0168367034103b607680c080d3044c832817300d1030603a80c081db002407680f1011202f468f8d1b02663452076c0ef25f501de0ca8077005602ec280817d0b2a3bcc1a98eea80ef006c778810f21720024a1193971dea12841f68eef02920b3c8ef4071821a1de4045844b00024a64b0b81ab076201c4010802d182901c60168c0e805f00bc041401980320c5403a80191b5236bc00d8243213201cc0d98cb1180e4bf46d6402580860c8a00cc02502ae00640c380711eee03b4024959900863444039807718cd03b600480ed14e20eba076c11729fe05fa038c07102f631a4076804302c6344c97e8f8681db3e240bd81ff00123e3c03e94f728464e5c68984a107da04141ac808d027e3a52038c00900e2045c02480c929ee1b9c1c1821301d901c6038816f018603bc0b18e9900e64bf461a416fa9ee05ba038c071015a1c3c09fd4f7284610341c1813f02ea07c20c3c0190012055c0128f791f323e4c0ff82791f260c0c02194f7053905fe518959882eb084c052401982ae00947758ee71dd20024a7b94231dea33c42508eef0086080c51880192741055e0ab81751eee01cc04481da82eb05d40e58c6902f702dca7b8d1282eb072c06f808900e62fca0b7c337011233220abc0251dd63b9c7748009039653dca1180f719e212841c48e0481db09340f84077800203fc0d590332c32476a012c42300ee03b406381571f023ddcad28e93009200920abc051000a051406280c728461034219815681db01dc07680090107165420680bb148e114c21f848f0105009614a963d004a0baa076c0ed1dce3dfc08f86f102de076c0d892ac82df561477340ed839605bc076801107ee051422886ad071d05be0048ef529ee508c67884b31dde0cec73740ed823e1bc407681fd24060732076cbf314b6283205fc195017d01de03b80ed00a205f2076c02f00ed02ee28080ec80ef02ec03b80c705aa3a4a03bc0bb001216640ba802d00ee05ba0bac0bb00123e0c7738f7f18ce08bc0d88a1c82df00240ca8f0300563bfc28e80ed272e1d2c1f6873b029102ee0798051017504a6259812882db115c190416b8082067a0abc12d1129052e25894bd28ee0fac028857302f100569438014828b11448494141a2260fb49cb94631b5504f6137844f11dd04d602480471af1046ea27911281ef046c07b41338a9e040c1179529212a154c94c86b30f2a11742518417076a588c223878f0f221a243b183f524b218dc1388726811f1134047936480470edc011412f8c6e50a4117412d87b20e4a07ec2e301f9049609684b90dc9019e023806682371034199410782fa3b42081c22f089e4b0207ec049049d03ce2cc8511019503c6259942281c300b464240dd808e010c654404587ae011206bc0ff023a420c81986f881ab030c08140979db600f60138002804b1bec914401b8036009400180091b01009600d8d930a9e00946c4803d0b2a000c6c092871b0e363404c8d831b0a0b9408f81870d0a35541a780c5195a0db40168c02807b006c6c9801b1b1e006c2a783491b050096001801b1b02002400d80251b0a38549438d871b26153c01e82a3005a0d9c601403d8036153c94392cb1b0d009600d80031b02002400d8d930a9e4a1c6c3803d0671006e00d8003004a01569438ed8804b0024012801b0659009600d928702e23c3a00dc01b0006009402a8edb00123b6c77580d51df23c642cf809718f23c4c1da854b0661035678c8505012f05f42758f1680ab009406a8055000604ec76e80971dae035c77183752975035e09d865d02fa544c2ab83fb08b60dd49534097800609ec56480971dc5035602a800304763b9204bc3730645009601280970036000c1c240978006015404b8ed4817f075401540978006015404b8ee306aa3b7a04bc0550006009428d8edf0a9a3b8408e87a9021a1de410c40558012009201ec01107ee4afc1f48b5907f612840868b612109006e0019287003600f476c80550a0a115404b92850a3639cc78695ff1dd1025e282817d250e3c3c76c8f0d09d60cb202ad287007a0154001837880ab4a1c01e8f0b00063b64787832d0a9e13ac50f82e51e1a4ecc85780c506c21c3478487eb0942477a01ec01b0006015404b8009282612c476f8e6d007a153417180e11dc1025e00d8099012e16642888aa50177114499c40998b2a141422a80cb010612642479442812f2d640018055012e3b941a48ee0812f015404b81711e59025e02a8b590445015600d9287000600ac2818317012633c477a81d11ddd00d6137812e80374a1c00d80031db20024943801b1e1e4a1c00d80031db2085c02382931dd1006e001801b006a16642888aa50a36144425884e716aa03cc20c403580062d6400d85110b32011c01a821700aa0a4c0658307041639fa02acef501960c1c09e81d2806b2d6400d85110b323b9476a8ed71dbe0b940878aa5205e0db41a78c45005a33ba011c54f02dd006e943801b1db23c34784854d04463ba200dc01b00123b7c2a6811f0c36052a00dc04716b2008c10b801b1de63b9c77a8eef00aa05cc0e98295040604f47028cf102720d9c623401b96b2006a011cb591dca3b5476b8ee31dbe0b94087811f021a40bc392834f24c233bc70180c5005a0d2c622401b808e085c11182931e59)))) (q (q (ReplayFast.packedGroup 6 0x15c004805b0a26144427c80bf1e2e08dc78c405780ae0024544804a80af1424288805b04ee0184004828f00ae3ff404f8d3880af144402d827700ae018669f823f0012040c804405b80f6016c04180611df2002403b8fc280f7018402d80830a26144404d80b50112117c03d81632a2901ee041805b0a22018403d809a816b1444041805b00c2026c03d808300ee018204dcf01001201dc7eb408980123ee203dc05b0a2602d477b406180b6020c28885091f92002403d8fca80b7020c288850900c2002402d8ffd1ff601ee2a782350205016e289805b01060184044800900f601dc7f0407b836613e427983b500f6002454440898106002428480611e22144c78280c11e31018604d80610106144428480891e3e002479680c18a9e5392044c09b00c23854041805b0a22142400480c12026153c0448073035903061da9391088a2cec37787ad0181026e03080830a2614442848f0d1fce002403b8ff480c3020c2898509283a03b400480ef0a9e026c0d9816300c23e3a076c0ed01df047407f801920ae408c147906b27ca022a076c54f00123c3a060d5630366098429585f1278102d6041801b1df2144c28485150012508c01581591e05026e0048fe88107020c05a85110a2a026c7a4845f0a123d0c5e08bc301da0ee4060811d021a047c2a990830ea210b41d084cf09761e443b58137080503b604185110a2a026c7a480b5208e03062a68f44813702d4041809b0a9e172428885150a9e14247b383b508964a6204dc083016a026c28885090a2a03047b3950d1ed90306284851504c603040dd8f628183142428a8153026e0afc0758d9c8137142428a8f69076a14447ba845f0e52026c02384a12846369205ac0830a26145479f80b50576583c28985151eae144c28a8f3f0896144c28a8f3f2ba20fb408d9112816b144c28a8f511e6254dc76c409b88be4fc49f440838a2a3d042898f4d0a123d640418d9b272e0fb488380858a9a3d6a041c13703763d6a03ec065230501de0b182c680b7144c28885090a2a016c04180770a261444284807d010a026c80280ed1e29026e2258513001251acaba840d0de2006cab1953504d6040c7f94085a02203047fc407d8a12113c03e808504ea15547fb844f04ea155428985091fc6113c13a85550a221424a0e900c810b142400d95c91e2101f622785130a2201f40878f171e0a298c9cd8481189a569c016407d889e03bc13a81b32236518453b40778a12145428885130106026c28485150a22144c041807d00ee3bda03ec5090a221454289808300fa02148d680090a1211347e38fd500ae040a03ecf011fa601f47e4408588be585c3b987712046419405a8eff1f8e06cc95894b1010902d6b0b8779016a3bec0a38fc4816b585c3b9807d0f9a3b9a041d66b01063d1c7a48f3f1e823d0ca068ed70ee209d49de408381063d347af8f59016a3d72041c0831e9e3d547a981050226046e2a68f50820b1e541ef8f3081074b8404140b58be60ed497f92990e821d143cd87a90a4e16a42a88f5a810750747b3405b80b6020a03bcfb100fa3ed202dc077016a0414087811b0012113c289851100b608cca3781130a9e3fd202dd0cd04ea113c28985091a6657246e3822b007e1ad4ae2815f00b6036208dc10f219a09d4288941d02ba352a087d5c90035041605a844f0a2614442848515020a3c5c788939b0055041628985110a1200240778d391ffa08fc081c54f009503be13a844f28de4c247ef40b58a22142405a8f15200a3fe4076c0571f2902d628985110a12112c05a8f0b1e5252ec78e40b58a26144428480b520220306a0e8fe4816b144c28895351fe2015c7c5408380ee14240418eff1f8e0554694408380ee1424288808301373be47dd8fc100ae3de2041c5130a22142428a80831df63c04423802a81071444284827500fa0574692407d84ea002422681b328de4ab453b8fd70dda41943d4943b0c2616ba03bc5130a22142428a966b00fa01dc76b8f471e923d047a1827526e6503203bc5150a121444289807d2cd601dc7b28f7104c63d7203bc5110a12145403b8f5f012e3d642f98275261e4bfa03bc5110a1214540418edd00ee3b8a041c5090a2a43347b182750a2214541da944d15fe07f4686407dacd63d3476c8f3f1e9e3d547a982750be64dd4a30911880ef1c2c846940c80eb4a1c70d407180e235b401f8cda80e3010433d4069844202d2025d28700330064034811f0de201c470a804b01123e240ff920303ad01c60258f85003201a403a859501763e1c0b1807080eb3e2c0048f8f2a3a3e22038d2fb003101a6774804b803201dc034804b00fa03041bb807500e64bec1ee8dab02c601c203ed2fb000206ac041810d00fa476c1d88b3a80fb01cc03e8c6b08960502041c08925f634540b180011a2e06ac22592990aa60ec40108d1c80970064034804b010602f497d40838b2a04343a880c70966597c221844508b60dac889404b803201dc034800901da020c0258073023e4bec0a980010356026c61a95e30936476a041c129018e020a076c01900d21654211811f01124bec0a980ef053a0da205ec047009235ba04ac1b1076e480c91886e9088a40cc04a406980ee006405e806903fe01d46d740bd81da02f408d40ed81da044c832810d0d6e047c004810500e6043c01681531d42) (q (ReplayFast.packedGroup 6 0x2de087800900a205f407984ab0192045c0b98e2b2af238d405b8e2e82e7039c378826b07a6064a087c10f1c4e00f470c8e0704d600241588e42821f01740288e15250e4a740b9817b018e3804004931f02f205d41f6850f021d05ee70a8e59001200f40ba410f821e37e20b9c05d02e608b20bacdf1018e38720b9ce150532565a074c0e9053d05be028833c82d3058c01f41679dae05967a295371e5d058e0218cda82bf571c073415b9e663854797410388c2040a095c46902550266184809882b3012c79840199dc23dac1d68f38802b005400c4157802a57820a8c015048d03e600a80f8829700541a94149802a0b5a0a3c0150745050600a8366827f005415a4135802a07ca099c015213104be00a82ac825b00543da4001802a0002040c015010104ae00a820c825300540f34127802a50b2091c0150cf1047e00a81d2823b005484a411b802a05a2089c0150fdd043e00a9106821b00545ab4105802a444a01cc0150071028600a80a0820700543f240ff802a047207ac01503e103be00a81ee819f005406740ed83fe2b1a045c0150142044c045906503be43da06bc01501ad03a600a828281cf005408f40df8046011e023803e819b00543a640c1802a0cda05fc01525f501fe231807e80c300540304025804a03ea05bc44d210d02ae021803e804702ac01180071b2d02d683280af802a044a055ccaf0496367a04fc44b013d008e00a80232b9a366a054c0150219027e00a946281130224a9b801a81370054a9e40898096000c0114085802a5392025c0150095020e00a8de30006006c6d083ad009501fe14887c280f7005407a40238036005401d8da51b3e047c342802305b235b2011c57f060e032c00a8307096615fc06380231b4600ec6d28d9f02261e543d78595258636546d083ed04da18dc2b0812f040a49542c184450be2367421e848d0a7d015e00a92ca8047008c063805d1ad9008e01d8da50046037c6578043015a1c3c00d82ef1b29008e02b8c05250e36642cc803b1b4a008c6cb405780ae006c6cf81ff00f6365c01d8da50596014c6d0405780f6365c6ce92871b32166402b407b8036003c5108da10412367a02ec049007d00ee01d805c80cf00548fb406180ce022a02ec009297a01440628d571b2a12c41f583fb02f212c494380091b32166c07985731b4603a43194057802a0dc201fc08b002b00fc00a805700e606fa02bc54d007a005401f854f1ede015c7a2836506223a2a02bc03d007e15342a7807f0086020c7b7812702461a5c8418057029e01740548d9f28460e1c25080251eb6568407d807a80af15342a7803d01063dbc0308e8b0846015a02ec04300ba07f476f40578a9a153c01e80831ede009407d8f5b00fe010c02b408380fe00fc05b81be80ff005401f807f00e600f400a854d0a9e00fc7b78d0b030653dc95f8317026a0fec1ce8f6280ff00f42a681bf1dbd00562a69287002a002402dc03d1ea100fe01f800904b22d641358151015d00fe01e854d0a9e00fc02d8f6f00c33d6c30d8e8a80b715342a78f6f0a9a00fc02d80611e8a060c7454061807e016c2a68d0b0086108c012854d1e8a3a2c07d80578c82015c7b6405b8a9a153c7b78e8b01d657446cf83ed008e286a01fc03f277200fc2a68f451e6e15342a78f6f0846009407d8f6b02b63b7a02bc54d250e0c8c7a8403f8a9a153c01f80851e8a3dbc184814b1edd00fe2a6803f1eb652f42a7962c807f4a1c2a68f5100a2045c2a7805718ca317401f8093018a317c62b8c3300fe307202bc54d0a9e015ca11805b010a03142588e2480b7508c08b80db06ae3d6c25084b11e7a343c171820080af0144024854f00ae36946cd84b101260fac1a68d9c80af01442a7805722ca1c8c02d80c51c4a28a40498e1e80b700947b08f3303f655ac7ae4057809215342a78165146e04ac3a990d300ae0e8407383fb07ce0fac1f684a12b8a03340e7405788d23d6c02880f31eea28a40498f66807f146c631402b836606c464d40258a12015c01f8061004a00ac041826b001214440cc901304a2144402d82770a12015c01f8061004a00ac041819900863512041c26b24ae0d44391402b804a018401f80570a12006c015845f051e0224004942301063c82044c03f004a00ac02b806108be006c3e687732a0100ae01f805b0a22002413b8f2d034633fa012c5130a121454015803f00ae018402d85110a1209dc00481030112351c0129012811300240b1815506463542041c4a12205018602d803f0a26144427c800904ee018478680bf1e1e33d4147912b1651018602d803f0a2609dc28880090a1201847f38fe91a6207f4055810280c3016c01f851304ee44ac0b18166807f016c2898515007e02247a882771a0e081c03080f500e309ac79840618a26145408d803f80ae026c01f80830a22145402d82771a1a010c181809a807f026c02d82770112145428480570a2200fc1aa8f671b4634340d78c62807f022402b809b00b609dc28a851100c2368c686803f0605018600782770a2a13cc191808100e2152c1a8812d088a115c0a380611ee5026e02d82770a2a015c2888f6d004a342a044c01b0a2a3b7c2888ee30a263b6402b8083a84612842a687a280f715347b5406189f212dc3f685732479015e28a805b00ae018402182771a1101861818f5a80af) (ReplayFast.packedGroup 6 0xf476c4015801a015400a91c900be4a1c00482c51e1d005602a805f000a4a1c01c8f06800b00840028017009a005401e80550082108c00680db010e006400e85fd009e09bc8cd808f235d007600e80510309013e0068015007a00840028017009a316c084801d0c1a010402a8f5500ce01fa010c017000a01040068061002e4804222801d000a013400a803d00aa010400680511db2021c00c826d223e06147aa401d800a005c0268015007a008476c803d002a021c00c80790042005c02a8041001a118400e92011dbe08e413e8647091618dc5b2401d8082005401e801d010e006403c8055001a31849b2930b067d00760108005002e013400a803d0082003476c801d009d021e002816d002d01e60108015007a3b92027c00d0082005c0029393088a0c82010c005002e013400a803d00aa00847ab955b1ea1008600a803d009e01e46878043004101e600a803d009e0154038c2e5028e556c685404f802e01040b7800c80430154135803d002a0a147b7401f875a3d1200bc0411c2a00f400a80551dae005caad8f44802f010470a803d002a015400680511e96146c09d801f0236006200ac055001a0a34020804f08c2005437d902301a50056027851d010e0034020805527ae385400b8eff00360a34230807907420fec1a083b10846036c0648071072e00f40ce819b042606ac052802102620aac244801501a22b0a043c055008200341a0828d08c201e41d084110846036c0648087022e3854124809b0e3a1c8c1e490d320461de43aa8537033a10b436d84d32ce5013e00b8055001a0a34085804e8137015413581430019013e0208e150c59005e00b803900a9005e02a8041009e00341a08005009a006c04d8c4b2402005c0558cf48137001402680550082013c0068341051a014408491e31e1604ec787809b02fa1b7204dc055001a0a34afe90d30e3a570a027c00d000a013402a828d076210c42228071009e096c22b881a809f0ec4020805508621114391877908561284049800d0846036c0648071015a1adc08b828d0a3a3854135854701b20f1425f8757217a013c8ce4093a846006a027c04f2a9d01c600681030081019e02a826b103604ec787406180a2035a02ac0411c2a015429a805f801a03040204055809600f425580458156340a020c04100960104035800c808300f4030800d008a017c02a80c700a2010462280711dca024c28d8edd1dc611a409580670032026476b4071803639b400680db05ce0d5ca11833519dd0106030804500be01040388051028901c602a8099003209bc07e80c702c6015a020c061008a017c038809b00aa0edc00680c71cda006c6778041029e0b8c094811901c6084c0538a50813701541db800d018e036c0028e6d00360124094810d0232084c0fb80a729b20d8cb32407180be3b5a030c04500be015403080c701363a02030c045018e015c01380bc80ab00f402a405f807a011402f80a9018e0bdc740405f808a031c028818904d603cc0308e8e808b0114025800d008a0a34085800d008a002402f4045812e011401e8f3304d60144030851b1ebd011604b803d1e6609ac0224061827e003202fc2c51e3101161588f60807309ac00ac00d051a00e2006c061008a017c00680c3018a005475289a11d2e39d4004955b1d8900569438061002a4a1c030804500be0034062809b1e0a0024074825680c30034062803d00be01140ad80c31d0e062404b4045801a0314022805f012e00f400680c500be01147ad80c31d0e54dc7994045808a00540308071001a031402f80c3075a3afa030c009001a031406180af09560182057c6e7042604a2038c00d018a017c6f7801b272e53dc1f68cf7102205aa022c00d00be031406184ab00e2011401f4071818a0014072812480bf4a1c038803d001a030c02f80af016e4df41d68e8a816f02bc038805f1c2a00f405b84ab02c902de057807100be385401e816700be00f407680b720963cda05bc03d00be03b400295371a06048400c814705d23cf407d816b07da07a2057c07100be385401e96011daa006c76b82e329ee508c6778edf094228b4540405f80ba02bc00680c3018a017c00d80090dce53dc9ce8213056e336202fc0af0096003413583ad0116017c0618051020e3b3a057c04b1c2a0034061805d1ce20eb41084071807a056405782e3016e3b6403893fd1ea102de057803d02b20b8c0248e15016e05dc77b40b78012062400d8f0f29ee12a408a40af807a056400680c31d0a00247398eb52ab65212040c213023d0036006810f09564a1c05b8e631c5e3924669817b1c1e00fc020826b00be37ea006c03d015e4a1c05b810f00a200140068e331c5238c404c80811c550036057810f0956003400c8cc71c06026407380250d0a0bbc712400d816e00240068e132ab639aa006c10f024e02642559287051e05cc666800d1c1105ce00480a9021e014400282af1cb20a647054127821e02bc25581731c2102be093803d02ea02bc832810f095605fc147811a82ff331c8f88e0282eb02dc711800902ea384a093d2871c52049c08784ab19924a1c71480b71c66014400282af0392565a085c26b007102de05b810b007a380a085c0b7021505ee01e8e20821700f470b83ad1c4102de08780b70036042ca7b8e0902f304cc662417581ce1c9415e83ad1cc9))) (q (ReplayFast.packedGroup 6 0xc005c005003e006c009800b0022003c004800d000e03dc00b400d8036003428b847b22fd005e00e81788027002c00f803d002233bc0218017000a007c01e801119de010c0098019012e006c1ed91808027007c13d800d8026007c0278005001a007c01e801b004a0e5c00494f7012603dc10784a10556122402c80291e263c641ae8cf680530a3c22f9089168a077c3bb400d800a00f401280971dc617640a9801b003e00f4a7b800d1dbe33bc1ae8ee4804b00f4030401f803e00f476b8005013e025a00fc005003e3be40029287000e0094010814118990096002804b00123c64172801b19ee010c0c08e0b01021b9a00fc04b003e002478182e51dfa00a4624802119e61cec0124029800a007c77e804b00123c0c172801b250e001c04984a1210242240fa8e071e023bfc3738053042603e477d401f8096006c00f8009296e00a40169357000d00b6002801b081a4e5c016800b00fa03da016c141183500a600d8021081a2a4200fd627000e01740258009012639fc25082e5023a422473d8e7d006205f200bc057000d004e943800680074a1c001400d803603ac736400380060034042801e801b000c033800700720032001c0131e6e06ec09b8003015600a2009c01304d60102009c08b002500360028f33075a3d6a003c03d000e02ac0064007800a00f400380171e7e027c7a64017807a001c00b8f5103fe00d4009cac9003100366838007800e003400980051e0a03fc055908319ea53dc77b93e70125004e03a80091916009c643400d8012004c645800d1815004e00d81b10486011c6e44007800e00b40048013009600bc783805b008900be0028009005e01dc00d804f1dee1034a7c8f04805f06547878155004200ea016c03d005a013c79f402d800a00bc7a64007807a013c0098021009a012c002851d1e9a2f145e38d071e7e3b64021844b000e1d1c0168380809b001401e804f009a3d340178f3e809b0014010804f001201147828ef719ea112c05c8f08808b02ac14c8d36808303b403d402f804200f4225802d020900a6a7b8d02800f1c3c3779407154e04d403582b905fa0cac39a4005805e00a4025808b000e00140238082800f011c2ca8099005e010402280290096009c00381ff000a00240448dc31afe02ac02a8cc10272305a022c041000a00bc0048029250e01140138dce808b00bc01482d10083001401780090052011c6d78de705ea028403b808300f2376a017c03d000a037a014c0050035009e0ff804b05ca058401b81bb00021a14011c19701dd0016011800500960eb40134005805e00a4011804b000e001407380d502a63362017c023000a02ac0048d008053008c02582e506b6009e0029287004e33ec0998f08804f008c002804b005e07f4047802904da009a017c00500ba03c46734029809600246a48227202d009e025800900c605740374023807a008c76f80051a16021ca1184b3094202347454023800a008c002803d004e33bc14c803d010d009e1ad8005000e00f417182e5004e00f40b44023807a0112002d423081a12cc9cb800b00ca289423c80a30452084c036806900a20134002864704fe09f4192836f022201041408023009603340144023a84612cc026800529ee00f401780868007000c011403b9a0e34dc03b8d308057039c05f90a90a5e079421c4029a50e0244073872505e1009e0ec802a800f00f400380270052006c6778edf06ba021a014c071010e037a013c04d0056009c011814d0035009e026802b004e53dc0028ed71dbe04f400c4027809a0a640154007803a009c0148095000e011c0a08bfe800f025403f80950132001c06e803b05ca0524127801b03fa09b466a403b812a011c01d4095804e00a4047956d081a458c04a82d3013638fc0508e06813710348b1802929ee225204ac14101ce054c60c408faada0012013c029250e308c0138e4b0132165471b80bb1c8e023c6ae939707da0542047d287004e392c04c815f1c6d01d60d88049800200fa013d287009201d401380471ab9012694380092766393caef8e4880534a1c014808f0b2a02ec7238e49012a0c1c9d9803d1bee07fc03a82e3009206cc0914095a50e00a407982f90196393403a857f00120244067408fa50e00a47258e49009a393caef93b28053013c01e80291c06037c0108087044e331a014c029003600240428e43001a356a014c0e70042508c259805702a600a2043d56d005500ee01d8d68810b08c405f407f808e356a03cc595017501be1728d4c80d707f407a406780963cba030c04b1da9017e147810a806b02d487b402f803203fc82b87a9005e3a2c01a8f36805f00bc09e93d31da900be74180351e5d0016002802e80b700140704055800a0252028c00500dd013e00281ca809b0014a5e4041800a040201cc1570032052c79d8053010a3cd2016cd0707e63d42015c02b0156343a015c02b250e3d5a015c02b1e9600840a08c64805753dc06f402580860522010c00500590076035804a802b0024015400d82e2012a005c00b000b4a1c002801500be003401e8f4e801b005402f805500a2008401e800d1eae0b940268f55003a05f400c401d80aa577c00e400d80be00540208e15007a3cfc02a8423001a014428d80250071013602a812f001900e600c81131ea9008600a805f00b5007600a805f002f) (q (ReplayFast.packedGroup 3 0x34005805f00050006005800300ea00340058005000e00041d68c8e80030004003c021001d00060008006801f002c0018049001a002c00180ab01ce1a14392803f002600ac04e800f04bd004e004800d0016013c15e8d2c800f0034001800b000e0b940138147007e000c00580b317f5001e006800b075a04b400480431a9900060098007001a002c001804701ce00fc00080730d0a005417282b1001e00da00ac009001a002c60b94f701623202009c00d001600fc009808b0016000c0048001036200540198ca48027003414c800a80230b940738001056200dc342800f8316008a004c009000500360258003807a) (ReplayFast.packedGroup 0 0x1f800d0016000c008800d0016002400083ad2032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41545 : (runProg 6 (evenMask 217) (s41545,get4 s41545 0) p41545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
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
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h101 h108 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s41545 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R Z7825 u118 118),(R u1 Z14 1)⟩,⟨(R u21 Z1104 21),Z4722,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2000 u37 37) u55 55),Z6733,(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨(R u108 Z3086 108),Z7306,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z308,Z4134,Z308,Z308⟩,⟨Z1360,Z4936,Z1360,Z1360⟩,⟨Z2229,Z6847,Z2229,Z2229⟩,⟨Z3326,(R Z7412 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R Z562 u67 67),Z4310,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1522 32),Z5259,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2550 113),(R Z6958 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3509,(R Z7529 u82 82),Z3509,Z3509⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4507,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6081 u118 118),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7082 u82 82),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,⟨Z3721,(R Z7695 u89 89),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3998,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u119 Z1184 119),Z4750,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2050 48),Z6769,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3132,(R Z7327 u118 118),Z3132,Z3132⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4171,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1405,Z5014,Z1405,Z1405⟩,⟨Z2295,(R Z6877 u118 118),Z2295,Z2295⟩,⟨Z3384,(R Z7443 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z628,Z4350,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5381,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2646,Z6992,Z2646,Z2646⟩,⟨Z3559,(R Z7556 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z980,Z4558,Z980,Z980⟩,⟨(R (R Z1791 u3 3) u51 51),Z6265,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2958,Z7104,Z2958,Z2958⟩,⟨Z3769,(R Z7722 u89 89),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4046,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),Z4774,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2134 u97 97),Z6791,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3182,Z7360,Z3182,Z3182⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4215,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1431 32),Z5120,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2359 48),Z6900,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩,⟨⟨Z660,Z4398,Z660,Z660⟩,⟨(R u96 Z1601 96),Z5441,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2676,(R Z7022 u118 118),Z2676,Z2676⟩,⟨Z3633,Z7590,Z3633,Z3633⟩⟩,⟨⟨Z1021,Z4614,Z1021,Z1021⟩,⟨(R Z1839 u44 44),Z6409,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2993,Z7135,Z2993,Z2993⟩,⟨Z3832,Z7752,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4094,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1307,Z4888,Z1307,Z1307⟩,⟨Z2204,(R Z6813 u118 118),Z2204,Z2204⟩,⟨(R u119 Z3252 119),(R Z7389 u118 118),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z522,Z4259,Z522,Z522⟩,⟨(R u21 Z1480 21),Z5217,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2456 48),Z6937,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3464,(R Z7498 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4458,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u32 Z1642 32),Z5636,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2755 u50 50),Z7062,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3672,Z7617,Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1051 21),Z4667,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1899 101),Z6563,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z3035,Z7162,Z3035,Z3035⟩,⟨Z3863,Z7781,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,Z7832,(R u65 Z31 65)⟩,⟨Z1121,Z4731,Z1121,Z1121⟩,⟨(R u119 (R u101 Z2015 101) 119),Z6738,(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨(R u108 Z3098 108),(R Z7311 u82 82),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z315,Z4143,Z315,Z315⟩,⟨Z1371,Z4945,Z1371,Z1371⟩,⟨(R Z2241 u111 111),Z6853,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3333,Z7417,Z3333,Z3333⟩⟩,⟨⟨(R u10 Z567 10),Z4319,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1532 32),Z5314,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6964,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3519,(R (R Z7534 u82 82) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4522,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R Z6127 u89 89),Z1756,Z1756⟩,⟨(R Z2864 u55 55),(R Z7088 u82 82),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3739,(R (R Z7700 u89 89) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z180,Z4010,Z180,Z180⟩,⟨(R u119 Z1194 119),Z4755,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6774 u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3147,(R Z7344 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z354,Z4186,Z354,Z354⟩,⟨(R Z1409 u89 89),Z5062,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2314,Z6885,Z2314,Z2314⟩,⟨Z3393,(R Z7448 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z639 u9 9),Z4359,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1573 32),Z5416,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6998,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3579,(R Z7564 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R Z988 u67 67),Z4567,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6307 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7119 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3793,(R Z7730 u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4055,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1236 96),Z4779,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,(R Z6796 u82 82),Z2144,Z2144⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7365 u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4226,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1445 96),Z5194,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2363 48),(R Z6921 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,Z7476,Z3437,Z3437⟩⟩,⟨⟨(R Z669 u69 69),Z4415,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1605 96),Z5491,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2680,(R Z7028 u118 118),Z2680,Z2680⟩,⟨Z3641,Z7595,Z3641,Z3641⟩⟩,⟨⟨Z1025,Z4627,Z1025,Z1025⟩,⟨(R Z1844 u44 44),(R Z6495 u89 89),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2997,(R Z7140 u118 118),Z2997,Z2997⟩,⟨Z3849,Z7757,Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,⟨Z1314,Z4921,Z1314,Z1314⟩,⟨Z2209,(R Z6830 u89 89),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7396,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4274,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1486 21),Z5225,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2464 48),Z6943,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3489,(R (R Z7513 u82 82) u89 89),Z3489,Z3489⟩⟩,⟨⟨Z747,Z4470,Z747,Z747⟩,⟨(R u96 Z1648 96),Z5757,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u119 Z2819 119),Z7067,(R u119 Z2819 119),(R u119 Z2819 119)⟩,⟨Z3683,Z7622,Z3683,Z3683⟩⟩,⟨⟨(R u21 Z1058 21),Z4678,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6641,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z3046,Z7170,Z3046,Z3046⟩,⟨Z3869,Z7786,Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3978,Z7840,(R u65 Z68 65)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4736,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2035 48),(R Z6743 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3109,(R Z7317 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R Z322 u3 3),Z4151,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1376,Z4959,Z1376,Z1376⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6866,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3351,Z7422,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z601 108),Z4331,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1546 96),Z5330,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6982 u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3525,(R Z7546 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4531,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u97 97),Z6141,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2921 113),(R Z7093 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3759,(R Z7712 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z185,Z4018,Z185,Z185⟩,⟨(R u32 Z1206 32),Z4762,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2113,(R Z6779 u82 82),Z2113,Z2113⟩,⟨(R Z3156 u117 117),(R Z7350 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z379,Z4198,Z379,Z379⟩,⟨Z1413,Z5066,Z1413,Z1413⟩,⟨(R u101 Z2338 101),(R Z6890 u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3399,Z7454,Z3399,Z3399⟩⟩,⟨⟨Z645,Z4370,Z645,Z645⟩,⟨(R u32 Z1577 32),Z5433,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2665,Z7003,Z2665,Z2665⟩,⟨Z3614,(R Z7579 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z992,Z4579,Z992,Z992⟩,⟨Z1818,(R Z6361 u82 82),Z1818,Z1818⟩,⟨Z2973,(R Z7125 u89 89),Z2973,Z2973⟩,⟨Z3813,Z7735,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z256,Z4066,Z256,Z256⟩,⟨(R u96 Z1244 96),Z4800,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u108 Z2164 108),(R (R Z6801 u82 82) u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3211,Z7377,Z3211,Z3211⟩⟩,⟨⟨(R u10 Z478 10),Z4235,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1452 96),Z5201,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2404 48),Z6926,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3446,(R Z7481 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u10 Z677 10),Z4427,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1624,Z5591,Z1624,Z1624⟩,⟨Z2736,Z7036,Z2736,Z2736⟩,⟨Z3649,(R Z7600 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R Z1037 u82 82),Z4639,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u108 Z1852 108),(R Z6525 u89 89),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3006,Z7152,Z3006,Z3006⟩,⟨Z3854,(R Z7762 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,⟨(R u10 Z1323 10),Z4926,(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨(R Z2214 u44 44),(R Z6836 u89 89),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,(R Z7401 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z541,Z4286,Z541,Z541⟩,⟨(R (R Z1513 u85 85) u89 89),Z5236,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6948 u82 82) u89 89),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3496,(R (R Z7519 u82 82) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z762,Z4482,Z762,Z762⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5973 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u119 Z2823 119),Z7072,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3697,Z7630,Z3697,Z3697⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4690,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1941,Z6718,Z1941,Z1941⟩,⟨Z3052,Z7294,Z3052,Z3052⟩,⟨Z3874,Z7794,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3986,(R Z7848 u118 118),Z160⟩,⟨(R u21 Z1162 21),Z4741,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2044 48),Z6764,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3126 u57 57),Z7322,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z335,Z4159,Z335,Z335⟩,⟨Z1395,Z4984,Z1395,Z1395⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6872,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3375,(R Z7438 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z620,Z4339,Z620,Z620⟩,⟨(R u96 Z1556 96),Z5345,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2616 113),(R (R Z6987 u89 89) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3540,(R Z7551 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4543,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1770,(R Z6237 u82 82),Z1770,Z1770⟩,⟨(R u113 Z2933 113),Z7098,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3763,(R Z7717 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4026,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1215 32),Z4769,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2128,Z6784,Z2128,Z2128⟩,⟨Z3166,Z7355,Z3166,Z3166⟩⟩,⟨⟨Z391,Z4206,Z391,Z391⟩,⟨(R u32 Z1424 32),Z5072,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6895,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3420,Z7459,Z3420,Z3420⟩⟩,⟨⟨Z651,Z4382,Z651,Z651⟩,⟨(R u32 Z1581 32),Z5437,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2672,Z7016,Z2672,Z2672⟩,⟨Z3618,(R Z7585 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z1005,Z4594,Z1005,Z1005⟩,⟨Z1824,(R Z6379 u82 82),Z1824,Z1824⟩,⟨Z2985,Z7130,Z2985,Z2985⟩,⟨Z3828,Z7740,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z263,Z4078,Z263,Z263⟩,⟨(R (R Z1275 u9 9) u17 17),Z4819,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6808,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R Z3235 u55 55),Z7382,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4250,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1463,Z5212,Z1463,Z1463⟩,⟨(R u48 Z2408 48),(R Z6932 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3458,(R Z7492 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4442,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u32 Z1636 32),Z5602,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2748,(R Z7057 u89 89),Z2748,Z2748⟩,⟨Z3654,Z7612,Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1044 21),Z4655,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z1859 108),Z6547,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7157,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3859,Z7776,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4123,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4930,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u108 Z2219 108),Z6841,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3322,(R (R Z7406 u82 82) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z550,Z4299,Z550,Z550⟩,⟨(R (R Z1518 u85 85) u89 89),Z5241,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2512 113),(R Z6953 u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,(R Z7524 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4494,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1723,Z6039,Z1723,Z1723⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7077 u118 118),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,⟨Z3704,(R Z7690 u89 89),Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1096 21),Z4710,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6725,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R Z3077 u44 44),Z7301,(R Z3077 u44 44),(R Z3077 u44 44)⟩,⟨Z3880,Z7820,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3885,(R Z7826 u118 118),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1105 21),Z4723,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z6734 u82 82),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u108 Z3088 108),(R Z7307 u82 82),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨Z309,Z4138,Z309,Z309⟩,⟨Z1362,Z4938,Z1362,Z1362⟩,⟨Z2230,Z6849,Z2230,Z2230⟩,⟨Z3327,Z7413,Z3327,Z3327⟩⟩,⟨⟨(R Z563 u67 67),Z4314,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1523 32),Z5261,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2551 113),(R Z6960 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3510,(R Z7530 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4510,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z6105,Z1749,Z1749⟩,⟨Z2840,(R (R Z7084 u82 82) u89 89),Z2840,Z2840⟩,⟨Z3724,(R Z7696 u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3999,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1191,Z4751,Z1191,Z1191⟩,⟨Z2083,Z6770,Z2083,Z2083⟩,⟨Z3134,Z7330,Z3134,Z3134⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4175,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1406,Z5057,Z1406,Z1406⟩,⟨Z2301,Z6881,Z2301,Z2301⟩,⟨Z3385,Z7444,Z3385,Z3385⟩⟩,⟨⟨Z632,Z4354,Z632,Z632⟩,⟨(R u96 Z1561 96),Z5396,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2647,Z6994,Z2647,Z2647⟩,⟨Z3560,(R (R Z7558 u82 82) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R Z983 u67 67),Z4559,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1796,Z6287,Z1796,Z1796⟩,⟨Z2959,Z7105,Z2959,Z2959⟩,⟨Z3771,(R (R Z7724 u89 89) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4050,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1229 96),Z4775,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2135 u97 97),Z6792,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3184,Z7361,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z443 65),Z4218,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1432 32),Z5132,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2360 48),Z6917,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3432,Z7472,Z3432,Z3432⟩⟩,⟨⟨Z663,Z4402,Z663,Z663⟩,⟨(R u96 Z1602 96),Z5442,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2677,Z7024,Z2677,Z2677⟩,⟨Z3635,Z7591,Z3635,Z3635⟩⟩,⟨⟨Z1022,Z4615,Z1022,Z1022⟩,⟨(R Z1840 u44 44),Z6411,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2994,Z7136,Z2994,Z2994⟩,⟨Z3842,Z7753,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4098,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1309,Z4904,Z1309,Z1309⟩,⟨Z2205,Z6816,Z2205,Z2205⟩,⟨(R u119 Z3255 119),(R Z7390 u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z531,Z4262,Z531,Z531⟩,⟨(R u21 Z1483 21),Z5219,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2458 48),Z6939,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3465,(R Z7499 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z724,Z4462,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5637,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2757 u50 50),(R Z7063 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3675,(R Z7618 u118 118),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1052 21),Z4670,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6573,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z3038,(R Z7164 u118 118),Z3038,Z3038⟩,⟨Z3864,(R Z7782 u118 118),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3931,(R Z7834 u118 118),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4733,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z2016 101),Z6739,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z3100 u128 128),(R Z7313 u82 82),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z316,Z4146,Z316,Z316⟩,⟨Z1372,Z4946,Z1372,Z1372⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6855,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3335,(R Z7418 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u10 Z568 10),Z4322,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1533 32),Z5317,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2603 113),(R Z6966 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3521,(R Z7536 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z894,Z4523,Z894,Z894⟩,⟨Z1757,Z6129,Z1757,Z1757⟩,⟨(R Z2865 u55 55),(R Z7089 u82 82),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3741,(R Z7702 u89 89),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z181,Z4011,Z181,Z181⟩,⟨(R Z1195 u85 85),Z4757,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6776,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z3152 u117 117),(R Z7346 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z360,Z4187,Z360,Z360⟩,⟨(R Z1410 u89 89),Z5063,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2316 u37 37),Z6886,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3394,Z7450,Z3394,Z3394⟩⟩,⟨⟨(R Z640 u9 9),Z4362,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1574 32),Z5418,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6999,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3589,(R Z7565 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z989,Z4574,Z989,Z989⟩,⟨(R (R Z1814 u67 67) u97 97),Z6313,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7121 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3794,(R Z7731 u89 89),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,⟨(R u96 Z1238 96),Z4782,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u10 Z2145 10),(R Z6797 u82 82),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7367,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u10 Z471 10),Z4230,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1446 96),Z5197,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2364 48),Z6922,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,Z7477,Z3439,Z3439⟩⟩,⟨⟨(R Z670 u69 69),Z4418,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1606 96),Z5492,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2686 49),(R Z7029 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3642,Z7596,Z3642,Z3642⟩⟩,⟨⟨Z1034,Z4634,Z1034,Z1034⟩,⟨(R u108 Z1846 108),(R Z6497 u89 89),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2998,Z7142,Z2998,Z2998⟩,⟨Z3850,Z7758,Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z289,Z4106,Z289,Z289⟩,⟨(R u10 Z1315 10),Z4922,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R Z2210 u44 44),(R Z6832 u89 89),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7397,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z537 u3 3),Z4275,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨Z1489,Z5226,Z1489,Z1489⟩,⟨(R u48 Z2469 48),Z6944,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3491,(R (R Z7515 u82 82) u89 89),Z3491,Z3491⟩⟩,⟨⟨Z748,Z4471,Z748,Z748⟩,⟨(R u96 Z1649 96),Z5759,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u119 Z2820 119),(R Z7068 u82 82),(R u119 Z2820 119),(R u119 Z2820 119)⟩,⟨Z3684,(R Z7624 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1062 21),Z4682,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6713,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z3047,Z7171,Z3047,Z3047⟩,⟨Z3870,(R Z7788 u118 118),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3979,Z7842,Z141⟩,⟨Z1148,Z4737,Z1148,Z1148⟩,⟨(R u48 Z2038 48),Z6745,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3113,(R Z7318 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R Z323 u3 3),Z4154,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1378,Z4979,Z1378,Z1378⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6867,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3352,(R Z7434 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z611 108),Z4334,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 Z1547 96),Z5333,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6983 u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3528,(R (R Z7547 u82 82) u118 118),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4534,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1762 u97 97),Z6145,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2924 113),(R Z7094 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3760,(R (R Z7713 u89 89) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z186,Z4019,Z186,Z186⟩,⟨(R u32 Z1209 32),Z4763,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2116,Z6780,Z2116,Z2116⟩,⟨(R Z3157 u117 117),(R Z7351 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z380,Z4199,Z380,Z380⟩,⟨(R u32 Z1414 32),Z5067,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2339 101),Z6891,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3412,Z7455,Z3412,Z3412⟩⟩,⟨⟨Z647,Z4374,Z647,Z647⟩,⟨(R u32 Z1578 32),Z5434,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2667,(R Z7004 u118 118),Z2667,Z2667⟩,⟨Z3615,(R Z7581 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z993,Z4582,Z993,Z993⟩,⟨Z1819,(R Z6365 u82 82),Z1819,Z1819⟩,⟨Z2978,(R Z7126 u89 89),Z2978,Z2978⟩,⟨Z3817,(R Z7736 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z257,Z4070,Z257,Z257⟩,⟨(R u96 Z1245 96),Z4803,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u108 Z2165 108),(R Z6803 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3223,(R Z7378 u118 118),Z3223,Z3223⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4239,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1456 96),Z5202,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2405 48),(R Z6927 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3447,(R Z7482 u118 118),Z3447,Z3447⟩⟩,⟨⟨(R u10 Z689 10),Z4430,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u32 Z1629 32),Z5592,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2742,Z7053,Z2742,Z2742⟩,⟨Z3651,Z7602,Z3651,Z3651⟩⟩,⟨⟨(R Z1038 u82 82),Z4642,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u108 Z1853 108),Z6533,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3009,(R Z7153 u118 118),Z3009,Z3009⟩,⟨Z3855,Z7766,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4118,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1325,Z4927,Z1325,Z1325⟩,⟨Z2215,(R Z6837 u89 89),Z2215,Z2215⟩,⟨Z3319,(R Z7402 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z544,Z4290,Z544,Z544⟩,⟨(R (R Z1514 u85 85) u89 89),Z5237,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2506 113),(R Z6949 u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R (R Z7520 u82 82) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z764,Z4486,Z764,Z764⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5985 u89 89),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u119 Z2830 119),Z7073,(R u119 Z2830 119),(R u119 Z2830 119)⟩,⟨Z3699,Z7631,Z3699,Z3699⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4698,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1943,(R Z6720 u89 89),Z1943,Z1943⟩,⟨Z3054,(R Z7296 u89 89),Z3054,Z3054⟩,⟨Z3875,Z7795,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3990,Z7852,Z161⟩,⟨(R Z1173 u55 55),Z4745,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2045 48),(R Z6765 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3127 u57 57),Z7323,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z336,Z4162,Z336,Z336⟩,⟨Z1396,Z4985,Z1396,Z1396⟩,⟨(R u112 (R u108 Z2286 108) 112),Z6873,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3378,(R (R Z7439 u89 89) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z621,Z4342,Z621,Z621⟩,⟨(R u96 Z1557 96),Z5346,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2617 113),(R Z6989 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3553,(R (R Z7552 u82 82) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4546,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1787 u3 3),Z6253,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2936 113),Z7100,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3764,(R (R Z7718 u89 89) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4027,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1216 32),Z4770,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2130 u97 97),Z6786,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3167,Z7356,Z3167,Z3167⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4210,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1425 32),Z5089,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2349 48),(R Z6896 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3424,Z7460,Z3424,Z3424⟩⟩,⟨⟨Z654,Z4386,Z654,Z654⟩,⟨(R u32 Z1582 32),Z5438,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2673,(R Z7017 u118 118),Z2673,Z2673⟩,⟨Z3619,(R Z7586 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z1010,Z4598,Z1010,Z1010⟩,⟨Z1825,(R (R Z6381 u82 82) u118 118),Z1825,Z1825⟩,⟨Z2988,Z7131,Z2988,Z2988⟩,⟨Z3829,Z7748,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z267,Z4082,Z267,Z267⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4831,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,⟨(R Z3236 u55 55),(R Z7383 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z512,Z4254,Z512,Z512⟩,⟨Z1466,Z5213,Z1466,Z1466⟩,⟨(R u48 Z2409 48),Z6933,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3460,(R Z7494 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4446,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u32 Z1637 32),Z5606,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2749,Z7058,Z2749,Z2749⟩,⟨Z3656,(R Z7613 u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1045 21),Z4658,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1860,Z6557,Z1860,Z1860⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7158 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3860,(R Z7777 u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4126,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4931,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z2223 108),Z6842,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3323,(R Z7408 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z557,Z4302,Z557,Z557⟩,⟨Z1519,Z5245,Z1519,Z1519⟩,⟨(R u113 Z2514 113),(R (R Z6954 u82 82) u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R Z7525 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4498,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1733 u50 50),(R Z6045 u82 82),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7079,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,⟨Z3706,(R Z7691 u89 89),Z3706,Z3706⟩⟩,⟨⟨(R u21 Z1099 21),Z4711,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1977,(R Z6726 u118 118),Z1977,Z1977⟩,⟨(R Z3078 u44 44),(R Z7302 u118 118),(R Z3078 u44 44),(R Z3078 u44 44)⟩,⟨Z3881,Z7821,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,Z7830,(R u65 Z21 65)⟩,⟨Z1112,Z4726,Z1112,Z1112⟩,⟨(R Z2002 u55 55),Z6735,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u108 Z3092 108),(R (R Z7309 u82 82) u89 89),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z310,Z4139,Z310,Z310⟩,⟨Z1368,Z4942,Z1368,Z1368⟩,⟨Z2231,Z6850,Z2231,Z2231⟩,⟨Z3328,Z7414,Z3328,Z3328⟩⟩,⟨⟨(R Z564 u67 67),Z4315,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1530 32),Z5271,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2556 113),Z6961,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3515,(R Z7532 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4514,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1752,Z6109,Z1752,Z1752⟩,⟨Z2852,(R Z7085 u82 82),Z2852,Z2852⟩,⟨Z3733,(R Z7698 u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z178,Z4002,Z178,Z178⟩,⟨(R u119 Z1192 119),Z4752,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2084,Z6772,Z2084,Z2084⟩,⟨Z3135,Z7331,Z3135,Z3135⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4178,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1407 u89 89),Z5058,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2302,Z6882,Z2302,Z2302⟩,⟨Z3386,Z7446,Z3386,Z3386⟩⟩,⟨⟨Z633,Z4355,Z633,Z633⟩,⟨Z1570,Z5397,Z1570,Z1570⟩,⟨Z2648,Z6995,Z2648,Z2648⟩,⟨Z3561,(R (R Z7559 u82 82) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R Z985 u67 67),Z4562,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1808,(R Z6293 u82 82),Z1808,Z1808⟩,⟨Z2962,Z7106,Z2962,Z2962⟩,⟨Z3773,(R (R Z7725 u89 89) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4051,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1232 96),Z4777,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,(R Z6793 u82 82),Z2136,Z2136⟩,⟨Z3191,Z7363,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z447 65),Z4222,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1440 96),Z5150,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2361 48),(R Z6918 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,Z7473,Z3434,Z3434⟩⟩,⟨⟨(R Z665 u69 69),Z4410,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1603 96),Z5448,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2678,Z7025,Z2678,Z2678⟩,⟨Z3637,(R Z7592 u118 118),Z3637,Z3637⟩⟩,⟨⟨Z1023,Z4618,Z1023,Z1023⟩,⟨(R Z1842 u44 44),Z6413,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2995,Z7138,Z2995,Z2995⟩,⟨Z3847,(R Z7754 u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z286,Z4099,Z286,Z286⟩,⟨Z1312,Z4906,Z1312,Z1312⟩,⟨Z2206,Z6817,Z2206,Z2206⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7391 u118 118),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4266,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u21 Z1484 21),Z5222,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2460 48),Z6940,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3467,(R Z7500 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z735,Z4466,Z735,Z735⟩,⟨(R u96 Z1644 96),Z5641,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2759 u50 50),Z7065,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3677,Z7620,Z3677,Z3677⟩⟩,⟨⟨(R u21 Z1056 21),Z4671,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6575,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z3042,(R Z7165 u118 118),Z3042,Z3042⟩,⟨Z3866,Z7784,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3974,(R Z7835 u118 118),(R u65 Z62 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4734,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u119 (R u101 Z2019 101) 119),Z6741,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨Z3105,(R Z7314 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z320,Z4147,Z320,Z320⟩,⟨Z1374,Z4951,Z1374,Z1374⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6863,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3337,Z7420,Z3337,Z3337⟩⟩,⟨⟨(R Z590 u44 44),Z4326,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1534 32),Z5320,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2604 113),Z6969,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3522,(R Z7537 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4526,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1759 u97 97),Z6133,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u119 Z2873 119),(R (R Z7090 u82 82) u118 118),(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3756,(R Z7703 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z182,Z4014,Z182,Z182⟩,⟨Z1201,Z4758,Z1201,Z1201⟩,⟨(R (R Z2109 u9 9) u57 57),Z6777,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3153 u117 117),(R Z7347 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z377,Z4190,Z377,Z377⟩,⟨Z1411,Z5064,Z1411,Z1411⟩,⟨Z2318,(R Z6887 u82 82),Z2318,Z2318⟩,⟨Z3395,Z7451,Z3395,Z3395⟩⟩,⟨⟨(R Z643 u9 9),Z4363,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1575 32),Z5431,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2659,Z7000,Z2659,Z2659⟩,⟨Z3591,(R Z7566 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z990,Z4575,Z990,Z990⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6349 u82 82),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7122 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3799,(R Z7732 u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z249,Z4062,Z249,Z249⟩,⟨(R u96 Z1241 96),Z4784,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u10 Z2146 10),(R Z6799 u82 82),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),Z7368,(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u10 Z472 10),Z4231,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1450 96),Z5198,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2402 48),Z6923,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3443,Z7478,Z3443,Z3443⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨(R u96 Z1607 96),Z5506,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7030 u118 118),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3644,Z7598,Z3644,Z3644⟩⟩,⟨⟨Z1035,Z4635,Z1035,Z1035⟩,⟨Z1847,(R Z6509 u89 89),Z1847,Z1847⟩,⟨Z2999,Z7143,Z2999,Z2999⟩,⟨Z3852,(R Z7760 u118 118),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z291,Z4110,Z291,Z291⟩,⟨Z1316,Z4923,Z1316,Z1316⟩,⟨(R Z2211 u44 44),(R Z6833 u89 89),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7398 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4278,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1502,Z5228,Z1502,Z1502⟩,⟨(R u48 (R Z2471 u44 44) 48),Z6945,(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3493,(R (R Z7516 u82 82) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z749,Z4474,Z749,Z749⟩,⟨(R u96 Z1652 96),Z5764,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 Z2821 119),Z7069,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3686,(R Z7625 u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4686,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,⟨Z3049,Z7172,Z3049,Z3049⟩,⟨Z3872,(R Z7789 u118 118),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3982,(R Z7846 u118 118),Z158⟩,⟨(R u21 Z1151 21),Z4738,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2039 48),Z6746,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3115,(R Z7319 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z326 u3 3),Z4155,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1380,Z4980,Z1380,Z1380⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6869 u118 118),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3359,(R Z7435 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4335,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1548 96),Z5342,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6985 u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3534,(R Z7549 u82 82),Z3534,Z3534⟩⟩,⟨⟨Z936,Z4538,Z936,Z936⟩,⟨(R Z1763 u97 97),(R Z6149 u118 118),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2927 113),(R Z7096 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3761,(R Z7715 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4022,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1210 32),Z4765,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2121,(R Z6782 u89 89),Z2121,Z2121⟩,⟨Z3158,(R Z7352 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z382,Z4202,Z382,Z382⟩,⟨(R u32 Z1419 32),Z5069,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2340,Z6892,Z2340,Z2340⟩,⟨Z3417,(R Z7456 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z648,Z4378,Z648,Z648⟩,⟨(R u32 Z1579 32),Z5435,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2669,Z7006,Z2669,Z2669⟩,⟨Z3616,(R Z7582 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z995,Z4583,Z995,Z995⟩,⟨Z1821,(R Z6373 u82 82),Z1821,Z1821⟩,⟨Z2983,(R Z7127 u89 89),Z2983,Z2983⟩,⟨Z3823,Z7738,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z261,Z4074,Z261,Z261⟩,⟨(R u96 Z1247 96),Z4806,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,(R Z6805 u82 82),Z2170,Z2170⟩,⟨(R Z3233 u55 55),Z7380,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4242,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1457 96),Z5208,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2406 48),Z6929,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R (R Z7490 u82 82) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z695,Z4434,Z695,Z695⟩,⟨(R u32 Z1630 32),Z5593,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2743,(R Z7054 u82 82),Z2743,Z2743⟩,⟨Z3652,Z7603,Z3652,Z3652⟩⟩,⟨⟨(R Z1039 u82 82),Z4646,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1854,Z6535,Z1854,Z1854⟩,⟨Z3018,Z7155,Z3018,Z3018⟩,⟨Z3856,Z7767,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4119,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u10 Z1327 10),Z4928,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2217 108),(R Z6838 u89 89),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3320,(R Z7404 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z545,Z4294,Z545,Z545⟩,⟨(R Z1515 u89 89),Z5239,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u113 Z2508 113),(R Z6950 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,(R (R Z7521 u82 82) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z767,Z4487,Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5987 u89 89),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u119 Z2832 119),Z7075,(R u119 Z2832 119),(R u119 Z2832 119)⟩,⟨Z3701,Z7632,Z3701,Z3701⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4702,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R Z1948 u37 37),Z6721,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z3073 u44 44),Z7297,(R Z3073 u44 44),(R Z3073 u44 44)⟩,⟨Z3878,Z7796,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3991,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1180,Z4746,Z1180,Z1180⟩,⟨(R u48 Z2047 48),Z6766,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3130 u57 57),Z7325,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z346,Z4166,Z346,Z346⟩,⟨Z1403,Z4989,Z1403,Z1403⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6875 u118 118),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3380,(R Z7441 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z622,Z4343,Z622,Z622⟩,⟨(R u96 Z1558 96),Z5351,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2628,(R Z6990 u89 89),Z2628,Z2628⟩,⟨Z3555,(R Z7554 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4550,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6255,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z2942 u89 89),Z7101,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3765,(R Z7720 u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4030,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1218 32),Z4771,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2131 u97 97),Z6787,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3180,(R Z7357 u118 118),Z3180,Z3180⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4211,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1426 32),Z5095,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2351 48),Z6898,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3427,Z7468,Z3427,Z3427⟩⟩,⟨⟨Z656,Z4390,Z656,Z656⟩,⟨(R u96 Z1599 96),Z5439,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2674,Z7019,Z2674,Z2674⟩,⟨Z3620,(R Z7587 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z1014,Z4606,Z1014,Z1014⟩,⟨Z1828,(R Z6393 u82 82),Z1828,Z1828⟩,⟨Z2989,(R Z7132 u118 118),Z2989,Z2989⟩,⟨Z3830,(R Z7749 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4090,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4852,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2200,Z6811,Z2200,Z2200⟩,⟨(R u119 Z3248 119),Z7385,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z518,Z4255,Z518,Z518⟩,⟨(R u21 Z1477 21),Z5215,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2410 48),(R Z6935 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3462,(R Z7495 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4450,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u32 Z1638 32),Z5610,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2750,Z7059,Z2750,Z2750⟩,⟨Z3658,Z7615,Z3658,Z3658⟩⟩,⟨⟨(R u21 Z1046 21),Z4662,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 Z1864 108),Z6559,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z3031,Z7160,Z3031,Z3031⟩,⟨Z3861,Z7779,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4933,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u108 Z2224 108),(R Z6843 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3324,(R Z7409 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z559 u67 67),Z4303,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1520 32),Z5248,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2519 113),(R Z6956 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R (R Z7526 u82 82) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4502,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1735 u2 2) u50 50),Z6061,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7080,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,⟨Z3716,(R (R Z7692 u89 89) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u21 Z1101 21),Z4714,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1984,Z6729,Z1984,Z1984⟩,⟨Z3080,Z7304,Z3080,Z3080⟩,⟨Z3882,Z7822,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3915,Z7831,(R u65 Z22 65)⟩,⟨Z1114,Z4730,Z1114,Z1114⟩,⟨(R (R Z2003 u37 37) u55 55),(R Z6737 u89 89),(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,⟨(R u108 Z3094 108),(R Z7310 u82 82),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z314,Z4142,Z314,Z314⟩,⟨Z1369,Z4944,Z1369,Z1369⟩,⟨Z2235,(R Z6851 u118 118),Z2235,Z2235⟩,⟨Z3331,Z7416,Z3331,Z3331⟩⟩,⟨⟨Z565,Z4318,Z565,Z565⟩,⟨(R u32 Z1531 32),Z5292,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2574 u82 82) u118 118),Z6962,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3517,(R Z7533 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4518,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1755,(R Z6125 u89 89),Z1755,Z1755⟩,⟨Z2853,(R Z7086 u82 82),Z2853,Z2853⟩,⟨Z3735,(R Z7699 u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z179,Z4006,Z179,Z179⟩,⟨(R u119 Z1193 119),Z4754,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2105 u9 9),Z6773,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3141,(R Z7343 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z353,Z4179,Z353,Z353⟩,⟨(R Z1408 u89 89),Z5059,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2308,Z6883,Z2308,Z2308⟩,⟨Z3388,Z7447,Z3388,Z3388⟩⟩,⟨⟨Z634,Z4358,Z634,Z634⟩,⟨Z1572,Z5402,Z1572,Z1572⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6996 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3572,(R (R Z7560 u82 82) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z986 u67 67),Z4566,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R Z1812 u97 97),(R Z6305 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2965,(R Z7118 u89 89),Z2965,Z2965⟩,⟨Z3774,(R (R Z7726 u89 89) u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4054,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1235 96),Z4778,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u10 Z2143 10),(R (R Z6795 u82 82) u89 89),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),Z7364,(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4223,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1444 96),Z5193,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2362 48),Z6919,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,(R Z7474 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R Z666 u69 69),Z4414,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1604 96),Z5464,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2679,Z7026,Z2679,Z2679⟩,⟨Z3639,Z7594,Z3639,Z3639⟩⟩,⟨⟨Z1024,Z4626,Z1024,Z1024⟩,⟨(R Z1843 u44 44),Z6415,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2996,Z7139,Z2996,Z2996⟩,⟨Z3848,Z7756,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,⟨(R u10 Z1313 10),Z4911,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2208,(R Z6829 u89 89),Z2208,Z2208⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7395,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4270,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1485,Z5224,Z1485,Z1485⟩,⟨(R u48 Z2463 48),(R Z6941 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3488,(R (R Z7512 u82 82) u89 89),Z3488,Z3488⟩⟩,⟨⟨Z739,Z4467,Z739,Z739⟩,⟨(R u96 Z1645 96),Z5666,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u119 Z2818 119),Z7066,(R u119 Z2818 119),(R u119 Z2818 119)⟩,⟨Z3680,Z7621,Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1057 21),Z4674,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z6581 u118 118),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z3044,(R Z7166 u118 118),Z3044,Z3044⟩,⟨Z3868,Z7785,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3975,(R Z7836 u118 118),(R u65 Z65 65)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4735,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u119 Z2022 119),Z6742,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3108,(R (R Z7315 u82 82) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z321 u3 3),Z4150,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1375,Z4953,Z1375,Z1375⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6864 u118 118),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3339,Z7421,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z600 108),Z4330,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u32 Z1535 32),Z5327,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2605 113),Z6970,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3524,(R Z7538 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4530,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z6135,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R (R Z2892 u104 104) u118 118) u128 128),(R Z7092 u82 82),(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R (R Z2892 u104 104) u118 118) u128 128)⟩,⟨Z3758,(R Z7704 u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z184,Z4015,Z184,Z184⟩,⟨(R u32 Z1203 32),Z4761,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,Z6778,Z2110,Z2110⟩,⟨(R Z3155 u117 117),(R (R Z7348 u89 89) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z378,Z4194,Z378,Z378⟩,⟨(R Z1412 u89 89),Z5065,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2319 u37 37),Z6888,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3397,Z7452,Z3397,Z3397⟩⟩,⟨⟨(R Z644 u9 9),Z4366,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1576 32),Z5432,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2662,Z7002,Z2662,Z2662⟩,⟨Z3613,(R Z7578 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z991,Z4578,Z991,Z991⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6357 u82 82) u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7123 u89 89) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3810,Z7734,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z255,Z4063,Z255,Z255⟩,⟨(R u96 Z1242 96),Z4786,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u10 Z2156 10),(R Z6800 u82 82),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),Z7369,(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u10 Z475 10),Z4234,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1451 96),Z5200,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2403 48),Z6925,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3445,(R Z7480 u118 118),Z3445,Z3445⟩⟩,⟨⟨(R u10 Z676 10),Z4426,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1608 96),Z5514,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z7034,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3647,Z7599,Z3647,Z3647⟩⟩,⟨⟨(R Z1036 u82 82),Z4638,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1848,(R (R Z6513 u89 89) u118 118),Z1848,Z1848⟩,⟨Z3005,Z7144,Z3005,Z3005⟩,⟨Z3853,(R Z7761 u118 118),Z3853,Z3853⟩⟩⟩,⟨⟨⟨Z292,Z4114,Z292,Z292⟩,⟨(R u10 Z1317 10),Z4924,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R Z2212 u44 44),(R (R Z6834 u89 89) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R (R Z7400 u82 82) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z539,Z4282,Z539,Z539⟩,⟨Z1508,Z5235,Z1508,Z1508⟩,⟨(R u49 Z2500 49),(R Z6946 u82 82),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3495,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z761,Z4478,Z761,Z761⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5841,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u119 Z2822 119),(R Z7071 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3688,(R Z7626 u118 118),Z3688,Z3688⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4687,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1937,(R Z6717 u82 82),Z1937,Z1937⟩,⟨Z3051,(R Z7293 u82 82),Z3051,Z3051⟩,⟨Z3873,(R Z7790 u118 118),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3983,(R Z7847 u118 118),Z159⟩,⟨(R u21 Z1160 21),Z4740,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2041 48),Z6747,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3121,(R Z7321 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z334,Z4158,Z334,Z334⟩,⟨Z1385,Z4981,Z1385,Z1385⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6871,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3372,(R Z7437 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z618,Z4338,Z618,Z618⟩,⟨(R u96 Z1549 96),Z5344,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2615 113),(R Z6986 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3536,(R Z7550 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z941,Z4542,Z941,Z941⟩,⟨Z1765,(R Z6151 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2930 113),Z7097,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3762,(R Z7716 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4023,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1212 32),Z4768,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2122,Z6783,Z2122,Z2122⟩,⟨Z3163,Z7353,Z3163,Z3163⟩⟩,⟨⟨Z385,Z4203,Z385,Z385⟩,⟨(R u32 Z1420 32),Z5070,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u101 Z2341 101),Z6894,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3418,Z7458,Z3418,Z3418⟩⟩,⟨⟨Z650,Z4379,Z650,Z650⟩,⟨(R u32 Z1580 32),Z5436,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2670,Z7008,Z2670,Z2670⟩,⟨Z3617,(R (R Z7583 u89 89) u118 118),Z3617,Z3617⟩⟩,⟨⟨Z999,Z4586,Z999,Z999⟩,⟨Z1822,(R Z6377 u82 82),Z1822,Z1822⟩,⟨Z2984,Z7128,Z2984,Z2984⟩,⟨Z3826,Z7739,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z262,Z4075,Z262,Z262⟩,⟨Z1255,Z4810,Z1255,Z1255⟩,⟨(R u108 Z2176 108),(R Z6807 u89 89),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3234,Z7381,Z3234,Z3234⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4246,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1458 96),Z5209,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2407 48),Z6930,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3456,(R Z7491 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z705,Z4438,Z705,Z705⟩,⟨(R u32 Z1634 32),Z5601,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2744,Z7055,Z2744,Z2744⟩,⟨Z3653,Z7604,Z3653,Z3653⟩⟩,⟨⟨Z1040,Z4650,Z1040,Z1040⟩,⟨(R u108 Z1858 108),Z6541,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7156,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3858,Z7768,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4122,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4929,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u108 Z2218 108),Z6839,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3321,(R Z7405 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z548,Z4298,Z548,Z548⟩,⟨(R (R Z1517 u85 85) u89 89),Z5240,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2510 113),(R Z6952 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,(R Z7522 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R Z771 u80 80),Z4490,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z6029,Z1712,Z1712⟩,⟨(R u119 Z2833 119),Z7076,(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3703,(R Z7688 u89 89),Z3703,Z3703⟩⟩,⟨⟨Z1095,Z4706,Z1095,Z1095⟩,⟨(R u101 Z1957 101),Z6722,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R Z3075 u44 44),Z7298,(R Z3075 u44 44),(R Z3075 u44 44)⟩,⟨Z3879,(R Z7818 u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3994,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u119 Z1181 119),Z4749,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2048 48),(R Z6768 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3131 u57 57),Z7326,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4167,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1404,Z4996,Z1404,Z1404⟩,⟨(R u108 Z2292 108),(R Z6876 u118 118),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3382,(R Z7442 u89 89),Z3382,Z3382⟩⟩,⟨⟨Z627,Z4346,Z627,Z627⟩,⟨(R u96 Z1559 96),Z5374,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2645,(R Z6991 u89 89),Z2645,Z2645⟩,⟨Z3557,(R Z7555 u82 82),Z3557,Z3557⟩⟩,⟨⟨Z967,Z4551,Z967,Z967⟩,⟨(R (R Z1789 u3 3) u51 51),Z6257,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2946,(R Z7102 u118 118),Z2946,Z2946⟩,⟨Z3767,(R Z7721 u89 89),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4038,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),Z4773,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2133 u97 97),Z6790,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3181,Z7359,Z3181,Z3181⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4214,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1430 32),Z5117,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2352 48),Z6899,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3428,(R Z7469 u118 118),Z3428,Z3428⟩⟩,⟨⟨Z657,Z4394,Z657,Z657⟩,⟨(R u96 Z1600 96),Z5440,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2675,Z7020,Z2675,Z2675⟩,⟨Z3632,Z7588,Z3632,Z3632⟩⟩,⟨⟨Z1015,Z4607,Z1015,Z1015⟩,⟨Z1834,(R Z6395 u82 82),Z1834,Z1834⟩,⟨Z2991,Z7134,Z2991,Z2991⟩,⟨Z3831,Z7751,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4091,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4883,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2203,Z6812,Z2203,Z2203⟩,⟨Z3250,Z7386,Z3250,Z3250⟩⟩,⟨⟨Z519,Z4258,Z519,Z519⟩,⟨Z1478,Z5216,Z1478,Z1478⟩,⟨(R u48 Z2411 48),Z6936,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3463,(R (R Z7496 u82 82) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4454,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u32 Z1639 32),Z5633,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2754,Z7061,Z2754,Z2754⟩,⟨Z3660,Z7616,Z3660,Z3660⟩⟩,⟨⟨(R u21 Z1050 21),Z4666,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1867 u104 104),Z6561,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3032,Z7161,Z3032,Z3032⟩,⟨Z3862,Z7780,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z302,Z4131,Z302,Z302⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4935,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u108 Z2225 108),Z6845,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3325,(R Z7410 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z560 u67 67),Z4306,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1521 32),Z5258,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u117 117),(R Z6957 u82 82),(R (R u113 (R Z2521 u97 97) 113) u117 117),(R (R u113 (R Z2521 u97 97) 113) u117 117)⟩,⟨Z3508,(R Z7528 u82 82),Z3508,Z3508⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4506,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1736 u2 2) u50 50),Z6065,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7081,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,⟨Z3719,(R Z7694 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R u21 Z1102 21),Z4715,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1998 u37 37) u55 55),Z6732,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u108 Z3081 108),Z7305,(R u108 Z3081 108),(R u108 Z3081 108)⟩,⟨Z3883,(R Z7824 u118 118),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41545 ok41545)
