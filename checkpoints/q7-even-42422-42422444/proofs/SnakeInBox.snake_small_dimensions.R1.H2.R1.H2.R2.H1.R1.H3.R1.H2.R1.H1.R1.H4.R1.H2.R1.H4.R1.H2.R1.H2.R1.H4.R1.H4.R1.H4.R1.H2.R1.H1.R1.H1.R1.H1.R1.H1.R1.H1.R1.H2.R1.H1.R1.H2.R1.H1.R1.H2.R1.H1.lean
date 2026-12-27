import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37376 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3539297) (lf 1125984577425653786) (lf 286731)) (node (lf 11068316686594672459788) (lf 963849490866094096) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15906513101) (lf 9372062984415078187066) (lf 15906513101) (lf 15906513101)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43432789794827) (lf 837759150552727568) (lf 909818389697478694) (lf 43432789794827)) (node (lf 134702859460773) (lf 9372026936926361485336) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587159) (lf 1098966829160628236) (lf 48934106587159) (lf 48934106587159)) (node (lf 138005018534075) (lf 137448349712396) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119307280507017) (lf 119857706909726) (lf 909835984299442246) (lf 119307280507017)) (node (lf 1548349) (lf 981877083783626782) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1044919784603189274) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 909809593067159572) (lf 3293449) (lf 3293449))) (node (node (lf 1319065) (lf 1144014371850010678) (lf 1319065) (lf 1319065)) (node (lf 614467) (lf 8855247897879028072492) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 108862456348742) (lf 8255266891) (lf 8255266891)) (node (lf 3522861) (lf 747680004871340054) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11342585993) (lf 3441009) (lf 8560036937906308562980) (lf 11342585993)) (node (lf 26941189316623) (lf 9371864802941729341456) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 9298276023513268551766) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135041812513849524) (lf 127552476479496) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 44531361898509) (lf 774708756306296856) (lf 16778215474) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 1134992876326076444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122060287959190) (lf 1157559254183215118) (lf 122060287959190) (lf 122060287959190)) (node (lf 114852675792886373586534460) (lf 82472901722126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10404224882845128286218) (lf 1080956280485314600) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058205) (lf 981884780365135902) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 1157559255659610148) (lf 14967070935) (lf 14967070935)) (node (lf 3195157) (lf 1062939679260966932) (lf 3195157) (lf 3195157))) (node (node (lf 94569275629730) (lf 1135019264605519907) (lf 94569275629730) (lf 94569275629730)) (node (lf 14027382921) (lf 9371909854331165917228) (lf 14027382921) (lf 14027382921)) (node (lf 13429788193594314408012) (lf 134151224066130) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3473723) (lf 10067296278) (lf 3473723) (lf 3473723)))) (node (node (node (lf 909811796654784651) (lf 3473785) (lf 1044925280483164196) (lf 909811796654784651)) (node (lf 7583703087) (lf 810731499300306968) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 17247944737) (lf 5436465229) (lf 5436465229)) (node (lf 66528305946681) (lf 1125974681821560840) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10335994003) (lf 89620666892316) (lf 16375513170) (lf 10335994003)) (node (lf 3825639449) (lf 8043591149838238384156) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 141300800765972) (lf 16711885013) (lf 16711885013)) (node (lf 17114816703) (lf 747675611388231694) (lf 17114816703) (lf 17114816703))) (node (node (lf 33537051025429) (lf 1144008874291871788) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325111) (lf 981901273039798302) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 13557309514) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277083) (lf 16778215444) (lf 3277083) (lf 3277083))) (node (node (lf 31338833174565) (lf 1080983768276009050) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979623499) (lf 9371909858729212428340) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734827) (lf 78074452492296) (lf 17114734827) (lf 17114734827)) (node (lf 3195211) (lf 1044917584841736214) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112710479126669) (lf 3408255) (lf 11140481062) (lf 112710479126669)) (node (lf 16174686353) (lf 6715425574329711493144) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 1157559253780561928) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 9002704739286475030540) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1252047979033067543) (lf 1134992876326117404) (lf 1098987168514752562) (lf 1252047979033067543)) (node (lf 33539064487963) (lf 9371864809538799108124) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825608357357961242) (lf 141297310908438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 7453376396575170412558) (lf 3260675) (lf 3260675))) (node (node (lf 52228882915343) (lf 954862087988478004) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 9371864816135868874792) (lf 1564857) (lf 1564857)) (node (lf 1990819) (lf 1056886) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1099008059235991572) (lf 3260709) (lf 3260709))) (node (node (lf 128104984289447) (lf 6346364587667236257808) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053955576194228362) (lf 8855355991966666555450) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13577380161132188794928) (lf 7305586267904576503816) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3342675) (lf 747682208457998362) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335435) (lf 3260771) (lf 9224263834251578359834) (lf 1335435)) (node (lf 130304007577765) (lf 6641602564839673528336) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 9372062994310682837068) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104933028083) (lf 91268592222216) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961593105864873598986) (lf 954852740864573456) (lf 91267384623142) (lf 9961593105864873598986)) (node (lf 134152768102564) (lf 756690501989810204) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232641470487) (lf 88520215658510) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372081034555501002938) (lf 8560199054298754662412) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 972878685320454280) (lf 138549404860446) (lf 1098989367538106442) (lf 972878685320454280)) (node (lf 8389107771) (lf 981879282806915102) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 88521021767706) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 82471291109396) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 981886984287633466) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 8855256905078282829868) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1157554859894734918) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 8560036930209727168534) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006739467) (lf 3539313) (lf 9224119724561060380708) (lf 1006739467)) (node (lf 97318524477583) (lf 702645106767003672) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 9372026973210245202010) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528440148023) (lf 137448081276936) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44533509398537) (lf 819744752580083736) (lf 129755660517446) (lf 44533509398537)) (node (lf 855785096552431766) (lf 9371702679952213475356) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 1157562552718147598) (lf 1777753) (lf 1777753)) (node (lf 139104664527037) (lf 675618017350172686) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120407060603027) (lf 810742501865848876) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091037) (lf 954865381221548062) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 17248337958) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 1044926379994693652) (lf 3162391) (lf 3162391))) (node (node (lf 30239724216359) (lf 981897979403911246) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908945) (lf 9372062976718496792620) (lf 1908945) (lf 1908945)) (node (lf 139104127639757) (lf 137449758998610) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408193) (lf 82468875419670) (lf 3408193) (lf 3408193)))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 1125990074983792676) (lf 24740957921293)) (node (lf 3288670225) (lf 981868287690522648) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 141296371138568) (lf 5436448785) (lf 5436448785)) (node (lf 136905641238745) (lf 738667307118788620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 134155988795496) (lf 46732801187861)) (node (lf 8120639513) (lf 8043600157037493141532) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 129753177489428) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 9530130446) (lf 1056893) (lf 1056893))) (node (node (lf 85835946946058649289785356) (lf 918829992434565166) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325175) (lf 1117012562409111582) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 1318994) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 909835981346619412) (lf 3440925) (lf 3440925))) (node (node (lf 26940786647049) (lf 1135039055815114787) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829174300683) (lf 9371864823832450269238) (lf 58829174300683) (lf 58829174300683)) (node (lf 17114685615) (lf 738665108095533064) (lf 17114685615) (lf 17114685615)) (node (lf 3342667) (lf 90170288537626) (lf 3342667) (lf 3342667)))) (node (node (node (lf 918820095555379338) (lf 3539327) (lf 127554489745446) (lf 918820095555379338)) (node (lf 1378133375436873762) (lf 7896026202248525037592) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1744981) (lf 88520081440780) (lf 1744981) (lf 1744981)) (node (lf 67627146502203) (lf 7453232280287582666764) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 118209782161559) (lf 92369915805726) (lf 1126010965704917042) (lf 118209782161559)) (node (lf 67624193450011) (lf 9371900838335818137628) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356763) (lf 1157552657650221078) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326211) (lf 909805195557945358) (lf 3326211) (lf 3326211))) (node (node (lf 52231030431767) (lf 1116991674574110772) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548473) (lf 9371927866530652176424) (lf 1548473) (lf 1548473)) (node (lf 197920146980969) (lf 17249026170) (lf 197920146980969) (lf 197920146980969)) (node (lf 3211559) (lf 84672461881366) (lf 3211559) (lf 3211559))) (node (node (lf 128104984289445) (lf 8043465042451602014224) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162635) (lf 9371873833230728282170) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175177937) (lf 9002686722688942260232) (lf 16175177937) (lf 16175177937)) (node (lf 3424599) (lf 111061009776666) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 22541666230281) (lf 3211625) (lf 9224416956638909235226) (lf 22541666230281)) (node (lf 130304812884109) (lf 9371720687753653223440) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 9371909876321398472788) (lf 43435743043599) (lf 43435743043599)) (node (lf 134706483601589) (lf 8560036922513145774088) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95667176464522) (lf 1080953530431176720) (lf 1098969576463302694) (lf 95667176464522)) (node (lf 31339772796967) (lf 837755296490438684) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907479) (lf 10805690382) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072701) (lf 1062926485793112076) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 810740302842593320) (lf 1098989367672602698) (lf 50029859676187)) (node (lf 4094009373) (lf 819754091852234782) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 11006148641) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 84667898478612) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 1135009371618508858) (lf 1351717) (lf 1351717)) (node (lf 1468220762757849154) (lf 8043618180232095678508) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1941613) (lf 111061479604298) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 9224119716864478986262) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033287691) (lf 3342709) (lf 11006525476) (lf 5033287691)) (node (lf 12819226791) (lf 6862891440528599253016) (lf 12819226791) (lf 12819226791)) (node (lf 122609439694991) (lf 9372063014101892137072) (lf 122609439694991) (lf 122609439694991)) (node (lf 1684412239320891446) (lf 74774709944328) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849055752) (lf 927831143637172248) (lf 13556662346) (lf 82209907429036952849055752)) (node (lf 855785096552431766) (lf 8043555121041219354652) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901717) (lf 270356) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606910140) (lf 9002704740385986658318) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 837755303000948874) (lf 918828892922937388) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4228341791) (lf 1116994970222805022) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 141298385207334) (lf 778329) (lf 778329)) (node (lf 3326231) (lf 409620) (lf 3326231) (lf 3326231))) (node (node (lf 1324087980348203042) (lf 981901277938794580) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1908873) (lf 9371927869829187059758) (lf 1908873) (lf 1908873)) (node (lf 139104396091565) (lf 141302814392424) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 7453376400973216923670) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9887797112474236461066) (lf 3391869) (lf 909817290185850916) (lf 9887797112474236461066)) (node (lf 11879702697) (lf 6715371531134182948888) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 17248092168) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410180968664) (lf 82472767504396) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1243039680132513813) (lf 837755297094647836) (lf 15838658668) (lf 1243039680132513813)) (node (lf 16711622839) (lf 7822257242551085383708) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 17247944724) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105597) (lf 9530425358) (lf 2105597) (lf 2105597))) (node (node (lf 87971467575436) (lf 963865988708352046) (lf 87971467575436) (lf 87971467575436)) (node (lf 516145) (lf 1144046255204073502) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 17248878696) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 111056177938452) (lf 3408159) (lf 3408159))) (node (node (lf 89464347826477860678582308) (lf 1135043456478969976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 99740291179273090748661770) (lf 9150548930943806783542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654084772014) (lf 891787497707831304) (lf 139654084772014) (lf 139654084772014)) (node (lf 3359055) (lf 738675009203240986) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1171471) (lf 89619861585936) (lf 137450094542886) (lf 1171471)) (node (lf 29140480991253) (lf 8043618169236979400728) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995624981) (lf 1157509776025010188) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204713140459) (lf 9395650572) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 963870386017198226) (lf 100066497314846) (lf 1099005860212703282) (lf 963870386017198226)) (node (lf 138001394393243) (lf 9298140883638609985564) (lf 138001394393243) (lf 138001394393243)) (node (lf 137453853434010) (lf 10335035418) (lf 137453853434010) (lf 137453853434010)) (node (lf 3482023) (lf 78073245089806) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 918834390481076278) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 6641611587432091074604) (lf 1515697) (lf 1515697)) (node (lf 16712081641) (lf 17247649842) (lf 16712081641) (lf 16712081641)) (node (lf 3424553) (lf 90170020102166) (lf 3424553) (lf 3424553))) (node (node (lf 8560118009301034123428) (lf 7600761199080276983824) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249052440094493458444) (lf 9371909862027747311674) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16174948529) (lf 7305604282303086018568) (lf 16174948529) (lf 16174948529)) (node (lf 3539291) (lf 134150754304026) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 145138219417609) (lf 3244397) (lf 91270471270436) (lf 145138219417609)) (node (lf 1062952877965025420) (lf 8043618164838932889616) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12322848423588720623630) (lf 9372081013107238862932) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104664330421) (lf 9127215112) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113261375774858) (lf 734172511369134104) (lf 15570108466) (lf 113261375774858)) (node (lf 65424633258023) (lf 963856087935860764) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 88520216166414) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419804) (lf 78070828662798) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 32437673615371) (lf 927833893154439208) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107373) (lf 981883680853491742) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 90170758676516) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 747687700647411732) (lf 3457297) (lf 3457297))) (node (node (lf 1315079681179164706) (lf 981896879892283468) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1777863) (lf 7600977387255553949740) (lf 1777863) (lf 1777863)) (node (lf 68727060930637) (lf 1157562556744679498) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359031) (lf 10067001366) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624254603) (lf 3309943) (lf 11006820388) (lf 13624254603)) (node (lf 1450033) (lf 8043483061248158040088) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 88520216551438) (lf 13893165199) (lf 13893165199)) (node (lf 66528440393817) (lf 9002920909869565952008) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7674638256168252850316) (lf 1080953530968047640) (lf 13556957258) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 8043564128240474112028) (lf 3825655849) (lf 3825655849)) (node (lf 1777879) (lf 17247387668) (lf 1777879) (lf 1777879)) (node (lf 115457138711704186634616894) (lf 738668407570071566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043618171440365453450) (lf 1080958476085461027) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341879) (lf 981896874993221662) (lf 8523341879) (lf 8523341879)) (node (lf 761945) (lf 13288128545) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 15570108436) (lf 3473689) (lf 3473689))) (node (node (lf 100066833784994) (lf 1080981569252753494) (lf 100066833784994) (lf 100066833784994)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 1135039063399415980) (lf 134151224082548) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3227975) (lf 909809593604456470) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112709673787531) (lf 3506557) (lf 1125990074984054820) (lf 112709673787531)) (node (lf 11879686289) (lf 7527046284777389129752) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 88519813513224) (lf 14027432081) (lf 14027432081)) (node (lf 9445854496202495295672) (lf 8707538819708075819020) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47832447000599) (lf 963859940924637212) (lf 16778215542) (lf 47832447000599)) (node (lf 12416524441) (lf 9297996768450533867548) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 10066599958) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195139) (lf 1044913185855258638) (lf 3195139) (lf 3195139))) (node (node (lf 17044242358287) (lf 819754099167117364) (lf 17044242358287) (lf 17044242358287)) (node (lf 466993) (lf 9371765736944066543656) (lf 466993) (lf 466993)) (node (lf 876579) (lf 16375619700) (lf 876579) (lf 876579)) (node (lf 3522847) (lf 127550328815636) (lf 3522847) (lf 3522847))) (node (node (lf 101716168335525) (lf 1144052852273938499) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813212455051) (lf 9298276005921082507318) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 6051207670890045292552) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 7305658335394219212826) (lf 3195219) (lf 3195219)))) (node (node (node (lf 25840603766799) (lf 783705503086960656) (lf 91267384360998) (lf 25840603766799)) (node (lf 64324987297813) (lf 9150548914451132366872) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262711230484) (lf 891801246301208588) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139105067163867) (lf 127552744914956) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 13745439023113) (lf 113254932439070) (lf 137447141720114) (lf 13745439023113)) (node (lf 1126004373065261210) (lf 9372080982320913285148) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869901) (lf 1157536165243994138) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 747680004065902612) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 981884785264377910) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 7600869300864496861228) (lf 2105521) (lf 2105521)) (node (lf 136355549880488) (lf 10805493810) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375405) (lf 8560027923010472411158) (lf 3375405) (lf 3375405))) (node (node (lf 8560118009301034107016) (lf 774698303697960976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323595) (lf 9371927876426256826426) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 9224065665972369047560) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 84667898675226) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548875) (lf 3162467) (lf 8560181047596826542106) (lf 548875)) (node (lf 11068532865974057410572) (lf 981863889644011536) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027432077) (lf 9372080998813587701818) (lf 14027432077) (lf 14027432077)) (node (lf 1675407239156768820) (lf 738665111182671880) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 43433863536651) (lf 918823943845543952) (lf 909818392113397798) (lf 43433863536651)) (node (lf 103366442524836) (lf 9298275989428408090648) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426915254295) (lf 1157559254048997388) (lf 65426915254295) (lf 65426915254295)) (node (lf 138004481663163) (lf 909804095509250060) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 972865490711134344) (lf 119852807774238) (lf 9224281872839343685702) (lf 972865490711134344)) (node (lf 4094124085) (lf 810742494416699422) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 1157552657918656538) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 82468875190292) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 927843788759089210) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 9150395803058917769260) (lf 680003) (lf 680003)) (node (lf 1630370142566047818) (lf 141300532396102) (lf 1630370142566047818) (lf 1630370142566047818)) (node (lf 3359023) (lf 7305658333195195957270) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11342651529) (lf 3457393) (lf 8707610890496253411364) (lf 11342651529)) (node (lf 34637770711055) (lf 9372026932528314974224) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448519) (lf 9372062999808240975958) (lf 14027448519) (lf 14027448519)) (node (lf 1135043461982617780) (lf 129751499767816) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 26939175854089) (lf 774702703288090648) (lf 111063962566726) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 1144000075715035164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118761685827734) (lf 88520216461326) (lf 118761685827734) (lf 118761685827734)) (node (lf 139105067245805) (lf 675618014934253582) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10404368998033204142090) (lf 1116985077504344104) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091061) (lf 1144014369366392862) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 90170758971428) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 90167872618516) (lf 3277077) (lf 3277077))) (node (node (lf 98967322140834) (lf 1135019267223158860) (lf 98967322140834) (lf 98967322140834)) (node (lf 15638143175) (lf 9298140892434703007788) (lf 15638143175) (lf 15638143175)) (node (lf 13429788191944845393964) (lf 141303619682386) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3506491) (lf 137449020801046) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155085) (lf 3506553) (lf 1062939679261081636) (lf 1155085)) (node (lf 3288703017) (lf 837753097467183128) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 137449759055994) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445950812216) (lf 6051171644292049518604) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 85766403506204) (lf 966738) (lf 29139004497941)) (node (lf 8120639541) (lf 9371756723147742019612) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 10805198868) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 9529868302) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 51129237069845) (lf 810743601377476654) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 1144030862041055262) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 13557047370) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 127550328553492) (lf 3293467) (lf 3293467))) (node (node (lf 22542605918217) (lf 1135026961187029027) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829040082955) (lf 9372026952319524274228) (lf 58829040082955) (lf 58829040082955)) (node (lf 17114734799) (lf 7305550239107557474312) (lf 17114734799) (lf 17114734799)) (node (lf 3244363) (lf 1062931983351250966) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112711552868493) (lf 3441023) (lf 108862791794726) (lf 112711552868493)) (node (lf 32439284441139) (lf 7896017195049270280216) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522263958689046594) (lf 88519813808136) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727731871803) (lf 90169349013516) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047979033116695) (lf 1134996726765027356) (lf 108859570569266) (lf 1252047979033116695)) (node (lf 67624059232307) (lf 8043708243428550230044) (lf 67624059232307) (lf 67624059232307)) (node (lf 104576584825608357357895706) (lf 1157533965952270358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 891790797048430606) (lf 3285391) (lf 3285391))) (node (node (lf 52231030431771) (lf 963869287243235380) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 9371900844932887904296) (lf 1564849) (lf 1564849)) (node (lf 16242262178) (lf 2105462) (lf 16242262178) (lf 16242262178)) (node (lf 3309861) (lf 134148338384916) (lf 3309861) (lf 3309861))) (node (node (lf 101716168335497) (lf 7526956208386795044880) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173263995018) (lf 9298077849736501100602) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13577380161131920359472) (lf 7453160220494521352200) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3391829) (lf 9224119719063502241818) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 1062934181703204890) (lf 1335443)) (node (lf 103915460010125) (lf 7600833256674315042832) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9372081008709192351820) (lf 1695823) (lf 1695823)) (node (lf 136905641320629) (lf 747672308289945608) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113809185431691) (lf 963859940119330832) (lf 1125991174495682598) (lf 113809185431691)) (node (lf 134153036538020) (lf 774704900767727644) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426781003847) (lf 141296773791758) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372081034554964132026) (lf 9002920912068589207564) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1269787) (lf 139648916504606) (lf 111058593923146) (lf 1269787)) (node (lf 4094074925) (lf 1144008871808172062) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 141297579900954) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 747682203089190932) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 981886979388497978) (lf 417827) (lf 417827)) (node (lf 1468220762757849154) (lf 9371765739143089799212) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2056427) (lf 1098987171535028294) (lf 2056427) (lf 2056427)) (node (lf 3162419) (lf 8707610882799672016918) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1812045835) (lf 3178869) (lf 11006263332) (lf 1812045835)) (node (lf 11879702695) (lf 6198808653873847435288) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 9298276025712291807322) (lf 13893198023) (lf 13893198023)) (node (lf 69826975031351) (lf 909801896485994504) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82208726765350394861289480) (lf 819738699561877528) (lf 134153707094086) (lf 82208726765350394861289480)) (node (lf 104465954168998) (lf 6641602571436743295004) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973401685) (lf 141297310679060) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606975724) (lf 84671925010446) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 102814874558603) (lf 819749701120606252) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564735) (lf 963872580610506782) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 141298384650278) (lf 17114587343) (lf 17114587343)) (node (lf 3211543) (lf 1098969576328445972) (lf 3211543) (lf 3211543))) (node (node (lf 10846928735012546469922) (lf 1080977171206242382) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1712265) (lf 9372080991117006307372) (lf 1712265) (lf 1712265)) (node (lf 139104127639725) (lf 141304022384722) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440961) (lf 1044917583901769750) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42333143965709) (lf 3244411) (lf 7453376408669798318116) (lf 42333143965709)) (node (lf 7583703081) (lf 1143997876691779608) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 1157509775756574728) (lf 7583965201) (lf 7583965201)) (node (lf 136905641238713) (lf 9395404812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243022086335823893) (lf 810737553593761820) (lf 15570223208) (lf 1243022086335823893)) (node (lf 12416639157) (lf 9371765730346996776988) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 141303082745876) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 127552879132686) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280084) (lf 927837185984806947) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 1135026961187029022) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 2105426) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 108857154650132) (lf 3473693) (lf 3473693))) (node (node (lf 57727112224777) (lf 1135039058432458864) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979607051) (lf 7896134305132256542774) (lf 58829979607051) (lf 58829979607051)) (node (lf 15772278959) (lf 747672307484491784) (lf 15772278959) (lf 15772278959)) (node (lf 3391821) (lf 738675004639838234) (lf 3391821) (lf 3391821)))) (node (node (node (lf 918828891648401546) (lf 734170311808974864) (lf 129753513033766) (lf 918828891648401546)) (node (lf 1482805) (lf 9150404799263056248856) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 76974471151628) (lf 64327403610195) (lf 64327403610195)) (node (lf 13946306041455445884986) (lf 747674509460684812) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 118209782145171) (lf 95660598911006) (lf 129749620506674) (lf 118209782145171)) (node (lf 67623924949019) (lf 9371909845535072895004) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407790235) (lf 1157554856673509398) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 8560199055398266290190) (lf 3350935) (lf 3350935))) (node (node (lf 86440483642843358226989070) (lf 1135006073083625524) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548465) (lf 9372026945722454507560) (lf 1548465) (lf 1548465)) (node (lf 1621361844068098088) (lf 108862456250418) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260711) (lf 693636809342795798) (lf 3260711) (lf 3260711))) (node (node (lf 128104447385737) (lf 9371630615761105649680) (lf 128104447385737) (lf 128104447385737)) (node (lf 59929625469003) (lf 8043735281518988918842) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177905) (lf 675614718815289352) (lf 16175177905) (lf 16175177905)) (node (lf 3359067) (lf 10335436826) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1188972293469110281) (lf 3309929) (lf 9003074042152501477402) (lf 1188972293469110281)) (node (lf 846773498580074636) (lf 7600878292670588829712) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534031) (lf 9371927890719907987540) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104933028053) (lf 9002758780282980319240) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113259362508938) (lf 1134986279256350736) (lf 13288128562) (lf 113259362508938)) (node (lf 34638307680295) (lf 918820090991067164) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 17248141326) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084845) (lf 9529622542) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437539397643) (lf 819747502097350696) (lf 1126027458379694184) (lf 32437539397643)) (node (lf 8389107757) (lf 837768490630152222) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 11007172644) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 1044919782924828692) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 1144016570873266234) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430101703) (lf 8855274919476792344620) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930667) (lf 1044946175029739594) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 10066739222) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033385995) (lf 3211639) (lf 127554355527716) (lf 5033385995)) (node (lf 11745419407) (lf 7526974227183351070744) (lf 11745419407) (lf 11745419407)) (node (lf 13893197967) (lf 9372081028500401651824) (lf 13893197967) (lf 13893197967)) (node (lf 1684415537855774774) (lf 7453376393276635529224) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 79724190736521) (lf 954852741401444376) (lf 127556905664586) (lf 79724190736521)) (node (lf 104465886920854) (lf 9297933718055750565916) (lf 104465886920854) (lf 104465886920854)) (node (lf 5973385241) (lf 1318932) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204256956) (lf 693632415859687438) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 981870491076804746) (lf 954857689941966892) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8523341883) (lf 1135009369000722462) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 409633) (lf 778321) (lf 778321)) (node (lf 3375385) (lf 13288128532) (lf 3375385) (lf 3375385))) (node (node (lf 100617059377319) (lf 1117009266760155220) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077577) (lf 9372026949020989390894) (lf 15638077577) (lf 15638077577)) (node (lf 132507057627309) (lf 141303082827884) (lf 132507057627309) (lf 132507057627309)) (node (lf 3547567) (lf 8560181045397803286550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797121270329483274) (lf 3416479) (lf 8707773020082839044132) (lf 9887797121270329483274)) (node (lf 11879702673) (lf 7895963151853741735960) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 88519813251080) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410180968632) (lf 675616913275142156) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237015) (lf 918823944650850332) (lf 137454792163436) (lf 1237015)) (node (lf 12416622761) (lf 8043618171436002656284) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 137449758998548) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105593) (lf 137448483930126) (lf 2105593) (lf 2105593))) (node (node (lf 103364831715482) (lf 981880387217866798) (lf 103364831715482) (lf 103364831715482)) (node (lf 1056831) (lf 1144052852273938462) (lf 1056831) (lf 1056831)) (node (lf 1712289) (lf 15839010924) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 1044946171204288532) (lf 3440927) (lf 3440927))) (node (node (lf 89464347826477860678582280) (lf 1144050655733727352) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99740291233316286277107722) (lf 9371909859828724056118) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957100495022) (lf 1044909887320129544) (lf 131957100495022) (lf 131957100495022)) (node (lf 3408207) (lf 9224110711864247484442) (lf 3408207) (lf 3408207)))) (node (node (node (lf 17043571204107) (lf 756694357259911184) (lf 891803990382493734) (lf 17043571204107)) (node (lf 64324987412517) (lf 7896125281440327368728) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 9395511308) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140443) (lf 108861046964236) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117659959230615) (lf 102265520603166) (lf 127551268519986) (lf 117659959230615)) (node (lf 138001528610971) (lf 9371927859933582409756) (lf 138001528610971) (lf 138001528610971)) (node (lf 1126021967331803290) (lf 10805788698) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3514795) (lf 1044913186795225102) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 927841589735833654) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 6715425585324827770924) (lf 1515681) (lf 1515681)) (node (lf 136905372803241) (lf 141302814277682) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457321) (lf 738672805616582678) (lf 3457321) (lf 3457321))) (node (node (lf 8560081976655523119240) (lf 7895909104260166680592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947084) (lf 8855419042361449857082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9445818463007429755056) (lf 8559982879317617229832) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3318163) (lf 10335731738) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1188972293469110281) (lf 3285391) (lf 747687701452734500) (lf 1188972293469110281)) (node (lf 1062952877763625100) (lf 9371783738148436525072) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588720590862) (lf 9298140915524447191126) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135043461982863572) (lf 108860778528776) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1187857) (lf 83565232767000) (lf 15838576690) (lf 1187857)) (node (lf 65424633258007) (lf 981870486713778204) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 141296774299662) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658419772) (lf 1044913185855012878) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50029859659787) (lf 954855490918711336) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107357) (lf 837769590141796382) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 1044925284308811812) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 11006148628) (lf 3490065) (lf 3490065))) (node (node (lf 1315079681447600162) (lf 1080976068271767587) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1908935) (lf 8043699245025388494892) (lf 1908935) (lf 1908935)) (node (lf 68727060930605) (lf 141302814277714) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 127553416003606) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10403045515) (lf 3408249) (lf 137449960325156) (lf 10403045515)) (node (lf 3288719405) (lf 9371648634557661675544) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 141302814277665) (lf 14966972559) (lf 14966972559)) (node (lf 66528440393785) (lf 909801899438981128) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7674638256168252850312) (lf 1116982327987077144) (lf 137452510462026) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 9371729701549977747484) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 108862456250388) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893577273406) (lf 8560027918612425900046) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 981886983751221386) (lf 1080958479508570156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228243487) (lf 1144026463994478622) (lf 4228243487) (lf 4228243487)) (node (lf 761937) (lf 13288874054) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 15838576660) (lf 3490073) (lf 3490073))) (node (node (lf 100067236438178) (lf 1117010366271782998) (lf 100067236438178) (lf 100067236438178)) (node (lf 50033081294923) (lf 7822257255745224917044) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080994218401956012) (lf 76974940848136) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3260743) (lf 909809596020375574) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112710479093899) (lf 3539325) (lf 8707908128071660404772) (lf 112710479093899)) (node (lf 16174686381) (lf 7822194189957278826520) (lf 16174686381) (lf 16174686381)) (node (lf 1974481) (lf 1157552656710696968) (lf 1974481) (lf 1974481)) (node (lf 2056315) (lf 9002686724887965515788) (lf 2056315) (lf 2056315))) (node (node (lf 47832447049751) (lf 981874339434151964) (lf 909835981346619442) (lf 47832447049751)) (node (lf 16711622825) (lf 9371783744745506291740) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 10805755926) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 1098956382189010958) (lf 3219847) (lf 3219847))) (node (node (lf 34636696870935) (lf 837768497676632116) (lf 34636696870935) (lf 34636696870935)) (node (lf 1056825) (lf 8043618178033072422952) (lf 1056825) (lf 1056825)) (node (lf 194620672196642) (lf 17248977012) (lf 194620672196642) (lf 194620672196642)) (node (lf 3178789) (lf 1062977062656868372) (lf 3178789) (lf 3178789))) (node (node (lf 92919941079177) (lf 5756068777307456864272) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206375243915) (lf 9372062982216054931510) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722695761) (lf 6124994647185017716744) (lf 62129722695761) (lf 62129722695761)) (node (lf 3227987) (lf 7453232287984164061210) (lf 3227987) (lf 3227987)))) (node (node (node (lf 43432789811215) (lf 783715955024183312) (lf 7453376409769309945894) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 9371909843336049639448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449557) (lf 909815644810723340) (lf 16443449557) (lf 16443449557)) (node (lf 139105067032763) (lf 129751768203276) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210772) (lf 113260637044766) (lf 909835981883523142) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 819747494782369822) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369947) (lf 88521021472794) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 10066509844) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 1080963977066709046) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 7822230229749414133804) (lf 2105505) (lf 2105505)) (node (lf 1925227) (lf 17247944754) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 8707601875600417259542) (lf 3391789) (lf 3391789))) (node (node (lf 1417261) (lf 819734300642754576) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 9298239979323086733370) (lf 15906480331) (lf 15906480331)) (node (lf 68727597867093) (lf 6125057697579801018376) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473761) (lf 1044919782925025306) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 141841429446666) (lf 3195235) (lf 9002902905366661087258) (lf 141841429446666)) (node (lf 90673421238059478307602444) (lf 1143993478645268496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 9298140910026889052236) (lf 130306155323533) (lf 130306155323533)) (node (lf 1675405039931916340) (lf 9002749773083725561864) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 43433863667727) (lf 927820693310300176) (lf 9224281855247157641254) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 9372062965723380514840) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470535) (lf 88520082243596) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372081034555501134042) (lf 1062926485121548300) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 972878685320454294) (lf 131952334995486) (lf 1098987168649347142) (lf 972878685320454294)) (node (lf 4094124077) (lf 837764092583575582) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 1157554856941944858) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 1062931982679457812) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 954865386523361338) (lf 1335331) (lf 1335331)) (node (lf 1745101) (lf 9297969755648862617644) (lf 1745101) (lf 1745101)) (node (lf 1941739) (lf 1157552660871446598) (lf 1941739) (lf 1941739)) (node (lf 3408175) (lf 7453232285785140805654) (lf 3408175) (lf 3408175)))) (node (node (node (lf 92369178460297) (lf 3482023) (lf 9002758795676143108132) (lf 92369178460297)) (node (lf 1360121175547961358) (lf 9372062961325334003728) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 114912858267791) (lf 9372081014206750490710) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511255) (lf 134149546344456) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26939175837705) (lf 783715955561054232) (lf 13288226886) (lf 26939175837705)) (node (lf 101717107859607) (lf 6862945485923151052828) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878962077846) (lf 141296774594574) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105067245757) (lf 8559964868217642598414) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10404369013426366930954) (lf 1134999476013858856) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 918836583665713182) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 11140382753) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 11140382740) (lf 3293461) (lf 3293461))) (node (node (lf 98967590576290) (lf 1144026466477916236) (lf 98967590576290) (lf 98967590576290)) (node (lf 14564253833) (lf 9371927868729675431980) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091627) (lf 10805493842) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 891795194289471510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 15944059559947) (lf 3539321) (lf 1098968476816916516) (lf 15944059559947)) (node (lf 3288702993) (lf 927825091356770328) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 1157502079175065608) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445145505848) (lf 78074720927756) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190542357) (lf 756694358065217564) (lf 16778215506) (lf 46731190542357)) (node (lf 3825541145) (lf 6863008536317934354460) (lf 3825541145) (lf 3825541145)) (node (lf 2040025) (lf 17247649812) (lf 2040025) (lf 2040025)) (node (lf 2105473) (lf 108861181181966) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025421) (lf 819750800632234030) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 1117010363385823262) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 17248632906) (lf 1827025) (lf 1827025)) (node (lf 3375389) (lf 129749620244500) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241189) (lf 1135026963804553306) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979639883) (lf 9372080995515052818484) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114734767) (lf 8559928836122088685576) (lf 17114734767) (lf 17114734767)) (node (lf 3260747) (lf 1098960780370280470) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112711552966797) (lf 3473791) (lf 111061815083046) (lf 112711552966797)) (node (lf 1378131176279400482) (lf 8043591147639215128600) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1522266157712302146) (lf 1125988426656464904) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827243630651) (lf 8707601870102859120652) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 100615582834835) (lf 1144000075715076124) (lf 111056177938482) (lf 100615582834835)) (node (lf 34638576115739) (lf 8043735265026314502172) (lf 34638576115739) (lf 34638576115739)) (node (lf 138003676356811) (lf 909815645481811990) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293443) (lf 8560181040999756775438) (lf 3293443) (lf 3293443))) (node (node (lf 34636696838159) (lf 981883685752750132) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564833) (lf 9371909852132142661672) (lf 1564833) (lf 1564833)) (node (lf 1908841) (lf 16778535034) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 137447141720084) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160359) (lf 7600743184681767469072) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173398212746) (lf 9371864826031473524794) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 111225898279994892218925104) (lf 8559964864919107715080) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3424597) (lf 10335174682) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 10872832138) (lf 3342691) (lf 1125984577425915930) (lf 10872832138)) (node (lf 130304812884133) (lf 7895981161854204739600) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523139655) (lf 9372026966613175435342) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576213) (lf 7305658325498614562824) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113811198713999) (lf 981874338628845584) (lf 1044926380934758438) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 783712100156686364) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 1157509776159227918) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 909804098462236684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 17044376608779) (lf 774711505823563816) (lf 1044946172144058442) (lf 17044376608779)) (node (lf 4094074909) (lf 837765192095219742) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 1157562553523453978) (lf 6376087639) (lf 6376087639)) (node (lf 3326221) (lf 10334978068) (lf 3326221) (lf 3326221))) (node (node (lf 1351843) (lf 1080966176089964602) (lf 1351843) (lf 1351843)) (node (lf 179225630400578) (lf 7527109346167288709164) (lf 179225630400578) (lf 179225630400578)) (node (lf 1925323) (lf 108862456643654) (lf 1925323) (lf 1925323)) (node (lf 3195187) (lf 9002758787979561713686) (lf 3195187) (lf 3195187)))) (node (node (node (lf 5033271307) (lf 3277173) (lf 108862657576996) (lf 5033271307)) (node (lf 11879702671) (lf 6346382606463792283672) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 9372063002007264231514) (lf 113813078204559) (lf 113813078204559)) (node (lf 1684415537923154006) (lf 1044909887320375304) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 82209907429036952849072140) (lf 837759151089598488) (lf 13288521798) (lf 82209907429036952849072140)) (node (lf 104465954168982) (lf 6862963500321660567580) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901719) (lf 141298250317844) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345131196) (lf 7305604285601620901902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120407060603019) (lf 837764099630121004) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341815) (lf 981886979388424222) (lf 4228341815) (lf 4228341815)) (node (lf 1144036915530088654) (lf 1044926383820439590) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277079) (lf 91267384262676) (lf 3277079) (lf 3277079))) (node (node (lf 1324083581899038754) (lf 1144027565989544014) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1908953) (lf 8043618181331607306286) (lf 1908953) (lf 1908953)) (node (lf 130307900154029) (lf 1157554862176436328) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473729) (lf 1062931982679687190) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217707533) (lf 3277179) (lf 8560181053094384680996) (lf 42334217707533)) (node (lf 7583703057) (lf 6346436649659320827928) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 9127075848) (lf 14027448525) (lf 14027448525)) (node (lf 136905641107641) (lf 909804095509004300) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1243039678521868309) (lf 819744752848519196) (lf 137454523727976) (lf 1243039678521868309)) (node (lf 12416639145) (lf 7527109337371195686940) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 141303619682324) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056881) (lf 129751902421006) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280076) (lf 927837191689322542) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516157) (lf 1144034160575987742) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 15570108449) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 1044943972181000212) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128457) (lf 1144046255204073507) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385855918146) (lf 9371873831031705026614) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17114456239) (lf 9126969352) (lf 17114456239) (lf 17114456239)) (node (lf 3457357) (lf 7453223280784909303834) (lf 3457357) (lf 3457357)))) (node (node (node (lf 918828892453707914) (lf 684626312694005776) (lf 134151559610406) (lf 918828892453707914)) (node (lf 31339638579237) (lf 9371765728147973521432) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 141296639574028) (lf 48933972369429) (lf 48933972369429)) (node (lf 13946297033705294348346) (lf 8707610877302113878028) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 100065759912082) (lf 95668450738206) (lf 7919517746) (lf 100065759912082)) (node (lf 11585104751533025091634) (lf 8855419025868775440412) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 137453853434058) (lf 88520753332246) (lf 137453853434058) (lf 137453853434058)) (node (lf 3416479) (lf 9002920913168100835342) (lf 3416479) (lf 3416479))) (node (node (lf 86441664234464075638292494) (lf 1144013272338382900) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 9372062974519473537064) (lf 1548449) (lf 1548449)) (node (lf 197919610052648) (lf 141300532297778) (lf 197919610052648) (lf 197919610052648)) (node (lf 3309863) (lf 693636813906198550) (lf 3309863) (lf 3309863))) (node (node (lf 128105521160329) (lf 702640708720492560) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132458688525) (lf 8043744288718243676218) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175145169) (lf 84671522357256) (lf 16175145169) (lf 16175145169)) (node (lf 3391835) (lf 127553684439066) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 145137145610249) (lf 3342697) (lf 9224470999834437779482) (lf 145137145610249)) (node (lf 1062952877965025444) (lf 7896026197850478526480) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12322848423588720623686) (lf 9372026969911710318676) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104933028021) (lf 747672312853348360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837190414786698) (lf 1134996725959720976) (lf 13556596786) (lf 927837190414786698)) (node (lf 65425170161715) (lf 927827290380025884) (lf 65425170161715) (lf 65425170161715)) (node (lf 103367511432038939215151126) (lf 891801246435426318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 78068681179150) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50029725442059) (lf 837761900606865448) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107741) (lf 954862082686615582) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 11006910500) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 84670314397716) (lf 3408145) (lf 3408145))) (node (node (lf 10773132750418941878306) (lf 927853684363739212) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14362984647) (lf 9297996777246626889772) (lf 14362984647) (lf 14362984647)) (node (lf 62129722712109) (lf 1098989370558283850) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391797) (lf 108861718052886) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 129753378816036) (lf 9597722763)) (node (lf 12819226767) (lf 7600761203478323494936) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 9372081032898448162936) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 9002902895471056437256) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059465) (lf 963859940656201752) (lf 129755928952906) (lf 114908697059465)) (node (lf 1515577) (lf 9371720694350722990108) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 2105364) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 6125057700878335901710) (lf 2089087) (lf 2089087))) (node (node (lf 981886983818403986) (lf 963864889196724268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228309039) (lf 1144016568389681182) (lf 4228309039) (lf 4228309039)) (node (lf 1056863) (lf 1318962) (lf 1056863) (lf 1056863)) (node (lf 3408153) (lf 13556596756) (lf 3408153) (lf 3408153))) (node (node (lf 819750800968704162) (lf 1135023665269669972) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 15638143113) (lf 9372080992216517935150) (lf 15638143113) (lf 15638143113)) (node (lf 139104127393965) (lf 1126029660020228204) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162439) (lf 8707754997987748134934) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9887797121271134789642) (lf 3441021) (lf 9224281854147646013476) (lf 9887797121271134789642)) (node (lf 16174686383) (lf 9371702677753190219800) (lf 16174686383) (lf 16174686383)) (node (lf 1712333) (lf 1157533965012746248) (lf 1712333) (lf 1712333)) (node (lf 1153058410180837560) (lf 7305586270103599759372) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 30238650343447) (lf 927831143905607708) (lf 16375529588) (lf 30238650343447)) (node (lf 12416622745) (lf 8855274910680699322396) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 141304022384660) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105585) (lf 891790796242960398) (lf 2105585) (lf 2105585))) (node (node (lf 846764701413228684) (lf 1135002774548742190) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 499769) (lf 6641602578033813061672) (lf 499769) (lf 499769)) (node (lf 1153043564894748832) (lf 17248911468) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3473695) (lf 1062960569982205972) (lf 3473695) (lf 3473695))) (node (node (lf 89464347826477860678565896) (lf 1144052852273938467) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654084542638) (lf 1098953083653881864) (lf 139654084542638) (lf 139654084542638)) (node (lf 3457359) (lf 91269800181786) (lf 3457359) (lf 3457359)))) (node (node (node (lf 25839664226315) (lf 774698303698001936) (lf 91264968441894) (lf 25839664226315)) (node (lf 64324987412501) (lf 9371864807339775852568) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544200349672429731860) (lf 10805673996) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204713140411) (lf 111060070252556) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117659959222418) (lf 102259078152222) (lf 1099008059235991602) (lf 117659959222418)) (node (lf 104466222637210) (lf 9372026939125384740892) (lf 104466222637210) (lf 104466222637210)) (node (lf 137453651968154) (lf 17248239642) (lf 137453651968154) (lf 137453651968154)) (node (lf 3547567) (lf 1098956382323769358) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 954863187500105782) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 6862999537914772619308) (lf 2105529) (lf 2105529)) (node (lf 16175145129) (lf 141303082745906) (lf 16175145129) (lf 16175145129)) (node (lf 3506473) (lf 7305649325995941199894) (lf 3506473) (lf 3506473))) (node (node (lf 8560118005452542083208) (lf 8043483056850111528976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285802504204) (lf 9150566947541339553850) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16846332147) (lf 9002704737087451774984) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 137449289236506) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 92919001391241) (lf 3375473) (lf 7305658340891777351716) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 7600977371862391160848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300615) (lf 9371927891819419615318) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982863540) (lf 111059801817096) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9346855575561) (lf 89620398456856) (lf 16375513138) (lf 9346855575561)) (node (lf 65425170161687) (lf 1080949679992324124) (lf 65425170161687) (lf 65425170161687)) (node (lf 122060287959238) (lf 1062938032275816462) (lf 122060287959238) (lf 122060287959238)) (node (lf 114852675792889672658288700) (lf 1098956382188765198) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738740763) (lf 963862690173468712) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 927841584031383582) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 1157554857613033508) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 891802890870751252) (lf 3522833) (lf 3522833))) (node (node (lf 99517413531813) (lf 1080976071694614604) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630345) (lf 9371864818334892130348) (lf 1630345) (lf 1630345)) (node (lf 62129722466349) (lf 129753177489490) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359035) (lf 129752439291926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 909817289648783396) (lf 13624270987)) (node (lf 3288719401) (lf 756688302966554648) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 141303082745889) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440295513) (lf 1044909888260341768) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7674638256168252833928) (lf 1134996726496591896) (lf 15570108498) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 6862999529118679597084) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 141300532297748) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893308837950) (lf 91268994875406) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1286173) (lf 1135001672419213347) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 963883575726948382) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 17248600134) (lf 1056857) (lf 1056857)) (node (lf 3522841) (lf 16375513108) (lf 3522841) (lf 3522841))) (node (node (lf 1384489) (lf 1135024764781297750) (lf 1384489) (lf 1384489)) (node (lf 58829174317131) (lf 8043618184630142189620) (lf 58829174317131) (lf 58829174317131)) (node (lf 1135037413930401964) (lf 8707493781512778776584) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293511) (lf 1062931982679949334) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112711552835723) (lf 3359103) (lf 9003074047650059616292) (lf 112711552835723)) (node (lf 11879653521) (lf 8855211858086892765208) (lf 11879653521) (lf 11879653521)) (node (lf 1712273) (lf 1157554855733985288) (lf 1712273) (lf 1712273)) (node (lf 69827377979499) (lf 84671790792716) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1252030385236410391) (lf 981870486714081308) (lf 108857154650162) (lf 1252030385236410391)) (node (lf 16711622809) (lf 7600977378459460927516) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 10067386390) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227907) (lf 78073244827662) (lf 3227907) (lf 3227907))) (node (node (lf 52228882915351) (lf 918833290969448500) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 9297996775047603634216) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990891) (lf 966689) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1099005860212703252) (lf 3195173) (lf 3195173))) (node (node (lf 128104447402149) (lf 684626310210977808) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173398221003) (lf 9372080996614564446262) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129722695729) (lf 82472499068936) (lf 62129722695729) (lf 62129722695729)) (node (lf 3277139) (lf 747682206042079258) (lf 3277139) (lf 3277139)))) (node (node (node (lf 43433863553039) (lf 810737552788455440) (lf 891803991187963942) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 9371927857734559154200) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16376332501) (lf 141296640081932) (lf 16376332501) (lf 16376332501)) (node (lf 140204578857179) (lf 134149814779916) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 84628054252200188107210760) (lf 116559171977246) (lf 8560199086184591867974) (lf 84628054252200188107210760)) (node (lf 137451571470490) (lf 837761893560287262) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241869853) (lf 141297579606042) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 82466727706644) (lf 3227913) (lf 3227913))) (node (node (lf 270353) (lf 1116992774085738550) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 7896017206044386557996) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255283307) (lf 909835987185123398) (lf 8255283307) (lf 8255283307)) (node (lf 3457325) (lf 738672810179985430) (lf 3457325) (lf 3457325))) (node (node (lf 33538124849165) (lf 837748699420672016) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980237) (lf 9372026955618059157562) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 90169080578056) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490145) (lf 1098962979258777626) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 1204363) (lf 3228003) (lf 891797396534116378) (lf 1204363)) (node (lf 97318390243469) (lf 9371702673355143708688) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 9372026965513663807564) (lf 15906480269) (lf 15906480269)) (node (lf 1675407238955171892) (lf 738665113598590984) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9961593105863934074890) (lf 927831143100301328) (lf 1044926379995054118) (lf 9961593105863934074890)) (node (lf 134153036562613) (lf 9372080980121890029592) (lf 134153036562613) (lf 134153036562613)) (node (lf 65427317907539) (lf 1157562552583929868) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372081034555501134010) (lf 909804096046317580) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7969822190145161576584) (lf 136350381572126) (lf 1044946171204354122) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 918828887084204062) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 1157559254988521498) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 1098960780235292692) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 963872585778118714) (lf 303139) (lf 303139)) (node (lf 1736908) (lf 9371756731943835041836) (lf 1736908) (lf 1736908)) (node (lf 16846266603) (lf 1062958374515998790) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 747680007018823702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1138699) (lf 3506545) (lf 747687706016137252) (lf 1138699)) (node (lf 11142112670088899641358) (lf 9372080975723843518480) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448463) (lf 9298239996915272777818) (lf 14027448463) (lf 14027448463)) (node (lf 69827109511223) (lf 9127772168) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361882121) (lf 810737553325326360) (lf 127556637229126) (lf 44531361882121)) (node (lf 105015642742935) (lf 8043537106642709839900) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060220711062) (lf 1125988427059118094) (lf 122060220711062) (lf 122060220711062)) (node (lf 139105067180221) (lf 8707538820807587446798) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 102814874558611) (lf 1144006675268616232) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091053) (lf 927843783054671902) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 11141390374) (lf 14967038159) (lf 14967038159)) (node (lf 3326229) (lf 91264968343572) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 963883580894396494) (lf 1368103) (lf 1368103)) (node (lf 15637995657) (lf 9372026947921477763116) (lf 15637995657) (lf 15637995657)) (node (lf 132507057873101) (lf 17247944786) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375425) (lf 909809593067388950) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42332338626571) (lf 3187075) (lf 90167872733220) (lf 42332338626571)) (node (lf 7583703085) (lf 954846689523646488) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 725157614459142152) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955257345633878072) (lf 693631310173995020) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801155093) (lf 774708756574732316) (lf 129757942218856) (lf 46732801155093)) (node (lf 8120639529) (lf 7896026204447548293148) (lf 8120639529) (lf 8120639529)) (node (lf 1777817) (lf 141302814277652) (lf 1777817) (lf 1777817)) (node (lf 1056895) (lf 111060204470286) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069837) (lf 837765199141748782) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819292335) (lf 1080983764853276702) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 671777) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 134148203626516) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 1144034163059310682) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081278475) (lf 8043618185729653817398) (lf 50033081278475) (lf 50033081278475)) (node (lf 16174932143) (lf 639585921796259848) (lf 16174932143) (lf 16174932143)) (node (lf 3293515) (lf 1125982378402955286) (lf 3293515) (lf 3293515)))) (node (node (node (lf 774704907479523466) (lf 3506559) (lf 11140743206) (lf 774704907479523466)) (node (lf 1378133375302656034) (lf 7600878297068635340824) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1522266157846519874) (lf 725157614727577612) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827243499579) (lf 91268860657676) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118207768879251) (lf 1144003926019784732) (lf 111058593857586) (lf 118207768879251)) (node (lf 67624193450035) (lf 8855392004271011168284) (lf 67624193450035) (lf 67624193450035)) (node (lf 122610245001371) (lf 141297311170582) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 891790799464349710) (lf 3318163) (lf 3318163))) (node (node (lf 52228882882575) (lf 1080962877555081268) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105535) (lf 9298140890235679752232) (lf 2105535) (lf 2105535)) (node (lf 66528037642281) (lf 16778272890) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 6125012669280108625942) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402121) (lf 7895891089861657165840) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 8043708259921224646714) (lf 1679437) (lf 1679437)) (node (lf 16175177961) (lf 8707538817509052563464) (lf 16175177961) (lf 16175177961)) (node (lf 3539285) (lf 108861986488346) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1122313) (lf 3178857) (lf 1044919783864991770) (lf 1122313)) (node (lf 130303739076749) (lf 9297933711458680799248) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534087) (lf 9372081009808703979598) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104664576181) (lf 747672310437429256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113811198697611) (lf 1080943082922598416) (lf 9224416963235979001894) (lf 113811198697611)) (node (lf 1499191) (lf 810733698323562524) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 1157516373229092878) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372076526007534436538) (lf 1044912087283597324) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 32437673631771) (lf 783718705078321192) (lf 9003074068540780544074) (lf 32437673631771)) (node (lf 8389107765) (lf 981880382318559262) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 747687708901818404) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 891797393312530452) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 1116994973108994106) (lf 1368227) (lf 1368227)) (node (lf 179226167271490) (lf 7896044227642150830124) (lf 179226167271490) (lf 179226167271490)) (node (lf 16846250187) (lf 141300532691014) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 747680009434742806) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812062219) (lf 3309941) (lf 111061680865316) (lf 1812062219)) (node (lf 105015105872015) (lf 6715317487938654404632) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966972619) (lf 9372081016405773746266) (lf 14966972619) (lf 14966972619)) (node (lf 1684415537923153974) (lf 1098953083654127624) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 82209907429036952849072136) (lf 918823944382414872) (lf 137452242026566) (lf 82209907429036952849072136)) (node (lf 101167352037526) (lf 7600833263271384809500) (lf 101167352037526) (lf 101167352037526)) (node (lf 5973401625) (lf 141298384551956) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975676) (lf 8559982882616152113166) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120409073885339) (lf 918828887084204067) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 1080966172666970142) (lf 4228341807) (lf 4228341807)) (node (lf 778333) (lf 1157554857747251238) (lf 778333) (lf 778333)) (node (lf 3293463) (lf 1125991174495322132) (lf 3293463) (lf 3293463))) (node (node (lf 1324087979945549858) (lf 963886879429279828) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1777801) (lf 9371783754641110941742) (lf 1777801) (lf 1777801)) (node (lf 139104396091597) (lf 1157559260223012968) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506497) (lf 82471291338774) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 891802894092255268) (lf 42334217805837)) (node (lf 11879702701) (lf 6420223625954293252120) (lf 11879702701) (lf 11879702701)) (node (lf 1712335) (lf 10805641224) (lf 1712335) (lf 1712335)) (node (lf 136904835801273) (lf 6124994649384040972300) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1243039680132481045) (lf 837759151358033948) (lf 134156257230956) (lf 1243039680132481045)) (node (lf 12416639129) (lf 7600896313666168111132) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978075) (lf 10805493780) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105599) (lf 134149948997646) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736230924) (lf 954858789453594670) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516153) (lf 1117024657037197342) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 15570313320) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 1126008766681628692) (lf 3359007) (lf 3359007))) (node (node (lf 89462576903014139050622984) (lf 1144046257687216240) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99739700883462732043010058) (lf 9371900852629469298742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139654084772046) (lf 74770146295816) (lf 139654084772046) (lf 139654084772046)) (node (lf 3490125) (lf 738675006787321882) (lf 3490125) (lf 3490125)))) (node (node (node (lf 918828892453732493) (lf 79167186255888) (lf 11141038118) (lf 918828892453732493)) (node (lf 33538661834789) (lf 7822257240352062128152) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045651) (lf 1157507577001721868) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204713140467) (lf 9002758782482003574796) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 117657945956498) (lf 98966985670686) (lf 137447141425202) (lf 117657945956498)) (node (lf 11585104751533025091610) (lf 9150566931048665137180) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122060489179290) (lf 141297311465494) (lf 122060489179290) (lf 122060489179290)) (node (lf 3449251) (lf 909805197973864462) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 837769597188259894) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 9372080988917983051816) (lf 2105533) (lf 2105533)) (node (lf 197920146923560) (lf 111061479538738) (lf 197920146923560) (lf 197920146923560)) (node (lf 3326247) (lf 6125057705276382412822) (lf 3326247) (lf 3326247))) (node (node (lf 6789194545579406164104) (lf 6862891436130552741904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710733) (lf 9298122885732774887482) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145137) (lf 693629112761401352) (lf 16175145137) (lf 16175145137)) (node (lf 3490139) (lf 129752707727386) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 145138219352073) (lf 3457387) (lf 1125984577426210842) (lf 145138219352073)) (node (lf 1062946280693858444) (lf 9371765723749927010320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100948774286038799349235726) (lf 9372062998708729348180) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641074869) (lf 9224119709167897591816) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113261375783055) (lf 1144003925214478352) (lf 671794) (lf 113261375783055)) (node (lf 30239992635415) (lf 954848888546902044) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 909815644944941070) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366077) (lf 891790796242714638) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50031738724379) (lf 918826693899681832) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 963869282075574302) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 17248321572) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 1125984577425457172) (lf 3440913) (lf 3440913))) (node (node (lf 1315075283132653602) (lf 963882481382768716) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1712327) (lf 9371783753541599313964) (lf 1712327) (lf 1712327)) (node (lf 68726792478765) (lf 111061479899210) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424565) (lf 111060741341206) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10403029131) (lf 3277175) (lf 134151425392676) (lf 10403029131)) (node (lf 855780697969049742) (lf 7895909108658213191704) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439662223) (lf 88520082333708) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528440393833) (lf 909801897023062024) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6493974569610265067656) (lf 981874339165716504) (lf 134153975529546) (lf 6493974569610265067656)) (node (lf 3825655861) (lf 6862972507520915324956) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 10804936724) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893577470046) (lf 90169483231246) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 981886983818403978) (lf 981879287706239020) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309023) (lf 963882476215304222) (lf 4228309023) (lf 4228309023)) (node (lf 778273) (lf 2105394) (lf 778273) (lf 778273)) (node (lf 3424537) (lf 671764) (lf 3424537) (lf 3424537))) (node (node (lf 95668787273890) (lf 981902377450422358) (lf 95668787273890) (lf 95668787273890)) (node (lf 1044953874766020744) (lf 7896026217641687826484) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1135039063399416012) (lf 1157562559026380908) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3211591) (lf 891795197510860822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95117487743115) (lf 3473789) (lf 90167872995364) (lf 95117487743115)) (node (lf 11879686313) (lf 6641602569237720039448) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 909815644542287880) (lf 16174948557) (lf 16174948557)) (node (lf 1153058409375531192) (lf 7453160222693544607756) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 47830836387863) (lf 954852741669879836) (lf 137455329034356) (lf 47830836387863)) (node (lf 16711622837) (lf 9150422815860589019164) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 1157516373765963798) (lf 67626341195803) (lf 67626341195803)) (node (lf 3162371) (lf 78070828908558) (lf 3162371) (lf 3162371))) (node (node (lf 103364831715468) (lf 1144009973803499566) (lf 103364831715468) (lf 103364831715468)) (node (lf 499761) (lf 7896026211044618059816) (lf 499761) (lf 499761)) (node (lf 876611) (lf 16375881844) (lf 876611) (lf 876611)) (node (lf 3490079) (lf 111058593857556) (lf 3490079) (lf 3490079))) (node (node (lf 97318121824421) (lf 1144052854756982908) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 9372026953419035902006) (lf 120410416455883) (lf 120410416455883)) (node (lf 139653681889454) (lf 74774709698568) (lf 139653681889454) (lf 139653681889454)) (node (lf 3162451) (lf 747682203894595610) (lf 3162451) (lf 3162451)))) (node (node (node (lf 43431850270731) (lf 774708755769425936) (lf 1044926379994791974) (lf 43431850270731)) (node (lf 33538661720085) (lf 9371900836136794882072) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 17248124940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105067229403) (lf 9395912716) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1253401) (lf 112161125400606) (lf 134148338384946) (lf 1253401)) (node (lf 137451705696443) (lf 9372062967922403770396) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869909) (lf 891801247240732698) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 738672804676943892) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 963870386754863158) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 7527082324569524437036) (lf 1450145) (lf 1450145)) (node (lf 16712016041) (lf 141303619682354) (lf 16712016041) (lf 16712016041)) (node (lf 3522857) (lf 738672807764066326) (lf 3522857) (lf 3522857))) (node (node (lf 8560118009301034123400) (lf 9371648630159615164432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432139) (lf 9298140900131284402234) (lf 14027432139) (lf 14027432139)) (node (lf 16779215091) (lf 693629117324804104) (lf 16779215091) (lf 16779215091)) (node (lf 3408225) (lf 891797393312727066) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 10268844169) (lf 3408241) (lf 747687703600218148) (lf 10268844169)) (node (lf 1433647) (lf 7896125277042280857616) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 9372026971011221946454) (lf 14027448523) (lf 14027448523)) (node (lf 1117027414004367540) (lf 9127477256) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 26939175854093) (lf 756694357796782104) (lf 966706) (lf 26939175854093)) (node (lf 65424633159703) (lf 1116978477548159004) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962077846) (lf 1098966829294845966) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 114852675792889672121417788) (lf 78073244581902) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738707979) (lf 981877088682983464) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 963870381587218462) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1098968479837356068) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 90165456699412) (lf 3178773) (lf 3178773))) (node (node (lf 810742502202319010) (lf 1117004868713644108) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15638077639) (lf 8855401020266358947884) (lf 15638077639) (lf 15638077639)) (node (lf 68726792233005) (lf 141303082745938) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391803) (lf 134150485868566) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624369291) (lf 3449251) (lf 90165456814116) (lf 13624369291)) (node (lf 3288719377) (lf 774702701744472088) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 134151224172660) (lf 1712209) (lf 1712209)) (node (lf 66528440295481) (lf 9224434961141814099976) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10403111059) (lf 1144003925751349272) (lf 15838576722) (lf 10403111059)) (node (lf 3825639465) (lf 7822230220953321111580) (lf 3825639465) (lf 3825639465)) (node (lf 1777877) (lf 111061479538708) (lf 1777877) (lf 1777877)) (node (lf 17114816735) (lf 8560036925811680657422) (lf 17114816735) (lf 17114816735))) (node (node (lf 15944730714125) (lf 1135001675037114412) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 981897974504865822) (lf 8523341855) (lf 8523341855)) (node (lf 1056849) (lf 13556596769) (lf 1056849) (lf 1056849)) (node (lf 3244315) (lf 966676) (lf 3244315) (lf 3244315))) (node (node (lf 26940786663461) (lf 1144031964036055126) (lf 26940786663461) (lf 26940786663461)) (node (lf 43435877294091) (lf 9371864822732938641460) (lf 43435877294091) (lf 43435877294091)) (node (lf 1135039063399170220) (lf 6124958618387998687240) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342663) (lf 82471291600918) (lf 3342663) (lf 3342663)))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 1125990074984349732) (lf 95118293082253)) (node (lf 16174686377) (lf 9371720692151699734552) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 1098966828892192776) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979483) (lf 693631311784656908) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1252047977422454807) (lf 1116982328255512604) (lf 1044943972181000242) (lf 1252047977422454807)) (node (lf 1531963) (lf 8043699236229295472668) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 17248206870) (lf 67626072629275) (lf 67626072629275)) (node (lf 3252619) (lf 1125977980355887118) (lf 3252619) (lf 3252619))) (node (node (lf 34636696870927) (lf 927840490224205876) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564861) (lf 9371783751342576058408) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 1319030) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 127551268519956) (lf 3227941) (lf 3227941))) (node (node (lf 97318121824393) (lf 6198790635077291409424) (lf 97318121824393) (lf 97318121824393)) (node (lf 981897982156300426) (lf 8043699252721969889338) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129722499121) (lf 675614714251886600) (lf 62129722499121) (lf 62129722499121)) (node (lf 3293523) (lf 9002758790178584969242) (lf 3293523) (lf 3293523)))) (node (node (node (lf 25840603750411) (lf 819744752043212816) (lf 891803993603883046) (lf 25840603750411)) (node (lf 134702591025317) (lf 9150666008041444212760) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1157554856002420748) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 9396207628) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 117658683621406) (lf 9002920943954426413126) (lf 84628054252200188107194376)) (node (lf 137451705688218) (lf 963862685005709342) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241820749) (lf 1044919782924886042) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 891795194289242132) (lf 3260681) (lf 3260681))) (node (node (lf 1319069) (lf 1135007172595253302) (lf 1319069) (lf 1319069)) (node (lf 581699) (lf 8043591158634331406380) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 1157536168196784198) (lf 7315742795) (lf 7315742795)) (node (lf 3506477) (lf 91269531746326) (lf 3506477) (lf 3506477))) (node (node (lf 59926403915789) (lf 918813493921300496) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 9298276008120105762874) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528305913909) (lf 738665109035188232) (lf 66528305913909) (lf 66528305913909)) (node (lf 3514795) (lf 84670314594330) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p37376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f741c28bc90b3248de62e83b11b59489e1268d77889602c2690cd210d9e1b4c5ed86d50da216dc9138d76a46b093422585e4a2f30c3c3504d778daa1b4469085b70b721b3c1bd836f22f235dc919cacb00ca055a6bbcd770b221b3c3698bdb0da22f74362854d06f60dd49169231858e0b245ac8a6d245f008c08451798d9e1b4c5ed86d117ba15342fc85fb22f148b618a85090c8e1a84915c83b2453214c428522789620e145e75225a442285c0089223821229b2910c55106f60de403180bca437484c5dc4d778daa34843688d770b6e0e14906c6d10d9e2f74369920d17b5484e0ce828c8e7b1bd439e4d778daa1b4469085b70b721b3c5eb86d317b6159c5ac837506de0e14311819d050534866bb855d242634826bbc37506de486c6bb921f8bf20a1a90eccd10c6e331a6bbd21d0daa1b446bb521da43615742c886cf0da62f6c36a8bd70da22f74362837b06de055c5658509062a1a8442886ed103e356c30d83850b7e2f240ce844716b2092c2b385e4a437157436786d317b61b445ee8bb90c3a48662fe8d5aa42f045c90ac6631a192f365e6851d164535de10784070b7d348636786d317b61b445ee837506de0a345dc85fd1a4233341388d76a4271b44369837506de0a0c30e521190ae1bc43e683f4a41f211c401520d979e17ec6ad520b86f60dbc0ab52098d9e15341bd837506de02fc1438105199a2ee40618a6ca40f3284367855106f60de463080bb013a285a902c36f06ce06c417c5203870200c41e85201807604ea8ffc6d50da216142db51fd85ee04ea3eec4670dc300143ee881b0dc135b600b87670df3211c37c476f8ede35b41c751fb807600328fcc279033547de367852b0aa947d62b98658a3a7473c8e94ab3a3ea0c241828ab2a3eb2ab41898ad8a3e746a40a751cb8a8e1b3c8e551f18256049c00651ef806e01aa8f6c32123d705fc0a951e98a82467442e87f4a3cf0c848f2c17f0252054a8f1c17f06360d041be511586e20d8488a51e18bea158a8efc24f043104de25f847c826b04dc0038134a3bb113c29191cd0aaa0f5c8edc4bf070d17ce36a845b0be5476636a85f2a3af0f5c21e51d58f520d728e6c44f239a15528e9c1bb03dd46e68dc835ca3a306740fc51cf831a063c0f751cd873210f28e5c43d0b1a1742796c2971e59472601b8066a38f1bd440051c583660aa28e1c6ef107946a62a0874710a61fda0a4d1a902914706429877aa0af214c3f147fd8de61ff42a0504fa09e123482b51bf8a8610f28dec5050b3e08141fa877f0f9f1ffc3e751bb8efa209442b51b98f4e217642f885ca0b30f5c2775055a0b2136c82a51b7898a195a8dac7db0e7f20d439f51b38b0e16f28d8c5770cb146be2c385baa35b095c18f819d04251e5e0a7827d0e9220fc3cb51ab833a0c7c14251a98e9a0d7437987ae947b060451e51a79a6e34d41be4d299a4e34a41be517f86820bd2395d17f0e5546962bf8f3a820f06042638106a34706040834769a2fe1da28d0c7c30fb5122624484810a811e7642f879ca33f162c2b146bd8d8e146c35e519d8d8e1af28cdc8530e8d466636685e3232f0d7441188250f59465641a884aa327217c3e85191a2ca06b2402c8050ab5463e3b5872d90361cb28c6c55106f60de403180b8a2f71b6c1c647bd8fe61ef2375c6eb0edd368e3b783911adb1bac3df478f8706460a388c8490e2106c62c586d50d9e173c1b3858b0da21b3c1b781b122f51b9e1bf81890daa1b4c2bc81bd071a06b436dc7bd0fe61db20d8c40b1ada06248c28433085634f41bf81b11a16329401782658db21b6c3c741b186fe162c0c486d50da21b3c14c87b70db61e34134826505be1a1c2fa85d1043e06c43b686e70f7a0e442458da304ea33123dbc37f0f1f1edc1c646e38f1e1b8c8c5c6e1000946162a384eea2fb0e0c8c24d6d9ae235ec8c4917d0a8e132c6b684eea313162c8c3c6d50d9e173a6b6c383081610ac6b691858916460e1c8846723031edc8bfc8490fb145f62c586d10d9e0dbc1b3917a8f8720d43e1517b85ea1a2a36bc6d70009453e0c4914ea2f311f45e747658dd61d928b1c6d50da2458a8bbc3fd070d45d636a86d106f20dbc01c83fd0b6e085403644658706119202ac02b00a945ce1ba836f050d44c6002913103351c7e423871ea2e300ac09f8124a2df0a642459160a2db176c2b4516b870617f42fd826722be11923efc7f30fbd2026404855aa2d3156c23288099012459e40d87dca2cb156c3b488491009458e1fd85b6a2c30e0c233826922bf1f7c3f98790a2bb0a648a8515b838a06ba8acc189053245062ad914104d1455e09f80d0a2ab447c3c6515384ca1e3436d8769035d454614b8ceea29f0a64134514d9012156a8a5c78b2293211c3ad5147a28a45042ad514584e6099a382c8470e09450e13a855b04ce4506404913f90361e3a36ec8350db944f689183d4a2770dbc1b382f48f8f1fcc3e346df87a61f0c36f91398dba0012891d1230f8544de89287c0a26b0e042ad5129a2521da2899c55b10161b9637386e5000944c63ad88470dad015609f8054a25f00d4006512d872244ae3db91298db61b6636c8004a24f2014892c8490f6d448e36f9121900e156a88fc8490ed135fe1bf83811afd44760c48d28a23735440e28d16a23306240d851178316099288ac18f046d) (ReplayFast.packedGroup 6 0x2f5c36786d5180e1b446058a750b362c8c5ce4a7597ae35d41028d1d0d9e2f6c5df827119951e5e37a871c87170de410286cf17ae1b4460586d5180e0dbc10e8b9d0b36355213dc01118b5091e1c591270ab5081636986cf18121b54603820516c2159c6a886d30daa15e4102cc610086064436786d118161b546038247001e0084510817d049a112c05887150dda1dec13d8bbf033a2e742cd8313040909ee3678247004629d40108a210da630243688c0b0bfa09ea123c6cf0da630243688c0b06ea0dbc12385f90bfa0a1c5df427d8aa20dec1bc806f00da00d405d424798c2010c0c886d30d9e30243688c0b0aa215341bd837906ea09f451080bb006a091c570806d0a120c540ce8bbf05861de40618bc88ef305e43cb42478aa20de41bd80bb00e23184021819117ae1b3c3688c0b0daa301c362854d06ea0dbc02f8b9d048e166c1898c3d18ba08143bc877d0dee1bc43a788570212332c0a986a114ea03e4085852f02da2cea13ecc6106f60dbc04d827d033a01bc0358795806e054a13ec6cf0a9a0dec1ba8bbf179209ee36986cf18120b0c3688c0b061e31840c889a506f60dd41b7836704fa030c5708153006e341c376879504f647c40068be5017e098c697c2ad00b9341e36986cf18120b0c3688c0b061e1b54603824d02fa269436287a906ba47c45f28331167509f636986cf181212d416186d118160c3c36a8c07089609340be8c6100860644362827d0f2a1bb438a87350f5202b407d835d02ca2cea630cbd706f20dbc10c86cf0da6302436a8c0718c2159c5b08d2114422f5c3688c0b06f60dbc5ce859b18fe01246834d218aa20dec1bc80210179341e0ab8ae099431b5436981dd0af131866508bd70da61b541ba836718c235d42bc8db303ba341c6974c618d9e1b446058bd70daa301c1bc836f18c1341e155829900b932861b78bd706f21b3c36a8c070da2302c6d68c618b3608645ce48039006156a5ebc6d30d9e302436a8c070da216fc5eb8c61235a15e45b085671aa1318636886cf0da630246058bbf190648625ebc6d10daa16fc1078bd718c2356c641c6d50da61b4430e855d0b6d318636886d50b7e083c5edc37506de0a0a5ebc6d30d9e30243688c0b06ea0dbc2fc85fd051a2efa5e7c74710a61cd25e6c6f110452f260848a7497730dd41b78b8b8bf20a325acc4b524592c8e1bc836f04292b2e36a86d3004615e2561c0c7018a2b0a50bc19105191bbe37a877682d3067410a405d8aa205a4007854d142e0edc2b286cf0daa2f5c02e8bc9088e1b445ee85990a0a1b4c5ed86c506ea0dbc377804307ea1f2c3e686ed0de2207c42b85e506ae091c12586a117162d642fc85fd2435285e69086cf0daa2f5c3688bdd00ba2f242cc8c3d088e14140b4800f0da62f6c4c086c506f20dd41cd8dad0ace2d640fb81bb0dde010c1fa8b230f961bb43fb881f0a822b2c50b824d0bc12b2e367855106f60de405d808d17991bbe367805d179205a4007855106f60de405e86ef142d017636786d517ae01745ac8169001e1b445ee854d06f60dd4565859b244a2e2a565c6cf0da62f6c36a8bd700ba2d642b38d21177236b202ec169001e348436789810a9a0dec1ba836f00ba0e145e78ccb021229b406280f9159633ac0ab805b02a62f4e05f800c97733484367854d0a8e36cc6cf839b1b1212742458bd2964705a400786cf0da62f6c2a6837b06ea12d4911405d8d9e1b545eb86d117ba166c5c5923102d2003c3698bdb0d8a15341bd837506de0e145e785fb0962140402e85650c8e20ec37687e308f2042453680c52465017636886cf17ba0e145e785010da62f6c25885fb0daa2f5c0b4800f0b362e2c9108a17089605f469089810d8a0de41ba836f03f207dc0ce81bb1772188c187823304323284903805d00ca003456592090192341c8f98161164505a669086cf0da62f6c36a8bd70da22f741bc83751aee15942b38b5902d231740fc859b0b322e2c5e4819d070a2ee431185fd18c105a636786d517ae1b4c5ed8d770ace2d643688bdd2476008c0108a6d142e05ec2258169179214142cc86ef008602c438a86ed0f960fd2377c6cf0daa2f5c3688bdd0b32348463f804b246d05a636786d517ae1b4c5ed8d770ace2d640108a17004629b491e923b02d20e143778c831716012491bd20b1595483601f800c99071b3c36a8bd70da62f6c2b38b591a421b441bc836f043a48340ce86228ddf1b443678bdd0da62f6c5e785fb1a421b545eb837906de31fc641859b0c462e2c0ce821c82d31b3c36a8bd708961b4c5ed84b502f61b445ee804301621c5438b87190dda1bbc378877b0e6e1eb43fd80fd02d22b2c0328b8b0b360c4c10141698da21b3c5ee86c50a120c542a0835d02d22c8a6bbd231247235da918c6cf0da62f6c2a6837b06ea48c26bbc6cf0da62f6c5e784b10da22f742fd86d517ae48dc2cc8bc90b362e2c69086c506f20dbc323883d0dde1c5c91f8c5b2442318450b824d0c4635dc10e819d0af148fe36786d317b62f3c25886d117ba17ec362864710821bc43b9883d0dde1c5c36a8bd7246e16645e4859b171634841bc836f247635dc10e83b1032236bc0ea8623033a2d626bbc04300c6285c0be8d76a46f348491b523d858e0b245ac802314d948ee125824d16b2008450b52399a421b3c36a8bd70da2)) (q (ReplayFast.packedGroup 6 0x12b43688c330a1205e402c86c50aa2151c5a88519067615045d98449088a0e2c606808f07b20e7421e479586f60dd42a6922e82d71b3c36a87a90da230cc18a81790da630c436280e916a2017415e833706ba15341bd837502d604220b6c0590daa1b3c124824516d646b45d3416b8daa1b3c00f8023144609245b540e78f521d4439a86d10d9e1b54619831502f201643698c310d8a15441bd837905860ac454080e70a6212b460f91d101d22d4402e833706ba05cc03880b9144605ac36a86cf06a2027c0b98b5082d71b3c36a86d31862039c2568c1f0a621cd41588a8105861ea43a886d118660c540bc80590d8a31bc0748b5100ba0cdc1ae81730492028c5b580231889039e36786d50da630c439a82b115021c540bc854d06f60dd407380c902123054007816b003e288c3ca816d01611e5602c84490e9f0e141c5416d8daa1b3c124802316d505ae1bd83750d9e1b543698c310e6a0ac4540854d01ce041416186d118661b143d48751062a05e402c855106f204fc0b68c1f01d22d4402e833702d60d74038809f0e9d05b63fb87510da21b3c36a8c330a1205e402c86c50aa20dec1bc8b510a3215040b6807101421d3e05c8a2281cb1b3c36986d501ca30c2073c6cf0da61b5461886d1186617f439a82b1150209ac3a787951999039607380e5183e18a402e47958da21b4c311837b06ea153408483850d9e1b54102804b003e288a3a7c05918d90ac61618179096a030c07d40598da21b3c36a8c330da630c40218795150205ec25a82c900b22f0c60482b118121b3c36a8b510f2a2a040bd89cf06f60dbc0a9810b006e47c46c4800d17fa213c09483310dee30a43a7851302dd362636886cf0daa30cc3698c3100b22f0c2fe830f139e1b1401b91f1001a2ff40948c2909f6198c34e4c098d9e1b545a8879515022f6e1ba836701a6035469749cd82f614240618d9e8403044490a41cfa43a333202cc6d50da608042bc80590daa1b3c4e782010aa2153460483b7036e06e45b5837506ce2f6c0c882ad00b2069c36786d30daa30c43ca8a81059212d40bd89cf01a627345118011049203f40e787390ee720943b949cd8aa20dec1bc80bb139a44bc0758394981308043ca837506de00948b980b30506080436786d5139e068402f918d15ea08141c386110da21b3c36a8c33062a14245a880590da630c43ca8a81096a010c4e786c50a8e06dc2b1858d0b16172c2768d89235230a25cec17b1811080636786d516a21e54540804306f60dd41b78283050e06440ce85f9174e080402e80d5173a03b400380bf02a62bd403683fd24352e7636786d30daa30c42a6854719de12845ce42018da21b3c36a8c3306262d4402c86d318621e5454082c902f6010c36281b317660cec11d835d04021ea2654c0bf191f00dc00647ab86ba03f43d58ac3907e1cda4e6c55106f60de404680ba85632bd428480c31b3e2f3c07d41cd8f560d7202cc6d50d9e2d4436886cf0daa30cc1b782b1139e016400680bf06f6054c57a83150f2a2a044e685f901a61b4c61882c9096a05ec362837906ea0d9c56186ed0e6a1ea441d80fd0c8e003c2b281f705562dac02e81cd1b592b0e36886cf0daa30cc1b782b1139e016400680bf06f6054c57a83150a121e5454089cd0bf205ec02186c50a8e1d1c428814d0d3a044432d84f11851016636a86d10d9e0de41b38035191e08dc5d98b5100f2288c02c8057040a16fc53a8d54939b1b4436786d518661b4c618854d06f60dd41b780bf050e11f40a98bc3182a2b0c2fe8ccc85631b3c36a87951502337c36a86cf0a9a151c1ba8367056212844e64c8f8da21b3c36a8c330a8e0dbc1b38035006e00e464781b105f613cc6548bfd0cc630a23bdc6d50d9e15448e585d484031bb43bd8200a2d705ec07f80b11a171cdc41f8716939b307c06c805c8f370ff421e4795a3a21e5406986d50d9e27343688c330da630c4362920701ce039405f8b5115ea307c02e84ad0c520af419b8d0b1b4e35ec088810f22d62ff43219205108a0a8c37a879a8f2b474406980430daa1b3c4e7836f06ce003401b80390f2a2bd45a89209243601740748c1f0a32486436886cf0daa30cc18a850902f21b141b78367029a1d143a686f70de61d3c42c816f0d3a0cc432d82fb17f9486e36886cf0daa30cc18a850902f21b142a38337243605343a2874d0dee1bcc3a7885902de1a74289865b09e630a290dc6cf0daa0dbc1b39219821e0bd45fe479990be1e62904c6cf0daa1b4461986d318620dd41b785f90bfa0a1c5e1520786f60dbc8e880bf02a51e561bd836f0f2947461bd83750a9a04128d4c1790222144c8d4814ca2f3210c8a9c7ff0e75454601e800c9b671b5436782330ba136b619b835c9b3f0c540a74d898daa1b3c2238441181935de2fe91789aeb1b5436986d10c3615742dc4d3186f20dd48e8427b8ace09ea68ecc3d0fe9341e2a08c618e6e20fc3fc46f18de21c6262ec81d187b217c3a74c0981fe2f3c0a74c078f1a20ce424883297cb076c0d14bd799d635d41ba8367055a36cc14d805c979306248a94b3b8da61b442b0861c94eb1b5436886cf14ea2cec61941a3831a068a5dfca850c5229ea5cec629183d2d8636986d10d9e30d43148c24967716745d54a758daa1b3c53a4ae19af645446984a758b32167c5d34205840a) (q (ReplayFast.packedGroup 6 0xc4c28482bd0b3612b407286a0882f023c04585f90da61b4436786c50a9a151c1bd837906ea0dbc10c82130b2206340ab800d017e105c0828a7714762a145438509062a1a8442886ed10762b6c02e82bd094229ec2d684ad0c852b6e1ba808b011e0dbc1bc8213031a003405f8ada882f023c045836f06f2084c0c6800d017e0dd41b38d2f06de0de41098ce1031a0864147915d19ae06e48d68417190529de1b783790426022c047818d001a02fc53b837b02ae08642c885f900b21b4c36886cf0d8a15342a38af500ba03642508c2518462bac37b80c30ace2f048d68b6495eb0dd456dc367055929de1ba8367197232ac697829b19a129d60bd82c9096a03ec8bc86469437142418a86a10296281e42c87d18ffe1d3237bc2c916b116b636986cf177d105e36986d1070a188a1c5c0590da21b3c2a6854706f60dd41b384a117ae0414156859900ba2d846128a8704030364677408fa276023a0b6c16d15e62b6c08e8aa282db29dc59a811117f1023e2a3808f09e2023c36886cf0a8e17d4343858f09dd023e04786d10d9e17d4344408f86de0dec0aa86cf0aa20de41b3816d07b22fe44c984170172286c59a811118e23234024804b013a01ec03c82010716312c5f48a070432084c2d682370b222f94215808f0c22158a20bc6cf07b22fe41b7837b02aa05b404584171a1a1bdc67c84d919f91bde36986d1085a0f7c1f2855d070a186a20bc0710d9e1b4460183150a122fe42fc838900b21b1453a8dab0d3a136c269884f1b321bdc21687d117d2110c20b4a7589ba31f409f8cc487b333d46b482eb1a6d05b636886cf15f22bcc56d86631ad1022e367837b06de0d9c0b6815507b200f404582f5230a29d45798adb1546047467a4a7586de0de410c836705ea46145118af514e9288e36886cf14451d6642d81710deb1bd43ac4af58d9e29dc67a4a758d9e2fe459a811119f233f426c8d0c81170f641b7837b02da055436a86d30da2022c2ae861b07b629561c285be84031b443678bab16162e941008b9687b700f42a8837b06f21024508839d0179022e01e836f06f605542a883db08122844045918687b71b5436885b887b30dbc1bd816d02aa15441bc80b914aa010450883d907b6461a508c6d50da208142df8a7514212aee2b382c71553465c2f24a8180b21b4c3678c010ace2d7a53bc117021e2d3252ac16d06f20dbc0208219144b16248b14a078d9e2aec36886cf176a2ec490b8bae82db15441bd837906de05b401d80b902ae281c10291ff14231b3c1bc836f18fe086451289f7009e2842512c04b009a2ad2503c37b007e15441bc803b017205b40858385011f1544204836f06f6055c2fc86d30da21b3c2a6854706ea0d9c3118d750c3646b41ce839b0bea042427682f7011e281c61a8c17144a2db45428509062a12cc0628011058a1e52503c37b06ea153408480590da21b3c3628a55096a0b245408a271552281a52ac0590da21b3c3628a7714aa2a1c25882c71553159c9164a8180b21b44367827b16d22d8c5b78b5f0cc6031466a408f80b21b4c3678af7155227dc13d8a3a80b31b54367837b06de0164047815715e9288e2c3868a939f16fc53a8c7e8fc733e41f78c708f2b05e43ca47a9896205e416480c50f2b03fc5e7814a8e9f084c2dc474786de0d9c17b408f811e034c36786d50a9a151c1bd837506ce0ab4250805d183e03640828a8082d70c54284869d01cb48ac321408f8da21b3c36a8c33062a14243698c310d8a0dd41b7808f0dda2144072816b0b2235dc3508b8b178505ae02c8c7702d61b3c36a805906de0de4072821d174e07fc68b416b8d9e1b54072808f0dda21443688c33062a14243698c310d8a35dc3508bb91785039604786ed10a21b4436786d518660c5428486d318621b141ba836f01ca16446bb86a1243e2f0a072c0e5011e1bb43f186d10d9e1b54619850900b2273c3698c3106f20dbc0b58385182a17ec2588479018a2a040118219034105ae102805906f20dbc0b5874718fd05ae02c86d50d9e0de41b7804f02d51d1e10c8a7482db16442a8837906de00fc10c840914ea08120b5c219174d039e01d8bd281cb1b3c36a86d11866023c37680e70da630c42fe8bc30daa1b3c0728c150aa20de41bd8059017a288c3e586d1186614242a6837502122a041c28205009611240b583f481cf1b54367808f0dda039460a855106f20dec02c80bd144621443a386d118660c5428486c50a9a0dd435080e702122a040618bc3070a0814025816b94ea31140ce801116d5039e36786d50aa20de41bd8059017a288c3688c330a1205e46cf804b0e9d039636786d50fc61b4461985090da630c42fd84b108f21b54367854d06f60dd406281091501023e36886cf0daa30cc18a817900b21b4c618855106f60de439a883b01ce2f0c0478a81096a0b2407e80fb001e031405e8c15144600445b580e5032206745d38049048a0e14102844923790396362837906ea0dbc14681f90bf21594323408f8a9a0dec1ba810500b21b3c36a855106f60de40478a23003e02f2047c6cf0da61b54618808f058e1e545b5408f8d9e1b540738bc302d6307c3d481790da21b3c36a8c33062a1b1441d816d06ba1fdc1bd83750a9a042436786d30daa30c425689cf0d8a0dbc047800d01ca0a1c2fc8642811f1b3c36986d51862) (ReplayFast.packedGroup 6 0xe14605804b0de61dec8ff91de89a331b4624809d19150fc636886cf07e22d4a248c3fd007201a21f8c6d10d9e12442a8837906f6080405d8a270a9a151c1ba8109150e0edc268801116de0fc46458cbd00f201ec5da8c0f0dce10f42e58caf194245d2268c2010d9e1b442a8837906f602ec248854d0da60dd40848a87076e1b5462483f10af11246100854d0aa2122436786d106f20dec05d8a2713ae0dd41b78367021231240a98a87002232a45b78cab0ef62d4c06a91c517b9122602b86d10d9e0dec2a6837506de04245438137050e09ee60c80c71789080636886cf0da630d402c854d0a8e003c13d856716de03940118021150e289c0bd82c9096a112c10080b10e32209439c80fd01a62d4c06b873687e3015c36886cf06ea0dbc57c80c5018630645e28385051a067403742018d9e1b4402c86d3186a09ec2b38b6f0042289c0118a8701ca003c1bd836f00860fc4100815715f201240618bab033a2f12100c04300b2112c36886cf0da630d454384b5059205ec02b86c501fe1cec3ff88270bc2482c57c820100962eac605819d070a2f1460c85ff19990fc602180590d9e1b443698c3504f6159c5b78023150e0fc402b86d10d9e0dd41b78ccd051a32b45e2827319710fc602b86d10d9e0dec1ba836f02ae0a341c5caf901862f1213dc3b104f509f60628503173909ee07280590da21b3c362837b0aa2151c1bc827b0bc6112c2218447144e303c605879b017109ee02b8daf01ca003c36886cf0da630d41ba836f104620a441287b30eee09ec543802316de0b1c0ea8191198e0a3413c8bc484f71ce44208c3b1b0a1b4436786d3186a1b142a68547059212d432280fd0926034c39b40e580b21b44367824b049a2dbc0108a268117209c02ec7ff0e35016e126844b0159015e02b85650bf21b4436786d3186a1b54362837b06de016c045815715f2039454382c9096a191c41e883f0e2e208402e8d210af101760bc800f0aca016436886cf0d8a0de41b78a27004a0934225923503d6017405840e580ae2b2c02d408b80ae016c36886cf01162b2c543408b8086016c00780570aca17e436886cf0da630d402c86c502f60b2425a8647107a20fc38b808b244e289a045c6d300b6015c36a80210af101760248591043a2eaa02dc6d10d9e1b4c61a837b06ea15340848a87096a0b242fc80570aca1b1432388430ffe1cec0bd805d01a603f441e883f0ff220ec42987cb0aa20de41b7805b070a302c0458157017a2be451382b10022012c5e28b6f235a1bca045c059088e1b4436789d70d8a0dec2a3836f008632a40a98af90a0e15041f883b909de30bc26884d519f9016e36886cf0d8a17e402b856506f60dd42a68109150e1b4c61a805d01a629d41b78c19070e031457c815302ae016c2d6405d80ae0e6c36886cf06f60dd42a68109150e15342a3849f0da21b3c1ba836701c9015e1b7837b00ae055c0a980370da21b3c4eb800d017e01745a940578d9e1b441c58bc515f205e42fc86d3186a275c02c86c506f615442a6854706ea122408483b7150e022c16484b500861244605827d088e141c6988b6f0ace09ec6638c5b1b36191c51380f9107620f402b8ce910a620fc00687cb0ff202fc1f885411a060ee426984ef185d124636986d10d9e151c1c283fd1832186c06285f5198a335466084ed09b230ba244c6d10d9e1b4c61a8489058e0b245b78023150d12261ce800f0bf21b4436786d3186a0164362854d0a8e1bdc54384b50912159c5b78021144e0934225874d0c861274612849118160e1460c80c5198a1bb465e449182f2141c02580b10e3a1c643d9882510021ce42a0849101f91d3602c844b049a1b4436786d3186a12d40bc883d108620fc3ff87170e7602c407f804b018a302c1c28c1889131b4436786d3186a1bdc54384b5073a003c0bc85f900b21b142a68547198e366c32380c5107a210c60c883f0ffe0e143fc873b181603f4223850701a6122439bc49f18491bde1ce86d10d9e1b4c61a805900462dbc2b38d9b1b0a36c4376c6d10d9e15342a3848b093a30921c5c6d10d9e2be4369826b0c460e2c543838519060dec1ba854d02121b4436986230d9e2be41c2801f0046302c51381a300962c8c03786f287171b4c368826b0c3a17d4311830d0d9e30d4161817913aa276402c86c5096a030c6638cb919aa0e146058c830a0e0e2c66580d30bba15f407d855b0e761cdc40387ff107e20d43d7874910960d740a582e50cd5039615686ed17b9017636886cf0da630d42a6854706ea0d9c25082ad184a017431480db19dd023e2848d9f140e1a82045c08f011603942d6c0bf0b591bce36a86d1139e08122d6c00d06ea0dbc0c6828316750396072841795ea0172100c0590da21b3c2cd804915f103961bd83750a9a04141b78157082e17e402c86d30d9e151c25080e50dda1bcc2cd85ad15ee080457546f38da61b3c5d48ba1040318a410045ad8a9a151c25085f9082e0dbc1bd815706ea041407286ed02f6023c08586d50da61b4436786c50b5a286c61180c501b2305c52a8cea8ddb1b443678b61040230922d6c4b5057605ec02c86cf0d8a286c28483150dee0314350856710a2216437686f310761d34321814d0c522e846088b650092013c69083851441039602c86d30da21b3c3628a5f14762a145438a7b0b5a)))) (q (q (ReplayFast.packedGroup 6 0x44e43848052978309cc5dfd1172296066a5dcc805176b20cc3184bb38b16214a5d8c7fd10cd2ebe14d8b2297571e1c3744ba98c6e11cc3024ba7870600125d1c18d19512d963ef846295772d947c4485fa24a0e3a429c18d23c121261f783d0908f136c233483f88220e4241ac5e1105b2f343fb482b84962aea412c17923e505260bc81489037062c8a1416b8d9205aa100c17b0401023e0bc808e8ef30c343bc481989fa46a240bc18922dd09f6259827c8f53140c3d4476f89661dba1c5c17b07151bde36486f690231b2c6bb47ff82f2367a3f9c6d323e91fbe16691c48f671b4c8d846478d96191a322c6cb0c8905360bc814c829705e40a5414f82f2053a35cc6c70d711aee36386ba8d6f1b1c35b40ab82fa02aa321c6cb0c851a6e364869a832f061c0cb438f86fe0e3a0ccc187033106560c38194816305f405840ad82fa02b22f2c6cd0bc903fe0bd80fe81f705ec07d40fd82f603f234ec6c90d391a8636486a08d331b2434c469f8d921a7a1e8c38107a10f4e1c083d2879f0e041e743cd87020f321eac38107a9178636685e08f031ecc3c047a58ffe1fba3abc7ff0ead00163d280048f271e943c947318f4a1cc2393c7a50e4d1c363d2870c8e071e9438147438fe61d0a397c7f30e5d1c963f987248e171fcc38547018fe61c022c1c8250b051f5641287d48f9b20943e64787904a1e1a3bec8250ef91fa641f87e88fcb20fc3f247ed90a61fb23e5c8530f951e7e429879e8fd7217c3f5480f903620b23a0c81b0e811c8e40d8722901720d440c4709906a1c22400c84910211bee42486fa8ff7211c41547f9908e203a2c1c8170b05156e405855a8a8320042a047f78ff615023fac7f90a811ebe3fb85408f5b1fd42a0435d8f5e0d72374c7ad06b90016374800488c70e0c23144678706119a0b7c17702dd05c60bb8170815f05f40574ba183164512133c18b04cd06be0c481ae835706240d541ad831206b21c8c37f072105ce0bb81728e77148c39d471b8da21c6a5cdc6d3236d1c760c1871c839f06040e7405b82fa016a5c6c6cd24692e2e0c391f896df0b4c8d540bd830602f205bc183016d02ee0c180ba8173060c05c415182fe05420aac17f02a904260c08108820706040814105830204120dbc18f036d1ace36886b28cb31b4c32c41b9831e06e20ddc18f037506d60c781b48caf1b4c32b46558da61952329c6d30ca519463698650834306340d0419f831a067a0d2c18d03491b0e36786c28d631b4435846af8da21aba356c6d10d591aae36886aa8ee320fc3b847b186ba15048e387b08f4f1e9c1ae4b6d86ba1ecc3d84b6b88720e525b4c035016601aa5b2c0bf24012d8e0c4915a96c316042be90b496bf00ec04c4b5186fe122c5a8478390be1e0a5acd1250eb92d4e0c5916096a313648c14b3ba24a1e3258fc60118411d6e0c3875a942b2c7c03d8a14811300bc0444b238c6e18c257cc37f07222bde3188af58f7620de40d88368337061c0cd484d90362132575cd6315c3352c2458d3c84d3062c13447b790921eda1c6c37f07191d6e0cd855b241e1d6a56dc6d30d9e0164616856716d12b2e2a384ec950f04fc5694a858daa1b4402c8c270cc22fca370c0330dc129ee1bf8da3223129de1bf917b2231214636886cf10a2212c5f8865f17dd214636886cf10a22fb253ac18b228129565138a751b1d289e52a8a2694eb360c2478ce294ab122c2498ce693b3276466b8ae1053634aa513cda7091a33ba511c0bf01e928861bf912c901320242334a1b8042024a4eccae105320a7c67049d7a2ca06ba4eac49305362f2a4e7c1fb0b71214660d866118392036406855a9097199c331805690831b441028be30cbe2f7a403c65f17291f8e1dc87e309be201a41ecb8d0cce2e6a3f1c7e31a09208e5c886611745201e64383ef1b6d1e6e40391348ef706248c8477780f601f458747138ab6449c1c646dd880e16da044c1590112001436e87128edf05e406282c501fd1d6630685628e9b14a424e473b889a475a39bc4550aa9178e36685e28e3b117405c471b8c321aba38cc6d105ae185432a415782fe055a37bc3150d3d1bce61e87328ddb13ec364851302ee0c24331811d06621d6434f45ad8a8a102226ac4b90a4e113c2aa44d18b0a175a244c5411a3a05ca1edc11d0cc6098c800438b895e035c07d437b82fa012c283814e84f705e41888049029d080616484b50a82318407d41cf897a04120a9cce301f23152072c76f035d015e07280570da21b3c3698c3506ea0dbc66681cf183217fc13d40e581ca0ec424440e5840201c402b86d10d9e1b4c61a80590aa215341ba836f02a6073c60c84b109a2159c5b783b70042008c00780e5144e2a1c0be844b015e0b2438c88250e7203fc063827b850e2f120e7c0570a9a11f20a9c2010da21b3c4eb837b06f20dbc1b3839d02a644bc006803b007a055417a8c0307b2073c10c83da839f4614511415380ae1b44367837b0a9a0dd41b78153017e04140e7828708fa09ec543415380ae1b44367837b0a9a0dd41b78109039e054c143838b150d134602b8daf0da21b3c1ba836f198e0a1c6b9827517890fc616381d4840308041ce820109120e6c0e7c0570da21b3c36981cf1869080636886cf06f615442a6837906ea0dbc10080bb144e0fc40848157150e2be426880c51832) (ReplayFast.packedGroup 6 0x196c6a286d10a8e0dbc1b382fb09e60554508883d0fc6208a1ecc37906ea0dbc1b38d290aa2151c649843d1b66162c3a3823303760dbc1bc81b115f6328410a800b144e35a442880e701d60f645758b8e944f15442a38c93087a46448bc8db30466162c0dd8d6915961d1c42880eb23e5214669e8747159615342a3849f144e21428c8cafb0aa2151c649843d06f20dd41b783671a5206c40c78ca1225e34ba649cc271aa20de41ba836f06ce34a436a8d4507021b3c65085d5230e08cc2bd8d3d192610448c84b578312124c14f80e495f7309c6a84a5195f62d5c06b8a50a4330a5c88b5217a3d601a290ac03b012534868978d20a41f2fdc0878af0980b1c4404348418da2081460286611081482e26d8464a40f00cc1ea5123a2460f32902d14d240744fc88b51e5a3ca0032403c65b03621b441bc836f06ce0f8c01f803905f60864411884b100d46ae02c859900ad46a601e80989013123c404515fa3fe174288ecb2b163603645214b358cbe2cd26bfc03907fa0f82682c6970f61309e6bf8d45184e2f0c8af8d3d235634141f392049a0b15fc6828c93223710448d492029a0b1b3c36a85cf0b16175410f857f0aca08cc88e837906ea0dbc1b38d691a521a4c890877b101606f488d8d050b4546ae69e8d45178615fc6138d7f081648141f391ab00021c4a902c137070d46f61f78c76a2bf356c613cd3d0da61b446a5915f0c362bac613517590be1f628afc54d0a8e0dbc1b385f5093a2bac6b484ed05ee2142123c625048d34de2c5874f1a6d2ee614d8bb89a6f1b54367858b0b9e1b54367837906ce10e42c582370ba134be6aa8d1703fe31da628c47f08cd2ffe01891bc978706c46aa4b67838a06b2570c1db0341289613c81988e9f063c2b146dda2be099a0d8c74f17fe34bc2ac8b670b0e0e048ba86d50da20de41ba836f06ce1b742dc85b7080e31dc0168a2504662b840d88d28944b101c63b83e703f628942a88547192610f45e1839d18a12b862058d63043e0de41ba836f06ce08cc21c80e71a5234f457089d914f534be2c386d50da216dc1f3840718ee00b469b818b0f36102c5b34c2b8dd620525ffd2051ad12d9e36a86cf22e51b7e1c086de96bb06f46974adb8b0a158a540cb5d1502212c56d4b5d8daa1b4c3688b671096197c5fd8bff0ace2d725b3c6d1150a30ac2b38b670cc22d6a615c6d30da230ac3308bf4a40b28946a28581070245d436a86cf0b0a173c20592050466324c01892072413062c69b5207944a35142c086d50da21e6c1f385b6a40b102c1bc8367046e447421c855b23ea34f2900cc25072147fe36a86cf06f20d9c11b84330b9d18b631b862ca3f31b54367842b0b9d47d63de838ca3e72bac42851f18ec6065a8efc02f0dc9475e0c68562a39748a43d751c78316156a8e2c4d908cd44d61c19134a37b062c3cd4c038052300a8dcc0291785457e8af8464a36f065c8d8c75d223e06ba8d6c8010add44a689481aea3570f448d4c7b70f81464668b81870e251d3e5128d448e071c0c3df46dd8daa1b442af86dd0daa1b441bc836f031a157c3a7518d83b606da8c2c58710a545ee2c4803907fe0f828bcc37906ea0dbc1b38d28a2eb1b5436785850ba145ce2c285cea2df16241f0516385a2195a8b0c3250431457601182d90211456e1a39145859e0aaa8a1c0990126094c05e51418fbe119a89dc48b07212cee59d9116a26f077467e81b903460b2c1a382aca26b123c611470d8e1a1f22896d22923a9449e24784629b6f04f409c4db1851e06e26d7c299035d36b614f81ae9b57093c0d04da386d60dc41434d9f84ae08626cdc29b04d1366618f824f06f9363e31b856e9b1317d430c868c9b0b0a6488b4d8388ae47626bbc3810ef535d624e80ee9ae7130c0824d2f84d6068a695c2991a3b06bc0de8cc09a1b20dc3b54cc19982068a682c1fb0341322e2478c8a9a07122c1c74cfd83ba06da67cd1b90d7533be5f4884699d711fc1ca4ce98be6097c12d81a099cf123c6554ce38ba6098404a4c1d891e3072670c3e7070d335e23f839099ab0b4432a42b388220e32157c2b306c20aba668c6290add33360e381ae99970a646ef4cc785be04d20f2c1e5198b0a940dc4cc184d6445a3cdc3d10f861e6a65cc58b23c132be11581e183c206da656c13302fe1552655c47308c52f9626d8be4991b0a6c6224c8b853e038a643c3030f611a2e16487b08d131a2c2ae86889907070c0cb4c7f8eae0d7263ed13707a92d965b2883898e31d5c3d14c6f8faa1fda636c3e718c311a41c34c5b8976195262ac4cb08cd312e3cf91d4989309cc0cd4c4584e6445a61dc2ab186b0b3c0774bb197621aea619c1bd034130c614781bd0371067e0ed819e985f18dc3024c2d96ca156a614c387184f11a41c78c25a302118a611c0f9183f0384396918a983b0a6c5eb4c1b8dca30663c8911685e70b3415642f185e20bca13fc27f03b2068a60bd117018e118a60ac275222d0bce179837c982319bc2b14c0f8652055a606c6bf0b9d302e41d92290d39302611581d7036d300e04e8052980310445104bfd84d6187a5fcc48b091e3dd25f8c45104be47625f7c1cb032d2fa623f840b07292f961ea91a1108d2f8e3ef876297bb08cc0db4bbf84e22efa5ebc47304ea2f4e2318bcfa2be445a5e5c21f178b17642e94bc3813a)) (q (ReplayFast.packedGroup 6 0x179c2dd405780ae366217fc05719590bc602b82f085fb015c39b428b80ae1352144c05723b9081602b91e28363015c8e6416780ae15520a9c05706f9039617e835f05fd016614583690511015e02b81531a79015e07280570b1e0164265836f06ce1b44367868905ea00fc1f2840b05be059c2fa8d5b06ea0de48d38d4b1ac615342a38389091612740d887bb072106c636986d1227e459c13384630bfe2c7a02cc0571a96054c5758d3d2312102c3c7405781ca059c2ae918723f234f41bf8d6900ae212c2058d4b15d6460a02bc36f06ce0bdc6b48bc300ae016407281670aba1b548c381b10da20de41b78bfb0cbe2fcc1eb8be10b3e2e4c102821480af015c07281670aba461c20591f91ad22f0c2be8d171a7a061c1bf871280af06c46aa805703f603940b3855d0daa1b3c2e891ff194247e42a8854d15c20eda02bc0571ad2059c2ae80e503621b441bc836f06ce1e6c10284cb100e0ff410c82f717291e6e02b8d690cbe081607281670aba1b5436785d123fe32848fc85510a9a08141c383b703b6068c39dc61108f9081607281670aba461c21991f91ad206c4368837906de0d9c39d83fd04320bdc411405781ca1b3c0d8837906de0d9c02b82050b360ff410c82f7172d1b169078b4a8bbf044456c448180521b921f4c7df105d059e0b380e50daa1b3c2b1818f22bd05ae3c9826682cf1634072415381ca16348fc412d88160e32095c1db0371049e0de81a281cb059c5e18d4503620de41b780e5024e063400485df042a05ac0368d2f237a24c2093c12b001a009c5e181271a8a15fc8c4812d2412102c6548c7707de1e6a072c12b0aa206c420480e51a6e1584428412b824e1b44367854706de0d9c05f812a824f337c09383e90da61b44069815311ca30821f4c0e5073a034c09389c3178615341ba91a30902034c36981270daa270c5e18599169e03541f444818daa1b4c3688a7f0b322a0a1f5c33f0d75054e5e189c32356054c315812701a61b4c368837506ce0fac2cc82ad17b10fae5e189c32356054c315812701a61b5436983e986ea0d9c1568bd482a7054c2408da682a7054c6208bc3138646ac28b8d4507d60fa436287fd10ce1ada4e1cd45178615fc07289c308fe0e54205843913ae32945ff8d7a93af03944e1847f072a10e42058d45178615fc2478c9b17fe35c24e1c0d3024e0394369854d0a8e0dd41b384a1055a2d145e8839d01aa468c53c48e58a9a151c2504851991e04b20b2c51f067e1ec2093c0d302ca049c2a68375020a35145e1857f0702151c1bc836f06ce352c65a91a7031612841568d630c4a189c5638a69018a30b2420c85d0d75190656f8b39021e2f7a20bca8b1612045c582412d8da21b3c2a3836f06ce04ae17a84ef0d11049e1b78167024e04ac09691ea82571b44367836f0d1204ac8f5412782ce1b4436784170d12177c093800c8bbf1b44367855f0ac21a12093c36f024e47aa20bc36f23ca05ae36886cf06de0d9c2af85610d0e04bc17a416782a635a20b2c0d323a206c42a88bc3040a1024021805900ae166c0a986cf0d8a05ac20b85df149628ec52f8177062a14240a680630e961f448cd89eb0de22164126844b00b61a740b2816706ba19043d745df882e05ac0d8855117860814204804300b2015c2cd81530d9e1b140bd82c9096a2104428816502ce23944e183150a1205343e8919b06ba177c3d749c3956a018c4fb48e582ce05946a28031096a0b240bd8bc3040a46ac02b80590afe0e0436786c5049a112c03d83d10f92270c3d8831511ca00124e1c5090a020e14574485180862a8c18a8509029a1f4442c83850d3a17ec5a14841882e05ac0d8855117860814204804300b2015c2cd86cf17b62c2c5518063062a1424502883d829a016c378874a882f15440d88bc3040a102402c80570b36034c36780651616297c06a841682d70dbc08591eb0216015c367854709de05b416f883d02d617ec6d38d451786081436784db070a304a41ecd4500662f0c8d580d30afe03942a6854709420e5420583d10f8a44fc6cd8d71091e2f920b5c10b0a8e13bc02b81531a8a1b3c0b584db1b4d05ae5798a7d059212d40b547e3900220cc2b78c310c61054e072839b02a51d1e0c39132840b46ac10246e78312275a0f5c1c70359054e6a881b11aaa196c2a384ed1a8a160407286d30da21b3c6a584d90e8e2a0454281530d2616642cd8d5b10820e741c286231a62208c5d2415381ca351436889c303d611a4670838122421f0c8a6916702a60f3217dc13d0e3e03420f5c38122d1054e2058c51072903966138d5105f6351436a86d30d9e15e40de8153043e039420585cf0af635da0a9c6d50d9e039420585d481cb35140a986e703d603940d88d3d1aaa35a467a838d0afe00cc26f8c7c8dcf0bec0d386d50d9e15442a3837906ce10f411b85d487b3178c04580ae83d7309c6a8837905f6069c36a86d306ea15e41d881ee82a70bec61386d50d9e46242c585d1043e102c6a886e71a7903960c682fb034e06246a283810daa1b4c2a6854706ea0d9c2bc81eb037a039c084849f055229544ec8a6901ca054c65e42fb8aa2151c1bc837506de0d9c649843d05f6162c6d98d2885f735a41ec8a270daa1b4c57d85790aa2151c649843d03620de41b79179031e32846908215225e47ec0d885510812) (q (ReplayFast.packedGroup 6 0x68a470c025097211740b34885849a112c2f144a7859212d407e8d0b015d128e253854309451cee25c849c8e3701e419d81728dfb0b3412881b303ed16fe1648642841713742324207841a08240a9419f840e082c0a9412b950604ac0db8acb1b56067a2acc3230e350f4601e842d07c104ae0958a830ab20f440dd85bf0bab0e542e985d50b161cda1e8ca8304620f422acca83159615640eb81dd0be6062c5658a830ab2076c70c812b0bb206f40ee90990ada204c3808017013616148eb86fd07321cec738809d160a3b0a39dc20f080e069439d83868dfb04ac2dfca55085610e421a81b08ab32a0c0db8255033f2a0c0db81b9068e2b2c0c58ae90dfa068a095cacb150615640cf812b045e4632095c12b1596156454181db11c22bac0dc412b95962a0c2ac819f0b7e04ac114918c82572b2c541855903b6067c095822f036d04ae5658a830ab2076c0cf818b234e04ac10c80b3110a00922dfcacb150623842ac43d1950616fc0d983d095d72b2c0c585bf0342068c10486fd8596469a2dfca831596062c0eb81d9234d15660c58e191506067c8498acb14aa1f041198c09036e33f40de81d921322bac409856d0ade17642ac909b0b0a174c2e8840b06920e342df81528ab3062c5658a83033e08cc67e90990f8216442ac89d70ba614ac1a4909f0d8618dc429909c8ab3062c84980010ab2162c2c690a1212a1bf4205838d0f721f0c1ea84d9212d1bf60c5858d212a162c8508a83033e08cc0db81bd160a026c00b86fd0f860264000818b0ab200ec01a8fe51ce2137c1f783d2960b08cc04b4aeb8316424c3de838f03162b8684f8a858916425a47cc58d08660f820cfca83159629540cf886f83b62b848c681b9034608c447c419f9596067c0c58ec321262a0c52a886f034206940eb8b05150a42542c6803907fa24bc6bf4a8584d6062c2ac841122360e341f387b500de0e1c38f813d08d20344798486f83163b0c5658207160a062c70c818b15062b2c10582071616469c1188afb1f2606ec147886f213e102c5758a8496871be400b4aeb83162baa58fc48d08c52c2e5658a8303b22c2c0d1419f95962a0c0cf81a315d22c2c604818b1506469c11881b696172a0c584c2cb0371067e0c590931d8639c45658a8314aa224c70c809d037a075c0ec81dd002e426438086f910261ed42b6838d0566176420590950b1a174c118819e9127076c570918d1812068c118889300ad2c1622e80ba95f70a9c0dd4a8589262a124a5c1b9068e23e61658056912721e4442c2cf037121e638e8024833f06cc1e881528257067c165812a90df21e447c889310dd21e64a58879010a22124a5c0791126252a579c1dd05a206e2541c18b0312418233fc5250cfe1b0a53cc6890d1e17d435949c98b9e175c12a91d8927b148425c8166927312dc0b3492f870e0f8c25f8523089e059a475c39511371484541489380fa01ec475488f8d26181a43ad1cb0d391c3e26c84648e0f069416981a087d30fa461743d186d62b2c0c5818920c2238470c893d1d86272484d83d103f60c9c1058e71016e027444981b9000206f40ee87070be6166444743d183162b2c0c4906111c2386449e8ec31392426c5798f3106420c8c49c909907a2102c1b4836b0e1e2ba40de8875013601ec0338007007242542089093072a12e40848a79113521d60c58e19002e1c04409856d0bb224bc20180bb10ea166c449470f8316426c7618e191ce202dc04e870f10ea166c2f9888e95e7069456549c99392062c49e8ec30b0a2b2c0c49061041a24e447085b90b7a17640c5818920c2426470c81b9037a15b440984070e0239c44cdc09d002d24f60c581890f824182470c1db15d11f0611981ba8e1f24f4470804911250f460c5818920c206e40c58acb13361c3c738820b07a11c3e0c58acb031241840ed8e19037a087c1198ec3013a1c3a1e8c18b159606941908f3103162b2c0c4906103b638640de80010ab206ec10f82331d861c3c04d809d1ce201bc03383e7000e00e484a83d10f821bec53c801895d703e47984ae983420c7c0d145bf95960834000818b0ab21ee43e189c90b7216fc2c483e707a242524e4cacb041a268619181a49337062c0c481bb20c106d60de81b4927307740dc477d8efa1e82497c939133624bc2cd89a0927324e42ce8599127924e649c859f13912b2e0c3818b20551c3e0008087002e1be43874ac781f20062502c637140a15ba55ac4c722b92a8e29286c2950b0e444f5c9eb01c1079e0f381b6950712e417e4a81863604bc8f54a7f8732059a53ec2570632054a53cc18b01ee03e40768f9294bf07740d04a55831634d2525c1830302076c0124a3b891a1e3a513c37f16ad284619185af0e360e1a503c5b906461aba502c7bd1025155e2ac85570db127de071839113d71cc43df49d98a4e059a4ebc5d10bae2fc40db470780a6005c37d87069387160426f83d491cb0e0489e485183120a5c894484b864a47aa411c5cf011a17423d9c2db0f65201e8e082028f371424027859f029a281c34f47378a521c4e1a486c28dab0fec8b746d3864e16d435846d189920b7408446cf84c202f22aac1c70ade30ac0d745518972131c078454d899204122a3c6b10b1613568f086b286fb132432c43798bce0dd41a585ce86eb179c2e9436f80da01a412c80ba86cf) (ReplayFast.packedGroup 6 0xdec5804c398a9e0b141608b011632185c3d94af18a9e0dcc42d86550bf2184c6c34aef8a9e15241b983650ee733b432a4717920205fc19683331642369c0b641138d2a043c480818314060c1c5f6824706e605d40bf836d02262c040088249058a446c0b68c39168e1b342258aef065a2c846d38b490ace1dcc8b580b101861c5c58c91c30ee2191c1f885f9142d1dce1628249002205fc1b683770086012409f841701fe087439c81910ee60fc2577c2c5049200441ae8aef00ba2bc261cc183140605d42e185c5167e025c58784450eee0cbc61c8d36a2372fb41628183021e280c1248011060e05d4363833315de2db41ae813f10d2017405885330d75044e34a810f17da091c08982bb05920b045908b49163234f46d58b469b6718543594dab821e060c50183070a9e0dcc38c865719aa35145a585650bf21a7442b8bcd1109369e2a7854906ca33b466a41138d2a043c089832f065a2c3c5908d9983660dcc1b282aa9aef1c9c35941138d2a043c0c18a03022609341bdc65d168d044e34a810f06f60c1c123854f02ea2db442d8113163235dc5a487b30bf218546a28d878d3a2d2a6bbc695021e044c58c8bed02ea0dec183865d168e2db43f3885b06da35dc35985f90c322d042818d7a822705d434a810f06f60c1c0e68ac317da030c08980fe9af7031423c4d778d2a0c1c087824702fe0db41bb8d4516961bdc34e85fd0b362c640b484168cbb154c1bb865c9ae303fc578c13f01610dee36686cb168e34f45a441138d2a043c480836d02261b242a38b4a82271a54087890314aa2fb40c18a03022600143f080c3060e05d40bf8b6d039a0d743f38ac30fa203ec1bd864115e22e4e1c28b4095e30dec52a81830aa6140c13d814f008646e42048c89007a2f0c23a8cbb091a119a577c01104922e4c07f469582fe1a545778af09ad3010c0584c65801e0eda577c17f06da1ac435988db19711c9e2a4836519d91a560bf8a9b0662060c4fa8bed0d220c246328aef059212d434a86890e4e15946b4823f049a2ae42e28aec9ad312d416486c902fe0dcc0ba836d16da211432385f90bfa0a1c560472785921b240bf818313ea05d42a9837723b22bb41268b6d06ba01748a9885b02fe091c393869b0d3e17ec2828ae51ab70e14320472782fe0ddc2a991d915da216c0c189f5089612d416486c911ba2a6c1238a5502ea16642c986411ab61a742a085fb0bfa05840ae880d00b603ec39391569ab705fc2808d5a8d2b1b240bf818313ea2a6c123854902ea154c1bb83651b6a1b0c0b6851f0d2a15948ec8aed049a33e234ac17f1536147c364818313ea05d46b48aed049a112c5b687b1108a1a543234d6982fe2a6c28f86c9030627d40ba86bb10c6219c43491c316da191c11f869515721ff42e3844515c5356e1c28ae498cb1a445f6854f06e6356c3448c650cad358e30b8ae498cb091c0bf818313ea0ec463280110aee2a9a6adc6910a9e15241b983650d8619542c585f50d19091e2a483650cb61b0c1234d55830627f41268b2e95af05fc598811115ad177e0bf85de9aa7060c4fe844b088a2cbc2e18b26946305fc0c08a310222290a6a8c05b027e03ea6a5caef021e2d226a2c10f0a122d2a5f6c17f030229240878a38848f0db432d86b1030605fc2a9837702da34c46978a19048e09341248bf316b619762ba91d8848f05fc569836d0cb61ac45fb8509062a2cb428f833f0d8e05d42a983771a8a0d745b68869108a46746a58bf323b21594123857117e9091e0bf8ad306da196c3588bf70a121974596851f030229c40c18a1913161b1c52a81750c4a12d45f687fd0c8e1114349824717ce0e4c6c34d4b82ea2db4414818114e2060c50c854f06e6112c44287b10aca12d432b8bf49a8b0604538854f06e60b141648b5b17ea15dc32b4d3d8aa60ddc2b991d89a6f02bc37886e898ff035415d8c7f02e534c60bf86670cc21b12697c17f0cbe177e2ef8b329a43122c6554d1799361efc1c64d0b8e7e048a67ac4c3021133b665c86c299bf01940ab4cbd85ae185c32c4cb584b202f2656c02f0009329623d816699430fec1f14c9b83120012649c44f0729165e0c38b8b04f2156c2cb860698fb0c9c127821298ef0f8c22683e498e3161c2fa86a30d1928461078aeb080e16ec50885bc9883462c391913f01a230ae08b8266984f085c4984c2187fa0f7a609c58d07c92ffe391876097cb1b5429183e297b70e0c8b447c586620bbc63881708f6f132c2a48d490f6e13bc5ed8003004e05fc0c1806700d2101c1f3836d06ee08540c680e71a82354c66d857f0126102c1e687c522ce119c24684391a752f6e5d287b79a92132c5f2840b17b62ffc23484650f6e1f625ffcbe507ae0e1a5fdc1ff032d2f6e5ed8bd9004e2f4469d4bf186e60d940c082ab01d92cf616f8266948b060452280d916792f965ed80270306024c5eccbd918e92f86245848d19d92f6e0c1817f09212f660148c9097ab060c0494bd183062f0e2168092974b35040188c90972f09c4133400398ea00b46a040018002000c2c09122972b052c0b78c3d0e892e4e56181cc971f147c19f817096af0c5434e4b4f8022313a5a2c6e304d12c2e03c8c6696130b4c5844b058aba0c7c19185bc95d7083c0d24acb89ba119a10dc57905ae182c1434217842e0dac10d4a838596))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc2258445165e2c9c2e185c70a8e05b458685df067a08fc18a8cf882d3044c51881d515ae12d416487ff02fe050c54884fd030627f4123817502d205b428887fd0a82219c33886bb06a21a5c008865d15f919c60898a3103aa2b5c25a817502fe050c54884fd0ffe05a40b685110ffa209c42c8867030627f4123836d165e221431c86bb0d6e1ac41a686370d3a177a0b4c7ff022628c40ea8ad7096a05fc0a18a9109fa05d433885410f2e1ff442182c911e6060c4fe855306ee21d4593816923b217142b2815d161a191c2ef823f00fa17ec0568695165105a60a18875164e1ffc0898a3103aa2b5c25a817f152213f40ba86710a821eb48c987fd104e0b2408a818313fa23d452a854f0aa62cbc6aa81690bc21a5c00783b7071210542bf913290eb1ffc0898a3103aa2b5c25a817f02862a4427e81750ce215043fe8827059204540c189fd11ea29542a783730aa60ddc2e185cd165e35540b485e30bc2159c57e8697001e0edc0fb86e5085606ec3c8828f04d2156c2bf8d6e8d2f1cf43cb8d708ce3044c0a1850d0a1e2cac593863b8726153c2a4849c82d315940a18b2f022628c40ea8ad7096a0b240bf8a9109fa23cc0c189fd048e057444285df103e0c5491481690dee17ec2cc8671165107563ff814311e6044c0bf863b0d2e07542888aef02d91ffe0a188f302fe0db436386c902da35dc59946978286044c518854f06e612cc59486950cae08746aa8b2f0c76060c4fe85650aee2bf400880b100ba209c2f14695830627f40bf8a91009619c61c28b24843b154c1bb821c8c77060c4fe855306ee112c31d41d5822605fc0a18a9109fa05d42a983770ffa1ebc42c87752336415c0ea863b965e08762b891d883ab044c0bf8143152213f40c189fd1462091c2a7837306da093431d85f90d6619642ef85650dee16642cd8b25082e07541c28b2883ab060c4fe817f15220db41bb80c50c021ffc5898043043a06440ce8afd00220b140ea463b82fe2a441b68b5716661acc30985c99af62ca22e0c4f909ee2b341c28ad086f7210c3234143830605fc089811113de170456a844b049a0dec0b686c70286144c51882470a9e0dcc0ba836d0d7621944338bcd0bc6159431c86b10bbe13ec3fe84b515ae172432c463986da162c53c45c98bf22184914886702ea05fc27d869d0ffa0c3c2598abd0c2e2b422e0c17f06f605b436381430226044446785131462091c2a9837723b215940ae86bb0bbe1a24431886710d213ec6da91c30b8215c456b45c1830605fc4f78175059212d432387fd0d2e11145b68acf047e171c55b437b8286060c0bf8113022227bc4678513048e153c1b9817506f62b542e285c30b82057455b8acf012e1a542ef823f00f2111464e8ca70d9232e46518655193e2b5c31c863b1a090dee0a1817f02260444467854f0a920dcc1b2837b0b921dcc56b45c9830605fc08889ef156e01e4225824d0d9a234408d8513146229540ba84b50b921ff43d68789104e30f411385e30e36159c06a91288b9305fc1b684fb15b21724358437b86f6044a2e4c6710d290dee0c1817f022227bc4678513146217242e68acf00f61a541bd8aef15ad0dee25a837a8d2b05fc467836d09f613dc56c8ad10eb21aca1bdc18302fe27bc225824d0d9a153c0ba85530ffa1eb42a0882723261e5c2f1841b015e15940afc38918c9050e0c1817f022604444f788cf14620d4419f815f02b60cec19b816d156e2b142e28da715aa2b5c22584a700223664552411382fe044c596814317e60dec26ac33f067605b42e28bac86f705fc0898ad3165a26240a18bf302ba483c18a8509030229c41bd8bf5096a0b2426a81831432091c0ba869502da147c35d886710d21ff45b68445047e1c9e5f385c717591a560c18a19165a05d42e285c3175a2f9c11f851d088a1ec21f5c51f07d505a6605864682bb0db42a341438302044c538837b17ea12d416484d502fe2b4c0c18a19165a05d41b68377049a112c0b1920f0d66050c02d830d062205040a28bbd172245ac008816916b5050e4c48b2d02fe0cfc393816c80b70574225824d0f620d740a1814700ba454c02d815901f50576126815c82c7093425a82c9062a1a540aec16302c205741ae805d22a6354234ac3150a12112c12684b505921ec42a0815f02b61e5c02d813f04010dee26a811313120604538817f0306286459682470a9e0dcc676837b058a0aec1608b5b178e2ef469e8da717e605b4225851f0caa0604538817f15a62cb40ba85f90c2e18545f5920f0a0612cc43a44d582262624596824702fe0db436386c9188605b4907867109a90dee0898d3719da0dec0c08a7102fe2b4c0c18a19165a091c2a7837302ea0db41bb835d23aa073402e915324521dc45a48b5b00221dbc5f586950d66196490785650ae2142437b81d517e60644225859b01622e44021821c9693044c69b8ced06f6060c50c82471a7a2d242258bf29a6f2624596817f067e0cdc0b68da7178d33b60bf811315a62cb41b6830d062a2ef46d9920e96930604538817f15a62cb42a7817506ba47548a992290f661a545f58503096603143d8815d01f51a562fc8613241e142434e437b83062864124824d16b634f45f94113848e060c0ba8bed0d2a043c1838a03022614f429c84b3096a2d045a4871715e230e45b68249049a) (ReplayFast.packedGroup 6 0x112c3208a790b66105c024880680b7047c0898373030605d40bf836503022cb45388a19021a023c13d87750d9612d40a08c7110ca05b419f851f00b62fcc0a28be70b8e2eb411f80790dd231fc3c386b7044e069c155414582ea047c596818314320604538827b0eea1b2c25a808f021a05fc089814118e221940b6833f00b62fcc28f81950b22111403d8145048a2e442d886c50a121ff442c86a0828b1ba43d886f1028e02b20a0c18114e209ec3ba84b50d96023c086818314322cb44c4811f022605d40bf836d02822fcc0b1805b17ee0cfc357867102d90506596811f02fe135413d87750d96023c0ca810d03062864089859102ea05fc0a08b6d028a216c5c88049190201bc2d786c50a121a820a0c18114e209ec3ba84b50d960654086818314322cb408f81130b2205d40bf8245047e2e445d681410b6617143628bdf02da142435084490a3e472a13dc08f032a04340c18a19023e044c2c8854f06e605d469b827b187e19642b287cb0ae22fca13dc11f1a6e023c0ca810d030628640c08a71165a044c2c8817502fe31c4432816d0d8e21d45f9824d00b62db429c84b310b62fac350861317ed023e0ca810d030628640c08a71165a262408f81130b2205d40bf835b05760b2416086b70eea2ef46d3816d0a3e09ec30a86170d8a2fac28484b3018a1a8404788590092012c3fe8b910c82112c2d98bf284f7060453882c90eea0aec35b854f19a906560c08a710a9e17e40ca82bb05921adc66a8774832b17e40c08a710a9e0654062847d17d506560c18a19032a2e44122810d030229c408f8175061a14f429c84b504f61dd43e88d3706b90c3608f817f061a141c2818641070a2faa186c1831432060453881951722012412285f9021a2cb408f854f02ea09ec5ce87490fa200445618b5b01f61ecc0ad87750d960d720cac5f9030628642a7837306da05043628145049209345ad8bf30fe61dd42fe9213177905160a086c5030628645968113028a2fcc2d98bdf0892012c0ca86f1015a01e403d8726832b060c50c811302821b140a28bf30b662f7c025818114e20dcc1b6874b139a2ef4146820f18e905163648183143206045388b2d023e044c2c8854f06e605d40b1844b0eea196469b8565171a209c414805d142e1ecc5ad4141821a060c50c818114e2044c2d885b517e62f7c025850702821d2c0a7814501862ef20a2c37306da0a1a0a0c1831432112c12681130b222f342f0410d823e2cb4086818314320604538811306aa0d5c1888145061a050418a8b91177a2fdc2d88bf30c1e00440ca8b5b0bf22dba307c1831432112c0c08a71022616442a780b122d6017425984b5104e2fac3ba85e50aca32f20cacb91022616ac5de8183143206045388989131629540088b5b0dca06743b181950ac6183c68f47e78d4211248e547cb849a112c554473d82fe060c4fa8ad3023e044c122824d156216c453c460d830205fc51c860d0c1e2b9456080c7196d1a6e2d78d2e8d33112c4168b8c88ef112402587af0f960fca053c17f023e044c638869b02d20444432816d0a221b1c0c189fd09fa28c42fc81750c2618545948b130966031416080a682d3047c34d8a31022631c42fc8591030605d40bf89ef15222194289816d0d8e1a64309861515a22af427b84b30582031c053ccd309be137465f84770b1205a43f3905718d21cf43d780a701fd1a660bf8a91067e144c2ef8d2f09f62b6434c469b822631c42fc811f0b2205fc08b811d10ca05b4333851106662b1455083090d362b66420884e958b06040bf8a290c26185454b8a8f1513031c6694a7982fe2bb40878b46942f004416280b1028a2db243ac54f06e6195c2f3811290cb15241b286c28eeb047c3ba8bf48d8b047c0bf86c4906b153c1b9836d018a030c143847d17751ffe8aa81ae8fc7043c560477582fe352a35bc11f02fe2f1c58d811115891a5601c83e28d1718dc3f146718b0e304232ec5af0b9d18ee2e686888c73161c2f385630b2619bc2db45938b0a179c2e845478866304a1f8c24d0bc1091e126844b1069087625a868a83ab16240b4c03907fe0f8a000c0010dbd057624592008287050c33186611699050e59a8b2c823f05fc09a8cf2822705fc09a8cf30a9e0dcc0c1817502fe0db40c082470226050c08e8117145227b40ae8a9d0d9a09342258169023e05b431c83330d621aec550886110ca217427d830924522f343d6869d0bc612d42fc85650cb22a7a08fc1130286047408b816902fe057454e811f048e07542a483650d86162c0bf818313da112c36688c1118629540ba836d0dca47843598aa109f60c242ad87af0b2648a434f41d582fe060451488c1096a2bbc54f41698286044c08e811702fe143c54a850d0c762a620aec1130286045c08e817f02ba1444287816d0b862a520aec1130286047408b81d502d205fc460815d15420c2427d86c9048e05d43fe88590eea1a742fc817f1182154c1bb91d902ba2a842b2818313da0604514837306da087432e8a9f151217f4008824907e2285c54741d5830205fc51484b5043a2a7a0b4c1430226047408b817f1182057455083090d92060c4f681811452091c0ba8533088a2a542e185c7043a05b45468a9f066608fc1648cf88287044c123818302ea05fc1b68a3102862a444fe88f30ffe075456b82c902d2)) (q (ReplayFast.packedGroup 6 0x153c0ba8553014e2cbc2e18d530b8a2c9c3d68541161a464c34b807d02be106a053c59102ea091a051c11f00b628c404781130b2214cc287850d164e2cac05185c3165e05fc548818313fa0b2425a854f0aa60e4c1f8882918ca1a5a051c5330b22159405185e50bce2cba051c4d702fe2a4427e88f30b220db440f92290dee177c33886ae811f016c08f854f011e044408b8b3101561ecc02d811f011e044408b8b3109fa044c2c8817f0bf231c443280a702da177c2888d2f062a1a84427885d01460d4435d40a38bf2023c08f805b022e044459880a70bbe0c5427e81130b221a8442b8bcd0156060c4fe854f06e6195c2b285730146179459740ab80b6047c0478111022e2cc40c08a43030627f427e81130b2205fc57e8011015617e46388865014e05b42ef8d2f062a1a8442a8ac30ede2ca430b8b130186334a055c11f00b6023c08b81111662153c1b986548147112c2b88b2e811f016c08f808f02fe2b5c08e8a9e811f016c2a7837302d2195202dc11f0a9e0dcc0c1817f00b62b4c4fa808f049209345538a7901461dd42b986568147044c02d808f023e05fc569818313ea093453c80a304922a9c11f8ab906b22a6c0c08a3906ca12d405580fd01a603543f78ac88157016c047873d0d8a05fc0c189f5048a2ac4089811f15a6093453c85b315be14141ab85910e6a48a40a0869e814b05640b08d0701f9028e0bf818313ea0924553823f15720914558837306ee003c05280a30aea07e40fb820f0466319a047c17f00b62a6c0c08a39030627d456988db023e044c1b9836d0156023c0ac814306aa0c14170830315622b042d5810d0eea12d40a280fd00222a9c0ce828d0c1a158a0a2c17f00b6023c54d818313ea01e455c807b15c61734569811f02da05140b0833110821cca0a1c17f023e016c055808f1536060c4fa8079157201ec57185cd02da1b1c0ac8ad30662060451c854f06e605d40a381630eea050c0e68ac301fa12cc32a861315c9058e25a82c90f55051e0a2817f00b62a6c0c189f5011e047c0b080ab15a60cc40c08a3911b6044c0ba8011154e051c3ba86cb05921e9c42e81630b0e1aec608816c828b05fc02d8a9b023e2b4c08c88dd14aa0512047c17f00b62b4c08f8a9b0232237452a808f028b196c432816d0cca44ca047c17f00b62b4c08f8a9b0232060451c818313ea237452a808f00222a9c3728763028a0c141818ab1032e2b040ce8d12828b06040bf805b147202ac0c189f5011e004455381470eea0b243658ad315360cc446d811302ea0d743d3875710ba058c2c38c1102fe016c5698a9b0662060451c811f06e605d41b2816d0a3e05cc63f80d30289058e0bf805b15a62a6c198811f10ca05b428f86ba828f06040bf805b1472044c2a787b318e218543098ac115122b92047c0ab011e05fc02d8ad315360cc40c189f50226153c1b98175015e01740a387750caa050c38c8c711582310c181835c828f05fc0c1805b13ea023c54d818114720dcc1b284a701a603540a2c2ad1591050e0c0817f00b628e4160810d158102ae0bf805b0d8a02ac2808ae5023e14146ad40ab8d8a02ac0a0c65b0a920d940bf811f0d8a016c56986610d8605b2055c17f00b62b4c18486c9011e2a6c19881811472236c08f81130b22153c1b981750d3e216442d8b6d05760b241608ac90eea2b046d3816d0a3e1ff42598d630ca9023e0bf805b15a62a6c19881811472060c4fa811f022616442a781750a7e14ec224844b088a190453c8ae30b6616bc3628ab3011e1a7c42d8b6d058a0aec1648aa715921dd42b99162811f047c0bf86610113170c0b6405b823e044c2c88a550306016c5f6810f1406240c0a08143011e0d3c174832f0e2e1dd425a81450d8a351437b885510ae216c56186f1028e03fc34b80fd027e111404480aa828f047c02d810f0306280c5f681410286023c089859105d205146a286c50dee215c5e6832f161e0cb4590800f00222c0437e85650aea2e3453c4145823e016c5f6810f0282050c04787170eea12d40bf833302da0cbc587832d1642060c5018307022616440ba814514f2112c0a384170b6a2ce4025850702c6209c02e87cf0ffa02b41f984130b9a2cfa0b1c1831406112c1f8414788960124101877f2382017440f80b10bca003c00885650dfa2c020a2c183140605fc2d785b1167201bc0258c748287060c08f805b021e280c089817f0d9a1b2453c8b4b0b5e16c459c806f009630da0a0c183023e016c0878a03047e09345878a790b8a060c08f805b021e280c1268a79022605fc12284170b621b1434481431ac9023e08f805b021e24041838bed02ea05fc1b6808f0a7212cc25a8b410eea2bbc61c816d16da2bc432d8d310c261aba047c11f00b6043c4808bed02fe023c15d82c905822c843ba8b191b4e05b40868d3110ea36ac53c410d8a9e1c62047c11f00b6043c183817502fe1ba45b691d50f9a2f3442d808f021a05043d885070a062e4c3204141823e016c087818314060c1c08985910a5e178453c81410d8a1a7c0a185c30b8a1ddc59f41418306047c02d810f1406044c2c8817f0b6216bc20b8b3900920fd2086c17500b60c1c8ea808f0dd22f343788183023e043c50181130b2205fc05680490096105c32085b307e229e2047c183023e016c0878a03060e044c2c8817f0892) (q (ReplayFast.packedGroup 6 0x155a151c3130f3507d62c48ca083e707d41b881f2854312d42df428d807a2f0a13dc039184106562c2837482eb16141bc416d8066270a0b4c5090ded058e1928cde82c300f45e8415f85ba0df20adc45f0d9d051e16e854c828b0d1433f41439a0605062458c24823f179c2bc411586c60dc41544113889602b404583f0821b11cc5ed40ab89260e3a054c24f046d029610781a0814709441a381b3046d023e19e84af01b218ac0d480fd05461e6439940898d060bda02dc17f0226164408f805b0112045c08e80a502da028c047852f0a66143c54a80a915420c2434f8857179a05fc0c189ed0b860fc454e40a982fe047c052816d00b6022408e81170226230433888648147196c432408f82fe047c052816d011e016c04481170302047451484b5030627b436581130b2205d4054834d065e2a3405580a315421a7c42c87fd0896171454e40a38226023c365811f00b6022408b811d030205fc51484b501520d34052816d015604543c08351030627b42c8817501461fdc5e681411526050c0868416828701341014141814616440bf8140815705fc460836d09f613e427b8aa115262a5c2d486710eb21aba054c17f023e023c02d8089022e060408e8a29096a060c4f686cb0226164405488290156105c1828245022a14ec27d84f915422a4c0a0c5af0bc22a7208ac85b0b2205d40bf85410d3e028c55040ab82fe060c4f6817501561504224844b152616cc54e40ab82fe0452054c08f023e016c0448117030205fc08e8a290592060c4f686cb022605d405584170152045627d84f9154216d454940a9823e05fc02d8089023a05d404786cb022e060c4f6818114520b240558417096a044c2c880a9154204362d88247153902ae182824516d902a6047811f00b6022408b818102fe047451482c9096a060c4f686cb022616440ba83090d3e2db442c824d048a1ff454e8417089216cc54940a5811e047c02d8089022e06040bf811d14520b2425a818313da1b2c089859102ea199c2888333014a2a8427d83090d3e216442d87fd16da1124225824515262a742d98416814b022402d811f022e05fc08e80a509f213dc5498385152d0296089811f00b6022408b811d01460ccc2888667011e06040bf8a29096a1b2c0ba8bb0814705fc0c189ed0892112c54985af1539022602d817f023e044c0448c7101460444432816d0a22060c4fe84fd011e28c425a86cb0b2205d4052847709be136c6d440a580b6047c051811102fe044c0448c7111e621940b68511030627f408a84fd0bf2023c51882c9096a1b2c2c88b25014a02a42d985a7082e0c440248b9d01862c4c13e85630c222ca2054c18313fa05d45978d55089602aa053c0c501fe11e482b8734814b2c9447a818313fa12d452a80110dca029c41d838520ae1722051c05b02fe170402d811f02fe2a4452a818313de28c4051811b11a21b940088113011231c4432816d067e144c2fc808f059212d4365859102ea02940538843108a1ff45b6844908962b3456a85b30b5e2aca053c813059212d436581750c8e091c2b640a582fe060c4f7811f00b628c40518011154a2a44089808918e221940b6833f0a26023c25a86cb0b2205d41268245047e02a456a8aad156e1eb43fe85750b621e6442c85df10220432051c17f023e044c0448c7110ca05b402d8a910a26060c4f785f9011e28c416484b50d9616440ba80a3014e2b540528357048a2ab42d985b1159a1f9c2ef40a582fe05d4518818313de2a4428980a715aa0cfc052844902821a6c56640a7849a112c05240a3823e044c0448c7100b6133c6b24089823e016c04480a3022205fc2e04089830605fc02d811f014604444f7808915aa144c0478a31096a1b2c0538112821b05fc02d811f0222234408d808f14620b2452a837306ee003c0fb86fd0dca069c35b879101aa099c1504089830605fc02d811f014604444f78513011e28c416484b50d96044c2c88175028a0224552810d0fee1ff43e6885902b62ab41228147159a16bc0a185df1566197c3d8816d0676171455b415b828a05fc2c8837306da16c42ef881124262af20a3c18302fe27bc02683f4828705142c8817f0b6616bc559869f0bbd043602d811f014604440bf818313de023c51882c90d96044c2248445159a2b3c2d98aad0b8609140b6833f021a0502044c113023e016c0888145030605fc4f78513011e28c416484b50d9605d40a18449088a2b3456785af0bbe051c32f8088828f04440bf818313de05d45188513028a050c2248acd0b5e177c2d98ab3002209242c881410d3e056c42a8ac301f905160bf84fb09f2177c2d78acc8287004412480a5814a15043cb80ae8283060c0bf89ef0b2205d429d8449159a16cc2d78ab30bbe2db442d869e8147060c4fe811f022605fc0518d55048a08fc20b8b0d0b662c9422485c50281028e02d817f152213f40c189fd011e047c51882c90d96044c2c88175014605b408681410892112c2228b25165e2c9c2d985af0b8e105c2ef8b0d06221a7c19e912c8283047c02d817f02da144454884fd011e28c4365854f0a920dcc1b28181106a080406982ad09424472086c36d0cb61abc69740ab8d2e1502051c05b02fe2a4427e818313fa023c08f8a31059212d436581130b2205d405180ab0aca179c34c8b2e815705fc548818313fa) (ReplayFast.packedGroup 6 0x30962468c2507920f2c51d4c25831628841e2837895ab163c56a48f58b1e23d2603cc25205918c66038630987f1e741774c39852e3472093c12704d130de0bc8c36824f09ac1318126986f05ec0664c2d9fce02fc7ca4c27834606940ec819e81bb05dc0bd80dc984b21bc70d466b8d8e1b243354c219e1e02fc77f4c1b8066136c1bc4c118afa42a2605c2eb22e1300626d90ba97ff42bc2c090a297fb122c5654bf78d4616da5fac02d1cb91c9e0ea83ff041e1c9c5754bf384ba02ea5f6c4db0fc21f24677920697d716047d14be7961e30525e4c26b037a2f225f2c1c521952f7e7d080bf1fe52f4616682aa978f16047a04201840200625e1c00b19712ef641a85e716352eee0058bb98b0e47825dbd1b522e12ec63518620975b00a47284b9d9f3602fc7f64b9381f203825c8cfc1017e403a5c6cfe1017e3e3a5b7c4ef00b52d365a6898a96cb00cc0178ee896b742c45abc58121892d360c586e496972d848694afd83162bf25a0c2eb21a5135e0c58b4085f30d941b682f909ad2d2626d9084968f09d426a47e38fc606625a2cf7f053641ba589c29b162519c633888dc968319044064b2d805e0564596918a967f42ec2fa90b69673186c59ac32305052cce3638bb096633c5405f8f08965f18d45fe4b2d8e5a038a595c58f07c90f7e2a2845509e20f7a594cf7f017e3f52437ca4b10dd2c9e7e48b25817e3dc2590c577173521a637a88689613137c1e9494b99fa07740d1894b0341223e13a888e824f049c0d740579612015a58cc18b22ca2c6258fc0311d912c6e21c82330baa1f0258cc29708262d740d74865831221922d3c58d0b4d2c5e2bf90ba96273db414b8fe096230bac81d4b0f8f161fec6174b0d852e306a580c317050d2bf614b8b4495ef09d42094af1880a059a577c0f9019d2bb6019909490970da4082470b8e16066a21bc1870dca212a212c437084a059a571c1cb0ec6237256fc4391d792b661b1821495af10d41ca4ad589d60f8a569c76d035d2b462bf8f34906b10e41198bdd15a220d404b4ad1887208cc5ee8021012d2b3e247829b16ca2c8a566c7df10712b2611b85d2958b0d1c11b4abd8c6e123c1f943d182c20f4255cc48f07e12ade0038233156710e404c441598de1052550c2eb215d133e0ff91b887a30f4421684cf07291836019860c8dc31b845504ab188e61192556cfab017e3fea3e5c48d06fe156c3de87df0f96119c1e391328fbb062c3ee4aa99f2e02fc7f4482990523bea4fec9fd1df115ae36686cb0ad52a9e08580c0954b0f142334aa1891a211a301c6c90d96180a54fc17902f6032a54ec7df0bc92a5e1bf912b0f651c2e3858762952b09c479a4a91837a2142546caf701552a267de80bf20152a0e0ff8f9c94ff3ea405f8ff894ab29547984a798816335a408c811038a1d9c8a488dc94e33cc413c909c94c709e487a4a619f2602fc7f24a5583fe2e2a521c7b323022c7a50cc71f0f151f7601787dc942f452c13349fd817e3c2a4fac473163d27be13985e493b309cc1388f3c938741ac0ff8e668a7f14fc8aa881093171e44133492fa3622372481c76d223123d627583e491bb09c40cc48d184e2230614b8893838621d68d8819890cb00bc89948559fea15f47f7484f86fe477a425c2710bc920460e28810907706ec16681b6906b09740fc482da31e322a415c37f1959076e0ed8bdc905302fc786481f837a36ba408c297035d201e3df87e10a991fde3fb8fca8fdf12343f787b28fef02fc7b941f9836e06ec16681f88fe741040e3901a8fdf460423347e784e2104a3f1cbff019d1f760028c410fc211923e7c1cb0b830d342e047cb891a0e422abcd7f07fa102c2ab86948f6712341c747ab898e04123cdc52309e51e660198eaa84c3096c130806a8f2f0f943c0c52109e11dfe29c8ec68eef05fc0c180668def0c8418f86f706d60c8418f80bb00cd1dd61f0876f8a4613c23afc31705091cf6763857f1d9905960bb81648b47066c2d1880b0ebd1c9e8f3806c8e33301c59147178f7e0e3a37bc06d08b2019a179c1bb05e606da367c84b00d51b1636286cf151e045c58c46cf823a1f8a362cabd177a044458946b787ca31dc4ec469fa2fe0bd41a181ba8d370d242eb4699976e2c4406b8a608d071a0c58b80d514c51a5e16781048d07036c06c8a408c23184474e82711db519fe0cc8671a4061d8232fc80f0c0919063b287930bbd184613982791d29183e13985de8c1b136c1e945e58ec61e442efc199037a36c488b45c989160fc22e0c763033116fe01980048a6714cc61745ab88560e522d4c2731b09169e215857387ca23ac1f0455789961e3a2a6c391081631541f245418f920f4a29fc273243114f6188880c8a7316047694533901e1d82286c4d90b022f6a27dc2eb09ba2d4a26bc4f100b5135617584dd0db9133e44d83e4894f3b4c2be8ecc88ef095411b444983f601b210ec17b043905963638164882f05ec63f4413831648121f9c18b17710fc61c18c2c814f12cc053437d82fa1f2a123c17d048d0de60c587dc86eb00c4600435b830e451a17fc03705fd0d66365882a811f0ae40474357831632b21aaca4b11250d461cb8a7e869f24bc1f0434d830e1b92100c6cb0401044e126811281130c64044431186fe326a186c2cd15050ba61fd8be485c3063461342c18052)))) (q (q (ReplayFast.packedGroup 6 0x36ae09591b89b53016c1b6836505ed1b9609586e49b4f060c11980909b33132c16f805a85ff153c2a4836d0aa60d9402d82ff05e9362617a805a8d031a043a74001825616040004d8784ae07da6bdc39d073607da6bbc4c3020535c638f8aee9acb097405e47ed8fda138a6b1c03900191bbe0e986ef108922b6456800c84b309641094d5b91e600326a9c45900c210225a4c19316912b4e2408ad29857095c8b047db9a161f6a5c5c32102ad181e1c186e486271a8c2c38c710d0e1494277416988e628945c5915701a2181c1218313040646ec0b44c0da24a340a5a3c473168d1a661188afa8d071a0c34c4bcf8a4a059a5cbcc2b08c92d265a48fd31f9e13647e64b49a0aa137c26e9050968b2d148458fdd09be42025a2cb4509ba13647ed4b4596923f8a59ec4b909412cd63cf82ec91c30c0c15f87a68f170dac8f5472588e211b43fe46e3a22e1e3489280aa8d230d1c12a81528cc71314328460d8bea188430d84c50c19185e21a8c0c85f7179c0c2c5bb0b6e0c9c357413985f6152c2a2813902d70e5c24e41399ab6063c830816b20ce3c9409c84cb08d211943f08793222e0a3c3eb871f019e03dc005818485f705ac2348d5b0272132c0c78d2700160a8c792906708ca1f5c38f80cf01ee03bc37142a3896e14840b3416b8272063c693816b05f614840b383a9031e419c0c7818d203241a409c82fb0a4211fc6ad84cb1aa6349c2b084670fae4524151861f0c360c8c0cc81bd039638245a288e0854705ac6a986170c2a0a8c324c2dd0cad185e0b58d530ac21884306c2d70cad0bee17d818f02d6349c17e838685f7063c830800b20ce356c09c84cb0a460e54831906f0dc6122c17d80f4889317642e742fb88ce0a3c5e742a382d6356c09c8d53031e349c2b0862112c2229c79280c511960e1c194815705fa47ac20384e90d6105ae6a985610016063c0c6816b0c36187c191828305960b5483384b9030b03c4371416b8016063c25d8d710dc6419a09cc18f1e4a063c830818d203215842af8271030a41c409c87250f2205ac59e868e82d704e43918761031e0614838818d2032418413882fb0c1a00242af816b07c641946a98d2705460b7c6c48c7112ba41ac1dd895f033614ac2ce8ca508b6259a151c1390e4a1e440c7818d20322e5c8304139831e063480c906104e2183423480d10272285c6a9860d031e063480c906104e204f40b582a30c32066c0c7818d203200242af81fb00da16f44e142a3831e0614838818d2032418413882a30012157c0b583e320ca354c2b0861d12ba1a8c83583ef089104e609e82fb0016063c00482df022e04e20c2c18f031a406483082710c1a11a40c28723227e03443248266830b063c004855f02d60f8c8328581070206148a642fb8c1a11a40c79061031a406479282710c2e41c483384650dba1f5c17d86908c9304f434846179aa618340c7818d20324184792827112ca11a42af8d8905be1b74833460d82d60e1a151c16b070e063c0b58d5320c2063480c8617054618344ae42a39aa6185c309818f1e4a11a40c780090abe05ac1f1906520c2063480c827112ca25ac331906709b2136c13387910f161c948a480d10546066a0b5c18f0c9241940b585610016419c37190610012157c07a80ef059e0aac1a4834102761a3c7ea907109b60bac4c4464982d6063c83386e31aa635946b186491669358e004855f07ca31dc0c78d271ac53596004855f07ca31dc0b5818f0016419c3718d271aca358c59ac00b0aa2354c2b0818d1aee186c30f82cb166935de23d8d529acb35946b8c4c901dd35968b180f49ac710bc0b34d5b831e41840c6860d20312d1616a82828dc7063c7bf906120de0abc5a2848f12ed1a460c790610016002416f82eb027304e47ea466d862e0a0a306c2711e4905ae1c2818f0012157c693828b07ca419422a84b902ce14a423f8d5320c21584833860d0c421a14135907109b2119c4e389c50fc219840b5460d831e00242af8d2705160f94832847f07ce002c34886e320e213642c084670c1a1f6c7ea919502760b7c33646e3831e4184004855f1a4e0a2c1f290650702115425c81670a5211fc1f38d53031a40642b0800b030a1a8c347906b08120b7c2bf860d1faa04cc0308f25012609c475e826700621b8a306c847234218326aac5290d1d198e16f8561031e157c34886630d1a41c26a9c18f20c2063480c906d04e604dc83380591e4a11cc4b04d5185d641c26a5c05912b111260cd84491ccd35161fb83e09a7b00a47614d1d9a3a392a69bc0291cc534c601f8fc8899f445c1388e92830f061c2674417866e105a1efc44f07bd345e1bf86e48b7f0e042df40a78a06029a1bcc38306f1091e366824686fb1b341be4ba786fe345a0c4c189174d1e66018879885d316241744ad5807e2b5247ac03f11e9165e41785969a5f00a47674d079a0e19fa68ec0291d25341e1388f329a0b139c1f24cef8072169a5e4c1a517920682676c25f0be5337e2fa85870e9d335e18c82f499ab1a8c3424cd3838a46da65ec40b07b932b60c78b0d8b1e47820c5c18b1619329e0c7915087a300f41e84ca18d4646ca645c58f191644da64ecfb7017e401a393c0070e4d322e4a581dd03ca0db40d18853050d31fe35185b898cb122c81c4c5581ee03ca621c7bb0f7e44fc620c6eb1a55) (q (ReplayFast.packedGroup 6 0x4fc63c4a139426343c6964a138386071c68d4a0d8dca1db24f2c38313c927ce4f98a0d009e287a505d1671b65240e372890293e34494402411b823634d24f2c3d708cd27568b8873f1d2922ae3728c188e2f217c3c6467184e219c234fc37f0e2d0be60e185c0850f27945d0411b850e046c1c4854f0a92060424e80f3051e22ac05f82f91a92153c23e85490d3e09a416f805b20b20e1a34fc36d06ca1e443ef89f113a90be6143854f02360e240c08549093a03cc45580bf000e0a3c0c1809305f233ec64c8da119863054427879085f3046c1c4869f142606042a78549093a03cc45580bf05f2001c1478287142a322c2c783e50996282a50ac11b07123f3c4554a1382360e2445580bf06da0d946c4811b071206042a78549093a03cc147869f050e132c2a783890aa60edc5258d49141727543f08793222e276468949d588ce11942458db908e6333a143c11b07120a1c05f88aa850f046c1c4869f031e0a1a34fc54f0a920dcc1b28181093a0aac079411b8d3e02fc08d800b050d22ae2a78549030235d234fcbf1031e046c65c89d4850f22ac17c411b996635240c0811b017e0a1c13882751a3e2e8c5f88c8101da03bc525828f08fe317c34f84630fc21e4c13482df00b6132c3db83788d3f06340c1817f0302031c06489db013a039c64f4287817e35241c1817f030203b4077828f08fe445c3c887df08ce132c09980270dc9046e679854f08fa35241b683650302046c13a8d8b050e030c0648a47021e0bd4537428784ea09c468f854f08fa0db41b282870d3e27c62658d888d3f05fc1c18ae508ca1edc1ebc0050fc10a1e1b68373050e153c23e8549030605fc1bb8181018e276c5148387034635ec34f8a3909de0f5c0b08a3500f6327a34fc18102fe28a41b6811d0d3e28c208dc36d06e60a1c2a7847d070605fc4f884731b16282c54783871426047408d8b4c942715240bf8ac10f6e13bc1eb8ceb06f1282e2a4818302fe0604062813f14823204088849109de29924f8c17f157e2c54088810f0db92796372879093ab0be40bf836d06ca401c17b803f026122ae8f0858f16dd0be62a482f88e2f001438b4541800a15020cec18302fe282c02789f0810f06740438b6f0076369a388cc9718ae36ac63d4681891a124c6d2408998ae03e465f4087810e1c440ce900702fe0d947e78b6f026204cc04486808e23401c7e68bb319b6028e69a8d5f1a92355c60e8cb2810f06741b98365010e028c17fc2ad0375028e69a8181000e03bc23f819d01da0a3c1b683771fa6401c6a4821919be355c5eb8cb2810f001c0c080a3010e03b2051c2ff19b5021e7e680870f1a34d414780a31981021e1bb82ff000e06742a7837306da06043888833010e33946cb80ed01de3f4c803828f014611fc10c8cdf1b2a1954591811f1b25021e10f8d3505fe001c5d28fcd033a292c0fd81810702324466d8c4f01de3f4c6a4847f18ea02746d5808707760de217fc37306ca034c1568d351abe2e947e6819d1496060414d82ff08fe275462b8cbf01f222ac61149d588fe0e046598c23189d0bfe7e6819d14962e9417f8d3b0536292c2a78373030206ec1ca81b90b9a077432b89d5196603e462749d594d629a43128a6c85ff034c2a785490306154c1c4843d094a0bfc4ea84111b2e0a6c2498a1493ab153c0698549071212940c18181148a2c744ea8c631a1200dc642809d13ca035450942ff86fe311c651829b0926308c644419d85fe067469342ff97c2001c5f8419d99b60bfc7e6900b17c22a440ce81a3037a35045138297053e35e2513c1af0eda1ef469d8a27071a1044651419d830606040ce80250a9e154c1db42ff97c2001c805854906da154c1bb83651ade02a421e819505fe08626b7cbe11a8300ec5b74a9197c23f348058d7d004e35bc548826b03152a4654881a28aab18dc2aa4d2981ae28825f0c1831a822f840488bd50816087c805837306da0ddc1b281811f9e03b4077828f08fe34a453d8d3a97c3349c8058be11a75415e09982f497c30dcc1b68d410306024404985cb0816087c7e6900710a60a1c0d181bd035a1db43de839117c2352282ac7c31d2935068058365174a0dcc1b683771a8234a46488d3b08222e9a820c58523ad402e7e6900717660dcc1b68377050e35ec0d150078a920db41b282f709da016a7f1c1830872024a5b7c54906da0d945b74fdb8b0e475a7e9c00705fd3f3e2a4836d06ca02fc5b74fcd830605fc1b6837704263f347e782ff00d12c760ac8a45948a2c727e7c18302fe001c03442ff806e152427782fe9b230e0c1c08d909f9b0db41bb8fcb842a101c1094b6f85ea2dba6bec37f070235f2569c6e50ec504ae0958ad2890304ac24046078256181a132c12b04c9172609585c88dc304ac370453d825614f2286c12b0a192ae60958ab8901304ac4044b2d82562cb23e5c12b0f953ef60959130909f04ac427482b825620aa54bc12b152d345e0958d168b7f04ac2df410d8256043276dc12b22650dd6095837497b704ac5ed48e5825623921f8c12b07e11b7e09586de9d3b04ac89a4c1f8256307a611c12b18451b6609586d88daf04ac36b4e95825644e26dac12b23152036095880c9b6704ac8a648038256200a6d8c12b2241156e095855a900b04ac402400582560012510c12b1441343e0e581c71a1d) (ReplayFast.packedGroup 6 0x1ada216c003179d0a8e00182a2884b000c61343cd80062bc21c9c00312950dde001857286e7000c212436d800633ba1b2c0030b4d0d460018ca4869f000c475419f8006067a103c003040d0bfe001889a85fb000c53e42f1800624f2146c00306a10a2e001834e8513000c178420980060bf20e6c003051506c60018288833b000c8fb4183800606c20b3c00302cd054e001815283030fec1c3417f885a1b520b0c03d0a8d048636383390399046e0318cb48147082412f81a0811300ec8a1408789b61b7a039c0ef00b70b3c0844003824205fc0c182ff00e6000c1bf86e50f22016c16f811a80b701cc55f8d49091a000c02d84cb094101ce0398089000604840bf84cb1b221b943c8813505be2afc0438d351b36099c13581a51a4609c4667408998ea028c1f38003030606041fd81611b0236741ce828d18b2022464c809d10da1b646d581870df607ec68c8c33002505861c1817f024201cc265813505be000c372879102372afc69a8d9b1abd028e0518c9118ea0d9405181210236153c2a4818302fe0db41bb819d007e058424f84cb00e60dcc10c86d508160e4c2488b371532012c5004393830606041c98491079a279a248c681157d0f360bf8181146e012c539437380e6000c55f89ed06e601ec6948490833b046c2a785490aa6021c21e89ed033a01ec2528373957e27b41b980d7030605fc4f9436598ea0e74627838900e6132c0b0808706ca2afc04e837301f232ca1b9c1830302278c51689fe86cb028c648416182422b546d440a39a92048401d81611b22000c27786e50f22369c090803b030605fc1e68093026a0b7c0b08087157e046c1b983650552028c6b58d9b1b1913be090803b0306024c205800313f22afa250c3791a690f360b084cb03060f342058097043e31d40438183030227b45198abf00e60dfc00186e50eda048401d8da701aa446469343cd810e060c0c08c7513da0f34519449193c601345a643cd80e60e4e55f80031a5106760bf8a1d033a01340258aae82c32afc090803b15aa36a4265807317aa102c34080731442000e0bf80270306000c548806680072f640138183012610cc00140a3873a0dcc1b68377073607dc0d082830726230a001c121030605fc560800281132afc0b08cc280e713bc05187b700b60b7c2e5808904d201ca0b0c0f918b101ce0518abf1ad632dc1ce807301f2314a044c4ef01461edc0bf802700b60b7c23f8abf03061e443e38d3b073a01cc06b8a9b140601142508c69072a12440348407081602241f38cc90afe0f32039c7b702fe060c0c089e9149228e4039804502c21b743bb80028dbb060c0c087b713d22924039817f147201145d28161830605fc248816118cd172e55f818101b6036452442ff89222b02051c4ef1a7611fc0908abf073a028c01b803f010e0e5420582ff01ae31d44f683e701120e0454942ff8242028c01f8087006e060c0bf818105fe28a44ee86dd147d0bfe23f839508160484051803f010e00dc0c08183073a2afc0bf80db05fe21b44ed89e1000a1b643e486fb18ea005402783cf18ad0bfe090803b007e0e542058087006e31d40c0839d02360dcc0bf836505fe0ab451742ff8302012c02488a315261c42051c47f05fe028c55f80d901ae0e7423f839b02360dcc0c1837706ca07dc15489fb169e2942051c5ab01460e5217fcfe3142a33ac1cd89df0147063c17f85cb157e401c8f080a285ff046c1b9836505fd277e043837706ca08dc0c08183073a04841b9817f06ee07dc8e481a1142628ac4ef8a4d149e28f40248b0a942b11fc2d548c386e60ddc0fb8a510346284a36ec04918e913be69d84ef02fe060c248816117b227946a444ef824213bc3bb803b00063f8c6c083791ad513be2778ba513ca330a277cd911a760e7455f8ba5189e34d4611829b1abd128655f80f90186031436e412199e62dbc090803d157e05fc0c18491143e294c3408a210816024a090c17f03062dbc2488a1f09422afc57f815902422b742778a15118513be5b7817f0306124450f812115ba13ba090c17f03062dbc2488a1f094236341bf812095ff05fc0c18b6f0922287c2508c9519462b761bf86d9224a02ac55f4777806a021c3bb4121990a328c667813f0241294e2508d3a943f2b7467944ef894233dc50f8121192912861b683651b12152425084ee94a3294c52844a18a92046c2a784a10b55294e5298abe9427284c6274a51957e06045284a5394a6036c06c8a3c94a72afc0c08a5301aa2bfa36ecc590dba314a56ec02b18e92a4e82a83ce94b315f42ad4a3393c627fc0258a2d809e27824ffc18302fe06044f18a2d009a276a090cabf1b6a1d0409049f9891a28824f6c9ed13f1278e0bf81811466060c0c08a590092278a090c1590242366458e49ed830605fc4f68a93009227fa4f6c18302fe013c02689ec8a8313642a048f9807a23e2545c48f13c927e60c1817f160e2a2c02589f8943b060c0bf8a1d1732012456e4b4d82fe0604516804b14b12c760ac8d0b1d292c56234920095cb1d944064ac1810e472255fc11b19b52a462488086951f09cc33f4849805a15fc4244a6f80561a7a536c48d100d29ae01586e494cb1be436b4a4b8386291e6b681ae948b0dfc0024a4188fe279251ad1190db60e3a518c37f141a06b2513c3b103e1287e67b8a159976))) (q (ReplayFast.packedGroup 6 0x22c42828441009e142439ad2110d4114260c685910b32167c2f9821514b9013e0c680430426055c450804f11310f6e0c6836906e2269c4cb850508820f6c35088570f9a0fd4021821302ae24d402788d887b706341b483710b2216642cf85f3042a2e7a18ac17b001e063c15a836906e2036425780a701fa1cd45619229062a1414284891711a606a40ab89490166445218ac6c90fea1a842c885f3062a2654221899c862b110422389aa82230634454897112fe25dc4b9817b0a0a1104364830f095e1ebc91486a10b2216642cf85f3042a2e22047c50b0ac2002c004855f06d20d84291852b0d0a0f8c17b813b23d624cc04788a9128a25c4466897f12ee25e44788505062a030c19d80d70221023e00580090276023c1ed4933811a44521edc8a5119225544a8895311da0c5428480c301b20cdc088c1111729018e0c6891300c62d244bc408f8abe1584342808f124a247c47483db1229023e0c781a9168a271c45b808f136d1de6012845d02ce0ad4488896b0d92229c0bd89590a16003c005818f070a0e744ae84a30a0a03c44b180d9095e03f456180a70fea06a422084471286257c2e38966814f3e0c7c7848b1f0d018616e82db05ae0b44030838680c724ac02f88cc80c3002c00785f9031a0ad41b4837100c2084c0ab839d1406128c0788063135e25d44b089331166235c06c80c303263bda031c00b01e2063403180a7119a231c46588d90326274406c8ef680c7063445388a1116a27440c98f2317f23c7a030c0250bf20ad4021806300c202cc88a800b001e063c1ce8a03094603c43bc894f12ea258445989af11ae06a40618a128ef3002c078818f0ef2232446688cb11b222640d489d11427036477c47798a06029c45388a113a2064c3bc4a039236227c05388c4894703b42514999831e2f42434c16f10d21ae23a3c5190a3e26fa370c5ff0586190a36dc18d050519761a091448787002c00480e506861b6a1a7c4770b9d060e3a3834f15ae42b44cc81831da210441e14183933204e40c6903903060e04004865d1c4e0ec486581c50ef6087c04c465d93321d1c1a78ad7215a430c1c0865d1fe61b8434d8fa08cbb063481c81390386427c004865d0126026c52349998e8e0d3c56b90ad03060e0420589f107190d3e4cc90ad069e059c22a844f0272430c0c690390306063c1c383a9075611a486581f3038a246448b83bb17b50d3e26387472186060c00587cb069d26663a38c9314551d1e0c690390272060c1c0818f097207344cc81670e7611541d0839f1c4e07cc0e1891712320efc3a3499988fe427c8618139031e14844cc84db108e1f64892838f215a126c50949998a4211fc84f81390702002c0048ff302760b7c4cc8ed10062001457e87bf1f420e3c24d90ac933314a4285847f213e04e40c18381031e01c450190ad09360abc7d0829711e226045c7833f10d2467232ec28f052e288c7d0452d84e23cfa1e1c55f078626a432e852d0bad197635f90d909b2430a296c21f078626a4285909f027226b4296847f14f623ec1498297233a219c3ab90c309b605ba1e1c18f0abe149429085d7134e280447d82af1f42036c4b943bd84a208da1a7c0ef1f41060e32e83bd0afe43442c090d907720f0c856834f0a4610e40c1434f8abe0d3a32ec3bd0afe43442c090d90abe102c32e90ad069f0e541a78521097226640b3465d88160ef432e90c2933317a42db86730b9d19761c484cb0fde3e8432e85210d35197639d869a877b15fc868858121b2427c0c690390ac2002c0c790c3143e287485683c308160ef44cc865d0d7e1b0410484bf098a1fbc7d0855105560b2c30f89d912c919762b0855f0cba1a1250eca1f0afe43442c090d9073228744cc83bd135228a6227843502cd28762b0855f08aa059c35f8a1d0c2d287e2bf90d10b0243641e083c5078642b450f8a2914570e640b34a29884611544ca4a1f8ac2157c21a86bf0c2e265450ec5af0d09284e1578fa1052e25e21e1ca13071a1efc2bf90d1148a0f0c01683cb1cfe101c4cc4a138996430c1c687bb22ce15fc868846508d2284c0168e7f142b101c1c34a13974e04e2501c9f1071d1a6e005818f0abe03bc07a8a01059e1a6c1554a018016063c077915b01e927fe1c08eda8aef063c0c6800f002224442bb81f293a303240638898936b27444da85ff12d527ee2b0818d00b20b5459c49f3801600244c481111ab527b618e82f693d3410c82e82751e410b862c881ff07de0b824f3c2791e610c660c683190425278e4f1827104f243c24f1cf5d04e63d0a2d8c327031a16c412d821493c327841388a6293c33d141398f6093bf11041dd841893bb0c6417a83630425252e562895291d723ac7e4493d9802431249ccfe909b23faa475ce5d03fe3fba461c023239d228e00780fc91370bdc456486d831e3c1c79582971e8d1ede7088e3d053238b2322c2c70ace19123bbc24d015d1c461ca8c930a46059a36ec009233d016e07780f50986016a36dc13306360bda35bd119231e038a348c78d0fb2305a340cc0d0f19172e887827320a5169e0ef81e302a515ce19491ea8aa7154c6ff8e0504ea37222a9c5531c5e09e46e7455384e609c46ea454f89b223922a4cb61162e2d2a2a3c58f07a113be0d680578db60e42001c00300ad12860018938893f000c34844918006) (q (ReplayFast.packedGroup 6 0x102416e82d705b6009418482d112b2152c21f805d0092117422d887d12ce092420c83d90aca194220cc87d12be063c0048943012a06a403e8dbe87b3445403883d8804b1174012440980ba0b4416e84090272070c0c6902b053240e2204c8a90022117443f43f58abe17b42e943ed9c16384c1398dfa87b7157c18ac5290b9d0c26024818d0aa509166ec8ddf04e637a2056c55f0b9d017616d82dd048a113c26282d10092194402e854500160e7c07684a480bb159448c843f113e05ec2af891d0a2a12bc2f685d312424454366845d08aa01c44398917049a221440e8827232601743fe841907da02b2122c4c505ae0b6c48882dd113e0b4448980490016063c0c6824506120e54078891d062a05ac053829906fb3e942458fa886131314024865105b60b7416882d7122209140b3855f0a5215c42e74245913e244c005818d02ce0674293892701da0c1c48e81c98c5605ae7d78f7d04e63f120b2c29b052e3852030c18f031a37946ec81c51bb5013e0e58f8880930124030864b0c9a013c0b38435076d013e22780498c9a0b6c024850b02ce013c48c851502d62472027c64d0092142c0b385370a6a14bc2fc82d705a20ad41b0804f12b2257c28d850f12da259436181450ce6196c4ad896b065a0c2434e885b16da1174124887c809f192c03082d105b60124326850b02ce0d8415a82dd05ae17e4027816508ba0fd20b2c18f031a004404781650a36143c22e887f112e223413181451101059622e8886811f1fcc0e181cb20ed013e29b85350a5e142c005818f0012063445488a7113e22c428d850f117e22dc36181450ce6196c45688bd04c60cb418184a30d3a1fcc42d81c916d901260c682dd06d20dc4047816510d622c4222804f115e01247e588a080930b740b2808f116221ac222804f115e0b5c2b08049070a1882024c2db05ba059444f82d7114e064c04788b110d6111402788af00c2192c32683690c2622cc1ed818d02ae22644e880491c91013e16e886b05b6227c16b88a705a222a4030864b0bf200240c682b506d20dc41b083e7048a184c459804f06fa2284035819302ae2744724437d8016063c004818d042a16c42c886a311720bdc4568263065a0c0c251837d03961fca122c86b049205f40c682b506d20dc445e86c9061e141412288a1042a084c2c880430d42215c42d86f116da02b419a8071222a2292122c3e70012157c0c681fb032601342cf806b0b7a39920b2c08f00c2192c32685f9031e063416d82d705a20ad41b483710812244c488891910e6111439a8213121a0c2c1228165122e01343bc8613124a1ccc2cf8e6d1d0a0a6474847799222246c0ab84b3018e13fc4628c6b1049059622a8167076e0e141ca891b05fe14a4259891f11d2249c27b81648e6b0b6c2048919011e21cc22280610c96193439a83db122d1cd602182db10e60b5c48882d1122605ec2fc8009031a0ad41b4837106c20f9c03582150e66184c35185b112360bdc49084b309fe2454366824d0ef11cce2c8873512491026399808f00c2192c32685f90012063416b82d1056a0da41b88361002221fc43e88870812010c1ed888300d6110410a85910f6e184c44a8735861e141439a47b790fa05ec2b0862111121a8c2d884b309fe0bdc44888810d9a092c3bcc32d190d0f6e22a83da881321f42b0818f031a084c43b81930fe6098c44082f505ee23d43bc888308aa0e145d884088ef321dc0c7818d07ce32842f988910b3a416c0e390228e67023c1fac0610c96193416d82d705a20ad41b4836107ea184c39989131222246c3bc80c71b9d1cce0c684a30e661de43db8975018e374c0e28dc88e67128c0c7895910fa257c3998961088a092470a8dcb09660a6c06280fd11961ce40ab86f11ad10fd62b0862107ea244c4888e190ef306343db82990ef2381a3dbc18f031a37ec1388dca87eb063c0c684a307ea0edc3db85451c2a38346fd8dcb1c1e1274138848b12c50fd62518561001600242af8395072e0a8c0b3852909361a1417b813b07ea37744b780d511e5128e0c684a28f6f063439987b70ef209c448981c51ba51ede6e48e011c0e380c14c848b181a1a42399c18d12b224443998299038a381a3bcc2710532375a399c18f0f6d1bb60e28dca8947128c6ff43f5827214ec1fa81c51be514ee1758e288a1314a434244a3831e382c0e28e2c87eb06346fe408f80c2192c3268371011e116405e83db87ea0f6a20dc29705323c221fac1670abe14a420389c887b70e541db43159226036448e4307860e25dc06a88fe860f035c06c88f08223031c06188d6811f0184325864d0bf2158400580090abe0b5c16882dd06d20dc41b0845d02ce02f405d83b7008601c41c48395070e148429486130d0a0bdc09d89c923d616440478307022222dc44e86ed11590c1e4b288ef0dda256a088c30f02221f4c18386a110ae21643e687d1139a234c46a844107e90c1e29d850508362652088c30f2452466c35089cd0a0a234a047c97f12d622f44e289091322238c27e833701aa0c1c08780c317290186325864d0bf2002c0c782db05ae0b4416e82b506d20dc4007802508ba059c28580610c261de41ce8385094603c40478111062a26f445e892501b212bc05380fd03521ccc4aa8c3d222a01c4484833702e50c56012836906e20c3c1ed8315115e) (ReplayFast.packedGroup 6 0x9f619183270c9a295c1948aab063a0c041b5816704fa1c7405e8071001e00845aa82c508960dec11f444b96ea2aac3288795029612bc3a28b7d187a192a1bdc32706460dac13e80bd00422d543268a57058a059c285832706460dac09b8385076217e4354861316ee47645c18b810d96159c25a844708960dea13ec16706460c9c3268a57008611d4007802116aa0b14193832306020ca4555827d16f60c745ba8651029a1d1442e8c3d1606142c193831d06462dd4198816f01ae12845be44758c9a0dac05d8167006a01c4021850b06460c9c52b832915560c745ba830100da0e145bd823f0966053c3a28749187a1f943258b7d080e11e423a85f908c21aac5bf8673170e2c0c199810f02e1192e2858b750a422c0c36285e3866205c22bbc14d0296012c11f864b1411154e25f84c7047d13f61938323013e110c5bc83291556140c27e8b7b16fe148c10ec4bf02cd073e33c86770ac5027e193832306522aac2a2854b013e141c1048b76813f10fc193831d06462dd41948aab021e1b2c0bc8369013e30f43d684ad096a2df452b8455039e1a745bb409f887e2dd4198810f0d9605e40b8809f23361ebc2568b7d039a11745bc807b1411027e5ba8331021e05c421f86cb060205342bb8a57043a027c3414443864e0c741918b7506620ca4555810f06020dac2218b7d0e6a154c3a2885d187a05c4038807b141202ec00784a116f61ea400f8a5689430c9c18e832316ea0cc415184a116fe14a45c386670d75154e191832708862df418e8b7506620ca4555810f0d960da4180814b0aa62dec11f84b1039e034c32785051411154e191832708862df418e8b7506620ca4555810f0d960da418082a3096e12845bf8529170e154c25a8a57039e034c3704553864e0c741918b750cce0cc41948aab021e0c041b585530d75110e193831d06462dd419883291556043c365817906020dac25687710ea230f48cd8735029a1eb40218445088611045048b8116ee178c05e473586460c9c1948aab0a062dec25f832706460ca455584fd16fe1cd40b3477182e205bc038807b01ae282452b801f0175154e0bc886110ce466c3ab87fd029a05c4222804300e2154a39ac327063a0c8c5ba833106522aac08785210a4a2df45c386250d7a219c3ab816f01a6036c06b8b730d2e295a399c6250d711b860b78751233630f43658179029a1b843d684b514ae0e140848b77003e012c50446e188820e145bb46a18c26195234ec0d3064e0c741918b75066205bc3a8919b06522aac1808507029a012c341c45d141119460878b028c9f0c9c1918469047e19361b484c70c97007c08445e38b5e0ec46c1457796ea0cc4087836902de034c3d545538172282211fc23f14ae03145bd423f8192030c52d40af80f208fc057453789621b82282c177088a01ec28e848885bb0b7426491a28237116408d44a589920b7432a44a38c561ae2225c17b096a1ff220cc4bb0a521dca20bc44b0eed102681690a903fe39ca1f6c0d701f90f6e18b834302a5025e21c8096861f06dc0dc81a303420d1c00143098bce45ca168c6d5036207d2125c58d048b0ff414541c986fe27c4681405d853e124c070404988a63592012c2d705a20b74024805d004a092c2a285430a56149c1ec8651048a07242b8830883930724183889d01b622d20e4c18d061e0f6c00888a7117e072445a43db831a225c44581c910f90c3e007818d06e224cc05d8373061e070c0d48f7d12ae18ac4a8430f831e06340538f6f1f023e3413989628613003c2af83711152004443f882301750916125854300920b4401285270ca20b741ec82d70762063c0c6824500c60fb43418dda848b06344548959060e0912125c02504931314227816683a70a6c7964121831e05942514025804a012433140258ae2074c16e82d107b204841d8802500c70c246658dea804b0dc4012824905ba0b4416b864f076202ec05e816711522564031897a83a71594090805d05a20ad418789730ae225ec125844303a61dc441085e2861f048416882dd07620c3a1ecc00b01d90c3e005818f1c1605940768dda8613063c0b2829f1c6104860128049098a059c0908651049315c412482db8012024a124c55f222a174a090c24900ba002c0c780090abe063416882dd056a0da41b081210bb20b6c45488b1088622740bb85cf06121afc44d43098496098c1968303011e15948cc42db86e2009400780bb024202f412480638bb20f6c02e824b0d9a150c28580710086012400580090abe0b6c16882b506d20d842e786bf0a4a1abc17b83e50ca204ec2b28309061e25cc4bb88f112f2018c22184af10310c3e0bd86cd0016002420b88fb1ab6110c196919886130c0c18789908243150c02481210ca107464338757171d04862858371004a003c05d807104920174024818d05a20b7415a83690aca0c2445488b111720f6445f86c7067222740bb85e70d66085445e88a1061e064c12181210f4e1dc442e8c3d03a21af414f81728613092402e804905a20b742b8830887b300242e280988613002c0c7818d12f60f6c1ca80f1137203640b580a703860a647b94249801e009402e804905ae0b4416e8371114e15dc43e80bb098a059c3318565049215c44b342498a16257c45389590bb2092c22183db12c6036403888ef0bc60cdc62e8172804b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa3bbc37f1db51dce0ff83ef18051dc60e181cb1e511d2e1ee83e10e9300fc278417d82fa1ff23a2c1c71bf90a1619182848e6b10bc4e44657898a009432b46ed818603144b045a58b4a198e01280a08837106c77e46539ba61bb46e446498d8e33e230ac4c90c9118260e181c51c41169633186530c12158c2d291d906d6162c30a466386e247642d285630c12198a399c6c70666210447046158d5e1ac43048ada850b0b5c30a82848e530cfc35c4721805a27fa38ec58f07b91c561fb81668deb17d45d846ef8706200a354c6a90c362c1431146e38bea161c66a42a387ba0a8c1ca46e186fe156a225c44b185d1b7601589d48d9f1b3c03442658aba187a125c44f08ba024a0bcc42107c1037e1bf82648197351c00dc17b019633641258177003634e406f872d0f761eca065c24b003634e469986dd031a3444658817b02f209c4065885f0e411b7600d8d3904961b8c05f8c2919e21b7469f83fd18e600ac37046e3801a009c370c01b1a72092c34f454f8b02153a125c01b1a72122c6ae411b8072092a00dc39d1a6632c40bd817902fa313400d86ff0e462a7c61b826b04e211a468881a3070e069455a81630235006e0bd817d0736006c6a681bd038e072c692830f1a211b76019817902ee136c3ed88468d8b1604208854e8d571be4394411b8236276a352c48b15f20e4490085ff16751a7670e86838afe388a33cc22f15f519de29084f28ccf08c44eb83490375196614d86e28ca318dc249829b151901be03785bd23de15ca327cb5f14f2288a326c4dd09be42c2325c54b237d184e0188d168c0b090c185835c8bc70aec06c80fa85fb0d0c17e45d58a4611340b345ad898a19522bbc6290c090f5e1eb84628acb136c232803307060f5a2aac275161e36122a9d1170f1a1bec5634535a22e2864577453186be0dac11b452f88e611943eb87df2292165a0bfc17f05a108760ea917b0a460ffc227821d070d056e31b91ad1009025e21c809702b61752222c445035914761ca83990a37126c0b3450f85a2140e1fd88f889fb03dc00a44e3960a0692270c67d02ce116c2e744b38e060062258c09100920262251c5d304fa173a250c2990aa9120e01b8e7488f3160486b447586d60dc4142444b8ff6200a222c07d002d110e1ca8c930339107628b87328833145c251441584323f6c109438b803e041a1bdc5670dde1912162c3370a3a05ca0e9c41b03a63be213ec34b0d8509362db8c7d0b7508fe019802b1ce9073e019802b1c99057e0e1814f853224ba0a6c6dd06c905261a082fc817b0c740a940b18a4a13b2045c8850116105a050c5711735027e193832301421a0c04f80a106460c9c494832915560c745ba836906020d7c05880bd0a6a1154227845b16ee2de45c0804b0a361454287824d170e2df45bf867308321cdc5c18b73057a19441968148829700c447240bd955605345bd8503017a1b340a540bd887e02f441240b19556052c11f83690a960424007830116ea02c405ec04b08aa2dda058c24d16f6140c21f80b10e2a466c05e414d96f6140c2a584b11706115422e845b16ee28245c0814d0ca215da0a6c74b179a22142b28656813f0c9c19180a1013e052e22d8b80817b19440a6409f864e0c8c05e8b7f0142027c287844f16f1027e19383230142052c04f8b82829702842a583690c260ea432c40bd8142152c05e86a508f902f60508455064e0c8c05e8b83014215141948aab06be2ddc283814b09da1b0c5c3814f0a62027e04f8b02829f0ee4194832706462aac5bb85070d9a02842a58545087e05e424e8389083a2de428d841482970c9c1918b83014215141af8b7d02961b0c5c3414b895a1b34050843f06520c9c1918aab02f20c745ba83330c4a145c8f440bd8bb202841938613017a1aac0a585850b75052e2a283f909d902f619383231252073a050c323064e0ca455583690142140c5bd80bd1706130435040bd864e0c8c050852f09fa2c0a050c329064e0c8c555831d16ea0da418080bd1412053c328827d029605340258b770142003c0848385047d02861808323064e0c745ba8329155605e405e8a09029e059c328827d029a012c5bb80a10a16057c5c3819d16062de41988171088a1d543788417015e2e042e28b7082bf0c041918327063a2dd41948aab02f202f4504814f02ce194413e814d00962ddc050850b0d8e0b1429182ff16062de45be8b8f088611143aa8c3d17061eb437884ab095e105c5bd8a571702184c2b8815e858b0c041918327063a2dd41948aab017a28240a781670ca209f40a5814d00962ddc021850b16fe199c16284e109c60ee42d683850d521a9c5bd813508e64052162c327063a0c8c5ba83330f4a219c35d40a181422c0c0b3850b066201ec5bc81cd033a148c5be8b8716fe1b1c33382c50fe21fac3d286f50f5a219c0b784830d710b162708461070a2dea13ecb751556059c328850b0e8a217461e87eb04fa2c0c198807b02de2de40e6819d0a462df45c38b7f0cce1ae424784e084fb1d1461e8b751556194428585e31605053e1918327098e295c2628b83059212e45be83291556154c18e8b7506020dec328814a817b0ca4193832315560c745ba830106d6193452b827d0952131425c855317062df416482c5001e02f4021814f06f71d24561838b16050b1616486510f29) (ReplayFast.packedGroup 6 0xaac343868f06560d7c1b1817d0672129414286a3042a186431282a1128e250c18187fd0216043c8f588c88543034c150895b12520c143fe810b021e47ac46542a181a60a84137892d0ffa042c08791eb118d0a860bb823b054118960c6902d091640c230cc0d30e8e264c4a0896d06161ff4085810f23d6239a19cc00b01de05f406987470c2a186436d833906061ff408591ea8c3318540058009026214dc08788e70c4a237a30ac9930c4a263a29bcfe709163faa24bcc3f0f4d0bb606a811902720a6407d85610016157c07a852d0a2e009429b84c10d421a1417684970bc7122c2478f948a6f25d424b848b091e11847ca82ed12f1125e7cc84930fe21a6c852433992da18944b440d58232035454280d5023203ec0c78497055e0ce429685170d361fc47c9452d8c4a18a44c0451793a618ac4be4339831e0abc7d283390fe22604312814712f9125e2b0800b0abe145a06ac1190ac2002c2af80d5092e145e07a80ef059e05ec347817d2125125e4df818f055e25dc313833913760e5421a82488673063c7d2829f20e50bb6262871081ab03ec4df833f02321d1c2b0800b0abe196c24b80d501a6280407a80ef12a20b3c0bd86870d1e261c26582ed126a16c42e842ed860a0bb484b87a322fa1d5c37a40d5937e063c15789770c4e26ec01280d50671125e0c78495055e25dc31384c513751256005841d898e03ba06ac0d51f25106601890948673041445a41198232427a0b7c45f0b9d046607d800b02de046419c8333031e0abc7d0897512ee1fc4861848d08c225e40be90ac8673002c19c433d8706181c8e34339851e03d40e98fa08587060c7dd41d3852e04e208cc00b02de03ec08c828f01ea0b0c0e989868587098c7d080d501b622d44b1814713f505f626387108233157c2b0868f001605bc07d8747031e196c0c190c321720e0c2758ff302fa034c07a80ef059e0aac08c832b130e264c4c282690e5212ac3c8886310ce1fa43ab8497109e05ca08cc183217213ac7f98119031a40e429688aa82fb063c15782c31f4105be07d87470016196c0be833902de03d44c0897712de0cfc39488610f3e3e843f887a912b20c0c15d815905dd05be2af856106721a3c265868702fa11a407d800b031e196c15780d301de0b3c26182ab0d421c44195816f215a0dfc86184650fc21e4c1348119000905be3a387f502de26fc4c989d30ea21d4c256879f0fd2125423287e10f26445c18182ee8673002c19c8333866603d219cc17d01f6063c0c682af12ee3e843f887a912b214b481c42c392ee056415dc1831da242e42a390c3091a42b2150c26d04de19220bec0fb00160a3c07a817c83a7036c7d0417d9f42063c0c680d501b60a5c45a90270f52074c4b140fb831e063432d88ff121605f415788f1067218ac20c886315860a8416180fb113a0c1c25782bb0bc603f47c78f7d038609c447488ef05a619b207dc90b01f623f40be82c311fe063c15788f10c561ea44778fa111fe063c15788f10c56063414b902703a709c40e942c391fe063c15788f10c56427a150c8ff1216063c0be82af11e218ac07d88fd0ac2002c004855f0d0e356c1508307113a1ea44778263213d0a8600580091ab6063c15788f1031a3ebc13188ef0c3201620bec0fb11fa242c47f85170ac2002c2af865b01a6280407a80ef11da0a3c16784c3067a05ec343868f0d42132c4838625095a107443191c30fd2125484f818d08ca1f843c991170586190c139903881f7242c47f85610016063c2af817d01f61a3c480846105420abc199cc3502f50a8647f800b031e03d4478862b21da422414b8fbe82fb242c47f85610016157c343890902fa00940bd80f511e218ac15085f90c021d7c47742a188d215840c682a10cda18820bdc18f02f505f6484846911fe1584005818f0c36241c2fd862502fa0a8432e80f4854343dc0c79091055e3f1414b88f082fb002c0c780ef113a0abc1838fc481f7002c47f84ab1216063c004865b0cf6356c199817d120e189420e886323862b0c29b88ef0c2a03bc44e82af060e0a841648fbf08e603ea30ac46913f505f6485800b11fe063c0be862b11e20abc077861507621b420bec18d050a23bc00580090cf6356c47f817d01ea23c41318faf21da0c1c246889d21c61a6e30a83a705b905f632d890b11fe145c00580090cf6356c19986b910ce12ac363818f055e03bc264869b0a4617540b388f7087e114c27f817d10e11ff60b787510f3e0bba3fac747067e21a22cfc59d0b3e272a3f9c18d13c227a23afc18d0ebd13a627481668f9b109c0b3468d8486192208bc9f3022e043c480451593f6187a244c68d0a4a1a1a0bdc3410555035e0bd851501ae1222123c515048d1bd6042817285af0b5c37a831f0f991fc623f830701b622a23f5c52102cd1ede247829f12ed194e1c18808862f194c3b88f1a85af161c35185b90bea186c37a82d70f6e1b8c6388345062e17ac0a947b78bea161c351861b0dea0b5c3db85f50b0e328435185b908ae186c3f2c525098a059a3edcfb71f76104475447d1892642923dbc687062e1eda3e6c5f50d46186c16b87b7a30a0a0a3d7c31722fd1eb61fd91da8f5713745db820a8f530b546b940878066021a393c039031a1c9c00647a5a3ea1b8239ac5450b1a1cd23cac2d9020d1de624980f913d6)) (q (ReplayFast.packedGroup 6 0x23dc49889a5122e05dc185833f0d19013602784b9039a012c0c780090abe059c0b5843f08aa092c22d85bb0b9e174c3608531222a1acc1558c5b009a044c47b893112e2267c4ce89a3122e05dc19b830b0b360d62026c8ef125221f44b3895f12ba01ec02643018c0226d217fc52706290b1e2e884510bad098602585610abe1a1c35985e90b9e11342dd4253809e002c004852104a5096e1a185d684b308e418e80a884a7415c05442158a3e05ca0b5c4b90acd02a602785610abe14846aa404b809e157c02581cd097211740b38529047216c42e7404b809e12e40b583270b62012c0c780090abe085412780a90ba617442ce819d089a485a127c09308761f3210ac16b0b62013c2af86c1039a173a0b5c04b0012063411c816702d6115c1308069064a17a410a416b8472059c025818f0012157c0b5837b049e1134049852c849f00240c6804b047205ac0348325042a093c1b881670abe0b1c2e8416b8abe0f342db404b8096063410b85b5009e12e40b54239809e15842af85210a1105ae02785610abe115417f850902cd012e0c68217009616c412d83190abe1584244804f0bd20552025c18d042e013c2b0800b0012157c2db8327082a0d8c02585210a521a3c17a8c0f026501f603e88fb110e01e44a6404b809e012c0aac4b902cd012e0c68217060215842af85b7064e105423a825704720d8c126800904b202442c8843f02d6335c0aa83ab0096094c252859f10e2224443e817706621b34283459f80fa013c2cf8079039a25322cfc04f039a23ea283c2bf0606465c2f044a591e6220403c894684a7370412984a4809723a4439890f122e24844888915118a01e4181810f0a0e012c41e416b831a085c2b0855f0b6e0c9c20a8371049a05ac2cec00b001219d4339813a8b3312e402743ed831e0fb212cc18d064e09622b3c45d02cd14b605485d282d7157c0b585d08837131c0b3416b8ac2157c2d8825b05121a1a06ac29701a90446004855f045a338a06cc00b01e214b406c88bb114e22cc45485ff022221b206cc0d912fa25644ba85ff018e3d8a06cc18f031a03647c7841b02d61bb4465452d801603c44dd8977135e258c2ff89d110d9145e21988f4895b26ec2b389b88223274408888b2880b157c2eb43f58abe174a1d9c2970ce10dee0c6835f15b10c062af8bf6857b0af428b89ba857b14b44df862712ed0aee226806b02ad044e3f9859f057500760c7818d04ba00740f7404d809a167408942bb9276166449f4253849e113c1fa40a78bda152c2af86550af2029c22782510ba505ee4ef84f918dd04860c68297208e071487940d5a1c6123487640a78bda063c0c68579076607ba027c18f02f6029c2f1804f055e3e840a3866c80fb0354476807d10e10356042807b10f5022e0c7818d1f063dd40e28fb2809f0aec32185e3014e013c2a5817b01aa063c157866d011602be16c80232345022e0c782af0c32191c090800f011623c448382bd095a02bc47681a9047a0dec22d8904815f0af40c7834b046e171411c89050ace0dec14b90f28117003c0c780db12fa12b420280af128a0d2c11b85cd0b8a094c4b9897b10fe159c03d808a815f003c10f80af06020b1e2af86c102a617c422785d2815f08f419d82c70d9605dc21f86e916da1bc442280af0c8a21fc22f897a880b05dc0c6837106d20b5488a8959080a2512090c18f055e191c30c854b031a468c1b8836905aa4454090817701b625144be8959080b0cec202892b032640e2202c43f0ac2157c0c68415042a164420285e90b6e25ec33a8359060625ba090c18f031a23c447681210352192681381cb21190aee32180a702f601c415d46479226036c47446438bc6029c7d046258012024422980988bc7035400586428a33113c6a240a781aa002c0c780a70c4a03d2053c18f055e013c649817b00c2029c2f18f9887db094c11b40a7809e324c0bd87b70fa10186053806120fe12348444061891e124c83e404f809e0354263806086fb3efc14c8fa8809f035402783ad00c31afc0b3404f8cae05ec324866d001603d40c7818d009e01840f98913124618a47d04061827219240bd866d001603d47d0800f009e19240bd866d001603d406a864706fa0a6447888a912fa244c28c84af05920fb401086f300c1191e1d2844280c323c40c7800910fe1c6c4a2834b0b9a09440498236809f19240bd866d001603d40c6804f00c23dc400580f50cda013c007818d038a07047e08fab053223c4454897d095e0fb48a988430c8e17e41398d4a80c3002c32480f502f603540c780610886029a030c18f074a029a027c18f00c2013c32e466d8fe20c1c44e46498016063c32482cf01de0aba027c1c3009d19760c7818d00c23dbc0e38f788c9303541a4818f055505ee06a800b02f6190e07a818f0c4b0d2461d461988b615e2252c18f031a12940e381cb1d6912960c7818d1d76070c75f43399ece0a647b6417b827205ec1508977052e0bb614f909e8543063c157417b831e05ec157897682f73e4c08cc13901f70a647d040d581f60a844df833f023203543a3800b031e196c09c829912ee0abc06980ef059e05ec155898706be0bb44b183030ffa042c08791eb11b10bb60c782cf05560d7c36d42a18232035407d87470ac2002c0c7855f031a196c17682af01a6280407782cf02f6) (q (ReplayFast.packedGroup 6 0xe7411c84288deb1b3c0c6805914e2259426c84df1fd51bce02584f48ddb42543678581031e3f948308aed04711b8e0c6902a8db711a42b246cf80964282366c52b0e251aee84d8b411fdd1ae61bf8eda8d6f083c04146b383fe2efa356c0390d9d1aae2c683dd0d43107c284458988b610c225fc2eb04cd10c62c4818488431084218445f870e21bc1c984bf076d025622f80948d3700e4168407380e603d2347c6d313421ac2214c68f21250c7e6d1831f04310a36214828c8d2306943838b008d1f2a847f3468da2922fea322c29b0c891a1e0c6818f03e50e0e5c986ab158d0e063978b9286ff0e0c1c090b1029a0dfa1d5c3ab02cd1a160258cb88cf7012c586467580964782339c1c5029d12962658cbc86ff0dfc252465d8a42149c1ee4179807a05e232ac52702cd191638c8c14893312640b346438afe27fa31dcb930e5632aa2dbcc930b6d18c61758f408c3b00a46dd461788ce1cac5c946058aea33b2300c1ff1ced17ee8628693218117c685f857d218917b6292873483d707ac5e585be829b17b41fd814c87f30fe40b345e38bc627222f6c5ab07360a3429487348bc709f436185d306c6360a0a6c42b0b1a0f740a683e10b5614843a445e1853e36b4686863289c300a40178e46829b0e6c0a644499066200431b862d0ad21ad4224414d885616340a684e107ba0fec215858d029a13841ee845513921afc14644e1885616ac25c858d09ca13822dfc1c70ad9029e72280a71d6d08261ca849b041116de1d181668b6b001c0a986f7084916c60eb81d902a516960eb81d9084a0a040a942c9873620d207ec2c901f9167e245883e8b3b0c2c2cdcb59071d0d4e1c083528b3300c420880de8b2f009c68b45678b0239d22aac47f1445150624586e10fbe2b2a282c48b08e60442236c41116a10ffe245880687b72b4c6414367897a1faa05ec34301790b9616983da83670b340d940838b0a0d9a040c3ff11f101fe1bf807f0d6e038c4fb872d010636d203fc37f00fe1efc1c880850102240a03fc6eb062201fc88c40b1816204ea091c02b152e04fc2368471070629bc06f8db50dae11843a0870513aa048c02882e50a0914f68bb8d7f097e10c621881668a6b1a44070452f88e60e0c3ee409f813e1ab2296c3fd11f1142621781668033299400c4507944a2f8c65544f989f243bc26f90e489f3136c26e90e8898306ec41d81f906c60ab2259c637091e0a6c3188c8c877b00ac1de44a587064292248c3fd15a910de1c08031086d0fb614c83ec887f071421f448384e2285c46e443f887e2372054c40b015111de57288dc87df15fc1f78086888311cc1f8443f869a1d8a216c03313fd109e26d8ab0882b0a640e283ed8ffe31121f5c29911250f5e1c0857f10190f365cb80d0877b07fc7de437b813e18ea1b8c4730a690d662df8bec86ab36d43918aee86a700c4372417189b205c219cc27306150cde0258bb8864f187431084c122c50c6625f842c862b116c2b885a4836709440d981ee8617072c0cc430987062af2090c29f02410aee15d833886030e0c29742fb857e181217ac4730aa90b862c282fa858f0e0460d42bb81a62c4a141c37f1b650986234826084bf00cc584425b807e120a0edc1db06a9085619f821484b3162c30b4149859a0522129c7630b2d08e61bf853c846f02fc07741d188ba00845f94113838e12cc1c7411187060f5a054c00704660262035c1ff1905013e1c1857d07de00b42a0404d868e03b2025c599009a116c026804b00e2013c2af8167015205ec0c7806a809b013c2af804d05fe059a026c545009e0e5c39d404b809e0734026804f031e00242af804b0222115c0b387eb0a5202a40e8817b09221b8c1a18d5304aa093c11b41118096013c2af82ff0411012e02780090abe012c127811105fe05aa088c0090096026411a824f0222013c32d845f0b8a059c28585210152096417a815302160094089404b809e063c2af804b02ce02a417f817b00d70d0c23b404b809a012c650855f00120f8411c85cf0ba61b041f6806a8473157c00483e108be01ae035823884970a0c30f4239831a3adc7638ecd05c239120bdc5270a52175a0b8ca0b08cd029e0ff8ecc809b013c2af804d014e05ec0b8825f039a174a0bdc0a70b320134027855f02f6175c2938252814f16640268251014e05c40bd81d104a505c60b8804e814f0134128804f014e05c629486c102e1029e027804d04a2029c8f5825b021616642af865b02f6094c54082890496142c293823905fe01c435985af0225029e2cc804d00960da412c80a684c30c044da85fb12d1029e004855f02ce029c2f8836b04a2097415d85d284b7009462d42538012157c0b3816f058e092e0c7824a82df109c0b7824e84970d0c1de41d1809e157c293825904b6094a0bdc0a9009e059c130835f06d605c60c780090abe05c2053c18f031a029c0f8404d831a01640264171839a12e40b581670126116c5644113822623dc4d2807b83a20faa026c04b009e063c2af865b039a01342a2850b0a4214a411c80a904b20bfc2eb86b30686095418485af02a60bd411b85a5056a042c038811300f62572089c17b022605c43aa87570faa219c35d89ad13be271a0bdc8fb120213e44ef83bb0fda1f4a089c17706a60cfc19b89ad13a6271c4c0844102f60b3c25a88be80f7) (ReplayFast.packedGroup 6 0x26202fc00908a2025200ec53b1bd90046047804b01ca002c0c780091ab600444c9801d0b9a09f41a585430a5214942218987021e2804609896f00c2036c14c82c2803b012c07280111326002c0048d5b009a023c4a3809901221894219843b0b86067406187130d862634254898912de0d841b182410a26074c02580e512de251c19d804d00e2023c0058009031a05cc3a9875515861e1c11382910352245400e91d3114622b2008c00b0012012c072804d031e1ad408c80c512de0abc00880990c4a10ec0b381cd130e03bc26486148023002c004804b01ca356c0268071031e0464062896f055e034c10a875315861d5c19f86c702ee06341a38a01045a0aac4cc80e906d200941658915115a263c4ad84b501fa0bec1588011125a233c440805f042503160058009009603946ad833f0a3e1ad40268071011e157c14d862b0c4e08544c3898f0eae12ec43380c5049e05bc04681670a42304c1a741198016002402580e51ab60cfc28f804d00e2023c0c7919d10ce1d5c10a80d3055e074c4b7410f8016063c61d82ae818b002404c86250ca902160c190b8809b043c062804d085e021208ac08f00963fac17590c4810b012c2788119010a045404780e5031e0abc08e8365131225bc4c382bb00c20df414c84dd1f8d0476183866d116904662d580c4822b021400580ef021f0734026405780ae06ba062c085009a002c08a8139018a03bc29384990879031602680c5011e0a5c061818f02b20abc4bc40c5809a030c02580e506ca11544c44085809a021420f8192810b012c072804d018607cc087804d010a031420d8453009a030c75581591202254c03c888c818b013402580c5009a102c025838d0f723fa47fa81590f8616043cc83d4822f05644a9410f809a102c025821f04aa043c2148139022a106c2938457051e29da08ac44f0099043e21a842308350216047804d0096039408e80c3021e04544c482eb022e236c8f6808502310476026811d0327131c284411d809600242af854509e231da08cc95b11de04744b2410f811e012c072818d162240ec81784df131102161388f40809b013408c804b09ea064a026c10f009601342148119011e021475584111fd1021602582eb21761044769404d809a04641ca849b010901361bf8119021e013407b808f009606341b3849f16220bac09c90bb1da61e642088aa1098e059c1cf83a10c12006429d449f86ce0464087804b1fd605647558fe90f3210442148a4107290d9e025811909e6064e0ac89a88233157c00483e5021e0134025811906ce064c1ca8525085212bc22bc08f001603d41b2817d03a625da0bec48d0926430a087c0090abe05f41f2819302fa00242af83e5021e14942eb4193809613c208cc0090abe3512087c55f001205f41f283e1009a043c2e7811908ae0d9a08cc04b01ca261c00580091ab6023c24f896f01ea036c08c417d809603944c1804d001600246ad819309e60a140be8525130e264c280849f12de03d406d862b0fb514060c9804b09e61494202434f809603944c4808f031e467414c8b448327012c07281f2809b157c0c985010bae002c0c7855f009a0d3a280c04b001603bc39b80ec895f175c24fc18f0abe14c488a849f0b9d11560258f971ed2137c7d14365811e012c7b482eb1f450a1602586768327064c042c04b09ea039404281f284ab012c07284f503e726240acc04b022a24e47fa41158c9a012c49e4085809613d4047808505d642ec8628fa31da6136c0ac8900810b04e402584f5011e063c7f58ff51ed23fa475584d9052e26a44808979010a04544a54193827207cc02580090abe1e5c00580ef011e02b40c941f3809600242af879700160f9427880ef0a4a063c08a8ac50bad064e02580090abe1e5c1f284f10a4a0f840c784050a6244542e78255093e0d9406bc2bd1f4102b618382970cda29a2047c18f032607cc06b8285011e280415782bd213d023e004808f0abe0f84056825506cb15c41fd85f2850b035c2af81930bad035e025876f01ad07ce06b804b0f01064e06b810f8096149427840d7811e064c2d580d7021e2b844db410f8d9e043c7f24193811e00240c9836501ad064e2af8009011e0f9423f840b0d9e3f94087878f212d043e26e909681af1b3c02580e51fee10a486e84dd1311023e36790950e32023c0e686ed0096039404780c3131210a406b81390dc6063c0c68c930b6e059c84c83a5038a07cc48f40d7811e030c84a86ed0d9e012c07287191312031621a84288187012c3cd408fa12a1bcc70c86cf0096039427a87190dc626244d480c3072a10a4208840d011e0eb406289c50ae6236c480800b021e01cc7fc87ef1ed5031679886cf0e3226dc02580e51312002c364890100e60cc408188b7095e03e406b8fa91ed614042b2408f831e06340f9808f123d030e36787190dea3cc40628965050a030c46d91eb06d60da419291cf126e064c48f40c3809603940c780c3116e33d408b82d91fae070c48f428592ca15844d8861f0c42031c06486d10ae62262062c04b01ca2624367818d0ab20e1c4d884b908aa059c29489c70cc227142b9828511b627ec06288b68ab3012c23d8559138a19844e3852902ce0e5c3a646f38d9e012c07286f3212a1c6437b89888e33136426f8ff88def425436785811fca2bb40c790610096)))) (q (q (ReplayFast.packedGroup 6 0x3640a282bc80c33e8455182bc80bf3044857402580fa009402f85250115009603e80250132059c025800900160044047813106521abc25c800b021e03d415e80610135026603e808b004a148408782bd0109023e02589ec81170044025800b001204cc09d832905ed01f6012808f00fa059c04a808a80c700440c78237055e018a04ac0110016002429283450275022e1b1836106be0044005818f0012022c1a0813b0a4208dc157408b80961ac40108011001600240318521027602f4268408581160212031c3d901160474031407d80960d7c358836306c20084008800b0012150c03e917b09da04ec05e8345080901f60478011012a12dc11b835f06c60d840128021001600240ab8131017a0d041a28099023a0af405c807d1d510256025835f0d5e0d840128561031a092a047c04b06be1abc3588361004a0084008800b001201840b3808f1ae6025409d85210a4a03d41a384d0812b0d84025835f0d620d8c01080bd068a1342047c04b06be1abc2b0851480c315842618514804b018402586b1098a059c0458315004200440058009004a0bdc0589172804b00945cd804b00c21ac401081748117008400880090abe341203cc02105b50186008800b00120ca418e8130804709840118960809b0d8c1b582f68043008400581cd089e01840b38333009901860e684950041008e13089b50bfa26ca010c18f055e02b40e680110096002c0048023037a00840308543098e131415e86c30b860d142bc811d016216ac045848b1f310186227819d0abe073401082bd004a02840b3804d0096148c0624021804602b40e6818f031a018403c8543011e03542db83a502421924010408f831e06347c78f7d018607141da8fc080f3073404d844f011d0186056844f00960024057806102ce148c02680b512f20f0c478801d003e2514048887f012a01e42308ef080c30ed41d28fa1015a063c0308023031a2f9482740af804602b40e680af0cda030e0c7818d1f1e3df40e18dea816b073404d40af889e131c0838167003a0132011c44f039a02d448980c3015e0af47d080e902ce013408e801d0046041a074c1cd016a244c06180af057a3e8405684c70cd902be227804b0a56067405786c281ab063c06a806081b70dfc3bd40b5815a0734008804b0016002406d85230a560134099831b05ee0d8c05a8fa1057a18ac0618926816b047405a864681b702b422781cd009609240b384c70cda3e8415e86290d86248c057c18f031a0d841b180da815b113c0e6804b031e06344bb80ad137e14ac2e6819d0492254426386c3116a170c1b08363060e02bc48e80db83de0ed40f840af831e06f40d484ad0af23e22056c1cd0096157c35a80ad015e0af4012824901420134062c3c30ba102be0e680af123a02b44bb844f0096063c004809b098e059c026801d078623fc1c58951111602440d480791d8102be0e686b501860af404d84c7015d030e0128b20815b073435a844f0a4609240b382bd098e026e08e8fa0812b35cc4ba408f82ce013400e810480c70af4161405f80961b0a026c01100160024291813a8043063c0318e0b031e018c0b28dda803b012c1b0836905ed004609c808f002200841b2829700be013400e840b043e012c53b80948043017c026801d0816087c09c80110096002c0e680f501de0a3c2638a7706e610a200ec0c3027200840e281c3018a0ec400e402180be0134004818d015a008450d81b2804302b402f8251016a030c10f813900220134038808f07b20d9414b81ab11521d9c3fc80db056a0094169897d12b212d4138809b003a03fc0f680210e72031443f86f1082e15b204dc139011e0044056805f04a202d41ec8365052e087c0d5876d0e02013400b809b05b5036e056805f04a2063c0c68a27239d02d616c88c2815b02b409c8011009a01c4047800b123223a419880b5051e0a5c14c82c506ca1d5c07a88670a521af449340b5801201340568093013602d42a180c300be087c09c80110096002c48980db06ca08242148a35149611fc00e801f01dd036e0c780d3055d02d648b80090abe0f8448c80ad0a86017c10f81390022023c02580db05d642ec1dd80330169036e02f821f027200440258fe907760efc05aca31123e10a41428710815b030c06d80c502720714047805f043e2d9c3b3914911ba0044025863106fe036c06280c30272071402f821f0ef6012c7fa813901b6031406181c5015a004433484f1123d0076008808f00960072056c0db00be013411681390022023c005818f031a07c416682d9016a03c405640b582aa013406d8687001202d404940db81b6017c02682350096157c2ba86c30b9d036e008804b0012157c06d80250c32047c0b383a30852045427883e50a92072404240db80be013411a818f0012024c22e81670556036a056c0ad06c9036e008804b074605ac22b8428818b0044047804b1fda0bac866405f8abe017c2e980c5009a012c21d843309e2045a062c011022a102c062804d00e2012c1978241087210ec219842909e208940ac878914761e3c3ab848502e62402061c011011e012c0c680c2818b017c062805f07e90316026804b087610cc27881591381030e5888fc8812b10e4214405f809a017c04a8009013207340b38011009a012c005818f087210a422b841d055d025602680090876) (ReplayFast.packedGroup 6 0xbec849434b8b1e0fec1a4c5e7049a06ca15dc2bb08c90d1e0158e72868b0e6c852434389162c5416b433f860a125a18ac1c31b5d052e26c814a860f122c1ba40d9880e2da205ec29b0179015e18380571fd23f2406c8314867745043704333891e4712183c0571fd23fac1998ff31f920cec1838fe486773f2419b85371fca3c347f88bd71862141a199cff31fd20ccc7e48fe500ae0c1e06b830686670e7402b8cdf1fd63f247f28f0d1fe227646f6847307363fb42998338866309cc03042298b362fba0f0c22903c1007e018801f11c90ca6139831d83061792087c54f0272102c3ef810f07290c6e58d860517b90c665f491c4862b3f94183c2f91e190bee13981d285f309c403c42f780621ae2173c27306a6179216ec0f510710b6e5da813085b3184c37042d5804e1ae2169c80102610b3e3b28158859b449409842cb81ea262a162c703158d0b0e1e28a20857b00c436242bba2ce059215ac271222d0ac60ff81d285570dfc22542a186fe0f6a00cc37f00310a1e1bf843e850b0dfc2e0427d86fe11da130c37f077909561bf87ce84a70dfc1aa424b86fe1b720adc37f02b509061bf88aa846b0dfc52c422d86fe0a1a113c37f14d504ae1bf812a842b0dfc240400980124832109c37f1849062e1bf818a83e700248a841f186fe2c620f7c37f165907b61bf8864830f0dfc0c341eb86fe2bda0e9c37f1f7906ce004863883570dfc1ab419d86fe094a0c9c37f10a1063e1bf83f2831b0dfc60f418386fe0d320bbc37f193505d61bf8c2282e7002464740e78012039a0b8c37f0db105be1bf86d682d70dfc74a416586fe36d20acc37f101905561bf8db2828f0dfc401414586fe36c209cc37f0ab504c61bf8804800b0dfc002412f86fe36aa089c37f0eb5041e0048758820b0024654410186fe206a07fc009225d0036004800c817b0dfc53a40b986fe456202bcfd506fe3fa405e8057202e3f442c08fff0172041c80740b99fd202e47ff901706fe070c2c0810481730ec46fb4057817a3f2407f8fe9020202e402b8581025e13640e281c1037e33fc6808ffb1e26400c14c881704e22d4424582e305ce2f4c206840f0e4a0d7202bc37f200240248088299091630340e280570fb22a9440240b99fd20e740898df31bf202e46f7411386fe3fa40e181130b0204c43778db3016a1fe48b38cd1238904c67fd814f1e25044e8008299022602d2080c39b020204e4245813082730dfc2c08170826304c41d88df0826316040e1812f83923fdc0a78f0e8203040409740ff817a03fc7e440b98b02071405c412f876237e207fc37f1fd240347fc858101fd04060e181008243122c60687d92389047614c8117838e021208ac48b13c903a60048ada817b3fcc7e480bd0d0a030a05ec0bd1fe503561bf82f8817b3f247f48feb01d20ec434280bd06fe035c06a8fe4817b404c6fa8ffd0afe02f2074c337076204546fa8def0b520a643c6911f106603a208ac39b038604541f69005022e0466245809a822b3ff46f681151fc9045e1bf8ffd1bea39840e1802d141a36ba08ac27307d5044e06c8fe8821f11fc8e24107838a0416406876511ba3c52080d001029e3c5a07fc2990fce3c4207ec02d1a2d03d61bf86e481df0dfc1ad40e9a23206bc10f81bd0b26047c35a86350c5d03662c08ff481af15fc7f740c381863fc206ac2730532104a062c1c50109030e7f284151fd902f60e180b98532021205ac1c3010902c6239827517cd02be1038a07034902b62c28a10814335c43eb409b880e30a2025c48d009502666218d02812b122c502838e812711cc13c8a250a0e21d43b086290cbd023e247829f1726463c6d6408b86fe0a6445586e504d61db440f81a2810b0dfc373407d8012158a03cc37f09ad01ce1bf81c308ed018e139865880c30dfc209404d8cca18ca025c0f9022500960048d628047102c0f54021875e0eaa00fcbe913c900760d780118eda1c04563400b84e21f8a004c00908b600242a280210096157c2514009801601e400e80f500c2004420d854310960022008c079003a01840a382bd002202140b34011898e0182004c0110096002c00480950a4a47f200ec0210abe007400f84ae803b0184167801d0022002c0c7800906920aa408081670a4a04ec099804d0409007603c80610016007426180731aed0076030807d020e1584012806100fa0b7430d818f055e01e41b0801d05aa018c01182bd21a901f603c800b00c2131c03940798016004403084bd02ce0024290813b0042157c294804b0786175a00fc06100420044025800b0012007c25e81670a422d7c1e1813a803f018400584c700f2007c039810280c70044025800b00121b0c292813a809b012c026406180c6018426281670cae15c403e80210022012c004855f01262d7c1e18525104501f603080630cae15c4010804b031e157c03e82f70a62174a03ec06300420d141a1840480c7002c0088009027601843f280210abe173c33180618022012c005800900c204cc09d83c306360bdc1a28021080901861788011046e063c157802500c20c6408e8011046e035a030c011046e012c2b0861b00c20a8403e808f00c6022a047c011025e012c005800922ee02c2045d17709d901860088237031e0abc00882370096047403e815706be018203ec18d00b2004400580090262)) (q (ReplayFast.packedGroup 6 0x196c14c82211b5e16a48a7911904de06fc11182ef01961e743428d5911c10f5604980390082015c1ea8029007205cc73a43d587aa0fb21e1c0f50eda00141f6827302b215ec1e1867522210f0e6d781c30785080e18282030efa0bba20bc0391e690fb607a87910cb6074c142911704ce07040df8293060a0bbc69f8d4318950dfe85582d72151024e761809307d906ce1bf90948127425c0d99099038a427c19b909d01263cc20d9cec303660fb60c1837f8062190c84d41b3830600e41f590971d8610441c4909f09160ec40d98e19043e0dfa1f5c39b21250f963fd8146859b0b342cf43a589161a7a0d9c593032a06cc35f844d0879060e01c9094808300e40208183074a0fb4019800507d60f921f6d0970082060c01c83ed074910562b587a687db00cc00287e11e62109c5e1909c87b320b46d643a5a12a0e9477581c51dde2f0c1f68eec874b00bc15b41838072060c20a83a51d9200cc26d81151dba1a141ec8ef4882b0e9476344058d0236121d2c599074a42c20c1c039080a060c20981c3073600cc07a876d1daa36bc773441387360ec46e1418380721014209839b006605c437d80050f92060c3b681c3214a136c2b28469070e0f9c22283ce88270e6c1d88e1a880b10141cd8ee0880b00bc1e1800f03061d8c1cd8404881f3b2c74986731da1102684f8dad1f2510167a48e330386289434290fe87eb3ce429f83f38d0a3cf21f5c171223e0a646d783d70482071413889e3066e3d6a1f2d0cb050e3cfa15bc171223e0adc0e28daf050e3d5a15bcf53056e44321edcf35056e42e21e6c7691b590f0e85183a71c39010601c804116ca01ae0b2913f00d50106020803907860f321ecc03304e603541d88dc6879b3b1c01984db022a3b421e1c039008216641d2c65b0196425485c884f10721e443b6802f0916045426983a486bb141479a4041807201045b2835d007242c41dec643217d0d7601c80410b0e2d9433a835c808300e41de80411d8e00e439e842c808301041e180391d8e0ef61e683bd005e00e41ec8643005e431c0e282850d0a27821ecc02f21660714142909507ab09cc34290b6877b0e6c01786070f221a141de43cd808200e4203838708d2159401786070f220cdc1e643c3880e0f0a1e6d095217216a485b43c38db60e1a020c03902160104006435d81ea1e441ae4315a1c2441418a8e34877b424c85585a921590eee2fa8312874b0a646d7914f1b0a18cc0df8732817709c41e64039807202ec8184301968605ba01cc30115aa0ff401c830109d602ec1d2803d1cee07d485f80e703fe3e6414b8cd3236e42f41dac1c30762387a1d2c0bb212d00e605d8039074a12447f543a581760c047648e7700520dcc8528d1706cf1e44035430180723fac05dc367092202ea03fc48d052e01fa05dc0bb1f9202ec1b3858f07fa1a5410e867509963fbc7f883011e190d9e1b3851707490d9e1b38e6306ce0ed41d28eb7005223d42058c6514410ed61b3836e874b02ec7e4836786ce145c1d243ab838646da1d2c0bb06ce140c7868fe511d62efc1d1c2991fe50e8614c86a486ff070c277436786fe0d9c1d088f5081639c473f82990d4a1a1473e43a1817639741b3c37f06ce0e8447a840b074600a476882990d4a1a1476743a391ea102c05d8a210916123401f8bdf00190e861bf80bb1d5600a400287bf1a063fca1b3c37f06ce34f447a840b144212347c9839f807e0e2a1bfc0bb06fe0d8456a83fb11ea00fc146840907163e5414b8bc106950e2e05f800c86ff05348494373851a23d21b3c0bb1fc90d860a68fe686971a1485540bb86ce02ec1a580391cc600ac1b0434b86960d9e1b980390b1e0d9c6bf840b1d6e00bc06f436786e600e41b3803906c30d8481c437d827e09d423980d086e700e41b7c14d20590d9e015802f1c8503de37087df0f7a122c2a640f181ee03c47b8434b8a8e0d2a1b0c31106c50d2e01c902c85f706f43b188dd1e6d02ee2c7817880d71a141ae403980d6163c0bc806b0072163c08583fd1afe113c35682fb06de1e2c05d42fb8b1e0ff434a84e5004107f609686d480d701ac73b82fb03fa01ac01e8e710b1e39fc1ff82990f26445c1388e4a80d701ac0158f37212e430c15bc27104430a64120406b83fa0bec035802b0c0e1d8c2818221056e07141438bfb21350ade84c90c704e20ac2035c02b0b1e00f418883ff0c0e1d8c1d88e2700d6140c86842219e720d9c79d42158f7a340a0fec34b03fa0d5c7618ecb050e3a4a0fec34b06c20bec1a5835703fa39c473c82871c9507f610a876d06e62d8c3b181c503320adc0cb81fd16ce088c1108bfb06ae0c44065865b07720d8c6b086b90b061ba21b9c35706220d8c865436b89ca1aaa1b3c1c517f50d96252846486c71efc681434b86960d5c76180f51da21e4414c84ce86970ec41ab834b1ce236ec73f81c303060d6a1a5c3b10b1e08543b1876d0f2201f42fa834b06c6426c0358e1886c70d8c0e1806b1b5e43421b1ce270b5238921b0ce77212e430c76490bd05320714095435da12e430c2d490c085f7053417d435b8eda36ba1abc02b005e39120bcc3fd02f214f21aac27301a90bee17d90a7212607142c7807d0bea42b41f690aa869f163c33a90aa85f70bec1a6c58f0a5a0d1e1fe8d7f03621a5217dc34b08120d1c2c786752156) (q (ReplayFast.packedGroup 6 0x43621b3c58120750cd601680311c8907be14d81ee862b160486642e58b024282163c58120e109de1fd843084db00cc5fa425f8b02097a128c25105c9006e0c8801a848f09d4120418d85f23a4a0c1c58b16d605ec59e4169959a211a092c57f0769010600d8041018f00e48174041808204941ce806b0036031c0b48033164d05a60b88c0d003640e2092c07b00d60f0c020839d018d03263dd91250e5a14d2063c01b205901ee00d902a8083010400d8f1a8083010403d40c3831a031c088407b803637f2020c041038e006c01c801100d601ec592805680f7136c0198565058e021c07a816f000a11a423884ab0afe204c37c87c9070e0f9c00b856d048e0f3a035c01b206100460e3829700223332020c01b00821fdc81f8033000a1f842138bc3208901060e3801b0082023c8234041a07e006e03580410036105a020c07b008201c401c80cb018603241b340c38036030c77d40c9806609b200dc01b00f610d4143401b80363cdc00d80392162030c00d803901920e9c02b40c980f600cc14340c380f6204400d8f36812703e4009407b8036425a035c01b00d642f200dc183003601ec1e1801b00f601ac049881107e9024e14b8f39214e24bc1ce860880f7006c049804100e2196c0b481c507b6427c24785e100f60f6200dc1830126010403880c9018607140928033003609b2092c829029e2f7a061c183012601ac0618b9d00660faa061c183012601ac0208b9d0066030a064c183012601ac020819d024a032455684db022a43ca092c04100d6024c0c18315019301c432d8f31038a067407a8165050a1d8c3b6874104ee065c5b381af14c208ec19a84db0aca08940648785166a04921dacbdb18da1b7a18acaad033a030e26d80c313c9060e0c18039062a07141eb409381260ed41e98409078601040388039003609b4016803300ae03fc0738e50881300341e983b500d6010401c80270076015c1f5c4db022a432a1e9c315012600e41e943b5808203fc00d83eb076a0714049804100e209b40168e4b029e39fa136c1c5050a03d4136826f0ec61db4409819716ce06bc11d8293044a1e0c20a43eb81260ed40e2803907af3cd40a790b887a7003401382871e690f260168e78876b01040358093007242cc006803b00ae0b1c061c47f16d6429a049c09300d6010401c9099212a071406980ff1ce200b407a876d0811021e0438c6d0ac9024e0618183008200e47c980ff1ce200b4049836781ce015a049c4db01250cee245833a82d301ac84c40c380d6010401c909f212a3e4c84980ff1ce200b479880c303120562061c65b0af62dac33a847f01ce030c0b4909c862b01ac01c90b2858b11fc224875c84470e6c7a5406b87920f5c1118039058a01ac02b80bf1e6e3e6414b83b5125d0b1618a83c907ae088c020807100720d9c02b80bf07d60f0c00d83670cb620a466e83d305890fae1b3865b08360f0c5ef43678066136c08a83b11e7e09c406a8e26868b2eac112431584460e6c01c831500ae02fc1e483b106cd0c561eb83c9068a1a1418a43c98792425a1edc0d3154d0f261eb868507d60f6c246909d1e6211cc4fa920107e21f841e4800487b70fac34283d7044629840ce8f3106221f84213909c833b00cc530416984f211cc65587d70fbe1c7c8a487fb033a05a21ebc3d7007242c21ebc039217200e40c183d7152a10121ebc39b21450f4e2098fa08787084c3e54367a14a3e548518e1b03860a5c0d7876d0ed61bac3ef913f215a0f5c2d48367224d0d560168e508447088c020833f80760032162c271028e05540309149227e0a4c14888dd0336099c0df833e8447088c01c8057216201ae019806a8447088c01c8057058a1a1426d8033062a04541d890d506aa389a18ac0330c0e1db43c883b1073642b42d4831486ff33841e942c5844600e402b804100720b1401c83da858b00ac162436788d20dfa189c5f50626277463f42c581fe39d215bc2c50f65088e01c80570306136c019839b2126024e08a909e808300e402080570126088c15b80bf1d863a4c75088111d950ade11180390082015c04980bf056e3b5c74c8ee91d4609c458f818a856f088c761839b08463b12111c0390082015c049822306ce02fc15b803121663cd44088f96856f010401c80570126088c15b8367817e42541a9876d0785088e01c822306cd0e9e05f8f98844700e402080570126103c1d380310736088c85143a78072010402b8093074e103e1cd840e883b00a473a42b7883a0ada1e1d099038a10221d3c0390082088c1d383c2881f02fc84990951f260f5624683748127103c1ea809308463b2221ac0270019108e01c80411d8e3b4432d841b0392104e1e583c922f90d6e07a835a881f024c20983d5081d104e04983d51da23a4c14c892f0386104a20dc29901ea08843b6879104de36bc88c914f037e0cbc17782250f0e1e821eac0390082024c1ea822306cf42c41a983668447088c1f6c5992171088e24582150532196c3b68791107236bc88c8d85229e18cc0df822304de1b1c17780cb08350f561f683d501261076020803106a61db43c8841d0062432c0e2828504e61a1486a441d8cb60a641108daf229e446413781bf038a088c17780cb1a9e106e3ce88e087db0f5404983a7806201041a9876d0f220fb485683a71c4e1a141aa90d487db) (ReplayFast.packedGroup 6 0x6f426d81e1091605a423386b50fb20e4426841498b0e17d41dd86a302921ebc2dc85e7064d065608a8049194e42e40ca80a883cf1d3c1ae8b3e832b161c32d8f3504e21d3c59f8a9d1a4104560248ca7022a02a2099c9d90cfd04560998057022a06520b4c48b02d218ca0f0ca8f21a9045601984db085a15fc08a90d0832b04cc02b8bdd037a1f0414780ff0d0a08fc303867f0ec609cc2e58bfb1cf904ce0ca8bdd037a1f041478671046620ec01d809104ba04cc26591a506763cfa0cacbdd0f8206f41478671046620ec01d87c117ba024412e813309962d7c205917d1ead012665382db009202a4819902f0f820a3c81c848b067e015c26d884716a61f6416f883307762c8c81b40498f820a3c119883b0152162c0f08593032a179c0f386c10816054c35385b90422012418990390d4a40da16dcca7205e40d42bf87c1051e02a481c82db0d0a40da16dc48b0b9201842ff82da85f31394210425fa13e13b484e40a98152425c054825f09fa2d6c23b425fa06202a616485010f822f7414781bd0152341c84940a98a0213f417c80a904be137c57684f9076a425212fc2f901521f04147837f09ba13ec175848b04d21e443e387df08ca11a41c383e704be42e21bfc7c1217613bc86c40a997ba06f43e0828f00ae02a41bf90a081531f041478bdd037a135c05484d287234494205839089a702fc5ee81bd0f820a3c269450989b20ed2280d02d05f213f43e0828f207614048158c6509f5140602b80bf205e3dc4054c4d9015228ea27fc27105361a0488b44fd846610cc8d444f3a12e0ef485844ed83960252261c4c3207d137e172909487930f24859404980762d7c0488049036d0be616482f9214a0be48578ca721461364799902d21260cfc02b842907b61e443a1917101fe39ca17cc33f194e0be45ad8057085a42c217cc33f194e137c02b87c1051e13cc2768f3f21b2160417c909e89e742e485d848b09f64252277c48b108e1f843c9828f09de16042a044ef9e820ad485044ed89b600cc08a44df867e3f2481c903b0f82122c14784fb2055135e79a86712129134e7c986711df50816246861682773cec0ff8e4a826704ec1028132899f071c047429f853e3a72264c24b1cc5130e1de9050897b127c75b44bb85d6089c4c544b789fa03b2257c029067912966288a2280d701ac80f400189b200046368bda889b00a422644958052345a22cc4590baa4852243c4db0229113604e8c0502e1111e2458a208283122c1fd8140884300f42108b2a87f345dc234820a84970bac12540c9852e1ecc24680c887e711cc44743b3800e143a0a0c38708d205041c743958afa40d2125c4dd0495008e011838c86730fe41f042c593b21a147a042018736080400d82c50b0243642c0801b05320ce40e1837f8ce23d0219cc01b073a38a2185c70f09b211a41bf42c5858a08041ce86b9004e00cc016830b03860ce48078e8f02e63d7c1d98b908673031413e829716620032185ce3d038a09f46eb42c584020a6405a8201073a38843398dcc840308048378201058a15ec2c082c921b20c2c1738ed0861719d486a42c585f23cfc100c39b06720b1424a83bd073a08041638271077204e40ac844d04fa01843ef876500ae072c147829b06163e242aa91c484030ce41628495058e0ef409c81310e021f7c4008f2f238a121c24787711e52471423f850d09b20e54205856f0ada000427f844704010ce6162833907720be421b84a486730b141dc833907e61296164877e87e70b141de83b906b2015c35c84ad1e8205cc26c865310510ce61628bc705ed0b1625283f3092a12bc1cd83bd04e211cc25a83390af60b1225ac03106a60904088882f0aed12be25283f3092a0e6c19c857b0cea41b219cc27d039641a2162cebd20d22b7c19c82c516d5129679283f387e609c41de80790c8215ec4188675086e12bc2398c2f07361292257c2c91d9d0fce1cd83f2895b00b472544a585923b2a1f9cf39092a072c1f982730c8220546c74495895a12941de8271073a382424a864108e620c4617839b1c4112b61ce8dcd04e209f403081bd051e06e470444a5873a3732251c5811c51127e26c801e89370a6c74e4499805a36ea24ac5810d06389466f8e28877b40c41de9067073a387c0e18f37029e430a1dec1a707720ef2248cf37090309c418e43bda0ce0ef476484810b220c6a240cbbd217d0ef68188031077a00c419490c1066e2d6c35c42cf859e2fea23bc2f91e6d0aae23982aa88c3190441842ab84ea0aaa095c12b16ba090222bc57f213511563c98c4088a715fc85f44518afe41aa226c14702aa452489f84bf061740a4847830b1c2d112e85c802d1cfd11260168e66888b051439f91708887159c740443f83fe406221ec02d0c850f5e14d8061165e063a1e9c3d304e20f5a18ac31521650d9e1b3902e887711e485b443980561ae2218c57d03e1108e0148e5c883700a4733441780521ae220acad11ea9103e0a6902e8813053485d43f581ea1d8c3c88a950bbd0fae17c8f3487b709c425f43d9a27e0552165c271005e0bac16543d784ea40921e9cf1904e63caa1a2c08516ba018208bc29f022d0cbe0d18d870349064e1108b5d1b5d062e0c981bd034609ac0c542bf834630ac0d2423d847a0cbc18182bf0689006607c8018879f152435c43a78b02))))) (q (q (q (ReplayFast.packedGroup 6 0xb4722809f820a3a82031c0430016011c1e18ec68087061c021809f04e6007c085806300620d4c0e9828504820bdc3c882430b0215fc5d0832d0405018e00f8187020a027c023800b1f2e018c85c4187813e002c023801f030e09cc08581b500620d4c0e9828504821e4412182b917420cb418280cb05ee16046b38496836b39d40148d1713dd061e32d8273021606d40c385870cb639d485890b90052079a0c3c65b04e6042c0c381b580620d4c0e9828504821e44417824305722e84182832d01960bbc3ce86030f4d061e1398e7504ee42d204fc00b008e430485b830721a9011e0da800b003e00fc158818703f23b34005801f056200fc0c381f9036a3b3c13984a71da61a4c18982171c8a029c0e9809f0b462e140238475016e283a0dac00b003e00fc158818703f206d485f800b003e0ac40c3803f03f206d486082730bf60c4c10b8e770c02027404f8a0f170a11d405b41b58016007c01f82b1030e07e40da827303ea0c041898e7a860300a418e41f5836a002c00f82b10626002c1398277030e3a041938e4a836b002c00f803f0562061c0fc90cf036a0c4c73e41b5805207fc4ec81d2830f00fc2c784eb15aa07d41fe81871d9e3b24053827303361d941ff8ed0830f00fc27581f515aa0ff41f38187217e39dc8608601180609cc3854187807e13ac0fa8ad507fa0f9c47a840b060209cc0c38e7b005211341208285043e0a3c0da4187807e13ac0fa8ad507ce0ff418082730b1e061c73f864107fd0c0673e8187219d0ac66e082b11c3e00fc180869b1b9a389471183271c510c06180861d0d710c06714857d0602001401481f91b790c063df81fd1c450ac601f84eb15aa07d41fe8e251b82388c6dd827304ef00a4158422d8b0e0d2200fc01f045a3f92130c0291cbd08b600f8ec3003e08b484b418188d206020fcc6d504ee17ac2f385c703f108b6005882b019f1efc681909e803f007c755801f019e3b1c3cc8165227e0ca476786851d260f6c76940cf819e007c0058ec902db1a14769822d02da3b32116c57d0a823b42067c00b003e3b247678273019e3b4c17584d5045a11a48bb8356819f09cc2c7816d019e3b320b6c1411da1033e13083471c89007e0b6800b019e007a165cb5b0dc1007e02b81ab0f9200bc34282cb003e12047a042cba1760b2c79a416d8016033c0b6805680fb163403e40cf8016033c7f5800b07123c34138858d1fe614dc0a0855711d6108c0e940cf82da033c0d587e1060209c41628bfd1e7d0c064278791097e0c0465690d8860306ac1b1416d909e1e443b189d90bbd033e79b82cb195a431200fc41102d9002e005902d00160c0481f80cf2092053481e84d90b02007c75c430180160c041de836f0b0212f21b7c0cf001640ea180c40f0017002c180909286bb16341a3430180160c0476241d190921c343b9406f83a201ba180c0cf00160c045ff82f721450c9e138846107e50c06180800b019e3ccc10e90af04e2304403c4313826e45da180c00b214a033c00590af0602105c73943018afa39cc85482d107f600fc1c38fe7085211a43d58f328017002c761814d09e6033c0058301029a137c24f90948603002c06790a08017002c0a6831284a700a412a400b873605341ce825304020c0485a90b3064e39d4203838707ea11a40e58027005e00345548f3501f2002a193c02907e90c061008e1c84a7053406785910a92094a16dca290a390a8e2c3839707f60a8c0c042cf880e0eb4146c47d070d095604e830083df0fec56a414984ea2ea2067c0cf2126033c761814d02920e6c84c41498d0a427484a839d1c3240ac01889e704a9033e06781ef205a0e740a484c31d6e37f48178031000a1f845e1903720720a34593849b1e350a362138f1a83df033c0f78ec5051a42920d8c0071afe0ff40d883e2851b42b45e190ab04e619043f082cf185a339c79941ef87360524279831303de15ec129c20107d507be32d874f04022cfc85990b9065212cc0178aa88293001c14640f1891e07ba067c149205a40c475b839d06de40bc0188dfd1e3600141a9816f0d0a1f843c8871f206e32ac60a827508e611fc14780cf04a603c20a4c14905b63b14799843721450b6e16d82011e690c4e1008ec685b710d424042cf805e0ca20a4c1491d8a00947398029195a0ca485542c9805239da0a4c36d06e60b2475581491d250b261b9836d0b1e19d416484e106523cf2151c42b05450b26146802709010a362c7828d06ed05261ab8480826716142e886cd0ba504560738f9280930b2402440a989b60492024c115212e01240548bc317ba06f43e0828f022a05248184115809202a408a909317ba06f45e1902b213a427c24585071e6104560248bdd037a1f04147811501522f0c3e0828f059e2f740de87c1051e2f0c09942cfa06e40e42458bd71e3509760e4909e842312b479a41e18b0e17d416b86a309120d420cac13902d31ef43d940498092425c024903117ba06f43e0828f01521a140a4ca8f2181012665380490292424c0ca87c1051e08cc19f8057212a427484f84db091605a423386b50fb2164c4198b232131065619b80a8829301246539095213640ac2bf909b17ba06f407f82cf1ce101260248bdd037a1f0414781159a0e40b2024cca7009204540ca833f0152015c3e08bdd029208cc3e0828f17ba) (ReplayFast.packedGroup 6 0x30e210bc14d2129080e0f88f9883eb1524714811b1d0200a4160812b224a062c0d98015071d04b60fa812c8403469420a41ff8a9611620d8c44920c905e60bc81b083f3064410041f5805e108a063d01f00930124004406b9d6e40c4004901900d640b40a681f503f20cdc0a580c683f30534817814d06ce07fc087903a83eb01ac8169037073a40ac6fe839b2072128481941a983121f8455840c783fe1ae2035d03100d6031c0fa841105b20ee40a583432071031e817858d2072122c2ab8d37074901ae0d480c7001201aa063c009203240ac0d480c7082240dc1d09038835340c40d481f883ff00c481741a98352163434d8d7f02da102c3d241a9a05634dc08c816d0679005623f828f02de1be404e8c550029004e147802902de1be404e844d0352315400941f9a05e07d620880310a9e40ea0f3c42f0492047a0f2c3fb05c1078e3e5841315160f144fc41df8d72074e1d390b883a3163460983e10bda0fdc2f141b79e7615f47a041b39f4615f47ce418d805239fa005c4a31c39002600580092055002e004800b1d6d061e24987171b3505ce3d683fb06d600820a5c14b205d05b61ca903a829715fc81a400b8296002c004835d0b3240ba0a5c00b0b3200240a5902f001234dc0049031000a002c004858d1e36398c81d824b1a620ffc81c414b8296002469b414b801240c400580091e361a1481b85052071050613a852e827739ec2be8e8080c712342458fba804b1044424401f88a642c2004c009003e3b0a004c01f004a0024021841900c6002a02cc2d92129002600f81b3003e0094005800900b20d74067c6b9005239c202cc57b00f2425c0d88685019e1d9402c40b788ae4252012c01f0016009405b8063a12e014e00280ce808f001406f87e106c9009600f800b008e1a1403c802500ae2bb403140258d0a01e41ae8024808f007c005804700a5029e32190ea80a7425c0299094808f007c84b835d008e181c3b1805880c70b6409c860721c9009609c86b9109e098200fc0251d92007c012818c803f002c00f80250a721a147678ed104e619043f08d211d25009600f800b004a0ee416c8b5b0d0a0b9c860402586a61d8c01887910bbe1204208854f0589007e01280631d8e007c1d8839f00860d742c680a70282199c0de81e303be169c0cb87650276129c0ac413b8d0a13ac47a82890c220dec179402580c604ec7638025036215ec0c6413b80c63b240318ec71d560d5c0058d1702da1d8c3c8860f1d9d04b61ab8eaa80c7002c031812d029605cc085835d15523cd427f90b8825b018c005813b0d3602dc68b87630f2204b435c860f16b61a14884412d816e05bc38f80050fc2345c3c88407070e11a434d8057017604b209dc0630276002a0a5c35d216104ee1ae8057109e00bc3b187910c1e052a031c00b00c604ec021841d216200141b184811ead04ee031800b003e04ec85882c9073e050468b82fa827704ec20e83f4829742dc34283ce827700fc1cf858d028206f409d80291c963944138848d0c82201a09dc4811a2e04ec8f84141837206dc1158879075e1a5a08cc0050fc21efc08c40638016018c05b8d170f221d8c00285df04e23cdc096c7e10f7e0d8c7ab81198b0a0fec1c3846908ca132c09683dc816f009c01782d100ad018e00580471a2e1d8c3c884810bbe04ec0cb81bd03720a3c786826905d60b12023c3570845010e01f82d0803f010c761800b0086011c00f90970d0a0b94208803100c610440a54063888e43e200fc01f0086011c0318685212a161401f869b07660fec17486d5083e0d440b383ad098a1aa405b84c10b8e093205bc6990aa20a940a9822b0bd604ca031c04300c6425484b858d003e00fc005804301ee427a031c063008601e6850857d2135018e0238043195a425202cd09d2136295473840478016010c023805900c643bc2c082d880c7016400580470086007c03185f701d1018e2088e1907aa3e4c05f81732136074473840598086425c02c800b008e010c70c825f0b0e002c208803113f2427c84c8f930b3e0b3c2f3822d0d3207943da8e7107ce32bc0a987050d4e273c60140598086425c021800b008e014e84d909f0afe0b32023c043003e011c0299095007e07e2029c1ef2129011e021909b00c6014c02190950086002c023909d213201e4189809d03fe085c65780591e6202dc13c8a08808f42842be80470d7101e61898e7080c7010c70c40538086007c0058e19212e426c84a88f515aa102c1f383fd213e39c489d8029013a07fc3da870500a5010e005801f0086018c03c86850a721ae476483350786027a03cc0631d26010c031800b00f201f4763407984e217d476880791d923b1c0a084a680ef00fc0fe40638016010c03183b906a61a14165803102e244942cf83a70d71018e005806300ee42c408c81c921710466005806300ee42c485d8549030e00a42b390b9023242c20c3c171224a340c85c4077803e002c03b858d030e00a40e983471ced011e09c87bd0e02011a0e9c03f0b1a03dc01483471cfd061e005801f0d7201de01f80770052061c2f8869b1ced061e014857b068e061a0dad0d90afa43420c3ce811cfe15f40a08e7a80ef12440b89125000a15ec1ff90d90afa07f486840638d0a010a023c1cb002e01dc1c6404380863b2400f8043008e3b3c76380630652)) (q (ReplayFast.packedGroup 6 0x1de0f88159060a039c188805d861608b43de87b31cee00b48584051852e04aa00ac39f007e143c0d9401380263864009801500a2387c1cd8e211b9a2ecc71282f51c4d014670f8e1b0132389a012cde11be2039c6e14015802636ec00a80250932053470e4025802636ec00a8e1f1b9a38a40c58ddd049637b41cf800b021e387200ace1f1b9a38a470d824b1bda00540148dc101ce03246ee40159c3e386c714818b1bba039c6e082bd1c3a046471181f50679004e00a814d0026009484a8f311ce2427484b8473005a1594002816f03523f9438284cb00ee3b0c04e8159078204bc02881fb027a1a4409a4045868e1ae2009c013029a0052009c015004a011412f800501ea062c3f0876d03263b4486190b91cfe3cfc7d090d5025606a4655847f0d720f1400940458736033c11f821101ce0c2c14b801d038e0f2200ac045002a01747389093212e014c014802b1d86145c7f2405d802a0094027d0951e6239c4849909d005a427c2829096802b0094022804f00ba163c07d8269002a009c01481f6802b09a400280f50fc21db43c881931e7e0bec8618ed1182a0054655412787f61eb4146405d804a0114027805d04d200ac0938f371e66026479f412781f6049c28b81af85d23fca093c2750602429414b837081f742ac86a8099218101760c5816f01ea1c7c3b6819321aa3cfc7d08e7f218609d4073847322ae3fca027c05d04be062c07a876d0f22064c02781270481013e12f90b91f4242b473f804f1da10176012805d019f03d43b68193019e435479f80f50eda064c85c80f50eda064c00287e11fe6109c86140cf81ea1db40c980e705f5013e00a8374808b009402290a11ce2013c0f98079213608d4067822705a5013e26f826c808b0094027802706aa143c02280fb01263474013850f035e00a409d81eb053239fa0d7c4a703d60a6476840939a5e39f2022c025034e034c14b8bc9063e068c15f81bd0f2a367c0d7835f06d21db43b582a90e0244fc0228c151e8210c479d40459e7a39f407c8093008a28ba07dc1ff01f6392c015829e81f70d8c0d980fb03d50d8e13a80e706ee11cc1b982f71d0200ac7fa42f78afa0f941f941ffa1ae3cf417b8e7c811310cc47c816103fe02221aac05d009d0c2e1aa8f9685ef3e7c07390c104963fc2027c0f50eda009402781f30326436407a876d032608d4868429f871a3bea0f9c3fb0f5a07942c483b6822f1b4455a811e80ef425c79880e71f260a7c84f40259766009403b8e7105ee0e54016802900560d1c84a8ec3073607cc84c8a61022e427a17bd097000a1f843e4814d03bf428426f830b212901de0a6804f04be08fc1cd80e7089601dc256802d1cee39442678e7880ef42c479a8f97099e42ca027c08b03bd009603b8025009e19ec738909b087a4252027c02500ee01e4738804f005200ac169cec31fca039c17b426d8e424252027c0790d71009603b804f0cf600920fbc1f71d890096012805d84be08fc1c880e7095a00b47398e7707023942012c05d0116009486190b91cfe0fbc7f94025800a1f24045805d21720bec73f90ad004a039c167405da17e0b4c854404f809e01dc136805d04d339cc73b80991cfd017602e802b1fce3fac0b4c09904d10176014802700ba05a404c83a11d8905a61b190ad02d208b21b1c0291da2039c7d0405d9e6e429476480e71f3208b407c872f00ba430a136c077011606d435c4269a1b23cfc1258ff2809f013c12f823f0722039c256802d1d0239cc73b8e5109b20a5c102404f80ee15240c5800501161efc3f087c904c2013c7408e77061639d2027c549075a0ed413680e704d20acc764804f1da509b62a48363217609b4862436386c63cfc12590c286c70d8c7f543b59f463e5c0278f98875b42bc852804f214509862a48261217e42d47ce80e7010e3fba1d0c58d0516058421984e70e2a0eb40e8407780ee39c403b9093212e014c1cac027005a143c84a4077866e01dc7398395004e143c11f825f01ce394411687bd0f6639da1cac08b1cfd01de03b8027005a0e5203bc0050d72022c3df90c31e7e42b486c81d3049601dc7f943958a1e0e46858825f047e428c79a80e71f2e0e0614b848d070208b21c6c0e71e190dfe0a68f3286f73d042c08f3486ef39dc862909709763faa1b9c6bb1fde39ec3d590d286df394407e8f9683ef3b2476181f71da10dae09686b886cb097c35c4363809e3fa21aed0c70afa433210bc21721250d5e714857d1c450cce1e68332869305341944347829a02da1a1c5ad023d0cd60a6801e865b2eb4750419f833e0682194d0b30afe431a193c58b0d8219bc10385b883ef11541ff40a3880e083c0528707235e028c0fb431d83e20c12189d0a90afe428a182d0a52146021c180cfe701ce3e5217cc54305f109162c7824485f7062c7d042f78492425a177c4070d6d0ba604c8fea85cf06f412942e1a1ca0e9487342db85a215fc00f82d381324342168d0b1013242e2167cec901323b42134c26921610b36019902e859700ac11c42c580520e9215cc2d30ad9016602c8ec28563082c85d427785b23b4a136c0871fe909a673a84af1d8d098685490d3217e42d415e8ecc847f08fc1368fe884bf0cd420e8ec6849b0e5c1cc82da84933e4c0ca909283eb16442be807903ea42ba121d0cb08aa4262116c76d0f22) (q (ReplayFast.packedGroup 6 0x9c414380d522260ec472041198b023d9208ac581002240ec11083b904e20dea081c40901fb0ee407e81f909bd03f6008836681b703ec07e80fb0036036c7a0410185c609bc13340db838a036c0aa884d02b21d940628291052604e41a98199032e09bc131823b0cd608940658baa81fb006c5e340fb850e071446e87630fbe452440883b900360044019892f00ae0a3c0a38581079643142528bea81b3004478d40b38a2e3f52028c47300a1029e0148118813f2e3419f4099885e00fc2738c12811700448164059802240b400d90ae80a309e41f48d20809f1dd41f14045902a15b201ac0fd1cd500862f3858509720bfc24e40158f7a07f2009c4d901f50046008811b002600540088021212639c406c9096804300540098011004219ec03c909304ba425a008c01100a2013a008c0111e6a004479d804f008a00440108bb31e6e15fc7a081f1010e142414f8034809f0054022cf310023069c02c80a5008a00845d98011053215241a24011802242e2022c011212900d6018809f0f31004601a839b0022069c0528058802302640228035073a022c0198011009e2e8c7f6404f834e38847cd90bd052e03e41cc8103055e432c121848f0fc2119c53483c7039a299a008c08b006602640228035073a00445d180d702b211547f94011814e00447d0804f1f39022e022808b0255029e01081690afe16045d98e3e81330054022c0350132034c0228027033a003204cc035073a386484b9099213e133c7c94059802600d2028c1a7014900d601a90a300a200d41684051806a4252025c281034900d601a8685004100d601a804b17fe04e41a98ec4806b012c01a8bff0639012e01a80510096069c052854904ee016415e82ce80b32c7c35c404b806a01440d380a5027e012c0738239006606ba025c035034e0144052813f013100d684980350762012c8508ec3057a425a025c04b15da3f948508e19212e039c26c8f9305da0812025c0050fc21f240ef9096806b014426f81a7014a012c01a8aed1fca425c0828248806b00143df82b3006a3b5c2848ede809701645768031213238647f28ec3212e012c08a4059800a1f243f081df014d00d605983af006a093a028c051002a4252028c0152126014402c802d074a005484f4059802a39c2028c015212d013e2bf811c80430084027836d0042004e1ce80128043013c010811b00290086027811b00a2013c02c8e71212e424c029802100563f9202cc04f1ce2425c849805901b30e5408c4059a142426c03c82350492089c1cf8fe480a3013c08d8012804323d42178020809f069c02780a500a2425485b8f352162016409f90b905ea0e6c19440a581b201ba02cd0b703d60a6485c405180b20e7402880a5034e013c02e81010afe1cf4018808b21a1040602880a5009e07c40ac810117461e640bb410180a23a84018817680a302940d3804f00b20e7402e810104023cdc0f8805082030164027839b014a069c1ce805d0202007c2bf8349219e0bd48684101814a056408080e702ee0d1401983a2820301640aa880f014a07c41cd82031f3e3e6c0a48fa081a33e8c7cf82f71f3902960d3804f00b20e7402e8f31213a0d1c84b8441027211fc1a98b6b1d850166027815100de016409f80a5214a3b140ac803103110296027815100de0164052813f013205540ac82d90e463b24767808703120434239827502023aac01384cb01a20b7c05f8db6814b080479982d91d250166027806f00b2424a037c0a5041e02b4203858700dd016605b805882a305440b581a7009e036409f831c82d7069c02780d902a204fc0b58099840602640f88fa082d70d140ac80e7053205dc0198ff282d307c46ee4151834e013c06c9097016e092404380e71fc9036610780d900b904fe16d8312809f004c00a839d009d04be7f9802b1cfd048e79a90b7217214148514109898e0422087c5ef03d2086a07dc4dd1fd1028e14f8e92814311cc05089f480ef2e2c15f405d815a0bbc051405582a22a1a00ac013073a0052028c087053d0056087801504d2014401581ae80a30054028805d00260ec4087807702e6022c7f9816b0e12059439183110fc23cfc6b090d1218601541be80fa80ab0154234847b08ca1a8426583850e39015609f83870c1a0f9c6748c0f00aa048c2ca8ae680ef15ec03b85f102d204ea03bc50f07f6009c1c3807708d2011c7f5410f80ba004c1d88051002a39cc8538f33214a043c856829901620d3a087cfe7085242bc3d5818118210176028801500260174087812d05f20082087c2391ce610e47f3405d802a017408781af005609a2087c0150472017203bc1650e820c443f083fb070e11a45d3840b07ba132c2328f371cee302c862405d9e6639cc7f390a5085242bc26e844480a30054028810f05b608fc04581d305a20c443f08ff32186482c23482d721aa11cc79f4051802a08fc11c8fe72146021c852401580ee01741cf801500a204bc0c5822d0f7a1ecc0c9c2c91d9104be1cf832d01163e8200ac03f0a1e04bc00a822d0f7a1ecc28b85f0802b145c00a412f8a2e017a095c64321a10176087805d04be022c1f682ce80bb042c19f80e700ba062c0458bde821f39cc851802d011642b2028ce731d8a3e54014805080ef01dc1cf815903e21bac3c98d2b1f41033e01f850e80ef056403b825f0009) (ReplayFast.packedGroup 6 0x4184005802704820a3c01b80bf001e04240764053804e007c03c828f03020694135824d0482425c0299092808b00140224079817e03b401b800b001e042201bc03703b2331201bc38b017e00dc186803b004e004475e8e67001602740b886fb096d017e287801e805f0b1c832401f803e053402f8079005e418a03cc05f0126029c03c800a8127017c00f80390236399c833906f074a106c01580b31d79017e02f801f09fa043c004407b8726012202fc01f00f6017c01c857b029a429c83184fd0012214c8558093215a0dfc852909302921fec0b74093829a00e483184fd1d8a00a408d8e7280bf007c0a6805e80f7002c03d8093014e01e6008816d036e06d40af8078814f41c42be906a812717c400f84fd023604ec25380290d3e122c0da407b803e00e4049807b014e0124005801f069a0e7c05b8e771fd613f4015830f1d9206f412a40b7803e002c1a684fd061e04b40de83a5016339fc1298ed0814f007c01c865b019615ec83590670cea41b4830906f0916340c31b87b50f761fe48b3883722da118c2338b230c5a11bc23582950a222cca03dc01f0072002c2bd807b0092028c83590691efe419c830848d0d3e1fbc114859d004e132c21f827307c619ec1fe8e6e80f7007c01c807b012741a485e84fd1d960d3486582c51cf101ee03d817d1f32122c7d0407b8af6214c03d90971f3201f68608651218501ee00f8145071e449401c807b1efe13f475082c1069a394203dca97003e1fbc2658161148613dc2bd801f0996009c1f1838f0f7620dc3da87f910a6196c065834d0e2a024c254807b0c6e2c8c14e86510c5a15a484d85110bb62cca03dc18d1da1007e03d8049014e15ec03d807d0e7a08cc5ee81dd13ae42e435a831b06261f04147801f0916340c57a8632814f01ec03e873d06360c4c2bf90d1016e045400f407b80f6114403d906480fb01c42a4800900fa029c5d98e7501fa096c7f480b1216d03f6004857b01ae3024005800f001a16d40ec830e816302c418980b7066a050410040d7846233f433340b984fe16940cf40b180fa029c73a8071001202dc2bd90b90162077485980b91f2e194485b86670b4902e600580a700e2002403e8e750162077485981d703b206f485c800f0d3216942da90b71b1e204c2cb800c816342e405b857b072606e433390b301620a940cf40b19f2e0ab4328827f216d029e05b8071001201f42bf8e7b0a921a14867801f21a2029c189839b072e33a41cc825902cd029e2bf841122fa1a9426d829b01ae04147ce407d801601c400482e7061d01ee2a480110036052a01cc0110071002e03e800b008601f4005801100f5011e16e8b228087006c0088039017240ba017cc1100b1002e03e802f00162d6c1bd839d17fe02c400883670b0242541388405217100be03e802f1c52387c0a6857d1c36388c1fd821d11f236ec0538dc0805f15ec0a680430be2011c017803f073e06cc07e8c1114da1bac6d681b481fb05342bd90af14da1bac6d690d8805f010c42a80fd005e00ac253852d027503f60238043036a0d6c03c40478022010c0b681c507620d72021c14d07f6140c10e83b1008604b4008806b070e11a400287e1008e0164852820b06c1011e1c384690af6011c79b90bd050e425a058d0bb01fa137a03ec151016213f4004886f02ee01f41ab41778306387c058814d0306386c2bd815102ee0024429834d1b8238946dd8e27005214146e6418382a205dc437800882f709ac1204177816213f40a8407d8162054403e84fd001101f6058815109fa01f40a683fb0f5a010c22f854508b6107c35591730cfa13c20aec14d03e502c60a8817702f615ec0b9800b1c3237340248e1f023e38840588e1b066e38947138473159e09346ee40b18af6047c7108e1f02ba373405886851c4902c614780b11c4d057670f8dcd0f82370420880e90bea3894713847302b9060618682a7040d05ee0b9869c82ef05a40a8417390de01220b5cb6b0f8208cc0c1809701d603fa08fd1d703ba17d408f8af3068505a6024886f1c3905467049067073a418c0a89071058e15f4832906b0a06087475e80a71ccd0546342906d20c20ec4834906f02a234847924151a0de1f5c3fd81491e49051635f8734827f09fc10381a1034a0a042d8404b84fe08ac025412b84fe16141cb83991812059c56b817b009708c4103804b02a5043e03e811b03ba297c08081a315d2043c10c410183ba068c820811f15e6182c2d640a380924062039c11d01fa051c8a480a31e6e01cc46e8e1f038a0ec485e40a381fa0ee405186b90f96009c11f838b0615028e07e8087017203f40518ff5006e1f2c1c58fa2814703f40aa9167057a471424680a301fa02e40aa913f023a0ad414986b904fa06fc0e081c50a1a11c48b391c5090a1234255846902020514405838901960ee40008387081a0efc20387b12332098436485a0823b02e407e8011207640c426c833b207104668ba91c48173006c00880fd1a2a032c035807120720a6405c8061010a04c488f823d223103f61dc80110b0203f400d811900b213cc0a5801100360cdc81b839b1e3640e417a90328233046407e801b002240c208cc0fd003600442bd8675206e3c6c81c847302850456209848b05860de207ec0fd0b0201642c08115074e104c8624115822a04642c0801120be)))) (q (q (ReplayFast.packedGroup 6 0x1164198029008a42b45d79092808b007c011800b001e0c3c0b581bd00de1a2c05840238046009c0098f7f0052418c833801f058e0cdc836839b20de41a4830848f0c8a3c92014c029009200a4022801f0af6047c01380130d0a01347c98f99022a3e82026c027009a078c109909e809b425c03e90bc808b01145ab8026808b009c0098beb004e084c17280268053008c8338023004e004c7bf81e320dd009e0138029003e011466f801300163e5c84a90b9216242dc14d848f0c763cd2013c01f004e0a8c022c0270af6007c014804923ae00be09585f6804f00bc0138fe9008a2ffc26f804f008e061c0e9404785d642ea022c01f00520cdc2bd8027008e047c0178013008a101c11f8059009a43ec7dc910b22121944883405985c2436a026c027005e08fc02d90a2807b068c0d2820d0b61009e01780290092007c287803d004e004c7628f9521263f9c85680f12149009e01e8027003e1c9c005830f037a02c41d28e7704a63b22017c02f009a009c02f404d809e428c85c804d0cb600bc08580ab0f7620dc3968493008e007c84a86590536061c13580e30c660c0c575851f04be01c43e2404d97fe137c02781d3092602ac14d81870f7620dc02690ba809f004c7cb4047809200a2017c02f0026011c5ff805916b5011e01790b10052007c0178049002615ec027846905ae047c02d8fb121b643fc85690a70536123c023405b80260166031869e809f00bc00990a300c60442022d0a32162004c0318c28805f033c00f4029805200bc0a6802300263dfc8318171224a008c3d990668053008c8328023029a009c009801f1efe418c022841b00523af2022c023003e45ec0ea840b099628ec833402fa0ca008e011802f00360dec0228023003e140c74940458046004c77d8023029a3ccc79b807f1e6100be06c80238022008c0178367006f010c815402f80d6140c00f402988661b52011c0130046002c0e18fa1029e3e4a011c0230016070c84b808f213d008e468800a802b01648314013849a005401180131e1a3ccc79b8033090e3cfa009c023003e004c1268407006e00547f48f491ea2073c1d28f568047007c0098029049a101c01b801500461a1411f81232161008e01780230726007c0098029049a101c01b80150af6005c342830f041a1a9c0de85b90bb208fc027804502ca432485e9167084d013e7f98feb074a3f9a011c023003e004c014824d080e00540278449066e016c0418fde80b705948b39067084e41b2027c01f002609342038037002a3fa48408e6920f600ac1d29082805f008c1268037002a015c02780330092418c837848720cd008e0118029806e0dec00580290022007c0098407006e005411f836701aa09c426f40298052012400f8013080e00dc00a857b07261a6400b830f027e0da40de80af0bb208fc02283148027004c1c34029806e00ba009c01308d200dc00a805b0052012402b856520cd00a602d801f002611a403a801f0016003c02e8449002a3f54014906680b7007c009803700b601d4832405b806e004c027c04920c900a626d82ba8027004c011c01b002200dc014902a8027004401b801500ae11a400f857b009e061402d8011006e0054005801f0af60d9c5ad843b0386179c30382bb02e20a1418a876d1026004c89282790046040c7a7405b802200dc0198b5b06f610ec85d8b4700f1013e2bd801f002200dc00a805708d2002c08385bd03f6013c1508c8300661d8c3ef82b116b5013e1b38037803e002c00780370f5a053404483b703ca00dc00f804f07f60e1c04480070016003c2bd83510cba016a044c01f07f615ec2a2844f0e9501d600b9041041a138a027c037002a15ec03a804e81073f647f08fdd0a0a3c2a00bcc090d32054c152801681031bf4258407587f6007a01fceaf1d5a3ac404a8eb2806f007c3428126802f1a642d881b8802b01d400b803f001600dc0248099002a06f40e581c320d2007c2bd85e70af2079c2628338802b00540fd8075002e020401b8049003e02240418ebc811300540fd8075032e1d8c00b8081006e012400f80890d36106c07a4089802a07ec03a8017003e020e041828f007e02fc36a85510d410206040801681070eac0054075802e00dc040806a802f00dc05f8017067e01aa00bc0830036002c0e1801503f6320c3ae911f035a1bec3b180f5004e01d400b877e80eb020c00581c3002a07ec641875d223e06b410f9125236e0a3c00d864f15662ffa00bc075002d020e01b8049203200dc0249065011200dc0248082811300dc029402986ce010c0514015806e0054073806a802b02240148043002a00dc0249065010707e48379063022a419a014c015011200dc0058049005e0dec0af81d2802b022401b8081009201ac049800b029a00fc00f857b07f61a6c04185bb0bb200a47628ecb002a204c2df4029813a0dfc73990a700520a1a04ec01f0daa102c00580df0052005473c8ae31c95024e0a6803f003e418c75e86d50d36102c20d80de811300dc049808100d60124830800b0386007c76180890d3639c2044c029003e15ec1fd85bb0106176402290988103007c005800f01020222049c03700f3137c815801b00a7012483040378716004401f80531e4a00bc01b801f0016003c830807904d609d40d1832f034a095c1d4828903c241b203cc01100a6) (q (ReplayFast.packedGroup 6 0x11b47c7404f803e0242017c025003e01340078b1f1f710026012801f009e028400480291f2a05c489282b31f2d00a60179040804b007c01280290712008405680a10f8208cc14781330bd2117c2d981a504d601c488b8f9280e30dbc3c8402180420302014c02500223dfc7ca82330f8221bc0b580ad012d00967b88f93005201247bf8071003e00941cd8f9701b63e6a012c0c10216007c7d88eff01f63ecc1d8802502be3eda014c0491efe3dc4014800e812301cc7cb4029803e0244014819d1f4d024600f8f0100660a7a014c2711f3210147d0401f800e143c014801f0b1a05e40a68fc31f5a3ed472c809b1ef6003c782802b04e210145444029803e16340bc80070022143c7c58e5909fa076c1878ea705ce379a00fc58d02f205340038591003e00a4024839301ae13f418781d90b623e545cd80891cb6024c76740898b1a0a2c28c868505021a3c0e88623085e0d42014c0a1029a00a47d78fa5009a3ea2014cf7f0182042c5ef85910b1a05e40a68299005239547ba86b31dfd00a60418765005216340bc82151e0602447bb401f803e02842c885f90152007c04c8045229216340bc80ab053202240598ef68157393c7b7843f189102667c780390131007e2c68179029a13f4196801f1f2902a60a68fa501aa16340bc8e53029a3e947d78215044e29fa034c069009102860088f7e813f09c40304069800e0ff422f806907be113c094827a813701247c540998182042c7cc80d110510246138819b1506394203cc08507b50166043906480a300cc054403b8356020a01bcebd0836003a010c1ef007a0124010803720ca00ec02881f920c5014601e8049006e418201dc037004200f4024901b018e40748138f190d0a0e6c836800b204100860108037807a006c01b4021807a0124010906d05ae11a401d814320dd00ee01e80358092419a010c021007a01240f79065007641d484480d5012a44fc6468f8701ee02fc07f8034807700f402481ef20de122c007809b036100862c3803d009207bc832803b0712406c063868500420ec483683d31e32045c6fd80a1046e3dba01dc67520da011401d87fb203601ac0639021204e05243288058807719d4836803b210e41dc84680f70156022407682df0536132c55d403b8d0a41b404a8599227e3af401d807900a2013483c40518786014203cd075211232341c58f8680a3042c02c8051013d016608589fd067d00f601e801100f100f6342813710de1a1408081ef070e28542008091017e039c00b8699049a002412f8ae9007a0edc0de826b0aa20a3c04c824100b102662cc824121c2438c06790de81230e1c200886f02020c3c0ec81d7051202441db84e902ce096435f85af0d11024618781d703b20a244378387080228546b281bd01d207bc082809904660244179409987320e1c1f38a1510de1a1408085870012097c32585cf0b5e1a24265809901fa040a082c3270d82171417941039c7238ac71b8de30206112c00741038162123c14d8bd71ba503f602286f913363a2c7448e8d1d06395c0588e86812300ec117809080f307bc052807881ef166475e40f58832003a034c40308ba01a2078c7310105033609e816318c20332005c00b055503be00580f681db002c19d400180160002062c00b0189038e00583d6817b002c05e40878016021a05ac00b0169037e005854081b3002c14140d580161b82067c00b02b5032e0058358816f002c0f640b3801607aa058c00b061102be005810c80c3002c03040ab801603ba053c00b031d027600583f08133002c36f409580160552049c4950051023e00581948113002c198408580160f62041c00b02b101fe0058ab880fb00ac0074079801606c435c407580160212031c2f10e21016e0058364809f01bc12f400980b63b14005804f0012018c0ee81bd0b0a01e403a8ef280f3002c03c8ecf00c606f40ad800900c6077476540798012018c0de805b10de04fc34c8ea11b823b2476282b71d2501d63d2840b178a0172027c00900c607641188207034a002403181d90462081c2d881dd037a013c437858506460a042dc85d900de057412f8171100215b47654063861e002202fc00b06d5017600582b880b7002409585850e9e17dc027cec90b0a002408f886f009e337c0a68ecf00de0c3c12681bd04be0174400805b1dba363c76c405d801604c202dc6fb1002016c6e38e9f158e3aa202dcd8f1b8a3a6c24d8ea4809f013c0268ed0809f002c0048587023e3b8c76a8ee50d0a3b9c76782ab1d2d013600581c8808b002c0a3402d80160b52014c00b0271009e00582ca8047002c089401f80161dda009c00b0859003e35c800b8016004c01680230052009c2c0801f001e4314852909719be4304861816b05362c7c1238f36802700b40098f98805b00b40118029004e004c00f800b001e2fac7ca8cdf1f3e3e847c9816b1df63a842398275096900b601180490052009c1dc801f005a01145ff812b08f10116014834b0046007c013800b001e337c86a816b213a123c767829b1e7a00c40ba402d8046012401480270772007c0228bff015a0e6c22181d3062a00b4247868b02e10116011801f009200a4005800f008a123c856830f02d606f403780b0808b008c0248027009a01143ec8467079605c2026c57b0046012400f811f2132432c14d8bd71e71) (ReplayFast.packedGroup 6 0x4e00080d3009200440608025061e06f400a816900263cd2014caeb04ca188c42986b0804706ec14780288043008c008831b0022000406980c100920094011830f004209440eb81d910de08c4017402984d6018400a40278022000406980c10092009418781bd10de00547498ed100263702011c0490022000406980c1007a00a2010c049061e008411885b08043012418781d9034a0bf400080d3064a030400880250269007e00f80092195007e00880030012005400f8049204207e40a69064803f000c004906910de0024710801f00123ce200fc001061e06f400a829b000a123c1c1401d800200142478015013a11a40714017802a02f40004011800a005c00a8001003a00446038f3301f242b4247829b0041007600b81910092000c83140118006005c83140038046000400a80031022005c00e808a800700540118017001200740088003209900760118027003e00741ce80091c41009e00e8011001240ca00ec39d00460054000801110221d1400080150022008c408839d052e00746fe402380460054000829700e9008e00881a7002e002418b8023038a0e747a640238022005c1ce8f1c804303c40704009800a0004047839b001201ec831401f802a09c446080008013008400a80010012007a010c39b002a0014000801f0192022a00fc39b0022005c78e83b100020e6c00a8297016a374200dc00500fe000200ac0050002005484c839b011e424a00bc001011e001200ac005002e006c00a90612056424c18781bd003e426c84f80cf0256427200fc591042e0ee400a906121260c6c07a8ec2803700540c88052802f023c0004015800a00040478015000a004402080012056428484a81c50666427a00ac0112056424c0e283b306da011484d868d1ce1003e4378e26801709ac0304005800a006c00a800f20cd001600a8017212e000414b80c50016027c00282228017002c7ac401b802a3c9c0088f1e800b425c79b800100360a5c04f80052061006e00280c7002a005e0058f26800b00540088f27000a41d200ac015214a01240d39097000a3cda00ad0c3009221bc00080d3061e00940de80c1212e387c79b801380020a6c07c8ac70aa61bfc1358723227e06946cd80cd198d00160028013051e419c604827f0f8206ec02582310172054c02d827f0726001c5cd80888027419c43780011c3e1de4861400580260a3c8338c0910de1f040dc81bb03b208c42da808303260012009c0b32181003e00890310017425c00181910069002614b809e800709c4000829700c100060048001017e3fac0048f370012425c0018011001240c40018095227e002400d83db2189000e004800320cd002600580031652000c004800b00b100260a68008801700240a680110012000405f800b0196015a005d09500120e6c1ce800f0022000405f8057008600cc1668f35008e18242414009802a004c005800900064184792808720ca0ecc138802301b2270c391913f22ce45dc23480ba802b000400980a300063c94005801720ca136c0198015017e0494057906b20da02945dd8e6701ca13d46a88054802f000c009800b023601f473340158026000c83040138016004c00a8087212900560048013002a006c00580171e6a01e485d401780e6002200ac011205e047481540138022002c01c80131e3640ac035903b0a5a1322009c009001600e40138095002639c48b383f92141004e01c8027010602543c9916700260f6c05b8ed30a5a3a02009cf4107f2392a005c009000202fc00580111fca3c345938271080a2f7a005c003165100266168003001240b48498003002a13740058f3305d609c41ed84d50f2211a43a1917722e239ca005c0030016021c825906521b63d2400d82710042440a005c003001300448314003800202fc0018feb0012000c84b808303562adc76440098006002485240038012000c00584fd0026424c01d8ec48027000c0048c2c8017000c0048c2d0006002404390a280070004024839d061e0e5c1cc8ab503b2075c0098017000219e4001800a80272adc00080bf00bd000e0248425000e0c3c00183990b620c840368067011a0822005c001009202e400581bb01d62daa005c00900920e4c009801f010e440487e90db1e92002c87f401f801200040248393017e30848018ff7193a002c80240178b6a0a9c28d80f28027001c1228068801300040048389002601a405f84fd00bd004e0048017003e004c85d401f803e42c400b80df2172007e0098017800202fc7f48001017e00247fa8feb0232122c5ef400982e600040048017003e42e40268016803f001c122858f017e001c077812f001d005e0008009017e3fac003800f005642c41228e768013000400480bf00263faa004c009010e2f7a004c009060e00045e180870092005c57481bd0d320e241c980bf000e00fc34087c1051e445c040826b0849002684b804d213d000600f800100223e4c7cb8f711df601cc7ca80fb07363e6a000cf99003e3e5c0048f9d1f2600047bf8fa100920e4c7cd80511052002c3428f9e80033e6400f8f971f4600247ce8fa100a204840008c2c805f16d403b8134804b0e5c1cc80628003025400091670631008604284be8013008455380091f260094035802f003e30b40fc8f96805f0094027802f1d51013e0048049003e013c7c28f911f0e))) (q (ReplayFast.packedGroup 3 0x34c024801100420bcc1af81bb06820094060813502ae0a3c00a801b08d20e1c032800b03490026000802103760a3c0028015001e123c00480c3048100260088399072e0004069802105e60d7c0dd8341004a0014060813502ae059c285800f002e007c00a80b1009200ac037828f1ec205ec00080d300420bcc1af800500920c3c0ec8009173600a4234807e802f007c0008005091e034c01082f3065606ec1478049061e06f400a8125014e005c030809500ba1334365863d0c7e0c0c39685dd0bb603743d8400f80920c3c00081bd001e006479f400f801e0122009c02b002600c40134013802642e2015cab70021) (q (ReplayFast.packedGroup 2 0x15741e880368013002400a80070022000c0fc90188013000c003801f002a001400080b120da0a6c24780a7003a018404e86350bea09ac2348623034a1b4c1c3400780920044187800101a60084179835f0012001c0bf836d1b3e008c0d2400980920c3c0de886f0002004c004800b1c7600647ab400b8002) (ReplayFast.packedGroup 1 0xb40068001000e000c837400180060044003801f002a001400080b120da0024832836d003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37376 : (runProg 6 (evenMask 217) (s37376,get4 s37376 0) p37376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h79 h85 h89 h98 h100 h105 h110 h114 h115 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37376 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R Z7443 u89 89),(R u1 Z13 1)⟩,⟨(R Z1116 u21 21),(R Z4778 u79 79),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z1962 98),Z5751,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2965,Z6797,Z2965,Z2965⟩⟩,⟨⟨Z315,Z4006,(R Z7605 u105 105),Z315⟩,⟨Z1351,Z5053,Z1351,Z1351⟩,⟨Z2193,Z6090,Z2193,Z2193⟩,⟨Z3150,(R (R Z6981 u21 21) u85 85),Z3150,Z3150⟩⟩,⟨⟨Z600,(R Z4234 u79 79),(R Z7774 u123 123),Z600⟩,⟨Z1519,(R Z5203 u79 79),Z1519,Z1519⟩,⟨(R u48 Z2360 48),Z6327,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3357,(R Z7180 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4510,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5439,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2698 49),(R Z6574 u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3534,(R Z7321 u89 89),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3828,Z7495,(R u100 Z186 100)⟩,⟨Z1154,Z4875,Z1154,Z1154⟩,⟨Z2007,Z5860,Z2007,Z2007⟩,⟨(R Z2997 u114 114),(R (R Z6823 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z357,Z4062,(R (R (R Z7642 u21 21) u85 85) u89 89),Z357⟩,⟨Z1381,(R Z5071 u79 79),Z1381,Z1381⟩,⟨(R (R Z2238 u105 105) u123 123),Z6160,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3184,(R (R Z7056 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R Z639 u9 9),Z4298,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1557 96),(R Z5253 u79 79),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2428 112),Z6392,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3413,(R Z7210 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4613,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u100 Z1851 100),Z5498,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2755 u50 50),(R Z6642 u105 105),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3594,(R (R (R Z7341 u21 21) u85 85) u123 123),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3862,(R Z7516 u89 89),(R Z244 u85 85)⟩,⟨(R u32 Z1210 32),(R Z4924 u79 79),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),(R Z5946 u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3068,(R Z6883 u123 123),Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z4122 u79 79),(R (R (R Z7670 u21 21) u85 85) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1425 32),Z5122,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2280 112),(R Z6204 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3252 119),(R Z7105 u123 123),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z677,Z4366,Z677,Z677⟩,⟨(R u96 Z1599 96),(R Z5293 u79 79),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3446,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z991,Z4694,Z991,Z991⟩,⟨Z1879,Z5642,Z1879,Z1879⟩,⟨(R u119 Z2815 119),(R (R Z6736 u21 21) u85 85),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3663,(R Z7386 u123 123),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z288,Z3882,(R (R (R Z7567 u21 21) u85 85) u89 89),Z288⟩,⟨(R u96 Z1247 96),Z4979,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z6020,Z2084,Z2084⟩,⟨Z3109,Z6943,Z3109,Z3109⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4181,(R Z7702 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨Z1472,Z5164,Z1472,Z1472⟩,⟨Z2318,(R Z6252 u89 89),Z2318,Z2318⟩,⟨Z3323,Z7137,Z3323,Z3323⟩⟩,⟨⟨Z739,Z4442,Z739,Z739⟩,⟨(R u96 Z1644 96),Z5389,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2519 113),(R (R (R Z6487 u21 21) u85 85) u123 123),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7284 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z1022,Z4736,Z1022,Z1022⟩,⟨(R Z1920 u97 97),Z5721,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2864 u55 55),Z6770,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3706,(R Z7421 u123 123),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3771,Z7460,(R u65 Z29 65)⟩,⟨Z1134,Z4800,Z1134,Z1134⟩,⟨(R Z1974 u110 110),Z5815,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2973,(R (R Z6806 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨(R Z326 u3 3),Z4022,(R (R Z7616 u105 105) u123 123),(R Z326 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5057 u79 79),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2202,(R Z6102 u74 74),Z2202,Z2202⟩,⟨Z3154,Z7010,Z3154,Z3154⟩⟩,⟨⟨(R Z617 u74 74),(R Z4246 u79 79),(R Z7800 u105 105),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),(R Z5217 u79 79),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R Z6342 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R (R Z7186 u74 74) u123 123),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5450,Z1765,Z1765⟩,⟨(R u113 Z2713 113),Z6584,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3542,Z7326,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3832,Z7500,(R u1 Z195 1)⟩,⟨Z1180,(R Z4904 u79 79),Z1180,Z1180⟩,⟨Z2014,Z5865,Z2014,Z2014⟩,⟨Z3009,(R (R Z6828 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z372,Z4074,(R (R Z7655 u21 21) u85 85),Z372⟩,⟨(R Z1407 u89 89),Z5087,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2242,Z6168,Z2242,Z2242⟩,⟨Z3202,(R Z7066 u123 123),Z3202,Z3202⟩⟩,⟨⟨Z651,Z4318,Z651,Z651⟩,⟨(R u96 Z1561 96),(R Z5261 u79 79),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3422,(R Z7221 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z941,Z4630,Z941,Z941⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5507,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2768,(R Z6650 u105 105),Z2768,Z2768⟩,⟨Z3615,(R (R Z7346 u89 89) u105 105),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z261,Z3868,(R Z7521 u89 89),Z261⟩,⟨(R u32 Z1218 32),(R Z4932 u79 79),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R Z5964 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3092,(R Z6903 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z478,Z4134,(R (R Z7675 u21 21) u85 85),Z478⟩,⟨(R u32 Z1432 32),Z5133,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),(R Z6214 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z692,Z4386,Z692,Z692⟩,⟨(R u96 Z1605 96),(R Z5304 u79 79),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,(R Z7257 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1001,Z4713,Z1001,Z1001⟩,⟨Z1887,Z5679,Z1887,Z1887⟩,⟨(R u119 Z2828 119),(R Z6750 u74 74),(R u119 Z2828 119),(R u119 Z2828 119)⟩,⟨Z3670,(R (R Z7399 u21 21) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3886,(R (R Z7572 u21 21) u85 85),(R Z295 u66 66)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4996,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2136,(R Z6034 u74 74),Z2136,Z2136⟩,⟨Z3125,Z6963,Z3125,Z3125⟩⟩,⟨⟨Z548,(R Z4190 u79 79),(R Z7711 u89 89),Z548⟩,⟨Z1482,Z5177,Z1482,Z1482⟩,⟨Z2337,Z6272,Z2337,Z2337⟩,⟨Z3327,(R Z7145 u105 105),Z3327,Z3327⟩⟩,⟨⟨Z743,Z4458,Z743,Z743⟩,⟨(R u96 Z1648 96),Z5411,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R Z6492 u21 21) u85 85),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,⟨Z3500,(R (R Z7295 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z1028,Z4746,Z1028,Z1028⟩,⟨Z1927,Z5731,Z1927,Z1927⟩,⟨(R u119 Z2869 119),Z6776,(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3719,(R (R Z7426 u21 21) u85 85),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3794,Z7478,Z158⟩,⟨Z1141,Z4812,Z1141,Z1141⟩,⟨Z1990,Z5842,Z1990,Z1990⟩,⟨Z2982,Z6812,Z2982,Z2982⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),Z4034,(R Z7630 u123 123),(R (R Z347 u67 67) u79 79)⟩,⟨Z1362,(R Z5062 u79 79),Z1362,Z1362⟩,⟨Z2208,(R (R Z6122 u21 21) u85 85),Z2208,Z2208⟩,⟨Z3158,(R Z7029 u123 123),Z3158,Z3158⟩⟩,⟨⟨Z622,Z4262,(R Z7815 u123 123),Z622⟩,⟨(R u32 Z1533 32),(R Z5235 u79 79),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,(R (R Z7195 u74 74) u105 105),Z3384,Z3384⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨(R (R Z1791 u3 3) u51 51),Z5459,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2734,(R Z6602 u105 105),Z2734,Z2734⟩,⟨Z3560,Z7331,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3849,(R (R (R Z7505 u21 21) u85 85) u105 105),(R u1 Z207 1)⟩,⟨(R u119 Z1192 119),Z4910,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2018,Z5870,Z2018,Z2018⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6837 u89 89) u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z379,Z4090,(R (R (R Z7660 u21 21) u85 85) u105 105),Z379⟩,⟨(R Z1411 u123 123),Z5097,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2254 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3208 u110 110),Z7079,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z665 u79 79),Z4334,(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R u32 Z1575 32),(R Z5265 u79 79),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R Z6444 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3430,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3430,Z3430⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4654,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5580,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2775,(R Z6668 u123 123),Z2775,Z2775⟩,⟨Z3619,Z7362,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3874,(R Z7539 u105 105),(R Z269 u2 2)⟩,⟨(R u96 Z1232 96),Z4940,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R (R Z5984 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3099 u123 123),(R (R Z6920 u21 21) u85 85),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4147,(R (R (R Z7680 u21 21) u85 85) u123 123),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5141,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,(R (R Z6228 u74 74) u123 123),Z2306,Z2306⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7116 u21 21) u85 85) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4398,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1629 32),(R Z5309 u79 79),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,(R (R Z7265 u74 74) u105 105),Z3462,Z3462⟩⟩,⟨⟨Z1011,Z4722,Z1011,Z1011⟩,⟨Z1894,Z5695,Z1894,Z1894⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6755 u74 74),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3680,(R Z7409 u123 123),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z300,(R Z3982 u79 79),(R (R Z7577 u21 21) u85 85),Z300⟩,⟨Z1315,Z5007,Z1315,Z1315⟩,⟨Z2143,Z6044,Z2143,Z2143⟩,⟨Z3133,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3133,Z3133⟩⟩,⟨⟨(R Z562 u67 67),(R Z4206 u79 79),(R Z7720 u89 89),(R Z562 u67 67)⟩,⟨Z1502,Z5185,Z1502,Z1502⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R Z6301 u21 21) u85 85),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3335,(R (R Z7156 u105 105) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z748,Z4478,Z748,Z748⟩,⟨(R u96 Z1652 96),Z5418,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u100 Z2671 100),(R (R Z6508 u89 89) u105 105),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3510,(R (R Z7308 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z1037,Z4760,Z1037,Z1037⟩,⟨(R Z1946 u34 34),Z5742,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u119 Z2876 119),Z6784,(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3741,(R (R Z7431 u21 21) u85 85),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z3813,(R (R Z7489 u21 21) u85 85),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R Z1145 u85 85),Z4854,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2001 u55 55),Z5852,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2991,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z4050,(R (R (R Z7637 u21 21) u85 85) u89 89),(R (R Z352 u67 67) u79 79)⟩,⟨Z1375,(R Z5067 u79 79),Z1375,Z1375⟩,⟨Z2224,(R Z6142 u105 105),Z2224,Z2224⟩,⟨Z3179,(R (R Z7046 u74 74) u105 105),Z3179,Z3179⟩⟩,⟨⟨Z632,Z4282,Z632,Z632⟩,⟨(R u96 Z1547 96),(R Z5242 u79 79),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R Z6374 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R Z7202 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4602,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5473,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2748,Z6628,Z2748,Z2748⟩,⟨Z3572,(R (R (R Z7336 u21 21) u85 85) u105 105),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3856,(R (R (R Z7510 u21 21) u85 85) u123 123),(R u65 Z227 65)⟩,⟨Z1201,Z4916,Z1201,Z1201⟩,⟨(R u119 Z2022 119),Z5883,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3055,Z6860,Z3055,Z3055⟩⟩,⟨⟨Z403,Z4106,(R (R (R Z7665 u21 21) u85 85) u123 123),Z403⟩,⟨(R u32 Z1418 32),Z5110,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z6192 u74 74) u89 89),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3234,(R Z7084 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z669,Z4353,Z669,Z669⟩,⟨(R u32 Z1579 32),(R Z5280 u79 79),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2461 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4678,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨(R Z2782 u114 114),(R Z6702 u123 123),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3645,(R Z7370 u105 105),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z277,Z3878,(R Z7551 u105 105),Z277⟩,⟨(R u96 Z1241 96),Z4957,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R Z6002 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3104,Z6927,Z3104,Z3104⟩⟩,⟨⟨Z522,Z4166,(R (R (R Z7687 u21 21) u85 85) u123 123),Z522⟩,⟨(R u96 Z1456 96),Z5146,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R (R Z6245 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3319,(R Z7122 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z735,Z4422,Z735,Z735⟩,⟨(R u32 Z1636 32),Z5362,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2501 49),(R (R Z6483 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3467,(R (R Z7272 u74 74) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z1017,Z4731,Z1017,Z1017⟩,⟨Z1901,Z5705,Z1901,Z1901⟩,⟨Z2840,Z6765,Z2840,Z2840⟩,⟨Z3699,Z7414,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z308,Z3993,(R (R Z7586 u89 89) u123 123),Z308⟩,⟨Z1327,Z5044,Z1327,Z1327⟩,⟨(R Z2162 u34 34),Z6066,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3139,(R (R Z6976 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z567,(R Z4221 u79 79),(R (R Z7732 u89 89) u123 123),Z567⟩,⟨(R Z1515 u89 89),Z5192,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2350 48),Z6320,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,(R Z7175 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4494,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5435,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6526 u89 89) u123 123),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3527,Z7314,Z3527,Z3527⟩⟩,⟨⟨Z1041,(R Z4769 u79 79),Z1041,Z1041⟩,⟨Z1953,Z5746,Z1953,Z1953⟩,⟨Z2946,Z6792,Z2946,Z2946⟩,⟨Z3760,(R (R Z7437 u89 89) u105 105),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3765,Z7455,(R u1 Z14 1)⟩,⟨(R Z1119 u21 21),(R Z4779 u79 79),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1963 98),Z5752,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6799 u105 105),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z316,Z4014,(R Z7610 u123 123),Z316⟩,⟨(R (R Z1354 u74 74) u89 89),Z5054,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2199,Z6092,Z2199,Z2199⟩,⟨Z3151,(R Z6984 u89 89),Z3151,Z3151⟩⟩,⟨⟨(R Z613 u74 74),(R Z4235 u79 79),Z7775,(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),(R Z5209 u79 79),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),Z6328,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3359,(R (R Z7181 u74 74) u105 105),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4522,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5440,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2705 u21 21) u55 55),(R Z6576 u105 105),(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,⟨Z3536,Z7323,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3829,Z7496,(R u100 Z187 100)⟩,⟨Z1165,Z4900,Z1165,Z1165⟩,⟨(R u119 Z2009 119),Z5861,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2998 u114 114),(R (R Z6824 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z359,Z4063,(R (R Z7652 u21 21) u85 85),Z359⟩,⟨Z1385,(R Z5072 u79 79),Z1385,Z1385⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z6162 u123 123),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3189,(R Z7061 u105 105),Z3189,Z3189⟩⟩,⟨⟨(R Z640 u9 9),Z4302,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1558 96),(R Z5257 u79 79),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2429 112),(R Z6394 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3417,(R (R Z7213 u74 74) u123 123),Z3417,Z3417⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4614,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u100 Z1852 100),Z5501,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2759 u50 50),(R Z6644 u105 105),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3595,(R (R Z7342 u21 21) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z247,Z3863,(R Z7517 u89 89),Z247⟩,⟨(R u32 Z1212 32),(R Z4926 u79 79),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),Z5951,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3075,Z6887,Z3075,Z3075⟩⟩,⟨⟨Z471,(R Z4123 u79 79),(R (R (R (R Z7671 u21 21) u85 85) u105 105) u123 123),Z471⟩,⟨(R u32 Z1426 32),Z5126,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),(R (R Z6206 u74 74) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3260 u123 123),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z678,Z4370,Z678,Z678⟩,⟨(R u96 Z1600 96),(R Z5297 u79 79),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,(R (R Z7242 u74 74) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z992,Z4701,Z992,Z992⟩,⟨Z1881,Z5649,Z1881,Z1881⟩,⟨(R u119 Z2821 119),Z6739,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3665,(R Z7390 u123 123),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z289,Z3883,(R (R Z7569 u21 21) u85 85),Z289⟩,⟨Z1255,Z4985,Z1255,Z1255⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6022 u123 123),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3115,(R (R Z6947 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4182,(R (R Z7703 u89 89) u123 123),(R (R Z538 u3 3) u9 9)⟩,⟨Z1473,Z5167,Z1473,Z1473⟩,⟨Z2319,Z6260,Z2319,Z2319⟩,⟨Z3324,(R Z7138 u105 105),Z3324,Z3324⟩⟩,⟨⟨Z740,Z4446,Z740,Z740⟩,⟨(R u96 Z1645 96),Z5402,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R Z6488 u21 21) u85 85) u123 123),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3495,(R (R Z7290 u74 74) u123 123),Z3495,Z3495⟩⟩,⟨⟨Z1023,Z4742,Z1023,Z1023⟩,⟨(R Z1922 u97 97),Z5723,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2865 u55 55),Z6771,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3708,Z7422,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R Z7469 u105 105),(R u65 Z31 65)⟩,⟨Z1138,Z4805,Z1138,Z1138⟩,⟨Z1977,Z5816,Z1977,Z1977⟩,⟨Z2976,(R Z6807 u89 89),Z2976,Z2976⟩⟩,⟨⟨Z330,Z4026,(R Z7617 u105 105),Z330⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z5058 u79 79),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2203,(R Z6104 u74 74),Z2203,Z2203⟩,⟨Z3155,Z7013,Z3155,Z3155⟩⟩,⟨⟨Z618,(R Z4250 u79 79),(R (R Z7801 u105 105) u123 123),Z618⟩,⟨(R u32 Z1530 32),(R Z5221 u79 79),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2401,(R Z6344 u123 123),Z2401,Z2401⟩,⟨Z3378,(R Z7189 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4535,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1786 u36 36) u51 51),Z5453,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6590,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3553,Z7327,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3842,(R (R (R Z7501 u21 21) u85 85) u89 89),(R u1 Z199 1)⟩,⟨(R u119 Z1181 119),Z4905,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2015 119),Z5866,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3018,(R Z6831 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z374,Z4075,(R (R Z7657 u21 21) u85 85),Z374⟩,⟨(R (R Z1408 u89 89) u123 123),Z5089,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2243 48),(R Z6172 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3205 u110 110),(R (R Z7070 u21 21) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z652,Z4322,Z652,Z652⟩,⟨Z1572,(R Z5262 u79 79),Z1572,Z1572⟩,⟨(R u112 Z2435 112),(R Z6408 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3424,(R Z7224 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R Z958 u51 51),Z4634,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z5508,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨Z2769,(R Z6652 u105 105),Z2769,Z2769⟩,⟨Z3616,(R Z7347 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z262,Z3869,Z7531,Z262⟩,⟨(R u32 Z1219 32),(R Z4936 u79 79),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z5972,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3093,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4138,(R (R (R Z7676 u21 21) u85 85) u123 123),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5137,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R Z6216 u74 74),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7112 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z694,Z4389,Z694,Z694⟩,⟨(R u96 Z1607 96),(R Z5305 u79 79),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,(R (R Z7258 u74 74) u105 105),Z3455,Z3455⟩⟩,⟨⟨Z1005,Z4714,Z1005,Z1005⟩,⟨Z1891,Z5681,Z1891,Z1891⟩,⟨(R u119 Z2829 119),(R Z6751 u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩,⟨Z3672,(R Z7400 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3974,(R (R Z7573 u21 21) u85 85),(R Z296 u66 66)⟩,⟨Z1307,Z4999,Z1307,Z1307⟩,⟨Z2139,(R Z6035 u74 74),Z2139,Z2139⟩,⟨(R Z3127 u57 57),(R Z6964 u105 105),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z554,(R Z4197 u79 79),(R (R Z7713 u89 89) u105 105),Z554⟩,⟨Z1485,Z5182,Z1485,Z1485⟩,⟨Z2341,Z6276,Z2341,Z2341⟩,⟨Z3328,Z7146,Z3328,Z3328⟩⟩,⟨⟨Z745,Z4462,Z745,Z745⟩,⟨(R u96 Z1649 96),Z5414,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6498 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3503,(R Z7296 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z1031,Z4750,Z1031,Z1031⟩,⟨Z1932,Z5733,Z1932,Z1932⟩,⟨(R u119 Z2870 119),(R Z6777 u123 123),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3733,(R (R (R Z7427 u21 21) u85 85) u105 105),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3799,Z7480,(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1142 u85 85),Z4841,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1992,Z5846,Z1992,Z1992⟩,⟨Z2984,Z6815,Z2984,Z2984⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),Z4041,(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z348 u67 67) u79 79)⟩,⟨Z1371,(R Z5064 u79 79),Z1371,Z1371⟩,⟨Z2209,(R (R Z6124 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3163,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z626,Z4266,(R Z7842 u123 123),Z626⟩,⟨(R u32 Z1534 32),(R Z5236 u79 79),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,(R Z7196 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z894,Z4550,Z894,Z894⟩,⟨(R u100 Z1796 100),Z5460,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2736,Z6606,Z2736,Z2736⟩,⟨Z3561,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3852,(R (R Z7506 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R u119 Z1193 119),Z4912,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2019 119),Z5871,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6848,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z380,Z4094,(R (R Z7661 u21 21) u85 85),Z380⟩,⟨(R (R Z1412 u89 89) u123 123),Z5100,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2255 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u110 110),(R Z7080 u123 123),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z666 u79 79),Z4342,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u32 Z1576 32),(R Z5266 u79 79),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3432,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3432,Z3432⟩⟩,⟨⟨Z967,Z4662,Z967,Z967⟩,⟨(R u100 Z1863 100),Z5583,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2776,(R Z6684 u123 123),Z2776,Z2776⟩,⟨Z3620,Z7364,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3875,Z7541,(R Z270 u2 2)⟩,⟨(R u96 Z1235 96),Z4946,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R Z5986 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3100 u123 123),(R Z6921 u89 89),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z512,Z4154,(R (R Z7681 u21 21) u85 85),Z512⟩,⟨(R u96 Z1450 96),Z5143,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,(R Z6230 u74 74),Z2308,Z2308⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7117 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4402,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1631 32),(R Z5312 u79 79),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2485 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,(R Z7266 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z1014,Z4726,Z1014,Z1014⟩,⟨Z1896,Z5697,Z1896,Z1896⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6758 u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3682,Z7410,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z302,Z3986,(R Z7579 u89 89),Z302⟩,⟨Z1316,Z5023,Z1316,Z1316⟩,⟨Z2146,(R (R Z6053 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3134,(R (R Z6973 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),(R Z4210 u79 79),(R (R Z7721 u89 89) u123 123),(R (R Z563 u67 67) u79 79)⟩,⟨Z1508,Z5186,Z1508,Z1508⟩,⟨(R Z2345 u110 110),(R (R Z6302 u21 21) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3337,(R Z7161 u123 123),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4482,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5431,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2672,(R Z6512 u89 89),Z2672,Z2672⟩,⟨Z3512,(R Z7309 u89 89),Z3512,Z3512⟩⟩,⟨⟨Z1038,Z4762,Z1038,Z1038⟩,⟨Z1948,Z5743,Z1948,Z1948⟩,⟨Z2892,Z6787,Z2892,Z2892⟩,⟨Z3756,(R (R (R Z7432 u21 21) u85 85) u123 123),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3823,(R Z7490 u89 89),(R (R Z166 u3 3) u36 36)⟩,⟨(R Z1146 u85 85),Z4858,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2002 u55 55),Z5855,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2993 u114 114),(R (R Z6820 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z353,(R Z4053 u79 79),(R (R (R Z7638 u21 21) u85 85) u89 89),Z353⟩,⟨Z1376,(R Z5068 u79 79),Z1376,Z1376⟩,⟨Z2233,(R Z6144 u105 105),Z2233,Z2233⟩,⟨Z3180,(R Z7047 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z633,Z4286,Z633,Z633⟩,⟨(R u96 Z1548 96),(R Z5247 u79 79),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z6378,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4605,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5476,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2749,(R Z6632 u105 105),Z2749,Z2749⟩,⟨Z3579,(R (R Z7337 u21 21) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3859,(R (R Z7511 u21 21) u85 85),(R u65 Z231 65)⟩,⟨(R u32 Z1203 32),Z4920,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2023 119),Z5930,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3056,(R Z6861 u123 123),Z3056,Z3056⟩⟩,⟨⟨Z404,Z4110,(R (R Z7666 u21 21) u85 85),Z404⟩,⟨(R u32 Z1419 32),Z5114,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R Z6198 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3235 u55 55),Z7089,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z670 u79 79),Z4354,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u32 Z1580 32),(R Z5284 u79 79),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2462 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4682,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1873,Z5601,Z1873,Z1873⟩,⟨(R Z2783 u114 114),(R (R Z6719 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3647,(R Z7375 u123 123),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z282,Z3879,Z7552,Z282⟩,⟨(R u96 Z1242 96),Z4959,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6008,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3105,Z6929,Z3105,Z3105⟩⟩,⟨⟨Z531,Z4170,(R Z7697 u89 89),Z531⟩,⟨(R u96 Z1457 96),Z5147,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R (R Z6246 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3320,(R Z7125 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z736,Z4426,Z736,Z736⟩,⟨(R u32 Z1638 32),Z5368,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6484 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3488,(R Z7278 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z1018,Z4733,Z1018,Z1018⟩,⟨Z1907,Z5706,Z1907,Z1907⟩,⟨Z2852,Z6766,Z2852,Z2852⟩,⟨Z3701,Z7415,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z309,Z3994,Z7597,Z309⟩,⟨Z1329,Z5046,Z1329,Z1329⟩,⟨(R u98 Z2176 98),Z6070,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3141,(R (R Z6977 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z588,(R Z4222 u79 79),(R Z7769 u105 105),Z588⟩,⟨(R Z1516 u85 85),(R Z5196 u79 79),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2351 48),(R Z6322 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4498,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5436,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2681,(R (R Z6528 u89 89) u123 123),Z2681,Z2681⟩,⟨Z3528,Z7315,Z3528,Z3528⟩⟩,⟨⟨Z1095,(R Z4772 u79 79),Z1095,Z1095⟩,⟨(R u98 Z1956 98),Z5748,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2958,Z6793,Z2958,Z2958⟩,⟨Z3761,(R Z7438 u89 89),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3767,Z7458,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1121,(R Z4783 u79 79),Z1121,Z1121⟩,⟨Z1966,Z5809,Z1966,Z1966⟩,⟨(R (R Z2970 u50 50) u57 57),Z6803,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z320,Z4017,Z7611,Z320⟩,⟨(R Z1355 u89 89),Z5055,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2200,(R Z6094 u123 123),Z2200,Z2200⟩,⟨Z3152,(R Z6987 u89 89),Z3152,Z3152⟩⟩,⟨⟨(R Z614 u74 74),(R Z4238 u79 79),(R Z7794 u123 123),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),(R Z5211 u79 79),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),Z6332,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,(R Z7183 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z830,Z4526,Z830,Z830⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5441,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6580,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3538,Z7324,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3830,Z7498,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4902,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2010,Z5862,Z2010,Z2010⟩,⟨Z3005,(R (R Z6826 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z365,Z4066,(R (R (R Z7653 u21 21) u85 85) u105 105),Z365⟩,⟨Z1394,Z5077,Z1394,Z1394⟩,⟨(R Z2240 u123 123),(R Z6164 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3191,Z7062,Z3191,Z3191⟩⟩,⟨⟨(R Z643 u9 9),Z4306,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),(R Z5259 u79 79),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2430 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3418,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3418,Z3418⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4618,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u100 Z1853 100),Z5502,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2762,(R (R Z6646 u105 105) u123 123),Z2762,Z2762⟩,⟨Z3613,(R Z7344 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z249,Z3864,(R Z7519 u89 89),Z249⟩,⟨(R u32 Z1215 32),(R Z4929 u79 79),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z5956,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3077,(R (R Z6889 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z472,Z4126,(R (R (R Z7672 u21 21) u85 85) u105 105),Z472⟩,⟨(R u32 Z1430 32),Z5127,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R Z6208 u74 74) u105 105),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3264,(R (R Z7109 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z679,Z4374,Z679,Z679⟩,⟨(R u96 Z1602 96),(R Z5300 u79 79),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3451,(R (R Z7243 u74 74) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z993,Z4702,Z993,Z993⟩,⟨Z1885,Z5652,Z1885,Z1885⟩,⟨(R u119 Z2822 119),Z6742,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3666,(R Z7395 u123 123),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z293,Z3884,(R (R Z7570 u21 21) u85 85),Z293⟩,⟨(R (R Z1278 u9 9) u57 57),Z4986,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6026,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3120,Z6954,Z3120,Z3120⟩⟩,⟨⟨Z541,Z4185,(R (R Z7705 u89 89) u105 105),Z541⟩,⟨Z1478,Z5173,Z1478,Z1478⟩,⟨Z2335,Z6262,Z2335,Z2335⟩,⟨Z3325,Z7139,Z3325,Z3325⟩⟩,⟨⟨Z741,Z4450,Z741,Z741⟩,⟨(R u96 Z1646 96),Z5407,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2628,(R (R Z6490 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3496,(R (R Z7292 u74 74) u123 123),Z3496,Z3496⟩⟩,⟨⟨Z1024,Z4743,Z1024,Z1024⟩,⟨(R Z1923 u97 97),Z5724,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2866,Z6773,Z2866,Z2866⟩,⟨Z3710,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3774,(R Z7473 u105 105),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1139,Z4807,Z1139,Z1139⟩,⟨Z1978,Z5834,Z1978,Z1978⟩,⟨Z2978,Z6809,Z2978,Z2978⟩⟩,⟨⟨Z336,Z4030,(R Z7621 u123 123),Z336⟩,⟨(R Z1359 u74 74),(R Z5059 u79 79),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,Z6112,Z2204,Z2204⟩,⟨Z3156,(R Z7014 u123 123),Z3156,Z3156⟩⟩,⟨⟨Z620,Z4254,(R Z7806 u123 123),Z620⟩,⟨(R u32 Z1531 32),(R Z5224 u79 79),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),Z6348,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3380,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4538,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5455,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6594 u123 123),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3555,Z7329,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3847,(R (R Z7503 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R u119 Z1184 119),Z4906,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2016,Z5867,Z2016,Z2016⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6833 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4078,(R (R (R Z7658 u21 21) u85 85) u123 123),Z377⟩,⟨(R (R Z1409 u89 89) u123 123),Z5091,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2248 48),(R Z6180 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3206,Z7073,Z3206,Z3206⟩⟩,⟨⟨Z653,Z4326,Z653,Z653⟩,⟨(R u32 Z1573 32),(R Z5263 u79 79),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2453 u79 79),Z6426,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3427,(R (R Z7225 u74 74) u123 123),Z3427,Z3427⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4646,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z5537,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2770,Z6656,Z2770,Z2770⟩,⟨Z3617,(R Z7348 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z263,Z3870,Z7533,Z263⟩,⟨(R u32 Z1221 32),Z4937,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R (R Z5981 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3094,(R Z6909 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4142,(R (R Z7677 u21 21) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5139,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2300,(R Z6224 u74 74),Z2300,Z2300⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7113 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z695,Z4390,Z695,Z695⟩,⟨(R u32 Z1627 32),(R Z5306 u79 79),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),(R (R Z6469 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,(R Z7259 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1008,Z4717,Z1008,Z1008⟩,⟨Z1892,Z5686,Z1892,Z1892⟩,⟨(R u119 Z2833 119),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3675,Z7403,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3975,(R (R Z7575 u21 21) u85 85),(R Z298 u66 66)⟩,⟨Z1309,Z5001,Z1309,Z1309⟩,⟨Z2140,(R Z6036 u74 74),Z2140,Z2140⟩,⟨(R Z3130 u57 57),Z6966,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u79 79),(R Z4198 u79 79),(R (R (R Z7716 u89 89) u105 105) u123 123),(R (R Z559 u67 67) u79 79)⟩,⟨(R Z1488 u21 21),Z5183,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z6286 u123 123),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3331,Z7149,Z3331,Z3331⟩⟩,⟨⟨Z746,Z4466,Z746,Z746⟩,⟨(R u96 Z1650 96),Z5416,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z6500 u89 89),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3505,(R Z7305 u123 123),Z3505,Z3505⟩⟩,⟨⟨Z1035,(R Z4751 u79 79),Z1035,Z1035⟩,⟨Z1933,Z5738,Z1933,Z1933⟩,⟨(R u119 Z2872 119),(R (R Z6781 u21 21) u85 85),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3735,(R (R Z7428 u21 21) u85 85),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3800,Z7487,(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨(R Z1143 u85 85),Z4843,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1998 u55 55),Z5849,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2985,(R Z6816 u123 123),Z2985,Z2985⟩⟩,⟨⟨(R Z349 u67 67),Z4042,(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z349 u67 67)⟩,⟨Z1373,(R Z5065 u79 79),Z1373,Z1373⟩,⟨Z2212,Z6134,Z2212,Z2212⟩,⟨Z3175,(R (R Z7042 u74 74) u89 89),Z3175,Z3175⟩⟩,⟨⟨Z627,Z4270,Z627,Z627⟩,⟨(R u32 Z1535 32),(R Z5240 u79 79),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3393,(R (R Z7200 u74 74) u123 123),Z3393,Z3393⟩⟩,⟨⟨(R Z905 u50 50),Z4590,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5462,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2738,Z6618,Z2738,Z2738⟩,⟨Z3564,(R (R Z7334 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R (R Z7507 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R u119 Z1194 119),Z4913,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2020 119),Z5872,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3052,Z6853,Z3052,Z3052⟩⟩,⟨⟨Z386,Z4098,(R (R Z7662 u21 21) u85 85),Z386⟩,⟨Z1413,Z5101,Z1413,Z1413⟩,⟨(R u48 Z2261 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,Z7082,Z3211,Z3211⟩⟩,⟨⟨(R Z667 u79 79),Z4346,(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u32 Z1577 32),(R Z5267 u79 79),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2459 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3433,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R Z984 u115 115),Z4666,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u100 Z1864 100),Z5586,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2780,Z6686,Z2780,Z2780⟩,⟨Z3642,Z7365,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3876,Z7545,(R Z272 u2 2)⟩,⟨(R u96 Z1236 96),Z4951,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u100 Z2067 100) 112),Z5996,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R Z3101 u123 123),Z6923,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z518,Z4158,(R (R (R Z7685 u21 21) u85 85) u123 123),Z518⟩,⟨(R u96 Z1451 96),Z5144,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2310,(R Z6232 u74 74),Z2310,Z2310⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7119 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z721 u110 110),Z4414,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1632 32),Z5314,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6476 u21 21) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3464,(R Z7267 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z1015,Z4729,Z1015,Z1015⟩,⟨Z1897,Z5702,Z1897,Z1897⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6761 u74 74),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3684,(R (R Z7411 u21 21) u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z303,Z3989,(R (R Z7581 u89 89) u105 105),Z303⟩,⟨Z1317,Z5028,Z1317,Z1317⟩,⟨(R Z2158 u34 34),(R (R Z6054 u21 21) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3135,(R (R Z6974 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R (R Z564 u67 67) u79 79),(R Z4211 u79 79),(R Z7724 u89 89),(R (R Z564 u67 67) u79 79)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5189,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2346 u105 105) u110 110),(R (R Z6304 u21 21) u85 85),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3339,(R Z7170 u123 123),Z3339,Z3339⟩⟩,⟨⟨Z777,Z4486,Z777,Z777⟩,⟨(R u96 Z1654 96),Z5432,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u100 Z2673 100),(R Z6516 u89 89),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3514,Z7311,Z3514,Z3514⟩⟩,⟨⟨Z1039,Z4763,Z1039,Z1039⟩,⟨(R Z1950 u34 34),Z5744,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2924 113),Z6790,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3758,(R (R Z7433 u21 21) u85 85),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3826,Z7492,Z184⟩,⟨Z1147,Z4868,Z1147,Z1147⟩,⟨Z2004,Z5856,Z2004,Z2004⟩,⟨(R Z2994 u114 114),(R (R Z6821 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z354,(R Z4054 u79 79),(R (R (R Z7640 u21 21) u85 85) u89 89),Z354⟩,⟨Z1379,(R Z5069 u79 79),Z1379,Z1379⟩,⟨(R (R Z2236 u105 105) u123 123),Z6150,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3181,(R Z7050 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z634,Z4290,Z634,Z634⟩,⟨(R u96 Z1549 96),(R Z5250 u79 79),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),Z6384,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R Z7206 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z920,Z4606,Z920,Z920⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5480,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2750,(R Z6634 u105 105),Z2750,Z2750⟩,⟨Z3589,(R (R Z7338 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R Z7514 u89 89),(R u65 Z233 65)⟩,⟨(R u32 Z1206 32),(R Z4921 u79 79),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,Z5934,Z2025,Z2025⟩,⟨Z3060,(R Z6872 u123 123),Z3060,Z3060⟩⟩,⟨⟨Z405,Z4114,(R (R (R Z7667 u21 21) u85 85) u105 105),Z405⟩,⟨(R u32 Z1420 32),Z5116,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),(R Z6200 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3236 u55 55),(R (R Z7095 u21 21) u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z671,Z4361,Z671,Z671⟩,⟨(R u32 Z1581 32),(R Z5286 u79 79),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3439,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z989,Z4686,Z989,Z989⟩,⟨Z1874,Z5603,Z1874,Z1874⟩,⟨(R Z2785 u114 114),Z6726,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3649,(R Z7378 u105 105),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z283,Z3880,Z7558,Z283⟩,⟨(R u96 Z1244 96),Z4962,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6012,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3107,(R (R Z6934 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4171,(R (R Z7698 u89 89) u105 105),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5157,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R (R Z6247 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3321,(R (R Z7126 u89 89) u123 123),Z3321,Z3321⟩⟩,⟨⟨Z737,Z4434,Z737,Z737⟩,⟨(R u32 Z1642 32),Z5371,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2515 113),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7280 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z1019,(R Z4734 u79 79),Z1019,Z1019⟩,⟨(R Z1918 u97 97),Z5707,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2853,(R (R Z6767 u21 21) u85 85),Z2853,Z2853⟩,⟨Z3703,(R Z7416 u105 105),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z310,Z3998,(R Z7598 u105 105),Z310⟩,⟨Z1333,Z5050,Z1333,Z1333⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),(R Z6076 u105 105),(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3143,(R (R Z6979 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨Z590,(R Z4226 u79 79),Z7770,Z590⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5197 u79 79),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R Z6324 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3353,(R (R Z7177 u74 74) u89 89),Z3353,Z3353⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4502,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5437,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2686 49),Z6570,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3531,(R Z7318 u123 123),Z3531,Z3531⟩⟩,⟨⟨Z1112,(R Z4773 u79 79),Z1112,Z1112⟩,⟨(R u98 Z1957 98),Z5749,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2959,(R (R Z6794 u21 21) u85 85),Z2959,Z2959⟩,⟨Z3762,(R Z7441 u89 89),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R Z7459 u123 123),(R u65 Z28 65)⟩,⟨Z1133,Z4798,Z1133,Z1133⟩,⟨(R u98 Z1969 98),Z5813,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6804 u123 123),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z4018,(R Z7612 u105 105),(R Z323 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5056,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2201,Z6100,Z2201,Z2201⟩,⟨Z3153,(R Z7009 u105 105),Z3153,Z3153⟩⟩,⟨⟨Z616,(R Z4242 u79 79),(R Z7797 u105 105),Z616⟩,⟨(R u32 Z1522 32),(R Z5213 u79 79),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),Z6340,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3373,(R Z7185 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4530,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5442,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2712 113),Z6582,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3540,(R Z7325 u105 105),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z194,Z3831,(R Z7499 u123 123),Z194⟩,⟨(R Z1173 u55 55),Z4903,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2013 119),Z5864,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3006,(R (R (R Z6827 u21 21) u85 85) u123 123),Z3006,Z3006⟩⟩,⟨⟨Z366,Z4070,(R (R Z7654 u21 21) u85 85),Z366⟩,⟨Z1403,Z5083,Z1403,Z1403⟩,⟨(R (R Z2241 u105 105) u123 123),Z6166,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3193,Z7063,Z3193,Z3193⟩⟩,⟨⟨Z650,Z4310,Z650,Z650⟩,⟨(R u96 Z1560 96),(R Z5260 u79 79),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3420,(R (R Z7220 u74 74) u105 105),Z3420,Z3420⟩⟩,⟨⟨Z936,Z4626,Z936,Z936⟩,⟨(R u100 Z1854 100),Z5505,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2763,(R (R Z6648 u105 105) u123 123),Z2763,Z2763⟩,⟨Z3614,(R Z7345 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z251,Z3866,(R (R Z7520 u89 89) u123 123),Z251⟩,⟨(R u32 Z1216 32),(R Z4930 u79 79),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z5958,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3078,(R Z6902 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z475,Z4130,(R (R Z7673 u21 21) u85 85),Z475⟩,⟨(R u32 Z1431 32),Z5132,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z6212 u74 74),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7110 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z680,Z4378,Z680,Z680⟩,⟨(R u96 Z1603 96),(R Z5303 u79 79),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,(R (R Z7245 u74 74) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z999,Z4706,Z999,Z999⟩,⟨Z1886,Z5658,Z1886,Z1886⟩,⟨(R u119 Z2823 119),(R Z6746 u123 123),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3668,(R Z7397 u123 123),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3885,(R (R (R Z7571 u21 21) u85 85) u105 105),(R Z294 u66 66)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4994,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6030,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3121,(R (R Z6959 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z542,Z4186,(R (R Z7710 u89 89) u123 123),Z542⟩,⟨Z1479,Z5174,Z1479,Z1479⟩,⟨Z2336,(R Z6268 u105 105),Z2336,Z2336⟩,⟨Z3326,(R Z7143 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z742,Z4454,Z742,Z742⟩,⟨(R u96 Z1647 96),Z5410,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2646,(R (R Z6491 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3498,Z7294,Z3498,Z3498⟩⟩,⟨⟨Z1025,Z4745,Z1025,Z1025⟩,⟨Z1924,Z5727,Z1924,Z1924⟩,⟨(R u119 Z2867 119),Z6774,(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3715,(R (R Z7425 u21 21) u85 85),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3793,(R Z7477 u123 123),Z141⟩,⟨Z1140,Z4811,Z1140,Z1140⟩,⟨Z1988,Z5837,Z1988,Z1988⟩,⟨Z2979,(R Z6811 u105 105),Z2979,Z2979⟩⟩,⟨⟨Z342,Z4033,Z7622,Z342⟩,⟨Z1360,(R Z5060 u79 79),Z1360,Z1360⟩,⟨Z2205,Z6120,Z2205,Z2205⟩,⟨Z3157,(R Z7025 u123 123),Z3157,Z3157⟩⟩,⟨⟨Z621,Z4258,Z7809,Z621⟩,⟨(R u32 Z1532 32),(R Z5230 u79 79),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),Z6350,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3382,(R Z7193 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4542,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5458,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨(R u113 Z2724 113),(R Z6596 u123 123),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3559,(R Z7330 u123 123),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3848,(R (R Z7504 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1191,Z4909,Z1191,Z1191⟩,⟨(R u119 Z2017 119),Z5868,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6836 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4086,(R (R Z7659 u21 21) u85 85),Z378⟩,⟨(R (R Z1410 u89 89) u123 123),Z5094,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2249 48),(R Z6184 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3207 u110 110),Z7076,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z654,Z4333,Z654,Z654⟩,⟨(R u32 Z1574 32),(R Z5264 u79 79),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2456 48),Z6432,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3428,(R Z7226 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4650,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5541,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2774,Z6664,Z2774,Z2774⟩,⟨Z3618,(R (R Z7351 u89 89) u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z267,Z3873,(R Z7537 u123 123),Z267⟩,⟨(R u96 Z1229 96),Z4938,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R (R Z5982 u21 21) u85 85),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3098,Z6919,Z3098,Z3098⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4146,(R (R Z7679 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5140,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2305,(R (R Z6226 u74 74) u123 123),Z2305,Z2305⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7115 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z697,Z4394,Z697,Z697⟩,⟨(R u32 Z1628 32),(R Z5307 u79 79),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),(R (R Z6471 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,(R Z7264 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z1010,Z4718,Z1010,Z1010⟩,⟨Z1893,Z5692,Z1893,Z1893⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z6753 u74 74) u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3677,(R Z7404 u105 105),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z3981 u79 79),(R (R (R Z7576 u21 21) u85 85) u123 123),(R Z299 u66 66)⟩,⟨Z1312,Z5005,Z1312,Z1312⟩,⟨Z2142,Z6040,Z2142,Z2142⟩,⟨Z3132,Z6968,Z3132,Z3132⟩⟩,⟨⟨(R (R Z560 u67 67) u79 79),(R Z4202 u79 79),(R (R Z7717 u89 89) u105 105),(R (R Z560 u67 67) u79 79)⟩,⟨(R Z1490 u21 21),Z5184,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2343 u105 105) u110 110),(R Z6288 u123 123),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3333,(R Z7150 u123 123),Z3333,Z3333⟩⟩,⟨⟨Z747,Z4470,Z747,Z747⟩,⟨(R u96 Z1651 96),Z5417,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z6502 u89 89),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3506,Z7307,Z3506,Z3506⟩⟩,⟨⟨Z1036,Z4757,Z1036,Z1036⟩,⟨Z1934,Z5741,Z1934,Z1934⟩,⟨(R u119 Z2873 119),(R Z6782 u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3739,(R (R Z7429 u21 21) u85 85),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3806,(R Z7488 u123 123),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R Z1144 u85 85),Z4848,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1999,Z5851,Z1999,Z1999⟩,⟨Z2988,Z6817,Z2988,Z2988⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z4046,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R (R Z351 u67 67) u79 79)⟩,⟨Z1374,(R Z5066 u79 79),Z1374,Z1374⟩,⟨Z2214,Z6138,Z2214,Z2214⟩,⟨Z3176,(R Z7044 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z628,Z4278,Z628,Z628⟩,⟨(R u96 Z1546 96),(R Z5241 u79 79),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z7201 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4598,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5463,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2743,(R Z6622 u123 123),Z2743,Z2743⟩,⟨Z3566,(R (R Z7335 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3855,(R (R Z7509 u21 21) u85 85),(R u65 Z225 65)⟩,⟨(R Z1195 u85 85),Z4915,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2021,Z5879,Z2021,Z2021⟩,⟨Z3054,(R Z6856 u105 105),Z3054,Z3054⟩⟩,⟨⟨Z400,Z4102,(R (R Z7664 u21 21) u85 85),Z400⟩,⟨(R u32 Z1414 32),Z5104,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3232 u55 55),(R (R Z7083 u21 21) u85 85),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z668 u79 79),Z4350,(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R u32 Z1578 32),(R Z5279 u79 79),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2460 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3434,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),Z3434,Z3434⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4674,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u100 Z1869 100),Z5592,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2781 u114 114),Z6688,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3644,(R Z7368 u123 123),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z276,Z3877,(R (R Z7550 u105 105) u123 123),Z276⟩,⟨(R u96 Z1238 96),Z4953,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z5998,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3103 u123 123),Z6924,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z519,Z4162,(R (R Z7686 u21 21) u85 85),Z519⟩,⟨(R u96 Z1452 96),Z5145,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,Z6244,Z2311,Z2311⟩,⟨Z3317,(R (R Z7121 u89 89) u105 105),Z3317,Z3317⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4418,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),Z5357,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2500 49),(R (R Z6482 u21 21) u85 85),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3465,(R (R Z7270 u74 74) u123 123),Z3465,Z3465⟩⟩,⟨⟨Z1016,Z4730,Z1016,Z1016⟩,⟨Z1899,Z5704,Z1899,Z1899⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z6762 u74 74) u123 123),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3697,(R Z7412 u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z304,Z3990,(R Z7582 u89 89),Z304⟩,⟨Z1324,Z5041,Z1324,Z1324⟩,⟨Z2159,(R (R Z6056 u21 21) u85 85),Z2159,Z2159⟩,⟨Z3137,(R (R (R Z6975 u21 21) u85 85) u105 105),Z3137,Z3137⟩⟩,⟨⟨Z565,(R Z4218 u79 79),(R (R Z7730 u89 89) u123 123),Z565⟩,⟨(R (R Z1514 u85 85) u89 89),Z5191,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),Z6314,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,(R Z7174 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4490,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5434,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u100 Z2674 100),(R Z6524 u89 89),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3515,(R Z7313 u105 105),Z3515,Z3515⟩⟩,⟨⟨Z1040,Z4767,Z1040,Z1040⟩,⟨(R u98 Z1951 98),Z5745,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z2942 u89 89) u105 105) u123 123),(R Z6791 u123 123),(R (R (R Z2942 u89 89) u105 105) u123 123),(R (R (R Z2942 u89 89) u105 105) u123 123)⟩,⟨Z3759,(R Z7435 u89 89),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3827,(R Z7494 u105 105),(R u100 Z185 100)⟩,⟨Z1148,Z4870,Z1148,Z1148⟩,⟨(R u119 Z2006 119),Z5859,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2996 u114 114),(R (R (R Z6822 u21 21) u85 85) u105 105),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z356,Z4058,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z356⟩,⟨Z1380,(R Z5070 u79 79),Z1380,Z1380⟩,⟨(R Z2237 u105 105),Z6158,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3182,(R (R Z7051 u74 74) u123 123),Z3182,Z3182⟩⟩,⟨⟨Z638,Z4294,Z638,Z638⟩,⟨(R u96 Z1556 96),(R Z5252 u79 79),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),Z6390,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3412,(R (R Z7208 u74 74) u105 105),Z3412,Z3412⟩⟩,⟨⟨(R Z931 u114 114),Z4610,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u100 Z1850 100),Z5495,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2754,(R Z6636 u105 105),Z2754,Z2754⟩,⟨Z3591,(R (R Z7340 u21 21) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R (R Z7515 u89 89) u105 105),(R u65 Z238 65)⟩,⟨(R u32 Z1209 32),(R Z4922 u79 79),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2030,Z5943,Z2030,Z2030⟩,⟨Z3061,Z6877,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z443 65),Z4118,(R (R (R Z7668 u21 21) u85 85) u105 105),(R u65 Z443 65)⟩,⟨(R u32 Z1424 32),Z5120,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z6202 u74 74),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R u119 Z3251 119),Z7101,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z676,Z4362,Z676,Z676⟩,⟨(R u32 Z1582 32),(R Z5287 u79 79),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2468 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3445,(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),Z3445,Z3445⟩⟩,⟨⟨Z990,Z4690,Z990,Z990⟩,⟨Z1875,Z5624,Z1875,Z1875⟩,⟨(R Z2786 u114 114),Z6735,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3651,(R (R Z7381 u105 105) u123 123),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z287,Z3881,(R Z7566 u123 123),Z287⟩,⟨(R u96 Z1245 96),Z4965,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z6018,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3108,(R Z6935 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4178,(R Z7699 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨Z1466,Z5160,Z1466,Z1466⟩,⟨Z2315,(R (R Z6248 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3322,(R Z7127 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z738,Z4438,Z738,Z738⟩,⟨(R u96 Z1643 96),Z5372,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2517 113),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R (R Z7281 u74 74) u123 123),Z3491,Z3491⟩⟩,⟨⟨Z1021,Z4735,Z1021,Z1021⟩,⟨(R Z1919 u97 97),Z5720,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2856,(R Z6768 u89 89),Z2856,Z2856⟩,⟨Z3704,Z7420,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z314,Z4002,(R Z7603 u123 123),Z314⟩,⟨Z1348,Z5051,Z1348,Z1348⟩,⟨Z2189,Z6084,Z2189,Z2189⟩,⟨Z3147,(R (R (R Z6980 u21 21) u85 85) u123 123),Z3147,Z3147⟩⟩,⟨⟨Z591,(R Z4230 u79 79),Z7773,Z591⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z5202 u79 79),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),Z6325,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3355,(R Z7179 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4506,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5438,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2687 49),Z6572,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3533,(R (R Z7320 u21 21) u85 85),Z3533,Z3533⟩⟩,⟨⟨Z1114,(R Z4775 u79 79),Z1114,Z1114⟩,⟨Z1960,Z5750,Z1960,Z1960⟩,⟨Z2962,(R Z6795 u89 89),Z2962,Z2962⟩,⟨Z3763,(R (R Z7442 u89 89) u123 123),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37376 ok37376)
