import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s31741 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 101716168335497) (lf 7822230220953321111580) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323595) (lf 13288874054) (lf 130306155323595) (lf 130306155323595)) (node (lf 139653413453998) (lf 115458787917846) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 112711552835717) (lf 783705503086960656) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686383) (lf 9371864810638310735902) (lf 16174686383) (lf 16174686383)) (node (lf 7852433429) (lf 137448081276936) (lf 7852433429) (lf 7852433429)) (node (lf 66528440393785) (lf 9224471006431507546150) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1252047977422454807) (lf 954870335600754742) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639157) (lf 9372081006510169096264) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051466) (lf 909809597630562318) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2105597)) (node (node (lf 105014031999119) (lf 7822230214356251344912) (lf 105014031999119) (lf 105014031999119)) (node (lf 516145) (lf 111060204920846) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 11006148628) (lf 1777825) (lf 1777825)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 11068316686594672459788) (lf 7527172387765978988572) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448523) (lf 17248911468) (lf 14027448523) (lf 14027448523)) (node (lf 68727597867093) (lf 7748524313849688014884) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593097067841052682) (lf 1134990677302861848) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16308986003) (lf 9371864816135868874792) (lf 16308986003) (lf 16308986003)) (node (lf 65427317907527) (lf 6051207673089068548108) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727731871803) (lf 9224480031222948347974) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31337759301641) (lf 1135019264605519907) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845873339) (lf 9372081032898448162936) (lf 16845873339) (lf 16845873339)) (node (lf 14832853149) (lf 909818393723715598) (lf 14832853149) (lf 14832853149)) (lf 3514795)) (node (node (lf 303139) (lf 6862891440528599253016) (lf 303139) (lf 303139)) (node (lf 2105533) (lf 13557309460) (lf 2105533) (lf 2105533)) (node (lf 134156258156708) (lf 1126008766681628692) (lf 134156258156708) (lf 134156258156708)) (lf 3440943))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488437388) (lf 9372080982320913285148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448785) (lf 8707502788712033533960) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461493) (lf 129753378816036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175854089) (lf 918821190502735902) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443154597) (lf 8043618184630142189620) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061472918) (lf 7748524300655548481548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135045111048782010) (lf 134154512400466) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 3959676957) (lf 1117012562409111587) (lf 3959676957) (lf 3959676957)) (node (lf 12685107373) (lf 10805641224) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 1062960572264185870) (lf 8523604047) (lf 8523604047)) (lf 3522833)) (node (node (lf 1026919682631073957) (lf 9372026936926361485336) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1630279) (lf 111061480161302) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1108015258624950292) (lf 68726792233005) (lf 68726792233005)) (lf 3506497))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 1433743) (lf 6863008537417445982238) (lf 1433743) (lf 1433743)) (node (lf 185823505580115) (lf 9002758780282980319240) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775538359) (lf 1062960573874798630) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14161207443) (lf 1080958476085461027) (lf 14161207443) (lf 14161207443)) (node (lf 16577454263) (lf 9372062982216054931510) (lf 16577454263) (lf 16577454263)) (node (lf 14564368537) (lf 137448349712396) (lf 14564368537) (lf 14564368537)) (lf 9445872513899808129212)) (node (node (lf 6241361933) (lf 6862891436130552741904) (lf 6241361933) (lf 6241361933)) (node (lf 8523341879) (lf 10805673996) (lf 8523341879) (lf 8523341879)) (node (lf 761945) (lf 9076897040647423164430) (lf 761945) (lf 761945)) (lf 3195163)) (node (node (lf 1035923583082487942) (lf 6862945485923151052828) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 945846092506480676) (lf 5973286983) (lf 5973286983)) (node (lf 1135039063399170220) (lf 91269531746326) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 828759099802173604) (lf 8043600157037493141532) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 130305886871693) (lf 1126008769299300422) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011597390000) (lf 134150485868566) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 918828891648401540) (lf 954842291477176336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653521) (lf 9298122870339612098590) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716114) (lf 909805199449767948) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554745) (lf 1062960576022282310) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118209782161559) (lf 1116992771199516707) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622761) (lf 9372026966613175435342) (lf 12416622761) (lf 12416622761)) (node (lf 6241869901) (lf 9002686725987477143566) (lf 6241869901) (lf 6241869901)) (lf 3187075)) (node (node (lf 999903581619609750) (lf 7527172381168909221904) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 466993) (lf 17248141326) (lf 466993) (lf 466993)) (node (lf 876579) (lf 111061814788116) (lf 876579) (lf 876579)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 11879686309) (lf 9150485866255372320796) (lf 11879686309) (lf 11879686309)) (node (lf 113813078204559) (lf 17249026170) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407239156768820) (lf 9224263839749136498724) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113809185431687) (lf 900805692213190684) (lf 113809185431687) (lf 113809185431687)) (node (lf 133053390684306) (lf 9372080988917983051816) (lf 133053390684306) (lf 133053390684306)) (node (lf 119311441748167) (lf 7305649320498383061004) (lf 119311441748167) (lf 119311441748167)) (node (lf 67627146502203) (lf 1126015369120530514) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 84628054252200188107210760) (lf 981897974504865827) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2056379) (lf 10805583892) (lf 2056379) (lf 2056379)) (node (lf 16980353229) (lf 9002758783581515202574) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 10773132750418941878306) (lf 6862900447727854010392) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1450145) (lf 1056788) (lf 1450145) (lf 1450145)) (node (lf 16577781959) (lf 134153975529492) (lf 16577781959) (lf 16577781959)) (lf 3391797))) (node (node (node (lf 92919001325701) (lf 3539321) (lf 92919001325701) (lf 92919001325701)) (node (lf 1360113478899384334) (lf 8043537107742221467678) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 14027448525) (lf 891787497707831304) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618382004) (lf 9076897052742051069988) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82208726765350394861289480) (lf 981871586225446942) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 34638307581975) (lf 9372080995515052818484) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 13557137420) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084829) (lf 9076861049233799479378) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959676939) (lf 1144046259834699888) (lf 3959676939) (lf 3959676939)) (node (lf 12685058205) (lf 725157614727577612) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 115458251046926) (lf 14967070927) (lf 14967070927)) (lf 3326229)) (node (node (lf 1368103) (lf 6641539521041959993372) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 10805755926) (lf 179226167279687) (lf 179226167279687)) (node (lf 132507057823949) (lf 6125057705276382412822) (lf 132507057823949) (lf 132507057823949)) (lf 3195205))) (node (node (node (lf 42332338626571) (lf 3408255) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288719401) (lf 7527109338470707314718) (lf 3288719401) (lf 3288719401)) (node (lf 120410819158163) (lf 7748524298456525225992) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775440055) (lf 115459861659686) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 46732801155093) (lf 927837185984806947) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 8043708259921224646714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 747675606019375118) (lf 1794139) (lf 1794139)) (lf 115457138711704186634616894)) (node (node (lf 990895282853224588) (lf 8043483056850111528976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325111) (lf 1125988426924900364) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 747680004065902612) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391773)) (node (node (lf 26940786663461) (lf 6862963500321660567580) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362699792520) (lf 891803996489564198) (lf 114362699792520) (lf 114362699792520)) (node (lf 16175128751) (lf 9224119716864478986262) (lf 16175128751) (lf 16175128751)) (lf 3490127)))) (node (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 12483674284) (lf 7600896313666168111132) (lf 12483674284) (lf 12483674284)) (node (lf 1062970472097464460) (lf 2105546) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007283) (lf 909818395200110628) (lf 2007283) (lf 2007283))) (node (node (lf 17043571204107) (lf 1116971880478433296) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282405011) (lf 9371927861033094037534) (lf 12282405011) (lf 12282405011)) (node (lf 134155184283858) (lf 9076437672385918910476) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445854497302812229816) (lf 115462009143366) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7895918115861830975622) (lf 963872580610506787) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 9372081013107238862932) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 7305649321597894688782) (lf 8389369941) (lf 8389369941)) (lf 3260675)) (node (node (lf 270367) (lf 8043681215233716191248) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 1098966829294845966) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 1098969576328445972) (lf 1876163) (lf 1876163)) (lf 3506473))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611185293) (lf 8043708243428550230044) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 76974940848136) (lf 14966972615) (lf 14966972615)) (node (lf 139104664576181) (lf 1098989370759610404) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783713206245908614) (lf 981870486713819164) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987297813) (lf 9371864818334892130348) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631447) (lf 909818393589497868) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140411) (lf 16778870906) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 119309428007063) (lf 1117009263874179107) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107771) (lf 1157503178686709768) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 7748524301755060109326) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 99517413531813) (lf 8043537104443686584344) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 134151224066068) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 1062964968028782612) (lf 1941613) (lf 1941613)) (lf 3473719))) (node (node (node (lf 110512261177481) (lf 3244411) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702671) (lf 6862972508620426952734) (lf 11879702671) (lf 11879702671)) (node (lf 14027432137) (lf 1062924286098046984) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 7748524314949199642662) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 918826688060915747) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503480342) (lf 9371864823832450269238) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973286937) (lf 115458116829196) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419772) (lf 135255768875116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1270064574955225098) (lf 5829855753602429288464) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 16980091037) (lf 1157515273583230988) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 9224317870850037137422) (lf 17114587351) (lf 17114587351)) (lf 3326231)) (node (node (lf 1324087979945549858) (lf 7600770212876601507868) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211393151111) (lf 1157560354231730198) (lf 118211393151111) (lf 118211393151111)) (node (lf 132507057627309) (lf 90170020102166) (lf 132507057627309) (lf 132507057627309)) (lf 3342661))) (node (node (node (lf 42334217805837) (lf 107212852977692) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 8043618172535514284062) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056095482002) (lf 1107996568135319560) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204310192311) (lf 9224317884044176670758) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1243039680132481045) (lf 1135002771930857507) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825655833) (lf 9371909862027747311674) (lf 3825655833) (lf 3825655833)) (node (lf 8255135827) (lf 9529622542) (lf 8255135827) (lf 8255135827)) (lf 17114783967)) (node (node (lf 4228112407) (lf 7379409277394614468624) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 738678859104550926) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 10066509844) (lf 2105567) (lf 2105567)) (lf 3359007)) (node (node (lf 89462576903014139050622984) (lf 9297933718055750565916) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410416455883) (lf 11141390374) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114652879) (lf 8707754997987748134934) (lf 17114652879) (lf 17114652879)) (lf 3277139)))) (node (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 1523886) (lf 8855274910680699322396) (lf 1523886) (lf 1523886)) (node (lf 1504253957957607494) (lf 141304023040122) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16846315731) (lf 9002758795676143108132) (lf 16846315731) (lf 16846315731))) (node (node (lf 43433863553039) (lf 954846689523687448) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308936851) (lf 7379508369780556333096) (lf 16308936851) (lf 16308936851)) (node (lf 48934106488855) (lf 111060069810188) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827377979499) (lf 129755660517446) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7896026205551422750854) (lf 954875276826345507) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8254890043) (lf 9372081014206750490710) (lf 8254890043) (lf 8254890043)) (node (lf 8389369885) (lf 8707601871202370748430) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 1319071) (lf 9372026932528314974224) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 141298250317844) (lf 2105535) (lf 2105535)) (node (lf 133056343867586) (lf 13288128532) (lf 133056343867586) (lf 133056343867586)) (lf 3506477))) (node (node (node (lf 1188972293469110281) (lf 3277175) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 15906218125) (lf 9150566931048665137180) (lf 15906218125) (lf 15906218125)) (node (lf 5436465229) (lf 6124958618387998687240) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 8707809048879858073636) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837191354310790) (lf 1134992876326117404) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622757) (lf 8043618181331607306286) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061571270) (lf 9002758782482003574796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578660539) (lf 1108019662308687988) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972878685320454294) (lf 1117010363385823267) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 747686057956655112) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 9076689875064563744782) (lf 6376087583) (lf 6376087583)) (lf 3408145)) (node (node (lf 99517413499013) (lf 8043618169236979400728) (lf 99517413499013) (lf 99517413499013)) (node (lf 178126521466952) (lf 738678859641421846) (lf 178126521466952) (lf 178126521466952)) (node (lf 59930564993069) (lf 16375513108) (lf 59930564993069) (lf 59930564993069)) (lf 3375425))) (node (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745419407) (lf 6862999530218191224862) (lf 11745419407) (lf 11745419407)) (node (lf 16174948497) (lf 9076473698983914684424) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 9076689888258703278118) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252850316) (lf 810742494416699427) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 8043744286519220420662) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 9224317869750525509644) (lf 16711885015) (lf 16711885015)) (lf 139105067245805)) (node (node (lf 1946329101) (lf 5829873768000938803216) (lf 1946329101) (lf 1946329101)) (node (lf 4228341791) (lf 891801246301208588) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 137448483930126) (lf 17114587295) (lf 17114587295)) (lf 3473689)) (node (node (lf 127005338443943) (lf 8855148809891132719132) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 747687708901818404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127393965) (lf 9224110709665224228886) (lf 139104127393965) (lf 139104127393965)) (lf 3260743))) (node (node (node (lf 9887797121271134789642) (lf 702640709056036880) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583703057) (lf 9371783745845017919518) (lf 7583703057) (lf 7583703057)) (node (lf 7852433491) (lf 9002956938666584981512) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 137450094542886) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47830836387863) (lf 981883680853491747) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 1125977980355641358) (lf 138003407855819) (lf 138003407855819)) (lf 1056893)) (node (node (lf 6375858207) (lf 8043537100045640073232) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 891801246435426318) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 747687700647411732) (lf 2105565) (lf 2105565)) (lf 3260709)) (node (node (lf 97318121824421) (lf 8043564128240474112028) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 1125991177113255974) (lf 1679437) (lf 1679437)) (node (lf 139654084739278) (lf 1062960572801056790) (lf 139654084739278) (lf 139654084739278)) (lf 3539285))))) (node (node (node (node (node (lf 17314365450) (lf 3375457) (lf 17314365450) (lf 17314365450)) (node (lf 97318121808009) (lf 8043591149838238384156) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082829) (lf 17248600134) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132188794928) (lf 8707809041183276679190) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112711552966797) (lf 900799095143424016) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 8043708244528061857822) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 6051171644292049518604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950812216) (lf 9224480013630762303526) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252047979033067543) (lf 963870381587218467) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 9372026965513663807564) (lf 12416639145) (lf 12416639145)) (node (lf 1126020867820241098) (lf 7748308128972945932302) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2105593)) (node (node (lf 122606218043535) (lf 7379517363785671557136) (lf 122606218043535) (lf 122606218043535)) (node (lf 1056831) (lf 945844441963970574) (lf 1056831) (lf 1056831)) (node (lf 2105553) (lf 1062939679260966932) (lf 2105553) (lf 2105553)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865974057410596) (lf 7822320292945868685340) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912858300559) (lf 17248977012) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 8707755005684329529380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961593105863934074890) (lf 711654505380560924) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 102266796671122) (lf 7896161319033439420456) (lf 102266796671122) (lf 102266796671122)) (node (lf 52232641372183) (lf 909809597496344588) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243630683) (lf 14094516306) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 31337759285257) (lf 1144026463994478627) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845873339) (lf 88519813898248) (lf 16845873339) (lf 16845873339)) (node (lf 14832804045) (lf 7748380186566983991310) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 319523) (lf 7379400274593406222360) (lf 319523) (lf 319523)) (node (lf 1515697) (lf 115459526115348) (lf 1515697) (lf 1515697)) (node (lf 2023655) (lf 115462277578772) (lf 2023655) (lf 2023655)) (lf 3457327))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 6862945487022662680606) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 9002650693891923230728) (lf 7583965257) (lf 7583965257)) (node (lf 134705544077493) (lf 134151425392676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 26939175837705) (lf 927828389891694622) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 9371864822732938641460) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 108861046964236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052310303523002) (lf 135254024044626) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 6107160605) (lf 1135026961187029027) (lf 6107160605) (lf 6107160605)) (node (lf 12685107357) (lf 17248092168) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 1098989369283215374) (lf 6375989279) (lf 6375989279)) (lf 3178773)) (node (node (lf 1026915284316102788) (lf 9372080980121890029592) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 47834058006599) (lf 945844442500841494) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408012) (lf 1126029657402867732) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3522881))) (node (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 11745419407) (lf 8043600158137004769310) (lf 11745419407) (lf 11745419407)) (node (lf 185823505596499) (lf 9076545756577952743432) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672231) (lf 1098989370893828134) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1728659) (lf 1116987273641295907) (lf 1728659) (lf 1728659)) (node (lf 12282290327) (lf 9372080996614564446262) (lf 12282290327) (lf 12282290327)) (node (lf 16711885001) (lf 9003074034455920082956) (lf 16711885001) (lf 16711885001)) (lf 9445872510601273245884)) (node (node (lf 85837127663781805736230924) (lf 7379400270195359711248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 17248124940) (lf 4228243487) (lf 4228243487)) (node (lf 761937) (lf 9224470993237368012814) (lf 761937) (lf 761937)) (lf 3244315)) (node (node (lf 1035927981128999046) (lf 7379454319987958022172) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4899528713) (lf 11007172644) (lf 4899528713) (lf 4899528713)) (node (lf 1135037413527748780) (lf 8707610882799672016918) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 828759099802173576) (lf 9371765730346996776988) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1062970472298815690) (lf 115462278226002) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16577896691) (lf 135249997512726) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453732493) (lf 963849490866135056) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686377) (lf 8855419026968287068190) (lf 16174686377) (lf 16174686377)) (node (lf 120960776315090) (lf 7748272099076415275020) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775325369) (lf 1098989373041311814) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118208171532435) (lf 1144014369366392867) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 8043744303011894837332) (lf 12416622745) (lf 12416622745)) (node (lf 8389369947) (lf 9076473702282449567758) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 999903581619609742) (lf 7600959357463881646096) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056825) (lf 1062927584633036814) (lf 1056825) (lf 1056825)) (node (lf 23757406242) (lf 945847186716147732) (lf 23757406242) (lf 23757406242)) (lf 3375401))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 11879686285) (lf 7822338307344378200092) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 5239505895649074839560) (lf 14966972619) (lf 14966972619)) (node (lf 1675405039931916340) (lf 945866983428735012) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 96217938927759) (lf 918820090991108124) (lf 96217938927759) (lf 96217938927759)) (node (lf 133053390700690) (lf 9371765739143089799212) (lf 133053390700690) (lf 133053390700690)) (node (lf 135804250415315) (lf 909817294077853708) (lf 135804250415315) (lf 135804250415315)) (node (lf 13946297033705294348346) (lf 15839346796) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 84628054252200188107194376) (lf 963886874261880867) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 137449759055994) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 9076545759876487626766) (lf 14832738461) (lf 14832738461)) (lf 3178765)) (node (node (lf 1315075283132653602) (lf 7379409281792660979736) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 2105521) (lf 2105364) (lf 2105521) (lf 2105521)) (node (lf 16577781927) (lf 135253487173652) (lf 16577781927) (lf 16577781927)) (lf 3424565))) (node (node (node (lf 110511187370117) (lf 3162491) (lf 110511187370117) (lf 110511187370117)) (node (lf 1360121175547961358) (lf 6862963501421172195358) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448521) (lf 111059801374728) (lf 14027448521) (lf 14027448521)) (node (lf 9150688575524852891828) (lf 9224471005331995918372) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82209907429036952849072140) (lf 981891931754414110) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 8043618185729653817398) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 1098989369148997644) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084797) (lf 9076897078030818508882) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107160587) (lf 1144050653250650147) (lf 6107160587) (lf 6107160587)) (node (lf 16980091061) (lf 88520081440780) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 8707809036785230168078) (lf 17114587355) (lf 17114587355)) (lf 3211543)) (node (node (lf 30239724216359) (lf 6862900449926877265948) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167328839) (lf 17248206870) (lf 179226167328839) (lf 179226167328839)) (node (lf 132507057823917) (lf 7305649325995941199894) (lf 132507057823917) (lf 132507057823917)) (lf 3227973))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 7600896314765679738910) (lf 3288719377) (lf 3288719377)) (node (lf 133605092909203) (lf 9076689871766028861448) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775308983) (lf 8707809049979369701414) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801187861) (lf 954870335063883822) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 8043735281518988918842) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 891790796242714638) (lf 8255152219) (lf 8255152219)) (lf 14093889002893577273406)) (node (node (lf 990895282853224588) (lf 9371648630159615164432) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325103) (lf 1157562552583929868) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 891795194289242132) (lf 1827037) (lf 1827037)) (lf 3440925)) (node (node (lf 31338833174565) (lf 7379472334386467536924) (lf 31338833174565) (lf 31338833174565)) (node (lf 118760746303624) (lf 1157533967026012198) (lf 118760746303624) (lf 118760746303624)) (node (lf 17114734799) (lf 909835986446893078) (lf 17114734799) (lf 17114734799)) (lf 3162451)))) (node (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 12483674284) (lf 7822257242551085383708) (lf 12483674284) (lf 12483674284)) (node (lf 1062970472298815628) (lf 129755929387116) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16846348531) (lf 7748380198661611896868) (lf 16846348531) (lf 16846348531))) (node (node (lf 25839664226315) (lf 1134986279256350736) (lf 25839664226315) (lf 25839664226315)) (node (lf 16308953269) (lf 9372026940224896368670) (lf 16308953269) (lf 16308953269)) (node (lf 134155184308437) (lf 9224011624975863758860) (lf 134155184308437) (lf 134155184308437)) (node (lf 1153058410315055288) (lf 8707809067571555745862) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7896026205551489900690) (lf 981886979388424227) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16711622809) (lf 9298140915524447191126) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 909817294212071438) (lf 6241820701) (lf 6241820701)) (lf 3293443)) (node (node (lf 270365) (lf 7822338300747308433424) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 1125988427059118094) (lf 1564857) (lf 1564857)) (node (lf 1990887) (lf 1125991174495322132) (lf 1990887) (lf 1990887)) (lf 3522857))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218149) (lf 8043735265026314502172) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 639585915219591176) (lf 13893165199) (lf 13893165199)) (node (lf 134706483601589) (lf 1107996570014367780) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 927828394321764486) (lf 981891931620196380) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11363464596172608667668) (lf 9372026947921477763116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804116164807) (lf 7748380185467472363532) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067229371) (lf 1099008065007419500) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 119309428007049) (lf 1135023662652096547) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 88519813005320) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 108861181181966) (lf 6376087639) (lf 6376087639)) (lf 3244303)) (node (node (lf 95119098552453) (lf 7379481339386699038744) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 141303619682324) (lf 1663171) (lf 1663171)) (node (lf 62129722712141) (lf 1108000964973576212) (lf 62129722712141) (lf 62129722712141)) (lf 3522871))) (node (node (node (lf 110512261243017) (lf 3277179) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450159) (lf 7379481342685233922078) (lf 1450159) (lf 1450159)) (node (lf 16174948557) (lf 1098953083653881864) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 108862791794726) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97316510998665) (lf 954855485616750627) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639143) (lf 7896161326730020814902) (lf 12416639143) (lf 12416639143)) (node (lf 8120901657) (lf 8707809035685718540300) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 135256305746036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1270064576834273290) (lf 6862873421732043227152) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 1564735) (lf 747674506507853836) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 129751902421006) (lf 14967038111) (lf 14967038111)) (lf 3375385)) (node (node (lf 1324087980348203042) (lf 7822131141761518780444) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8486466157489772093634) (lf 1125988427595989014) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590605) (lf 8707601875600417259542) (lf 139104127590605) (lf 139104127590605)) (lf 3162439))) (node (node (node (lf 9887652997286160605194) (lf 107212987195422) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703085) (lf 8855274911780210950174) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 1126010966644834312) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 129753513033766) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1243039680132513813) (lf 918833285130780707) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639543) (lf 8855419042361449857082) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 1062927584632930318) (lf 121510733439179) (lf 121510733439179)) (lf 9445881521099733975230)) (node (node (lf 6375596055) (lf 7895918111459421437968) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 747686058359308302) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 1062931982679457812) (lf 1826977) (lf 1826977)) (lf 3490079)) (node (node (lf 10920724719606218145828) (lf 9371720694350722990108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 113263389532354) (lf 17248337958) (lf 113263389532354) (lf 113263389532354)) (node (lf 17114652847) (lf 9002902903167637831702) (lf 17114652847) (lf 17114652847)) (lf 3293523)))) (node (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720590862) (lf 14094180434) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2056435) (lf 9076545771971115532324) (lf 2056435) (lf 2056435))) (node (node (lf 25840603750411) (lf 963853888912646168) (lf 25840603750411) (lf 25840603750411)) (node (lf 12550856851) (lf 9371765736944066543656) (lf 12550856851) (lf 12550856851)) (node (lf 65426781003847) (lf 945832893064839180) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979483) (lf 134153707094086) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 981896874993221667) (lf 1253401) (lf 1253401)) (node (lf 8254906427) (lf 9372081016405773746266) (lf 8254906427) (lf 8254906427)) (node (lf 14832853205) (lf 9076536752677232869390) (lf 14832853205) (lf 14832853205)) (lf 3416479)) (node (node (lf 1319069) (lf 9372080975723843518480) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 91270269943828) (lf 1548473) (lf 1548473)) (node (lf 16443613413) (lf 1062958370958917652) (lf 16443613413) (lf 16443613413)) (lf 3522861))) (node (node (node (lf 1188989886728896521) (lf 3309943) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318390243469) (lf 9298140883638609985564) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 909805199181332488) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205941) (lf 9002956954059747770404) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 783713199668355102) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 7600959373956556062766) (lf 16443187381) (lf 16443187381)) (node (lf 8191327264458147414166) (lf 9076545758776975998988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663513306) (lf 1126034060818202740) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 7969822190145161576584) (lf 1135024762163740707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 891801246032773128) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 9224263827654508593166) (lf 6376054863) (lf 6376054863)) (lf 3440913)) (node (node (lf 125906229502117) (lf 8043699234030272217112) (lf 125906229502117) (lf 125906229502117)) (node (lf 21743894600) (lf 747686058896179222) (lf 21743894600) (lf 21743894600)) (node (lf 68727060930637) (lf 16509747220) (lf 68727060930637) (lf 68727060930637)) (lf 3408193))) (node (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433767) (lf 7379508364282998194206) (lf 1433767) (lf 1433767)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 9224263840848648126502) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674638256168252850312) (lf 918828887084204067) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 9371909859828724056118) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 129751768203276) (lf 14564384921) (lf 14564384921)) (lf 139105067245757)) (node (node (lf 4093878293) (lf 6198808649475800924176) (lf 4093878293) (lf 4093878293)) (node (lf 8523341883) (lf 111061480079372) (lf 8523341883) (lf 8523341883)) (node (lf 778333) (lf 9003074035555431710734) (lf 778333) (lf 778333)) (lf 3490073)) (node (node (lf 127004935774343) (lf 9150296715071022415900) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 747687706754334756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399366860) (lf 7305658333195195957270) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3293511))) (node (node (node (lf 95117487743109) (lf 711647908310794256) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702701) (lf 7600959365160463040542) (lf 11879702701) (lf 11879702701)) (node (lf 5704933397) (lf 9224317867551502254088) (lf 5704933397) (lf 5704933397)) (node (lf 9372058511608756486326) (lf 9003074048749571244070) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447000599) (lf 1116991671687872547) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 9371864833728054919240) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675210) (lf 6051207674188580175886) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056889)) (node (node (lf 34636696838159) (lf 7379472327789397770256) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 1157533965415399438) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 891802890870751252) (lf 1810593) (lf 1810593)) (lf 3309861)) (node (node (lf 101716168335525) (lf 9371729701549977747484) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315628109) (lf 1157562554328760358) (lf 7315628109) (lf 7315628109)) (node (lf 139654084739246) (lf 1098989369820086294) (lf 139654084739246) (lf 139654084739246)) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 6863008536317934354460) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629963) (lf 1098987171535028294) (lf 130306960629963) (lf 130306960629963)) (node (lf 1657395039200477232) (lf 9002956946363166375958) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 774704907479523460) (lf 918813493921341456) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686289) (lf 8043735266125826129950) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771155) (lf 6124958620587021942796) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710259286072) (lf 945866985710436422) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10256777044239291973655) (lf 981884780365135907) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12416639129) (lf 9372062994310682837068) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331868874) (lf 82472901722126) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105585)) (node (node (lf 855771900802154638) (lf 9371765723749927010320) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 499769) (lf 945833995731091470) (lf 499769) (lf 499769)) (node (lf 1712289) (lf 1125990074983677972) (lf 1712289) (lf 1712289)) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865974057410572) (lf 7896107269240841109532) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448463) (lf 16510099574) (lf 14027448463) (lf 14027448463)) (node (lf 66528305913909) (lf 9002902910864219226148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961593105864873598986) (lf 878288799225069596) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 133053390700724) (lf 9372026945722454507560) (lf 133053390700724) (lf 133053390700724)) (node (lf 65426780905495) (lf 82472767504396) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243630651) (lf 1062964974337228882) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 48929945329673) (lf 1144026468625399884) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564859) (lf 88520082333708) (lf 1564859) (lf 1564859)) (node (lf 16980353237) (lf 91268994875406) (lf 16980353237) (lf 16980353237)) (lf 3178761)) (node (node (lf 1351717) (lf 8043483061248158040088) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 270356) (lf 1515681) (lf 1515681)) (node (lf 1892551) (lf 1654804) (lf 1892551) (lf 1892551)) (lf 3506479))) (node (node (node (lf 92918464454789) (lf 3473785) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142112670088899641358) (lf 7379454321087469649950) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436416017) (lf 9224011622776840503304) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513108) (lf 135250937036836) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44531361882121) (lf 954849988058570782) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520925860) (lf 8855392017465150701620) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 9076689873965052117004) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 137453047332946) (lf 2072701) (lf 2072701))) (node (node (lf 6107144203) (lf 1144034160575987747) (lf 6107144203) (lf 6107144203)) (node (lf 16980091067) (lf 1098966828892192776) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 1107996568537972750) (lf 8523603999) (lf 8523603999)) (lf 3277077)) (node (node (lf 1026919682362613892) (lf 6346391615862070296604) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762757857351) (lf 945838393777602582) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 13429788193594314407980) (lf 1108019656671526932) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3547567))) (node (node (node (lf 122891) (lf 3359103) (lf 122891) (lf 122891)) (node (lf 1450033) (lf 9371765731446508404766) (lf 1450033) (lf 1450033)) (node (lf 120410953392339) (lf 9224119709167897591816) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672215) (lf 1107996570148585510) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004497941) (lf 1135001672419213347) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577388711) (lf 8043681238323460374586) (lf 16577388711) (lf 16577388711)) (node (lf 14564270233) (lf 675618010907705358) (lf 14564270233) (lf 14564270233)) (lf 2089087)) (node (node (lf 103364831715468) (lf 7600761199080276983824) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341871) (lf 1157554856002420748) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 9224480000436622770190) (lf 1056857) (lf 1056857)) (lf 3277083)) (node (node (lf 1035927981531652230) (lf 8043537106642709839900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118761216090310) (lf 17248321572) (lf 118761216090310) (lf 118761216090310)) (node (lf 17114734823) (lf 9002758787979561713686) (lf 17114734823) (lf 17114734823)) (lf 3359055)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 828759099802157192) (lf 7379535384781250838556) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 990906280989769868) (lf 141301338685522) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846332147) (lf 137449020801046) (lf 16846332147) (lf 16846332147))) (node (node (lf 918828892453707908) (lf 981863889644052496) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686353) (lf 9150566932148176764958) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716114) (lf 78074720927756) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641107641) (lf 1107996572296069190) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118209782210711) (lf 1144021519950659638) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 8855401042256591503444) (lf 16711622837) (lf 16711622837)) (node (lf 6241869853) (lf 9224047654872394416142) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 8191210140627843072142) (lf 7822320286348798918672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1056817) (lf 1062938032275816462) (lf 1056817) (lf 1056817)) (node (lf 1892581) (lf 11140382740) (lf 1892581) (lf 1892581)) (lf 3424553))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906250925) (lf 8043699236229295472668) (lf 15906250925) (lf 15906250925)) (node (lf 122609439694991) (lf 6124949611188743929864) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407238955171892) (lf 13557334052) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113811198713999) (lf 954848888546943004) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 8043618180232095678508) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 90169349013516) (lf 119311441748119) (lf 119311441748119)) (node (lf 13946306040904549089338) (lf 16376217716) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 101715094462601) (lf 981901273039798307) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124077) (lf 725156514947497992) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 9224119712466432475150) (lf 16980353181) (lf 16980353181)) (lf 3244301)) (node (node (lf 1315079681179164706) (lf 8043492068447412797464) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105505) (lf 129753177489428) (lf 2105505) (lf 2105505)) (node (lf 15503777959) (lf 137452510461972) (lf 15503777959) (lf 15503777959)) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 1360121175480778766) (lf 8043555122140730982430) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 16174948559) (lf 945830694041583624) (lf 16174948559) (lf 16174948559)) (node (lf 9298262528114529304756) (lf 9224480012531250675748) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907429036952849072136) (lf 1116979577059827742) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11437260579666835849238) (lf 9297996782744185028662) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973385241) (lf 1107996568403755020) (lf 5973385241) (lf 5973385241)) (node (lf 68727732019261) (lf 9224471030620763357266) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389983) (lf 1144052856904466556) (lf 6107389983) (lf 6107389983)) (node (lf 12684992669) (lf 725162012774154252) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 9002956941965119864846) (lf 14967070879) (lf 14967070879)) (lf 3277079)) (node (node (lf 10846928735012546469922) (lf 7379409283991684235292) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 118211393167559) (lf 1062938032812687382) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091597) (lf 909817294748942358) (lf 139104396091597) (lf 139104396091597)) (lf 3260741))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703087) (lf 7822257243650597011486) (lf 7583703087) (lf 7583703087)) (node (lf 8929188018558074372242) (lf 945866981549686792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421687) (lf 9002956955159259398182) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1243022086335823893) (lf 963865983540641827) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655861) (lf 8043744288718243676218) (lf 3825655861) (lf 3825655861)) (node (lf 6376087635) (lf 111060204027918) (lf 6376087635) (lf 6376087635)) (lf 14093889002893308837950)) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 88520215658510) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 111060740915220) (lf 1827033) (lf 1827033)) (lf 3473693)) (node (node (lf 22542605918217) (lf 7822194192156302082076) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819656) (lf 111061815795750) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114734767) (lf 7748524306153106620438) (lf 17114734767) (lf 17114734767)) (lf 3195219)))) (node (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (node (lf 1425580) (lf 7896044218846057807900) (lf 1425580) (lf 1425580)) (node (lf 1695823) (lf 134153975898228) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 91270471270436) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603766799) (lf 702645107102547992) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550840467) (lf 9372080983420424912926) (lf 12550840467) (lf 12550840467)) (node (lf 1761367) (lf 747674506507747340) (lf 1761367) (lf 1761367)) (node (lf 1153058410180837560) (lf 9002956972751445442630) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7896026202252887867526) (lf 981891933633462330) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9150418326558640242840) (lf 9371927891819419615318) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369933) (lf 7748371179367729233934) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 270361) (lf 9371864802941729341456) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 88520752545812) (lf 1564849) (lf 1564849)) (node (lf 1892547) (lf 111063962533908) (lf 1892547) (lf 1892547)) (lf 3391789))) (node (node (node (lf 40134926016521) (lf 3211639) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992653) (lf 8043744272225569259548) (lf 12684992653) (lf 12684992653)) (node (lf 8191291231262545068174) (lf 5534662808028219293704) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 1126010968523882532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 927837190414786694) (lf 1080949679992365084) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11363716799950966136868) (lf 9372080991117006307372) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211661586583) (lf 91268860657676) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 1108015264262176876) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 828750302635278472) (lf 1144030862041055267) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074909) (lf 725162012505718792) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 8707754993589701623822) (lf 6376087631) (lf 6376087631)) (lf 3326223)) (node (node (lf 125905692598437) (lf 9371765728147973521432) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 137449758998548) (lf 1728707) (lf 1728707)) (node (lf 68726792478797) (lf 1126015363751493652) (lf 68726792478797) (lf 68726792478797)) (lf 3359035))) (node (node (node (lf 6198790635083801870468) (lf 3309947) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 7895990176750040891422) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 1125974681820758024) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 8707755006783841157158) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697043081) (lf 954870334661230632) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639127) (lf 8043735279319965663286) (lf 12416639127) (lf 12416639127)) (node (lf 14564384981) (lf 9002956940865608237068) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 9076897092324469669996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1270064576834289674) (lf 7379382255796850196496) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 4228341815) (lf 747686058225090572) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 134149948997646) (lf 17114587343) (lf 17114587343)) (lf 3408153)) (node (node (lf 100617059377319) (lf 7895918118056491204636) (lf 100617059377319) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 1157562553255018518) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590573) (lf 9002749780780306956310) (lf 139104127590573) (lf 139104127590573)) (lf 3211591))) (node (node (node (lf 9887797112474236461066) (lf 119859854393379) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288670225) (lf 9150422816960100646942) (lf 3288670225) (lf 3288670225)) (node (lf 5973385299) (lf 115457848393736) (lf 5973385299) (lf 5973385299)) (node (lf 9372063017957968363734) (lf 134151559610406) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1237015) (lf 954862082686615587) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 9150566947541339553850) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066955) (lf 1098956382188765198) (lf 122610245066955) (lf 122610245066955)) (lf 2105473)) (node (node (lf 4228112399) (lf 8043492064049366286352) (lf 4228112399) (lf 4228112399)) (node (lf 17114325175) (lf 747675612126429198) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 1098960780235292692) (lf 1810649) (lf 1810649)) (lf 3178789)) (node (node (lf 10920724719606218145800) (lf 6862972507520915324956) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119860459299010) (lf 1107976778603741222) (lf 119860459299010) (lf 119860459299010)) (node (lf 15503843503) (lf 945866982489210902) (lf 15503843503) (lf 15503843503)) (lf 3342675)))) (node (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 9297996768450533867548) (lf 33538124849165) (lf 33538124849165)) (node (lf 1504253957957607438) (lf 17248698450) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1990867) (lf 9224119724561060380708) (lf 1990867) (lf 1990867))) (node (node (lf 43433863667727) (lf 981868287690563608) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308986039) (lf 7379535391378320605224) (lf 16308986039) (lf 16308986039)) (node (lf 47834326425623) (lf 9395404812) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979451) (lf 137452242026566) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 13745439023113) (lf 1080976068271767587) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414197357364871227) (lf 9372063014101892137072) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832853197) (lf 9224110705267177717774) (lf 14832853197) (lf 14832853197)) (lf 3449251)) (node (node (lf 1319065) (lf 5829873772398985314328) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 141298384551956) (lf 1548465) (lf 1548465)) (node (lf 15906676901) (lf 1098987168514752532) (lf 15906676901) (lf 15906676901)) (lf 3359023))) (node (node (node (lf 1188989886728962057) (lf 3342711) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103915460010125) (lf 9371927859933582409756) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 7748272096877392019464) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 9076743930354720194596) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 819741997224189982) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058213) (lf 7822239241346715402292) (lf 12685058213) (lf 12685058213)) (node (lf 9076798002144061571222) (lf 9224119711366920847372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052860663513274) (lf 1126035160329830518) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 972878685320454280) (lf 1144031961552699427) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 111061480046600) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 945866981952339982) (lf 8523604055) (lf 8523604055)) (lf 3457297)) (node (node (lf 125905692565637) (lf 9371864807339775852568) (lf 125905692565637) (lf 125905692565637)) (node (lf 21743960136) (lf 1157516373765963798) (lf 21743960136) (lf 21743960136)) (node (lf 68727060930605) (lf 16778215444) (lf 68727060930605) (lf 68727060930605)) (lf 3440961))) (node (node (node (lf 7379454317793767399558) (lf 3441021) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819226767) (lf 7822230222052832739358) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846528083) (lf 91268592222216) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537855774774) (lf 945866983562952742) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674638256168252833928) (lf 954857684640038947) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 9298140897932261146678) (lf 12819292327) (lf 12819292327)) (node (lf 14564368585) (lf 134149814779916) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345131196)) (node (node (lf 6241361941) (lf 6420169578360718196752) (lf 6241361941) (lf 6241361941)) (node (lf 4228309039) (lf 945844441829752844) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 9076861011850404134926) (lf 778329) (lf 778329)) (lf 3522841)) (node (node (lf 819750800968704134) (lf 9297870667660967264284) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 891802896977936420) (lf 1646665) (lf 1646665)) (node (lf 1135039063399366828) (lf 909818394260586518) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342663))) (node (node (node (lf 95118293082253) (lf 756683904920084496) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 8043681222930297585694) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158293) (lf 129751499767816) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 9224434977634488516646) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 1135006070465789987) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 7896161336625625464904) (lf 8120639529) (lf 8120639529)) (node (lf 999920078253867210) (lf 6124994650483552600078) (lf 999920078253867210) (lf 999920078253867210)) (lf 1056881)) (node (node (lf 52228882882575) (lf 7822194185559232315408) (lf 52228882882575) (lf 52228882882575)) (node (lf 516157) (lf 111060204134414) (lf 516157) (lf 516157)) (node (lf 1777873) (lf 111061680554004) (lf 1777873) (lf 1777873)) (lf 3326245)) (node (node (lf 92919941079177) (lf 6862999529118679597084) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315496973) (lf 111063963279430) (lf 7315496973) (lf 7315496973)) (node (lf 131956832059566) (lf 1107996569074843670) (lf 131956832059566) (lf 131956832059566)) (lf 3424599))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 7379517370382741323804) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849485) (lf 1107994370789785670) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132188794928) (lf 129752439291926) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 918820095555379332) (lf 927820693310300176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686381) (lf 8043744273325080887326) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 7305550241306580729868) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710125068344) (lf 13557612614) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1252047979033116695) (lf 981891933365026870) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622839) (lf 9372081008709192351820) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 8707538820807587446798) (lf 6241869909) (lf 6241869909)) (lf 3162371)) (node (node (lf 999887088878010510) (lf 8043618164838932889616) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 499761) (lf 10805690382) (lf 499761) (lf 499761)) (node (lf 9445732885817342951584) (lf 891803990382395412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307602444) (lf 8043681221830785957916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 17248993398) (lf 13893198023) (lf 13893198023)) (node (lf 68727329169461) (lf 9076689887159191650340) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387271) (lf 878304192388087836) (lf 96216999387271) (lf 96216999387271)) (node (lf 133053122248850) (lf 9372062974519473537064) (lf 133053122248850) (lf 133053122248850)) (node (lf 103367511432038939215151126) (lf 6125057699778824273932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243499579) (lf 1098993771356258386) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107210772) (lf 954876376337989667) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845889723) (lf 88520216551438) (lf 16845889723) (lf 16845889723)) (node (lf 14832803997) (lf 8707610878401625505806) (lf 14832803997) (lf 14832803997)) (lf 3211529)) (node (node (lf 10773132750418941878306) (lf 6198817661073102192664) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105529) (lf 1318932) (lf 2105529) (lf 2105529)) (node (lf 1892519) (lf 129755928952852) (lf 1892519) (lf 1892519)) (lf 3522863))) (node (node (node (lf 110510650499205) (lf 3506553) (lf 110510650499205) (lf 110510650499205)) (node (lf 1360121175547961382) (lf 7822176178857304195102) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 7583965201) (lf 747672307484491784) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618513076) (lf 137449960325156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44533509398537) (lf 963857187447529502) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 9372026952319524274228) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 945866981818122252) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084845) (lf 9003074072938827055186) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389981) (lf 1135039055815114787) (lf 6107389981) (lf 6107389981)) (node (lf 12685058221) (lf 1125988426656464904) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 1126010967047487502) (lf 14967070935) (lf 14967070935)) (lf 3293461)) (node (node (lf 1026919682631049348) (lf 6420178592157042720796) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179225630408775) (lf 1157540563022135318) (lf 179225630408775) (lf 179225630408775)) (node (lf 139104396091621) (lf 1126034055449444372) (lf 139104396091621) (lf 139104396091621)) (lf 3178821))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 7379535385880762466334) (lf 3288719405) (lf 3288719405)) (node (lf 118211795902611) (lf 909835985507368968) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672183) (lf 1126010968658100262) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190542357) (lf 918829986595848227) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577388695) (lf 8043699252721969889338) (lf 16577388695) (lf 16577388695)) (node (lf 16711884953) (lf 738668406630416398) (lf 16711884953) (lf 16711884953)) (lf 14093889002893577470014)) (node (node (lf 120958896832669) (lf 7822122127965194256400) (lf 120958896832669) (lf 120958896832669)) (node (lf 8523341855) (lf 1098966829160628236) (lf 8523341855) (lf 8523341855)) (node (lf 1056849) (lf 738672804676943892) (lf 1056849) (lf 1056849)) (lf 3293467)) (node (node (lf 1384489) (lf 9371702679952213475356) (lf 1384489) (lf 1384489)) (node (lf 972891882211819656) (lf 1157554857613033508) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175128783) (lf 9076545764274534137878) (lf 16175128783) (lf 16175128783)) (lf 3457359)))) (node (node (node (node (lf 106662426886276) (lf 3539297) (lf 106662426886276) (lf 106662426886276)) (node (lf 12550791341) (lf 7527109337371195686940) (lf 12550791341) (lf 12550791341)) (node (lf 1062963875027697804) (lf 1654945) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443662547) (lf 7305658340891777351716) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 1080943082922598416) (lf 1171471) (lf 1171471)) (node (lf 12550856885) (lf 9298140884738121613342) (lf 12550856885) (lf 12550856885)) (node (lf 134154915848402) (lf 9002650696090946486284) (lf 134154915848402) (lf 134154915848402)) (node (lf 1153058410315284664) (lf 1126010970805583942) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6715326495144419672198) (lf 954865381221548067) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 9372026969911710318676) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 6125057700878335901710) (lf 6241820749) (lf 6241820749)) (lf 3227907)) (node (node (lf 1318945) (lf 7896107262643771342864) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 1062927586042937358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 1062940778772611092) (lf 1990885) (lf 1990885)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 9371864809538799108124) (lf 12684992677) (lf 12684992677)) (node (lf 13893197967) (lf 909804099669688328) (lf 13893197967) (lf 13893197967)) (node (lf 139104664576213) (lf 1062960573740580900) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113811198828687) (lf 963856087935901724) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299813) (lf 7527172396562072010796) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804653068499) (lf 7305658327697637818380) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140467) (lf 16510435446) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 119307280507017) (lf 981901280086278228) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 725157614459142152) (lf 4094124061) (lf 4094124061)) (node (lf 9298154428528259072156) (lf 909835985910022158) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326221)) (node (node (lf 1315079681447600162) (lf 6862945483724127797272) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 9445588753034933305504) (lf 141303082745876) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255283307) (lf 14093533204) (lf 8255283307) (lf 8255283307)) (lf 3424567))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702695) (lf 9371720695450234617886) (lf 11879702695) (lf 11879702695)) (node (lf 14027448465) (lf 9126969352) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040562678857908) (lf 909835987520634918) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907429036952849055752) (lf 1144001175226703902) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437512784544570728486) (lf 9371846809433940754486) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901705) (lf 1126010966913269772) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419804) (lf 134156257230956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1270046982769180682) (lf 5756068777307456864272) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 16980091053) (lf 738678858970333196) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 9076743918260092289038) (lf 14967038159) (lf 14967038159)) (lf 3293463)) (node (node (lf 1324083581899038754) (lf 7526983236581629083676) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 113812943986823) (lf 1098966829831716886) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091565) (lf 7748371183765775745046) (lf 139104396091565) (lf 139104396091565)) (lf 3293509))) (node (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 7896044219945569435678) (lf 3288703017) (lf 3288703017)) (node (lf 8929206032956583854226) (lf 13557104648) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204310323383) (lf 9076743931454231822374) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1243039678521868309) (lf 981880382318559267) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825655849) (lf 9298122885732774887482) (lf 3825655849) (lf 3825655849)) (node (lf 8255168603) (lf 945833992576466958) (lf 8255168603) (lf 8255168603)) (lf 17114816759)) (node (node (lf 2080563215) (lf 6862900443329807499280) (lf 2080563215) (lf 2080563215)) (node (lf 17114325179) (lf 725162012908371982) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 945838390622994452) (lf 1827025) (lf 1827025)) (lf 3490077)) (node (node (lf 26940786647049) (lf 8043555121041219354652) (lf 26940786647049) (lf 26940786647049)) (node (lf 118761216090248) (lf 945847192018108454) (lf 118761216090248) (lf 118761216090248)) (node (lf 16174932143) (lf 108861718052886) (lf 16174932143) (lf 16174932143)) (lf 3227987)))) (node (node (node (node (lf 90169349832837) (lf 3260771) (lf 90169349832837) (lf 90169349832837)) (node (lf 1523884) (lf 8043618171436002656284) (lf 1523884) (lf 1523884)) (node (lf 52232104501263) (lf 137452510781562) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023667) (lf 8707610890496253411364) (lf 2023667) (lf 2023667))) (node (node (lf 43432789811215) (lf 711652306357305368) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308986037) (lf 9371729708147047514152) (lf 16308986037) (lf 16308986037)) (node (lf 65426915254343) (lf 891789696731086860) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 9224317901636362715206) (lf 2056315) (lf 2056315))) (node (node (lf 7896026205551489900678) (lf 981894675969933347) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 9372026971011221946454) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 90169483231246) (lf 6241755165) (lf 6241755165)) (lf 3326211)) (node (node (lf 270353) (lf 7896161305839299887120) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 90170758299668) (lf 1564833) (lf 1564833)) (node (lf 1990851) (lf 945864778902454292) (lf 1990851) (lf 1990851)) (lf 3457325))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 8855419025868775440412) (lf 15906349229) (lf 15906349229)) (node (lf 1712209) (lf 6051171642093026263048) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 115459727441956) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354318991) (lf 1116978477548199964) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93091568025198314593222676) (lf 7379508373079091216430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 8707610877302113878028) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578857147) (lf 1126029662771691628) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 972865490711134344) (lf 981902372551442467) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107765) (lf 738678858701897736) (lf 8389107765) (lf 8389107765)) (node (lf 8523604059) (lf 9002902898769591320590) (lf 8523604059) (lf 8523604059)) (lf 3375377)) (node (node (lf 99517145063557) (lf 7379535382582227583000) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704884297) (lf 141304022384660) (lf 5704884297) (lf 5704884297)) (node (lf 68726792478765) (lf 15838576660) (lf 68726792478765) (lf 68726792478765)) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226791) (lf 8043564129339985739806) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 82472499068936) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 9002902911963730853926) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6493974569610265067656) (lf 981877083783626787) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16577405111) (lf 9371900852629469298742) (lf 16577405111) (lf 16577405111)) (node (lf 14564384969) (lf 9076743917160580661260) (lf 14564384969) (lf 14564384969)) (lf 114852675792886373586534460)) (node (node (lf 1286173) (lf 8043465042451602014224) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 747674512614801420) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 135249460641806) (lf 14966972575) (lf 14966972575)) (lf 3424537)) (node (node (lf 96218610196615) (lf 8043492070646436053020) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 747687700647411745) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497500845) (lf 9076536757075279380502) (lf 130307497500845) (lf 130307497500845)) (lf 3227975))) (node (node (node (lf 9887797121270329483274) (lf 684626310546522128) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703081) (lf 9297996769550045495326) (lf 7583703081) (lf 7583703081)) (node (lf 6241820755) (lf 8707809033486695284744) (lf 6241820755) (lf 6241820755)) (node (lf 9372063017957968363702) (lf 135251071254566) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 30238650343447) (lf 963869282075574307) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 9298140900131284402234) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356811) (lf 1107963581577723918) (lf 138003676356811) (lf 138003676356811)) (lf 1056895)) (node (node (lf 6375596047) (lf 7379454313390888255504) (lf 6375596047) (lf 6375596047)) (node (lf 12819226783) (lf 1157516373229092878) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 1125982378402168852) (lf 1810641) (lf 1810641)) (lf 3195173)) (node (node (lf 10920724719606218129416) (lf 7379481341585722294300) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119860593516738) (lf 1157560355305472038) (lf 119860593516738) (lf 119860593516738)) (node (lf 17114456239) (lf 13557219350) (lf 17114456239) (lf 17114456239)) (lf 3391829)))) (node (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 9371783744745506291740) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423588720590862) (lf 1098993768604794962) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2007157) (lf 909835987386417188) (lf 2007157) (lf 2007157))) (node (node (lf 9961448981879765196810) (lf 981891931351760920) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308953235) (lf 8043618178033072422952) (lf 16308953235) (lf 16308953235)) (node (lf 65426781003799) (lf 1098955282677137420) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732002907) (lf 9003074066341757288518) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 48929945346069) (lf 1117004865827602467) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548475) (lf 9372081028500401651824) (lf 1548475) (lf 1548475)) (node (lf 16980353243) (lf 7305658328797149446158) (lf 16980353243) (lf 16980353243)) (lf 3482023)) (node (node (lf 1319057) (lf 6198808653873847435288) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 108862456250388) (lf 1548449) (lf 1548449)) (node (lf 16443547813) (lf 1107994367903711252) (lf 16443547813) (lf 16443547813)) (lf 3408175))) (node (node (node (lf 92918464454791) (lf 3408249) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739076749) (lf 9372026939125384740892) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965261) (lf 78074452492296) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461525) (lf 9224317882944665042980) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854093) (lf 878304192522305566) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443220149) (lf 9371765743541136310324) (lf 16443220149) (lf 16443220149)) (node (lf 9076770979996205891734) (lf 909835985775804428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052860663316666) (lf 129756465823826) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 2080612363) (lf 1080983764853276707) (lf 2080612363) (lf 2080612363)) (node (lf 12685107381) (lf 945844441561317384) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 13557153806) (lf 6376054815) (lf 6376054815)) (lf 3490065)) (node (node (lf 810742502202318980) (lf 7896161310237346398232) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 21743960140) (lf 1157533965952270358) (lf 21743960140) (lf 21743960140)) (node (lf 62129722466349) (lf 1099008059235991572) (lf 62129722466349) (lf 62129722466349)) (lf 3473729))) (node (node (node (lf 7379454317793767399556) (lf 3473789) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564847) (lf 8043591150937750011934) (lf 1564847) (lf 1564847)) (node (lf 185823237144659) (lf 8707610875103090622472) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672243) (lf 13557350438) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237139) (lf 981879282806915107) (lf 1237139) (lf 1237139)) (node (lf 12819292311) (lf 9372026953419035902006) (lf 12819292311) (lf 12819292311)) (node (lf 16711885013) (lf 135249326424076) (lf 16711885013) (lf 16711885013)) (lf 9445872513900345000124)) (node (node (lf 4093878285) (lf 6641530507245635469328) (lf 4093878285) (lf 4093878285)) (node (lf 4228309023) (lf 1157540562351046668) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 9224434964440348983310) (lf 778321) (lf 778321)) (lf 3162395)) (node (node (lf 1035927981531660455) (lf 9371657643955939688476) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436416071) (lf 111061681578020) (lf 5436416071) (lf 5436416071)) (node (lf 1080994217999302828) (lf 7748380190965030502422) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3375437))) (node (node (node (lf 112711552868493) (lf 774698303698001936) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 8043699237328807100446) (lf 11879702673) (lf 11879702673)) (node (lf 6241820693) (lf 134149546344456) (lf 6241820693) (lf 6241820693)) (node (lf 66528440393817) (lf 9076897053841562697766) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1252030385236410391) (lf 954863182198259747) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 9372026963314640552008) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051474) (lf 7305586271203111387150) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 2105599)) (node (node (lf 86441664369572614550765582) (lf 7379481334988652527632) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516153) (lf 111061480095758) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 945846087204503572) (lf 2105561) (lf 2105561)) (lf 3162407)) (node (node (lf 97318121824393) (lf 7379508363183486566428) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249124504285802504204) (lf 1157540566243360838) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139654084542638) (lf 1126010967584358422) (lf 139654084542638) (lf 139654084542638)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p31741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14643828adf088e09e40cb870315c21bd41d6883e94cb1c0437f8ae30a321c1456f844704f2065c3818ae10dea0eb431084cb107f1a1c420871d0e76201c065856902ee023c7c98a649017096c0f2446780961bfc3818ae10e0a2b7c3808ae3121a160c2bf8579075a0e9c7e685bd0b762aac5688f351f86104c033807f01062614505819704f2146419e880b0e721c6c3b48163107e122c26384d315b626d42338faf1e7e04e279ac6ff0e062b842bf83ad074e0bfc7e28f349f872d0c37f870315c22b5c265870115c6188437a868710821c7439d870515be3f342dd8ad10b7a2aac02585830af23f0c209880b80ce01fc4c2819710153f360258c209f970f247e4c3bd1f8f3bd43e94fc585fa0bfc54d805313693f0e13b8279153601444c24faf8afe0eb41d3813c907f012c37f870315c21c1456f870115c61bd42c1857f0af20eb41d0849302ce187c5058687107e056442085bd0b761c745558ad10e76104c03f898504f2202e22380ce80971bfc3818ae10e022b8c2bf85790096166c611862109262b5a025c6ff0e062b842bf85790096202c265848b15ad3c6e19b86d69017012c38287010bb6177437f8579075a0e8478d8faf1016282a7d7c5b10dfe1c0c570870515be1c0457186f50afe0eb41d38519067a1b5c41f885907120bf417f871b153626d4411813d0c0e014c2218ace9e371bfc3818ae10e022b8c2bf85790c3e188478d483f867a146434386d7107e069e42d885880971c1438085db0bba16c437f870315c22b7c57186f50af20eb41d081a715360bf413b8fc300961a1c41f88410e361c7442c88250c0e158c22386d7130a0cf403f8fae80971bfc3818ae1121a15fc1d683a7098e132c26784d315b62b5c56789b508ce04f47d9804b001d3f0e38086ff0e062b8457183a70742187c3118abf1e120b1279ac13d13691df61df87d11e3206ba0d3c7050e02176c1fc85dd04361bfc485870303ce3cd430786450c8e11cc15681b117ca1df40d34fc18ef63efe40087ce9e6b1bfc38287010bba0e9c1d08fbf1f762afa3bec77d1e6a0efa7dfc6ff0e062b843808ae31f7b188c6114fbb83620b123aec7230eb93ee62c587c71f6f21344084fb58b3a17727d9c57f075a0e9c09c801b02793ec62bc83ad074205aa7d7c16b14153be62cf87f18c223be2388c0030fe2207c3884fad8b4617e27d5c7050e021bfc2fc85930d793ea62d283da9f4f160c2bf801107dd1c9642687249f4b3c1c0e94f2f8f123cbc1e44fa388e611ba7d0c4b507b53e7e01483da9f3b0ac40d74f9b8e0a1c042ed4f99850606c410349f19f320cc419689f09f3327a419d8a1c87b70ec41ed4f9788a20f9a7cac6ff0bf53e4e1cc857103153e462b48f5910ca200a7c7c3491f1b066c0b34f8b83360d0c1b483ae9f0f0dc40ea8f869f1315c42b983ae8c131c143044b9997322e5c1d74abb87e210d253dc7bb071d294e53d8099012e294a53dca7b012a2aea7bccf79071d0f3e1d883cf001d3e1e1748f858c2e0aa27c1c723101d3e0638e88409eff216c3ca42b386aa0aca7bec19b0a56202e04181688fef216c3fb47218e42202c2b447e3901a1f8a7bdc7971052217a7bcc7b910cb219c4324f778ec21d2e427874a85670cac176838f05661ea442d87ba89c7138c3494f7582aa2d463f78763906e1d8a5a7cb51169e0eba3d5c8430f553dce30985989ee30d1c14183ae826b067409a4185833206125cecb9b173a0eba7b7c5290dc53db60cc819d134d3dae2d385989ed3186c2cc44e5833a139409d4f6783320db40c247d7814a3d843eb4f658b4a16627b1c5a30b311e0e05287831ec320dc3994f5f84861bb27aec3b307ed3d6e37785a30cf51ed643387b49aff038c6bf46ed865208621e9c3b107a5150637b85410dd93d6637b86ec9eaf1be428c838f02c61eec7aac85b0ed13d4e37e86051ea30e3c41388290f7d3d3e41b88508fbf1f943ef4f4d846202127a5c59f0b313d2630b85988ff7219c3fd47e590ce1f9240ec84d10393d1e78381ce9e8b204c2c54f438b4619e23c2c7850e9b207c3a64f418af215c407184fe9e7f160c2bc801b001e00442094f3d89e23c9a78bc7010dfe3c5a79dc8010fb51c663c484630e321fd279cc01901653cde38787629e6b1c643e84f338e321e22798c78907963cbe38c87dc8e1b1c343ea83ca9e5b05bc0aa80a50ec21cc642787309e571c440014f2982da0462793c49b1e4b0f2c791c4631e431f5442787ec9e3f018c78ec3bf0e131f1c38487078e0e000a78dc48d15ad3c6638c877c9e2f186c78ac3290d793c4e77a87ea9dd3018c7744f098e0a1c047844eeb80063bac0d74f1180c605640a980f30ebe1d0e42687429e1f018c0ac81529e1b006c00747f390021fca40bc58b08c2205c785c81f0fe13c2611985dc9e0f162c3c0884f10253c160748bb29e0715fc2bc84929e0305640794eff902e162a77ec84d0ee91cae426872a8e1f20dc3874efb81a2006405a4ef98e061c0416086469def1c3c0014ef5909a1f1a779c0e305551c562c588190e271c5438980029de3037c777c021001d3bb60018eeb8eea21343834ee982b201e2773c019001d3b961e587d50e1a1c2e38580029dc7213c3ea4ee1902a162a76fc67505ce12ea76ec84f0f013b6e38286ff04b617ea76cc1a303a53b5e22182770c09) (ReplayFast.packedGroup 6 0x299438e421d8af20e841d681690c3e010c38287010dfe1bd450f8ac30bc2014421f8a65107e2d945f38a4113e6087428a82730dae216438d88230c0d2b0e2c18579143e28f65498412943f2acc2cc49df8c222b0a4e0c9c1147a287c0a689de958f109c7ae49c1938229e40a18af895870ec410b8f6515670eac1d08aab8b3e166c1204aa1876210a41fb4a938e0a1c042cd85dc947f3d4430349c1828e050454843cf8b4a17e2021c7050dfe15e41d683a100860f3c0b58a3e933317845328b6492930bcc1ae838e924b0ca427f47b388ca122a38ec41312490f3e0218299975605645b140498092003a021c7010dfe1c1458f8703163a019c3d989c1032a134c17f871d158e010c54d899883b7065428c80e515f5010e38286ff0f6627040ed8a9301f22c5c07a8299079e010c4a4857f0ae22aac4ca84bc8e3b1bfc3828299008625243d989c1079e2aac00780df01c60a4438e8aa100812aae38186ff0b560b9430b86768f1f20a43c74aa5832a2b5a550c6ff0e061c1458e857f0ae22f4425e8ac2945f0e3c09487bd0eaf210c3ab4299802a0a620edc0430dfe1c144a48aa1001e00543d989c10e022c7c3818b1d0afe15e41d383a1145e076a550c571075a0e6406f8188945f3be414cc3ab074e004410680110f660a624ccca3f0a32039457d8769024d1e563de838e879f010c38286ff12920f3c23386ff0e0a1ecc4e08bcb008625241e7800f0e022c7c3818b1d0af20eb41d0871d158e188c3ca8bb301ca3c6a3cac7b317961bfc38289c1008625241e7800f0e3a1c0c380857f0af21924071848a8e3b1c1437f8571075a0e641488041031203dc54943cf8f660eac1d380150022081c14ccfa71541076e24982c5161e28bc56340a78532071a021c6ff0e0a010c05386ff0e0a160c2b883ad07560e6406d801b031a2a4c0ebcaab1795010e37f870513320f3c0eb804315fe111400e802f07560e9c10481a50dfe1c143d989c1032a019c3808b1f04622acc19d82710442033c3ca885b0e71075e1e7870507560e9c10581d703b63e521e7c6ff0e0a266400480050f6627040ca8067154a00c413a8f3515422cc438e873b019e032421d808f16120f3c5824b3180621bfc3818705163a0bfc26981950b0615fc3ab812901ea0fb400480050e0a1bfc2b883ad07320f3c0128b091662063404b8a929e6b1ecc002801f00be160c2bf83e49e37059c51f4f05832a04ac0678f038eae210c39d4b058dfe1c142c183ab075a036c4cc857f088a0f9c57f47b39f662c1406f8f028e471c8c3d94f03975e1c1437f8949001d1eb643387ac975f15fc1d683a7002204f2582c3ad074e15fc09c4b03901a1d6a57dc33d02c52b8e3118f1a95c315a4065871f10111dc63b8880295bf15a439ec7571086201a38fc71f0e791dc6433877095af04ac3b48162906b213c41a4abf8b3e191a558cab11685299638287010dfe299455f8b1e95a3167c0e24a8195022aa2567c7010dfe160c2bf83ef160200cc5a14ac38cae2c5a0bec7010dfe15c41cc83ad031a2a543818b210dea160c2bf83e51712300c5e58b0102fa0f842b486871f02201a55fc5bf156902a637f87050b060eb41d580db014f029c05485fe94cb1c1437f8a6495630f8c6014aa18e0a1bfc4e08aa515fe2a0601b8b4294cb16ec2e08ab2945f188c7824a0b877e3f040d6499581c6003a492c6ff1f6228bc505870516061c0458383a1075629941208ab10b7a20fe5b28159175d1d0639187408f5318442cc405194ca282c37f83ab07421ea41208051154220fc7d3801100f62bec5a18035132920fe37f883f124a003c53286ff00a22a845f28571075a0e6455f8bf303da2d0c00d801915012afe37f8571075a0e64013802315032f2c0c48b8902de2a024dec031168520fe00386ff14ca282c3d483a10756090449285790ae20eb41cc80df107e2eac0b38bcb031226f4043811d15022afc5a1405194ca282c3d483a10756090437f89250ae20eb41d38399041a082400e8011001e014406f883f1796062402b8a81157f0344555c16f1711014650583a10756299412080110af20eb40288167010d1ea650586ff0e022c1c3828b03156216f461042b58e361ea415a4a9b875a15e41d0816694cb282c37f8701160e308477c8c230d8e3c5c61448119022162a263c4c70d0d282e5058a65055a1c0438285e104361bfc4918703160a2c1c611862115361df63be8be495371c0438282330bc1299638086ff0e062c145838ac31f7a282e38287010b36176a3b4c76910b61d52413c71f104d06e61d583a1001e06e400882408c9f184432346498c9e163c32449b58b260a9a4c2c015001d00fe01f800e921b004c7734793834a0b12025c7230f2501060258f03008120fe2bf83ad074e04e47d9846781be003a025c6ff0e0a2b7c3808ae300961c0c5708467159e30842dd8ad10b7a2aac30f84cf121a15fc1d683a714ca019c03f8083130a282c41f82ff136a04f409c80df1e7d299637f8bab0af20eb41d08b6302d6056450540418dfe2b5c2bc858300961bfc3808ae30e0a2b7c2338acf076e2b4420980670e062b84486857f075a0eac1d38c210b7a2aac03f8081010626145058a6505fa0bfc17c8a9b136a2afc0d8820d0082003c06f813895b700bc1f7446788ce00bc2c1857f07dd20fe38086ff15c6)) (q (ReplayFast.packedGroup 6 0xecc1d5861d0b32038c78b8243082a3b6c380857f074e0e6426082e908e211b415382ab0e3a083c2f081ae8f0312941e541af8c860eb47c98b89035e15c42bf84c10e02300c6148bcb184630840b784a50d8e2a221d5c0410e061bfc2bf85710756185c76f86768757010437f87050bf2105478b83aa8c4b05bc41143f789e2118a1d5c9f3184d06be5fb8bd10346017e032805e82770eb42c183ab01b6004406c40418b4e2fcc2d18c2700823c5c0d186250bea090c2c980e318520fdc10b82ab0552086c16382ad03a61e243c087b7109e206c3bb883f027606bc5f243f780823c5c61480e30346090c2ca858d0e0a1c0418b820f0bba308441f85af1026205442788370f0221440e981cf05962f2c60883f307ee3cfc2748b430d5607b43638be50fe2308a312c6250b46309a312c5a50c4a2fca41cc81f10711f1e0d081ae8c4b0eb44c5808f04323e4c02080e313ce1c1437f85ff062e08542ca85930b1a1c0c3808571034630a442c82c7051e191c6118625092a11c4274871d1f36308441f85af0d8e277a3bec81f10a518964f38c291806068c02080e3082a1634382870107961f4c3ea87d9109a213c40f87c7102620e441f865b0bb61df41fc8625077d216660189e71852010407184150b260eb42bf82a7055a1df441f8813109e1f541e58495094a181c5e5477d9316023c2b880410b2a164c2c687050e02176c3be871d1f4520fe4e18c2080831694020482389e22a1a020c5a700811c6604c809d12e501062d18c270ae215e44fd85f50082085c19484ff1eba3042020c3a7073227ec2fa82430afe15c425c820f1f56010416382e901be208c274883f17e630740d18718907f307424d8c0290473d7441f8823180520fe41f8c188083164c1558f4101be3d7442c8041183121665058859107d282e5fd82cb17a927ee37687050dfe17fc20a89f3980630a479e8c1c8f7701ec1204775835e162c7db87748087068450540418f76010c38080410f761a7456e49e78dfe164c3808f149317262c5c4477d8b1a1c1438085db07f21df24efc6ab1e9e20523bec21b02761df24e1c5af0b1526f67988ed8907f1c0437f883f00862bc434d8aee93371f1c426875e93332edc7878b6a932b02ec059498b8e0a1bfc13085ff085e304241fc7010dfe20fc576494d882a3d724a4c1a31f49216642c8bff093e2efa42cc49b094a2f1a38cc71903a5210678381d0907f2c4c34e8b14904b206c2c548238b2a164c24a849b08e230323ddc70100822b2c34d8acc80871a9c35080428ee3068c7a34733812e026452b470f94a6262a02fc16f014a000c387873280bb017c002805c8eb7064c07382fb025518fe019827100d63c12317c62f0c7e166239fc28501b10fae22c828d01b50fa61f4857d07d51cf61a886e08e3b112455d46f588a214742c346058dfa1812327c701061a18e4348416b833605aa303c1190226006c185813c899f185c0718470898f0cf436a447f804202c2234c5690ee205fa233c19700da145c0b1444383260ce403581628533000c79b814e83ef0bfc26985690e7a049a0ebc4db027106e600d8466836f3cbc0e8416984b2086209dc59d1e1102a617e81f680a7039c2898aa48087010c6118bab00861c0437f857f0af212042498b1080a3203439f404f84f2111c0654043875a15e41d08167009e1c0437f8043075a15c41cc801b003206340eb8a94809f1bfc38080431f66270c38086ff075a160c2bf83ab07de2b3c580899b1562009406d40438dfe1c040288ac9129a0eb42c1857f07560e9c021813d07de270c5808bab0f762d0c01b811d15522f2c10680e1036e003a021c7010dfe1c0c590804309a60bfc0178a410326187c4a686f5075a15c41cc8bab0f761a1c0738847162220343ad812901ea013c008800f08d2062458d81431529013e38086ff05322902024c011001d010e01787010dfe29040c9861f0e062c8402186f5075a160c2bf83a7138604e402483e5009e014c0b4899b1552019c13c844705fa033c3dd873f096a203458c8847098d01261d683a70afe1bfc38089c302720144564861f0e062c844a680430dea2c0422184cf0f7603840248aa904ee0bf434388411086209430385b10372299479f8b0680931bfc38089c3129a0122028c0510e061c04156864e80a31c0437f894d0b3e1eec028813b0152190c5648a9b1482265438086ff1f66270c0728baa8153167c028813b0e021bfc58880a9104505f610d808c80a31c0437f83ad0af20e84559871d02d62ad4583805100e2290209dc7010dfe0eac1d38fa7175e004458089c3041a2a02054c59f0e021bfc0be801f027602a44cd417d8e021bfc3818b211f66270c17f81950c3e010c2c1857f07ca2c045588443003600645d5847f02f9208e3dd870101c61bfc4a6800e8f771c0437f857f0af2122c5888bab08f6307209dc7010dfe0eb42bf83ab074e00ac014801f041204ec55489bd13851c6e28c8afb0e361b5a3b7c4b50221014638287011332014238ec5830af228f238dc861043b20343b741698c3e0ec438187010dfe15e41d683ab074e0e840b489df1df2184410e858d0b5a191c104828f00821c6c10782410b621c745f98299039627ea38ec0430e061c0437f86f5154e279c5548a970326146419e826d12921b5c0d387ba8e37160c2bc8a931842) (ReplayFast.packedGroup 6 0xd9c3754c218ca21ba260ec613097930360098c0c983318642cc4c11892a118a606c1fd0385300e15881ac808301046084bff882a26f25fdc59b0b312fde1638bd1855a0a9a5d9c01f009104ee0d08bd08083010409d49df9766180a382c98b07951bfe4ef8f5c8083010438286ff084e17e25f9c1e7043606aa5f5c0650e252b2656483bc97cf08e410a4be581c611c25eac017001d2f467dc83bc979716742cc4bc7834e1cf2429c06110a5206e030881a977f06ac3bb8bbd9dba07425dbc23908192ece413886a975f07f45c44bab88120fca5c4c01d03c12dee7e383c696ef0f1c532ca650fa52dae183869296cb146c2804b6384320fcc0578b5c96bf00ac0f24b5d86ee062a5a1c4dd09aa0f4a421c2431085016e08d805a96632f2c5e483ae9643136c09e4b1f834e29ea58ec0790e5a3bda58dc2cb03a12c6624a8b1788e611b258ac55703152c4e20a83ca9623062405c4b0f868e09ec1d74b098b4a0f5a583cc9b09023352582c6c30d7a147c5584b0196be2d741d74aff88f218b257dc4530c112be62bd85850336067c205808695e311e46c84a1f893e287a577c49b07912b8e7bc86ea95bb0b041534ad7903e361a161c2c315a12b3e2748460959b117c564c3dd092a0f62561c02b004a343a55dc47308dd2ad636186bb068a1b8a559c01100b52ac61a586e295530c1c3484aa781c60aa254dc3bb152f3f040d5449787c2125c1e44a9584863b62549c49507912a2677e89fa950318642384a659dea0eea520c709077528f623e845e943f0b2c083472f8e5e1f42505c2ff0e2127ee0f681aa93e70b2c76c49e78ee60e3a3e0c7e70f81277e274846293870b1c1554999901e1baa406c80d0b15262e790845e92e70b0c0fd8ad090cf115406d485b8d5e166242cc52d06a205aa429c0bd00ed21461f183c8909f126c24f8dca909b11ec1df4843858e079241fc1e7035520de24a841507b520c63f9877a905f098c0f04829869e1b8a411cd81103f11ec404481b817a3bdc396807690330ab410d81c6902b209c301481388f2117a407c72110d920363f9845e9013117c78983be900f18347a548058c36037c15548038c06209c3e048018cba118c37284e90d8518fe222863e83ef06540fb471b83261c6a3fec3031f0d1fc60c98f5680a71334029475b899a1d6a263c6f9098d1fa637d8ae28f8b0c247b846878df61a1a342c6fb0d09058e0c981628dd31bdc37446eb8dee1baa373c6f70dcd03260cb80c88d071bec34146d18df21b420d5c1a1035506b60d081ac835306840d440cf832e033a065c197019504ae0ca812a824f06540934129832a04a2369c6f90da51b5e37c86d68d9f1be436746d58df21b52301c6fd0c051e9e3e287a68f371f143cd47b7901a1fa23b9c80d0ee5000e3db80028ea31edc3a847498f6e1d22397c7b70e5d1d9e40087668e9f20043a7474790021d1a394c8010e511f9e41487e68f4720a43d1479790521e5a3f0c8430ff91ebe42187ae8fb7216c3f047d7903e20c23b2c81f0ec91d1640f87448e5b20dc3964727909e1c9a3eac84d105d162e40c858a8ad3203c2b447c1901215a23dfc8070ad11cf640285688e2f200c2b4438f8f820e3a381c7bf071d000e38b8002819b065c06641d1834607420e6c1a30399073e0d181ce82ff06440bf44e38e06138a380c7010e791cfe0cf873e899f0ed426741d7833a075a027c197009d1f3e0d08f9c8f8700a47d047bd89ba3e5a3dcc3091f311e7600a8f4c8f1b1c047b740dd833e037206bc19f01ad036e0cf80da81b3067c06c4165833605921f9c3b307e506360cc818c831306640c4446d876a11b23c4c6fd1dad0f661d883d887ab0ec41ea43d787620f5a237c3b508dd11c61da8470827b067409e4137833a04da09cc19d02710fd61d983f48dc71c0437146958e061a52349c7030d251a4638186908d1f1c0c34741878332061a0c5c19903151bce37f86f28dc31c0437046df8e021b7a36ec7010db90fae0cf83ea8f0714847c74775869a3df239ac38f0f7a1c76421878c8e230e3c2b48f830f85190e3dc838e8b070e3c3e287c28aff1694219802507b515e606880888ae3219c3ce4435834606da1d6c1550faa213c3b043ab80ca1c421d3c239042d0e8612c802303c90e661d98598835f06d410a413b8dfe010438285f90bf6098412184151db61c0c1d5861d027619dc33a82c705ce12540d78b7717d62ef41e5806502de1f5a0e9c7b70e6906be0d189bd16f62efc032816f0f06074a09dc0411db604ec5f9416783421dd209dc5830dfe010438285f90ae217ec130843507660eac30e85990afe15e409d83991806068c02086ff0e0a17ec13082430756187407182a7058e074c3c487b710361e1c40087670fb61c0476d85f90b0615c421a83b30b3206bc1d382a9041e178418b83f509d23c5c20a83c7156206e400886428277010437f87050bf609842c185f90ae210d41d98edb04860eac30e8599074e0fd427480e31e2e105423684951806090c3828701075a15e41d089bd07960b1c3ea82ab109e083c3b088130bc2059c38e808b0276023238ec3170346190e41f8998874f038c30e85830ae210d41d983f90e3a11bc5f9847303460e9c15382c703a61e1c40087cf077d0e9e2bf85790733190c24941af8082160c37f87050bf215c42fd8261086a))) (q (q (ReplayFast.packedGroup 6 0x1b8a828c55506ea1bca2fcc5f9209f1804826c2810c11412e1f990499eba0f5c1ed90098a8e4022823c30303814116119859d0bc540d62a98b5c9177026404b88baa057097c10b8c27802a08c4613902b206a071a821cbc70da541060029037842e08540e181c720620cfc81b503f8bde085281ac33f206940f67c783aea07716942fe5039842e085481bc36b206b09f41d750338a5605aa818c1c70612070a817c013040a070a816c013040a0712815c231002a309c18481c6a0531354260488f8aa6062a43fc87f112616f44475021802607f481050278046169c13181e4a04b1b1c811c8e5117201ac449502183860d1c0e2501f80560f6a80ec22f042d251e12d9016923b0cfc10b4411981a07f42c681e2881f10442bb840e91c3238448e88db0b7a2482470c8e10b7e16ec47248e191c217044a3494b8f5e1e5249cc3e30775242648489390cb2252a5afc5ad16bd406e08e803c9fff096401185a71ffe05a280cc4f91501405e10c83410429405612782870429404e12d8214a0230d3410b500f851a403606c8be70c111cd60d081a300620bec39a81f0a017169c300500989ae1bd2803c25b03c119861838b6b0d2a19845fd43238646085a802c42707b5400e11c83a7011640061a18f8c9fef16b40158ff69fff07847fec21506d23fee1818b4c9fef0784181821906d23fae7f582189feb0dcc086855303190b6612d85a71fea3f641b6818d042a009c0f281e105b22d327fac5570ab218027f8c25704213fbe12b82189fd708545a6c28306820eba45ac5a703c122be24083bc915322d403588e0912f0da410c48958452085243cc0231fcd21c62c08573033e06640cd819d0342068c43880070012038c06f887917362f645dd879d16aa056444a88a3023a03e40b78b39115e2dcc02b84bb079a02ca43cc5810332066c2bd819d03423fb443c88a91fd62e5c5b8816f1146225c073848b118922a65dc8873166921e67f6819f0336068443c8bb9172a2dbc3ce8ff5169921e67f68199033a06847f58b971fe22dc2439c19f033a00747f74871833e066c0d188730f3a3fdc7fd88a91ffa21e47ff8b391ff2004c438800e9fff067c0ce8f1b1fde2cd27fecb551e362d3243cc19f0336068c05e88791ff23c6c0ac8b949ff305645cd48a990e6066c0cf879d1fee3fec2c081990b0a06740d18ffd17362d545dd8b731ff2056408880b3005e225443c803311520f341f34ffd9fda3c6c5b74ffb8336067c3ce8199033a068c7f58b9b16aa056444a88a3023a05bc7fc4feb8336067c3ce819d1fda3fac7f7c0131fdd3fe60cd81a317362dcc59c8159002621c47734ff7833e06640cd819d03463fdc5cd8b5502b2225443c88a31ff22eec08e816f167200645b94ff98016001401081b916e602f459c4ff7833e066c0118027003a3fac5b78b95169a2cd47fac159017a21e27f5c19b033a3fac5a48b2f16da3fce0ac811d11293fae0cc819b02de228c7f58b2d02b22cca7f5c199033a05bc44b8feb023a2d2a439c199033a06840d18bd9172e21cc0118027003a2dc45dc8b371fe305bc08e889690e73fc40d081a317b206640078fed1e3621cc5b8816f17713fc60d08b9703462f641d2819903360e7c1d48397033a00147f68b711e362ee40b788a3112e056408e8b4f00222cda78dc199033a3c6a7f7c1fd00a93fb60cf81991fcd3fae0cf819902de02f443d4fe99fc60efa7f3c2590161221603588849fcb0fe41df4fe39e2611827f0c49d1e492a260f681cf15121dfa7efc199033a3b8c76e83cb03a203ec07e89a69fbb18742364fdb8bba177c1a585290dbd3f6612d82189faf154c0c34fd589aa3f4e2a785869fa3168c37786749f9f186c1544fcd86da15340c447bb850a1eea7e2c2c105493f0e06880110af23f06043834d1f193ef606e8fb984fe08527dbc3070d292aa63358aa89f6713643494fb1868e0d0455384bc9f5f038425b861508d93eae18886949f4f3dfc1124fa58aa20dd433886f29f47086410a8341050a09024f5c4e7062604f24bdc9eb00da01c44bd49eb93d601bc4b14fa1851a03727cec611057e0a927cdc4e702713e667cc85e90b313e662e586088ed31da4093463189ce1a5208bc6310b31044e0898009022d3e5e27c83f49f2b184c7b14f9384b62f9a7c7c21506d6085a7c5c51d0a4611ba7c3c08d010e0a1406d4b0f880e0fca41bc7310e96029441b81068083010458746f580821bd23e2c0410f893e0e0208f8a8b0f01042c343af80820eba7bec22d04291c2638483bc929b13a44a64f7987f23dde20a83f29e2b0c5c10c45c38b8a170c10d8f149ee33cb45474f6f828628727b2c0610e253d5e00a808c9ea318b423087f310653d3641884609e970ef47e081ac9e8f10541e34f4183fa078a79fc47910113cde2a283670e213cbe79783be9e6b21943754a4d945a29fc0a08ae694970a842cc49c5938a29340a38a4a9e63034402b4f2f83423ee2420c1a3108106de0d184a5059606da776ceed13f53cb657b814114753c6e171810e8af300442bc4f17877e0fe40464a97952e0ef278ac3f9042e0fd418b84e90d553c2612182149e0f05bc03281551eee041a77ccefd0f8d3b7e00e800e9db701947964ed794de298407d89a894f31a6c53c4cd5892a0f1264dc473077930a601583d8984f08c400a81c29847) (ReplayFast.packedGroup 6 0x18645408fd508dd425623d8460a0071d143bc4fe780223b9a7efc3f30bea086279cc60d0db2166c35e85f30b313c8616b8f1585760a925e0c007010d1c3638687ec97330f2c790845c9663067c0cc88789647109c5bc4ab78dde3eb254ec2c115a1296e23d8ba6948b090c78a4a2980ba015c0098208944b169c12d85fc944712540884a07821e044c01484b893ef008405949e380c601945a449b7833e066479c498f931e0b26164806500c626dc5a449cd8b02067c2c2819d07ca01724dbc19f0332098421780b69367067c0cc8025085202ca08fc00f003e16040cf8585033a0f9408f805c93230fbc1eb498f931e01945c3498f859209840bd498d83da2a6a164c2c900ca2dfa4bbc3e301210b260cf81990592255613080b08edf06640ce80e10edd1ece1d2819f07520674008820900a90b2600280230032009401082c90eef098410c42c9833e06640cd806316b602143ce821b041e02dc20a82c88ed3168c30a859885930e941d4820717da2cf45fe8bc117be07bc0f68fdf0eed07be5f68b3d13f62f7a0bdc19f0332066c05880b7000a0fc4043412188f62e0a08fc3a50752083400e82088123067c0cc819b033a0014003809112c625544b8811f01ce263409087b302f504860cf819912e206744aa83a5073e0ea41cb8111131e03e4598411f833e02440ce89550336258c5b08011002a001c00283a5073e0ea41cb8b3316522e644d989770f6604844c68513099a1da40cf819912e206744aa819b12c6063c09f811f05920bec0f78335024e260e3ab87948ed30df41bf876902c525de0cf819912e2066c4b1817b82862642090c005074a2d841cf8397075200545cc8011166602444bb81ed173a07bc0cf819912e206744aa8121000e26cc594819b12c6063c3d9898d0a26260c164833502c608741c7817b1449260e0cd8199033e02444b8813f12c525de0cf819912e206744aa80f713060e7c1d283a9072e2e644bb811f040e0754058897f01362db24d9c19f033225c40ce89550222263c07c8b94812300140038b61002a004404889b3136e2ccc01883a50332066c1d4819d139a278c10389f703aa043c50380f7172927de0cd8199139a067c0588a2313ed26de5b0801101222ccc4d98031073e0e9400a83a9072e2e640028199136e2914103811f033e06640328a259fce2db24dbc39f074a0ea41cb8b99027e047e438819f03361c1c5208efd07f2047c0d549b396c202440ce819b134606644d5813f028226dc00289b310e2067c107808b07f229024d9c19d033226ac0cf80b11366288e04a8b6c8e13067c2bd840920051a1619e86d2812306740cc80911356066c4d18b61027e00540ce819b134621c434280eb0e1127fe1d2839f07520e5c598468597c60b2643887071dfa067c0cd8a410f8e0fe408fc21b0115024e2c085730b5616b42604091800a001c5b080150022296c0cc819d153a00c404880e7077a1f2476e811f166a043c163909501260b2476c8b38823f2d840028007002a004452d8a9d0062047c59c90950593067c0cc8065212d047e0488005000e2d8400a801114b6039407383bd0fa23c643e383390f923b7454e827500620bec84a809300ca2c8c0c780c900a20e3c1648ed88127067c0cc8243012602c45974091800a001c5b0801500222a7413a803105f6296c1d2819903360e5c4e68ab713fe2cd484c80f9023e0ba484a8a250ca219ac0488a2901921a147c0873a93ff2adc2c08199033615ec0ce8111092a426c14789ff01d2288c1de848b0f9212d477183c91675426e0cc819b139a28340a49094a133066c0cc89cd033e425404890979fce2cba84ac871033e066c001870714821f4477e83f9077a022c074821b0f8d2ade0cd8199139a06740878a0701ee2cd254eca5b074a066c1d4908f041a278a54cc611054d296e1d2819f0332066c1d4819d166e04740188bb9021e296c4e689e3040e0754058909313ed296e0ce8199166e04745dc810f00620e940cf83a901ca2a7454c8a5b040e07540588ab7212702545b84a9d833a066408783a507523c6c1478207153a050452250919dea3bf41de80e90359423e07380e51e951ece2c0857b0f65423620485e10d6a0fd2190c61b06421af2845c30503c541862279060a1130c2418081e2a10f005411f81c6a10b05bc6734f0384f2111c30244c385fe134c0948f03019912fe261856d097d420e04a836302fd4206181827d03aa082a83fc01b02313fd6071861d1fea0aac7b3836d031612c483f4ff58c3a038c1b98ff5031641fe2a68470a0fb13c4230507b857e0eba83cc4dd09aa0f62053c58f014d3ec629084fe847b12f430e8fb0847708ec11e83aea0ef117c789cf13077941d621483f2a0e709ec1d75071885e0fca837c725007541b624e845ea0d71d243e848e98a5a3e32461c015081208fc044488786020102441c231042d22061bd8559031521f628f86e090ef02f443b8883006e21f243dc881118622ec43d488191d2220404e888691d3025445d88e8a0d3085c10c822f0452419e12b83aea05708c4815444d889a17bc10a822904661822832c2330b3a177a831c307075d40ae8158214a0c309fc05680d8a0bf182c7b1505d88f23fa282dc69d0d4e250a82cc2310466104a82bc54b0d721bca82ac37906de086244bc371112d414e35f86c30c1a)) (q (ReplayFast.packedGroup 6 0x157c375431d83320adc0a0819f12ea26b41c1818f03360e7c2bd8683063a0dfc17882ff05ee298c5468a5f21a62a2c223866713821fec328866b150e14f4374886d0e42435c3ffc6390dc51fee2c083a50d25199e2c083a50cce1a4a18ec2b702820664465838303360c741ab835506b6295c53189c1099617dc3fd84cf8ae60e5c26786f28ff71bbc7ae8c1689970e7c2bd86e109961b8a18ec2b70282067c0cc8975063a129e13c84a68f6b1b4c547431d856e05040c78683065e190c3da831c88cf039c2338a40863b0adc197838306391f8601984450f5704ac373c159019d1a0e0cc86fd094f434c54542b7935a0e940cf8199031e066c1cf857b0752275c4b48359094e28ec371861f0d0618e431b8a0314660cac17b80e9099a2ca436689e521a628dc13c87950eae1eac09582b7005e069410646cd806209d44c1812a8d0715ec1cf819b094e28ec37086e30c1a187c0cc89d706b2067c4b488b3135a16141d48a3905fe134c3048a3704f2111c341832d065627bc50186410b321b344f280310d0e2114160871f0482019c06746cd874a0ea40d8820903b20862341c19b033e25a413c84d305fe1bec30f818f0b06212434344ef805e0fb2265c3a5075217cc0ea88070411129e0cc819b13ae0d644d68331094e28e417f84d309961b14267c61b0d81132e37c819b033e25a40cc89d7070615cc0c7858507520e5c26586f3138215143048a3704f22b8a265c65107061be40cd819f12d216040cc818f0b0a15ec1d48609146e09e42c1886f10921b9c34184cb1382187c51984890c2e038c1558671099d129e19886f90332066c4eb8359033e25a44d683830b020e940c785850752129c4e086090d261a5451b86510c3e09e4373886910de069c2c186d305ee144450184eb8c7a28ca253c6c50b0215cc1d28397094e1bcc348860d0d81129e36281990336275c4d68383033a197c33386651412044c07b86c117a50e0e2b9819903360e7c2bd8397033a1a5c37090d50de6168c1c1865f0cce199408984a709d626b436681411e5a22cc51a8a0901fa13ba366c199033a044c2bd839f0d2e1b844658a8f14c62a1c07d84ef979a1b1c1528bcf0c761662275c199033a15ec1cf86970dc2067c0c7819b0b0a0ea4538898715ee285c4dc8aed15961be428c833d099214fc178835f0c122bcc13c84470e21129e34b8573072e1bcc328857b073e1b840cc818f033a13ac27884ef0d9626847b786f90d9a050c4d48ed714de13243df87e1094d1b3637c8199033a044c0cf818f0336272c4b08a05142a03dc178835f0992129c5e687ff0ff61b343ae86430e2e031c09446cb8332066c3654383a1aa15ec1cf86970dc206640cd90dd07061b2e0a681470d4227721c1c6970ae60e5c3798651033e066c50d83830d9626a40a18961088e10ec50c85eb14211b2e4d084d305fe15ec1cf86970dc23dbc37c84ef09d6067c0c7819b0b0a0ea439088470c121a0c365871121be050c4b082791431437e0cf819912de09e453943838af60e7c34b86e11ede26842b983970de6194486f8382943706640cd8a750286286a7b7c19903363dba86fc19f033626a40a1836312c227d422385ed143126a60cf819912de111c21d8a730bd629aa4d0c199033606744d0814313510e0e1c0837f070613bc2758199031e066c2c283a909a61c84423882b0c121a0c363860314e6050c50c50dd8d2e15cc1cb90d50de619442bd839f0dc2067c0cc818f0b0a0ea40ce860921c2437c538898715ee26e457a8af30df20cf417f84d304f2111c86e87410eba160c0ba817121c7013c0ac8126a1bf067c0cc818f06320c6c4d68141151a2a3c4ba90df151543860cf818f0336067450b8a3b147225a44d28a3706320c6c86fc6f905fe134c13c84470b064376424882d0d061b1c30150db9472050454650d78282146454749ad8332066c0ce89ad0282269286ac57b073e1a5c370819f0332066c2c283a91382433c866898721aa09e486c50d58336285c2bd839f0d2e1b8457b8519067a0664538854506ce1bdc0c78585075243542c1886f1eb2194486b90d98c122bca86bc18f033a26e40cf89870b020e94223871109a61a4c57a50d5833229c42a28367033a26e40cf89870dee16041d2818f05e20bfc17b8acb15ea2b048698af3088e1a4c85786510cd62bac7ac8aed098a203a869c58507521822868c0cd0e3e1c0a4f3c0f705e2279c0bf50cf8332066c353869d1ee143360cc819b0d363dbe7b78a76a1970c0417450c9a14e1f741e350c781d60efa862c3b90f921f347718f0b078e253423050c384f60902860c5211f19421600483d707b60f7424a90769acf42146b350bf81be155c0c4839107260dcc1b682c5054942f618f8216a177151c25d50b9832a064424e8100a16f1d8c0a8413d8616138409e44cb8996188434150b58a4205aa859c10d2163154c0c44ab381b22acc06d50af861a18f434a50ad850a0372855c065000542a67d490091611429e0d1800288970f6422583daa14b06843e782b10b1616de2db862ca147182c5fd4fc98c261b0a1e2cfc907893dd61fb84f11ee942861fa844988923d7284fc60d0db21b0284ec6df068a0af4553509b8ab21bca84cc2c10c22193284bc25d04a20eba7fdc317042d3f562ce904095a30da40e38ffb15a12a0622486191f16) (ReplayFast.packedGroup 6 0x66c05481cd029a067c0cc814712b2434c4ec84470dfa22940c7839f0af6119c2348f0310561c84285850713ba18144e944cb8b02161456d44698336067c0cc89590be617c44e380b713a202645c34467833606640ce899d0992134c4ea866513b510660cd80a9039a051c0a681990a6a274429b89c1114a0e7c2bd85f108320cc419589dd13921b8c08bc641022d10660e680a9029a051c0cc819b0a6e270429a89d10bee271c1ab819d133a14cc4ea866513b60bfc0cf895921a627642238279031e3d4a0e6c19f033216141d481cd12de132c86980a91342119c50d84d3031e06640cd81cd139614342348419138214dc390882b033e25bc7818a72883311a405489a108ce286c2698199033607344e5850d031e1fc42b48741033e25bc3ff8a6b083217b4528826b01321ed40654419833207343ff8a6b08d202a44d084671436134c0cd89cb0a1a063c3f885690eba1d0438b87e505fe067c4b785810b0a437c3f087ab14ce00bc1f683c108311ffe23480a91342119c50d84d30332066c0e689cb0a1a063c3f885690eba1d0417f819f12de16042c285eb21be1f845338adb0f571d743a087aa8fe302a40cc81cd0a6a29ac2fb82188d0b109c607446788d206640e680a903361a143f884670a6614dc5378665138111a60cc81cd0b0a0ea437e84688fe306640e6819b139602a44d08581074a13342648a6d14de19944e090d321be1ed43498695215e19ac31b8a5914c23dbc19b80e505ee0d843f847b58332067c4b7819b139616142bd806700da104c53446858332067c4b785850752132e223846888cf02a40cc819b039a272c286818f0b0a0ea4390873d0ad221847aa87410eba119c234c60914e5119e0548199033607344e581450a1a067c4b789a107060e7c2c2857b04f2119c30f86e31ede131c2dd85bd14d227142348a5903b6019c20944698332067c4b783a5073e11a403380cf00620b140d88a4288d316142bd841288cf06640cf896f0336272c438839f0af61a1453b86e30c6e18e45368a5905ee0cd43f08466839b067c0cd80a9028625848698a19088e066423489c10dee073429c89a1070616041d2818f073e15ec375886d099e1b847b7850b0e42134c50d84cb0d29133e1cf857b20a5132e30f8869034e21b40c7819b0a161b4c3908337099a27f431e8a1288d3066c05481430b0a0ea42348609143111a60cd80a9028626841c18581074a06640ce84690996286c3338665140a044c07b8bd30dde1a4a265c19f0336050c4b089f5012a111c13c86fd0a7226840c784d30996067c0cc87b50be202dc5c34469839a02a40cf819b0286258422386fd0a7226840c785f30bee284404b87b5099e286c3338665140a285407b84c908d1133e26984ce8f6b066c453839f0af6142c2838a1d1426181631786e2899f067c0cd8961088e09e437e818f09971c844158604839b067c0cd80a902862584453814b13420e0c438819907020d9c0ba817106c60d7c4e089f5140a17b43338a191436111c26180310e2627843c384cb03aa07345fc86ef099d0ade1b38363138217b455c40a9815216141d482b721b11d6657485ef1571129e2a28c22856f067405489b9056e2bd426982ff094e066c50b819f130e066453883a5031e0ea413c84470eb205e419a833902b6057c5608aad1e0a1e3e0178031153e1d6e0d8820c8eb306744dc819f130e0664538817502e20d8c1af84c315722b2c289c02f0062420454f417982f2111c13c8711071e05740b080511606013c0b7812682f309e40bc41f784f2134c17f833d03ee05e60bc817702e60e3c0288b0321c507de19e8519088e09e426982ff0e2215a40ba81710e82013c0ac81f6856f129c054819d1372066c0cf8987033229c41c185810f1e0adc17d82f105ee2a7c5658ac121a6199c57989c1088e15147d5819d1372066c50b819914e2063c30f863d0c722bac7968513099a410a253c0a90b0a0ea437e90d8856f02a43c9878f056e06744dc819b142e067c4c3819914e20e0c2c083a5031e0e3c53d8b03034e1d6454f80310eb62bac25386948eb302a43c9878f056e067c4c3838321a61d642238af28f270664538819b06ce0d7c4e0866715951e3e0cd80a9142e0664538839f0af60cd419e8ac10ffe3cb23acc19d1372066c50b819914e216040c7838f14f62c0c0d38fab094e2bac28984cd01ce1c440b981268e772c0c02884d10fc1129e30f86371e5a146436942b7833e261c13c90d315e502a61c1819f0332063c0cd89ad056e05041978975015215742b28561099a13242698a85150e2a3418e866513821a0c37384a70b051b9e2c0819905f60bdc5248a5f0c7a3eaa341c581074a066443788630dd21944348861f0c6e1ed2332c581074a1994349431d8332066c1aa835b14c6199c4e040a983320adc0a0819f12ea0cbc4d68383074a063c0cd839f063a2924018827505f61a0c4e0884515161bf422386cd06aa298c3338a8d0dce3c1406780e50e76297c7c0871d0d0e02a430f87928dcf0bec13a80310332066c1cf83a900ce01ac0ac89c5025609043ac81a50f1e02a2366c2fb04ea00c41c786cd00a21b9a422c19f033225d40c785eb0bda2a0c05b8a5708761ccc1ab8b2721a11a0e4d682fb033e06640a0897504ea00c4197818f0dee0d6c3668583071e05644378051019e)))) (q (q (q (ReplayFast.packedGroup 6 0x5840ad819903360d6c4e0835714ae0d54531819f12ea0cbc05485b10bda28542238179138a176453f806d0a2e073441587e307fd07360cf819912ea111c2994179888e01ac112879900a2033c0b1c02f006242045244161833e0664093814112ea02a40cd86fd0df2285454785cd0b9e29fc045806d1649057e0cf8199024e05044ba826b04f2295c50a85ed033e0664093814112ea09e450a80a9033609c44e285d114fe01b42e789d50d7e07341d38b6882b706640938141065e26b40c7819b073e15ec0ad855d0ac2132426684d3150e2a1443486650dce27042c186830d2e433c31b86de82b706640938141135a02a42d8819b02b60bc417f82f714c621a452f8667138205744ea90d7219e131c42b886502be14f4543866b0ff5057e37486510ff505762c0839f0af6193c31c8fc90dbd056e0cf8199024e05044ba832f135a16040c785850e06160c53d838f0f2e209c4318f5516061cec53e815b0d9a057c0b0871102ba2b6c0954161824e05040cc819f12ea0cbc05485b10ab6180c50a816113aa1b540e685eb0bda1ccc5414161833e0664093814112ea0cbc4d680a90b62066c2e789c500d6089c847844282bf063c093832f14f6056c38188270e3e067c0cc814112ea02a42d8819b019601ac03689c5149a17442998a1482b7067c0cc8127028225d419780a90b62066c2208447149a28542e889c500d63e9a093c0a9033e06640c7819b033a245453889b9130e056c0ed81f710d21bec269815f0b36427c3fc89c106ce05e4579812715d2179c3d44127831e0664538819f130e06744dc81f710d21bec26981db02b6066c054815f0b36245484f87f913820d9c0bc8af30a8a049c2d8843b012e05841388aad0b9e275428c872110c21b5a0b0c7030e221c7c0b080ca82bf06744dc81f710d2134c37d81db02b6067c4c3819914e2063c0af8af304f2111c0bc817502e20d8c1af84c31572144c42d415f833229c40cd82b703ee21a437d81db024e056c0cf8987015216c40c7819b02be160c0b18863155a01ac5b3808b0b9a275428c86d682bf06744dc81f710d2134c37d812702b6067c4c3819914e202a42d8818f033609c41358aad1572057c2e885ed13aa2b9c4e085190dae11042a28bc683ef16041d286950152166c48a8a0a83b7049c0ad819f130e06744dc819914e202a42d8818f03360e2c17882ff05ee216c4348ac10cce27042a281db0c7218f44ea8aeb0a32133407386d70e362184035806d0e422ab452684470ba22bca0edc19d13720bfc43482f110b616047db4127833a26e42c0861f024e0bc417f885b1f6e21a2093c57b0c3e06744dc8581024e039c0fb4127833e261c0ed8aad04e2056c0ce89b9031e049c2b2856109a6110c434821d0f260e3a093c19f130e076c556806b04e206744dc85810b0a18fc57281270ac62b6c7824127833e261c0ce89b903b62ab403582710c3e056c0cc8a710b02063c2218aa50ed608740188757153e049c7d5817110d21bec1c747598b0215ec24941f789262baa0edc61f033e261c2c083a5073e057c4ea816304ea2a7c34a88690c463eec560416382be27540cf8987033229c4054816315e61744573844100da076c38f80cb012a025c3ac41db833e261c054815f13aa058c57985d115ce01b40ce89b9074a0e7c3b681db0f6a2b020b1c6f9033e261c0ce89b9033229c42c083a5031e07dc34a886882bf056c0cf8987033a26e405485cf0bb22bcc573806d0a2e057c3b681630f1e0394560478f81520e941cf87b482bf067c4c3844704f202a42d8881482b702a41c283870672057c19a815b067a2ab45608af70b9e2bcc3c7819f130e111c0ce89b90b023c1426684d315d642bc434478f955a2b040cf8987033a26e41d283a90f1d28de36b8441178d281613c8447147d27260cd819f12d2285c054827104f227bc2e78a148ff315cc1cb905f0de51fde2e690cc8fb71104036873d8e7a1b3e3ed83fe818b06640cd80a9213e27242418143117e28144e085370dee067c4b7850d1342187c0c786370c7229b452c84cd01ce0bdc062448393922684054909f0c3e16c40cf8199031e066c45389611396281429c89c10dee1b3c31b8639142627f428384cd05ee03a4062cbb509e22e8424184670ff21fdc5a5875d0e7a031409546cf8332066c4e583670a723dbc866850b146e1b3a4e4c0a9213e187c2d881990336051c0a688a5140a2704353853706b627244ee83310da228de79a8856939306640ce819b133a18dc31c89d3139228760748bb4942b06640cd8a3702822a2a505d05f0ff528162b983970de6198c851486990d22bd24eac19903363dc24c1c233042521b678087430e0d21a60cc819b21b5216e0cc819b159629840a18a04908b1f54316480383320674002800702211ffe1f280568ba7174c42d47f18dde3f223dac23305891b4e11982168d43168c85146418c2a12cc2384605885e3d72299c2790c05133e13c8447100511a62698a0a81270ed40718ef30b3211c4171809288cf10241fa44198b0a15ec1d9840a87070f9c04841cd839a1a8434e8a90839b29e453840a98b020e940cf8199031e066c1cf857b033a0e0c05481cd029a051c4ce895921a6276437e84470832119c4e084cf06b61b8437589dd10d221942858331034e1c5c36984d30c3e1a544ed44678832) (ReplayFast.packedGroup 6 0x187c0608093028e050c0cc8a75018a3dbc19e850d015216c436b885710ca066c2cd909f117e1fe44e090cd0a6e16041d280c906fe1ba432886928193187c0608093028e050c0cc8a75018a3dbc19e850d015216c436b88630336166c84f88bf0ff2270437b818f0b0603241b0885a8193066445f8581074a1a4c33486608183024c2c083a50182120c34a40c18332066c50d814d13b5024e0548581074a067c0cd80c91166285c4b4809304e209e44f78a150b960304434869520be1a4a060c0a90192024c0cd8a17033e25a413c8a15018227244ea827113de174451685150882172c13a89e504d627e41c4838d0332275c0ce89a5116616c41d2818f072e134c0a4812901ea03dc07c8173141228d439081d510c20ba43f48a03052619cc2cc41498192024c4e489d50336067c4b4827113de02a450b8279142a1744516851508820e1c1c6819913ae16c40c787550eae069c3df86d50a86056c51840c382de05dc56f81288183066c0cf896904ea279413589f904e227bc1d283a9005e030c060820d041608fc1318b48812706640cd80c913ae06744d2819f12d2285c1d283a902c2024c0b78095012e27e451885f702be0e14196832b13de280c0ae886909a60524094802f00621d6c4f2414983360324049819913ae067c4b4809513f2025c51885f7142e27040a4817706b23cd43a9415f8332066c06481610126275c0cf8969012a27e404b8a310bee270437b814902ee05bc50b8359033a26942c083a5031e057c0bc886902c6190c3ca88650eae1ba40948651099a1a4431b8a3282f3134c17f8a2e82bf05240cd80c90332275c0cf8969012602544fc817702c2285c1ac819d134a22cc05483a5031e0ea4017803113ca057c43486fb05fe190c43281790dd6270435785f3179608320a4c19b019206644eb8161142e052445980a910e20e7c2bd81da812705840cd80c9142e06644eb8149116602a4438839f0af6024c0edc6970dbe166c3fc89c10d4a1c52049c19b0192285c0cc89d7029206744d2819f12d221c4049802f00622794389877b03b60cb419589ef0356280c3dc81b102d22dc20edc19d033603244d28161033e25a4049803113ca00cc513815f10d20bfc37d8a170332275c0178359116602a42c083a5031e16141d4864310ca05e40e686af07da082c10685ad1795073630d86c282f3066c0648a170332275c1ac88b301520e7c2bd86df0b361fe44e085450dd5057e0ce819b0192269405485811f56427c31c863714062874519409382c2057c0cd80c9142e06644eb8359033e25a40548581074a063c066805102f2024c434869102c6193c84f8a0316560cac1c740938336067c064896902be03340288161142e06644eb8359033a269405485810ae60e940c783970df60bfc261838f01ea03dc07c832d0656282451a89ef14060ba425e85d50526024a0bcc19b033e03244b4815f019a1cdc4328051142e06644eb8359033a2694328817910d2130c07b80f902e6282451a86e90ce227020bcc1610336032450b819913ae0d6445980a9031e058c0e6838f065a0cac4f78a030baa057432f8178839b066c0648a17116602a40cc86fd0dee2cac50a89c10d5e171c0bcc6630b31058e0ce819b0192269417882f71412280c333815c82c3057c0cd80c9142e06644eb814906b2067c4b489d502c2156c28a816302f227040e681f7019a1cdc0ed8865184107de0ce819b134a067c4b48871006629020edc16102c6066c0648a1713aa0cc437c819913ae0d640ce89a5015216c42c083a5031e1ce402881a7071e1b4417f861f0d2221a20e6c0c9033606644eb819f12d2025c518809513f205e44e0816102c6057c50b80a90b6217bc25389df142905e60cd81990192275c0cf896902f228c40e680950bee27e20e6c0c9033605e451889d502c2144451981990a2a29342ad8a1706621be40af89d706b206744d2819f12d2063c4f38a090cce21a417f8703071e1c7c3b980cd02fe00bc01980f9144e28d41e687bc82f3066c06489d502c2144451981990a2a29342ad8a1706621be40af89d706b206744d2819f12d2063c04b89e71412199c43482ff0e061c7c3f380cd005e00cc51387bd0782106a0b1c9d50332066c06489d7033e25a450b88b3015215cc1cb86970d3a1b240ad89c114621bcc04b85a321462e4413080b682c3066c0648a1713aa0cc437c815f0332275c1ac819d134a067c4b4818f02c21a744e0815b1462025c2a189e708d22824333886882b71a5c2b983970332066c4ea80c9142e1a744e086f30ca2168c45980a90b020e940ad90a30d2a43820b0c19b0192285c19886f902be06644eb8359033a269405485b10b020e940c786d510ae218443188650b060bc417f82f7141221a450186671382151437487210ca21334275869082bf066c0648a170332275c1ac819d134a067c4b488b3015216c42c0818f0ace158c22084470876293450a8a310ba217344ea89f102b61b54431858305e20bfc50488690bce19820adc19903361a74093c5eb1381032605485b110e2067c0cc8127135a05044ba815f02c2056c1bf831b06ae0c7443484d302f2275486b84c710ba217c43187570e3e058c09587ab0252056421d805f0191058e09381410332067c4ba89ad02be05840ad835714ae0d540b18a6282f3049c4d6814102be)) (q (ReplayFast.packedGroup 6 0x30e1cf857b0185031e0cc819b028e0534452839f0af61a5c36580c38dbe166c3fc40c18332066c06289c10182024c0298147033a05344ce84d3033e256437d80a90b62063c063837d06ae271c06780c313ba1b544308721088e17b44ec40c38152030437d809300a6051c0a68199033a066c4ce84d3018e0df406289c106ae271c06780c30f360e040cf89590b62063c06489cf0292049c4e2414980de0892067c199033622941cf857b0a16142428389dd139e274c2f985d30c5e1b7a063c199033603040498053028e06740a6899d09a6067c4ac86fb015216c4063882d019e271419682710186158c285850913ba273c2e6860313b1030e43185b10332063c0cd85690daa030c4ee40cf8336067c0cc8959031e033c2b48441088e273c2e889d8819f06640cd8148818f03040498053028e06640ce819b029a267417f819f12b21bec054818f019e271406381498a1614244ee85d9139d031e0cd81990126014c0a6818f01821bec0a3819f12b206744ce82ff019e271426980a90b62031c4ee81278b9e133c4ec40cf865a09c42c140c78182024c0298147033206740cd814d133a0bfc269819f12b21bec05485b1031e0cc436a858310c209e4138872113b2271422085d1139d0316060809300a6051c0cc819d033605344ce82ff09a6067c4ac86fb015216c40c786a70a6e0d6c06289dd0a160cc436a886110c61c842c18441088e09c44e789d90ba22712062c05306b6024c29b86a70182051c0cc819d033605344ce82ff033e256437d80a9031e031428489cf0b9a17644ec89c504f20cb457140c58152024c0298147029a030c1ad85370d4e03040cc819d0336267426986fb031e2662061c19b033e06644ac8441088e273c2e689d880a7030437d8093015216c40cf8199031e066c4d084d305fe031430f859b213e030c0a1850d12de22fc3fc89c10a6e014c019844502b6033c390838704e2218436b89c50b9e3dba029c0930332066c05480c50b36427c0618143117e1fe44e08537033e25bc28680c11342134c37d85b1031e1f6c04980c302860664533819b015203142cd909f117e1fe44e08537033e25bc28680c113420bfc26986fb0b02161453480c7019e17444e2833900d62a9407283e514b2169402985990c6629b2067c199033e25bc0c78a7321be111c0a440c78332132c53340c381262684438819f0332066c4b089cb0296030c01980c70a122902063c0930332066c4e5819f12c2268405480c50b36427c45387f913820d9c29c861f01820bfc26986fb031e031c067884710921c842c18441088e283c50c85d10b9a27c2067c2ff09a61a1a063c19b033e258404989a1018600c44f08199139602a4062859b213e229c3fc89c106ce14e406084d30df6063c13580c713ea1c5c3d68126818706640cd80a9018a166c84f88a70ff2270404989cb0a72067c4b0861f0182268417f84d30df616c40c780cf02ba2864061838704e227a42e885cf141e28dc7b740c38336063c4d0819f12c206644e5853902ba28641b380c30882057c3fb8a0e82bb09e422380c2819f066c05480930a1614247b78a0f0193176410b40c58126032406281430336141c3ac8a128193067c0cd8093018a050c4b080cf143214e406089a109a61bec06480a8824f024c06089a105fe0e941d4802f041642040e4885b01ee0b32067c19f0336024c062814312c214e406089a105fe134c37d80a90332063c0b1812713c205742b487210e8221840b889e904e2033c50785cd02c23dbc4f8869b0e2227041b185ed13e905c60b1819b0b620e941cf85cf1ede1fa47dd89fc819f067c0cd89610b021614138806f019e00bc01983ef141905860b185b1033617442e689f10daa3dba0aec093018a050c0cd819f12c203044d082ff0df602a40cc84410876283c50885d113d217ac13889c106ce05740af41278152024c0a18163033e066c4b085390182268417f84d30df606640c78161088210ec5078a110b9a3dbc0b8869b024d05c60a1819b033e25840c789a10a72058c0b08441141e17347b785d113e200c413a85b102be1b540b8885d0eae04a20b1c19b0a1614247b785cd141d058601882750187030c2b487410199057e0cf819b12c216c40c785630882283c2e885cd13e23dbc2c188630da903160cc819f12de02a40cd80c521be09c413589c514a2174453484410bda057a062c0930332066c4e5850d033e25bc06089a105fe1bec05485b1031e03144e0815d02be1104223843b14d229cc53585d10b9a17bc4e28f6f14a20ce436a8365163d057e0498199033627040ae85371396143406089a109a61bec05485b1031e0e7c2bd872110c2131c7b781cd0dbd05761cf857b0d2e1b7c866415b806611140a4c7ab0ad1031604981990336272c28680c113420bfc26986fb015203140cc819b1396067c4b78581031e16140648a730bd626a42f68a6b0e2e15a452887e50e821d743d58099083e1f8401783c107da299a064c5b1031e133a062c1990126268406080a90b62157c29a8a6b0bd629cc0cc819b1396067c4b782ff09a616042c286850a6620ac416873b0f5613bc53340c1812616041d281990182050c0a38a750d2a024c06081430332051c53a88bf0a1a02a42d8819b0c3e166c84f87f9018a27047b78537219a0cf436b885710ca03241c086ea8193) (ReplayFast.packedGroup 6 0x12262b285a083d3345c24481e90ce335542408cf08b6b108420183f28acf13a479245438796129e20a86fe83d334940f484a71a7e125e5d5841507f60f8c61f8d571a92125c68282cb094a16e44de44a79a7e1024353849b1aad0fee5bd83bc83d306840f48d611ab6350c1fd8d4d094e162c2d7845d1ac5129e7df850d077a12941f18d091886125e07084a087f719c46a141e99a4a0fec08281e90c7a34f422ec32903ed07a66a08663056233b2082c45d092e04146a581e9094a341c07084a118820f8c0f683bd152e1f2410d8edd042a090c0e741e98a1a1e1c419883b03d2341c07084a118820f8c7e544a18b220abe0088f0c83d32e2c5c7858f059627cc32d865d03a20d9434086e503d2159c6af8699049618b42b882af0c8504160828495094a129c7df83bf09420ac42da44a78b5e1dec41990a519ca33bc070901919f104162d7850d0ef61e1c419883b214a041425087c91dc60f2c20a8f5d19de13e467c44a18b5e16441df83bd07f20f8c2a18d031f2e3432082c58d059627cc32d865d03a2090c1b2867f0d021b940f681e9049618043d287a3082a2c0c43587810256129c3ec874d0209125e0d08eff0b163cbc3eb8f3b1f7e143424b83bd094a12841f183df0d66198c3168b8f1716145439e46b38b220ac4352cce50a8730cc29ac011037111766ae8d4f08ba16bc6b28f9707f20efc3e887cd1f7e1a0c67b445d8d4a198a1fdc69b1a8a350422e863d0d2e163c5c08b7d07f6340406f832905510fee24d82cb08be1fb43f58ee30e9620d477a849715de0f2c50f865d077e0f7c2a184a707f6203a22ec49b03423bfc2c58f2f1e163cec22e849715de0f2c28483df0a6a10745c08b7d0f811a6e338869a8d5f0efc3e487cd1dc63c2c1e5894d08b91a9e1fa83f309d210545cc469b9aba199c34d8fbf077e16d4352c2b119ed1a6e3bd8833214a33da343c1ed13f6073c342c21b1e111a0e78c87d7214919c624d85108ccf068429b466589f23e5c5408f5c8a1b3cec7df850c8c9f146c2c34491870a0c8c8318380891f12442ba848e8b73090c5f34489891234fa2dbc6630b6a0efc3e887cd1e321f5c2db87c68b6b16e42da87c70c9e18b2331c1a11dfe209479787d71e3218b42e087c68cbf16e42da87c715fe193e3eb87788c7f0ca41d3463d9a8e16bc6a046379a7616bc69a46339aa216bc6a5463189d23efc317cfe507e9174e1d38bab17ce08e42f7908c8b9f0f8c0f68f4a864708d419145cd880e161a2e3c217046a0ebc7c4857b09fe014a2c1c48119dd159e27c8f9708ce101c55a4565884e2eaa2b1c56d09fd157e1f98f5d07f213a47f445398fea41f229bc8171e5e141e274855e8913163c29985070346142c24485390a6e2dc45c180e30e122e342d7858f0e2a158c4c78aba8ac71c54797898f0abf0fe41fa45378b1e14cc28585390a6e0c9418f83af05ae0a9c00380e319de353468a855f0b5e15946a5455f89020ac477f88251e5e1d1478c83f902fb03cc3e7815702f914e66a88b930a7115161fc83dd14811226285845b0a8a34cc2b0850b03460314244855e8ac311e423d8cf48913142c22d8545018a15842bd85730b022dbc27f8489097612742788b0a8ac3142c0628537063e15842d785630acb10245d58be708ce08e42f780c10bc1158e6798d0709e212747928f79103d158627888168abf34346b1855d893a156e23c85108a8b109c7ae8b0f0a8a15cc27f4545884e14cc2c7858d0a6e412c192831f00120ebc16b82a68a6f14cc2c78219042e0a9412f82350a6d142e2c786ef06521af410b83a70a15141e062858f19fa2dcc2838d230a73038c0fb82a7064a0c7c29bc2d7075d14ce115851984a60852283cd2908f2141c68f8513893a144622f87ed0fd63b8c77a850d877e3de41e5450b8d86147c4144507884e14167ae83f309d20fe482e45038dee3cda277c19513cd13ae0cb8a0489a70a047cc44cf832e1cd208bc1171561069e2ce81a6899b187484e44cb8b3e2b42264c36b184d131e0d08712898742b47de44839fee2d7a234c24f1129110e22c900e883700447984411804620ba1ffc59f21310fb630e8be4814f001c053438f84663f521c6c6111e410e2e7ff902687130074208438781be3c6a16cc19905b10e163098f5a8703184c7e8437f8c223f121bec25b20150dee28c84c6818b037c06240938b3a024a1b7c37321650d6e26f90ae86af00a43b7433d8b5a407a197c59d210d0c761bd909a863716b461442ff862618c217bc4d915510ade22c8fa08527038c7ee422786263e6a10ec36f20ad07e630e8ef283ef187455341db8a5a1c020e6c47915de126c4c541a7846607040e380070026085484082a6831f078c0f281fb03f2419a0bcc31f057a0a920bbc30f027105ce22780d882e30efc1fc83f51a25058e1a781618a4a1b820afc3b10b5a16620aec31f212d056e06f82a68293143c1ff41278a0a15ac28140cf88fa205a064c25503c9031e25283c8818b185c17382a68187184432540c18a3e1b7a054c3450d661b7a049c015047e070a029c199033602a42d8809300a6051c0a680c51382031c060855b0abe14d44e880c313ba0cc436a885f104e066c0cf819912b217ac29989d8818706640cd80c51382024c029814d028e02a406380c10a6a27442f888a501861abc2cc85d5042d))) (q (q (ReplayFast.packedGroup 6 0xefa3f1c0090fc51f9e1f183fa89ef038c004842f1eba0fcc27b840709fe153413080b88fcb148404347e381a21ef42a680b289ef0fcc27b8f5c8f7b00243de47e18b361634377904f156d1f6e24e83ca82fb001c158817c8f8311e423d8d9c8acf12742b344f789ee1f023ebc26104291c3624e870d20d91f0606f800906521bb412e8217031201fc059438d88f61e5a191c32306521bb41c690968f7b034477d80b306ee06223dac47b0abd1ece11c85788f2f10bc2af479384c21bb2082c1051a7d1b5e1de8fc703af12741e44105820a166c07180df03ae1b5c3c9476d8012163412d875b0e130b4c0f246d781c6352436b8ceb08f6068438485368daf037c67886b31a09075e08281d705760a5415f80e301be1db43cb82190d63097c1d741d781c63524071810503ae34cc06f86b10a2211ec67846b18b1e163424a849b093a342c34482d70cf1041603381048d0716bc68645c79a4e16bc69641d78f2a001c2cd81d70b8e1a0c3cd8fb920791a0e2e3822b0b1e1e641d786d70549171e00480070f661a0a0ebc1d701be001c2c785c7054a1db4358879b1f72163c3cc82a48d6308ac3cc40839f1a020c3584799864a0eba3b6cb8316f22dbc5b686b388f6144a2e3c0df0536171a358c52107e9171e3cb858f112e171c17483810dde18d435e41d781be0024003859b097e075c3d586b1073a082435987990f6a192426c866b09763e742b7834106861db23dac39d000e0d3c1a88085011a1ef4368479989aa122a3cac23521791ace1ce87ab0f321acc26c84d509ae1924559834f06a20212358c59b0b1e1ac43da879505491ef606a840a8f2b037c3d580070ed60c9411587948d63037c3d584bf0b36163c2c6879909b2135432486e10f6a0a9435886768f6b037c25f829b05c21e5c3ca47ab8ad615d425d479b810a02242958f8c8f3312ec85d854f1eb91e4e68a8ce708f61e4a3cbc22b042d1e561d78f890b0212ea3bcc54916c91dbe1de845f07ba125418d4489820a122469f474783da30fa39ac59117651a0e2bd86828e23163c19282ab0daf0dc410c46d59eba0fcc2a3851d09fd1b4604288670119041636881048d4b0c3434a469b8336067c04246838b0a066c3b7467185a6077a2e1c25b03bd16fe237847109aa124a2b2c3f30a9213fa286c2e503bd142e2c68009052a422410b83470589140e1a3891c892f41b41f18f12820b19c408241e98322140a0b8c6c70d5504166998d3f03d205c422d82ad1a2e04146aa8d250b9e2e1c61f80110a1a125a082c1e9055a345c0d080e30a1604145c88d5b0cca358c2d78f2f10223bfc77e881d0efa1f1c2df85c10b8504160f482ad0b9e116c2db8b8d18820044082850d855a163c2c687990aca086c1a387c7058a1dec16b850d0cc7125433c45658b1e163410a8217051e19e433b8551095617dc2e683f28a172dcc6948d270cca1cd469641718ac205c469f846709d2352469985910a261c441f18d050a6a30fa148c371008105c60f481711a2634f46a18d2f055a3504331829119da351424d856485230ab42c787351a8e0ca43778b0482e307a4156829102e2142c6948d4d1a6e173c2898c4309423422285c1e902e20ab43418d231a9634c439a8d510a160412341c2ad02e21a0c34d82ad02e21a0c14887470d4a1de2341cd350d0633aa352c5910a26173c36a86830d491b5636a84a118811a0e36b83bf0fa21f347df86828ef3349c39a850b1a591d1e0b882ad0ef20ca43a38d4b0e6a35423a3c1a10a6e144431b41719a1e34546888d19034605c428885af093634742858d1a8523037c3c987950fd60a446a68d3720da3422148c79701be1e4c14882950012001c2c7858d0f3219e43a38cef0d3633aa3a3c2ad042e086c1a3822b0f8e0b143bd830906161d1c7df80f3077e0ef42da815707f20f7455980868f330ab433e830d0c560b144198349068e3efc78b479781be1e4c3ca87eb052a125425f845f0ef235323cac007055a3bf477a87c7077e086c1fc83f50f071e0c0464779855a085c10d87c70ef61de43f987d708be18b42858d4b0d8e35423c9cd151a22144c67d478f8fba0f223b8c3e314811dbe2058f868ed7085c3b590010edb102c046476b842e4004046845501091d6e004858d128e096c29981e504320da41d745cd88061732359c40307e6113c35947598b1e16343ac47538d6a1d4a2f0c5e1011a0d144744759895241e42364753868a1b7a3a0cf5d21423f4a39ec56b0ada124a39dc5770afa124a39cc7d1077919d62a681868cc316442c7858d0ada1bc433d86610ce91cde18281388e6b16bc331472188da1c8423847338b06124a390c51b09251c7e1f18c3e83d31b440f4471b84b6120a38bc5ef0bc11c467f183bc8e1318dc380c25b0dd91bfe7df87f30dd70efc374c50708c11b9e2c7858d0cf219dc26d855109751b5e1fc83f509d211847a887eb0b823be236acd35093a341a368cf930b411b362138f5d21520fca317c58b1f7e18ba365c2e302b518be31780ce8d9306844128f1903da27ec34287708d7f038c15346b39f820222353c3e307791a6624d880c8d031dec601467f8ef606b232fc58b1f7e205c317c4e90c5d05c62c588171f7e13a40b845838a36148c1fa41e983d234fa2b0c5830ac235322c1c4790b0507a60f484891a65159640f82b10cbd) (ReplayFast.packedGroup 6 0x1fa61fe87e91e0126665ef876c815f0f0405748a39e8e3bea03bc0e300ed208e06f8e008d13037c6e7407780ee018c4d64675811e05bc04188a30cea061c2ab8f5c810705bc79582990eca0c5c0a8821909d21a2203bc8230b3a01dc75f89ad1046266430f807701060ff44d281a3091e0d0c4dc87891b1526e60ac8481115926964cc8077134926b603b808319a1208e41180771c6d159e0b785669353384c42f8d14934b36bc2408f1c9333208c03b89989343268471d859d1d8d26862cf859b1c712666760859f1c6d1cbe06f8d6e80f31cbc03c498b81be380a4c3c59b19b925d62ab81889047208c4ba80e300ee36bc432c48110d9208e4ba807701c63b040d080770106166c4118ebf00c605641fe821f1639208e2cd81a10012001c6db886500c60ff410f877b1dee29040d5872d07ba0f8c411497580ee020c0718cd092df05e40c7496188fa21b203bc45b00ed1d6e23d84790eb521b603181a1056221b203bc96100ee1abc23d808312ea123c4b7834302b222b24b7c97512de167406f8dd11c120ac4031886c923b0d0c48e49758b3e166c4b781a101be37424b7c0df1c0e22be1fe8f1e8d67018c00140778d66018c457859f0b36360403b8db6915f105c289407787fa002400381a1043e0f8438383dd07c61cac77e8c4f00ee22bc0d549618106258406f8ca492c31acc0418c9c923b0564500434382ca0d0c80847898b1a00243c447e38b1a00243f1491588f611e46df441788f6105a45fc2870c1122ce23d8479193d219e78e8003105b0fe43fa8acf07e91e2612d8215036a07820fac47d20d9012e3c481f5009620b2432cc9d10c7018c389482383ce313c43380768fc7096c4a3821503c20a0c12046d18fc63d72344cf5d0486105402f408381c6020a331c8bf00ca05bc20a8ef71dd63d743b1821b09d2085c18b81548acf129408345118f0e3b62248c731013d05f65d5846704720e9c5f385490bde218c84684fe8257231485f8926810714cc00380830462220c34d82151f1e218c130831f052a40041d781bf040a1b42041c51102fa198c0958be10ace1db40328e130346037c6bf88651b9e12040b7870b1e3a124439883f90786020a331c12b1d81178600385e082fb001c0be85e188122eac11c83a717ce17bc2f0417d834a14442b381a10256198c763817d1b61198e0d285670342198c0d2856703421a2424082b10b6d1a2606f812b1c0a1a240328beb10ca05bc38587150f0e0f741f187310b5e31e47668f5f11651a2660f876d1cd9198e06f812b174635bc3b6816f00ca2fac6c5870b0f0e1cc443283dd07c6313445982430dda208c6da417d890201945f58f1d1e561dec1fc874502f914462cf80e30256198c71b40838a22020a331c59f07820f142cd812b0b6a14cc3ff86090342037c071858f0b1a380460d8e6900ca42ac5f5886502de1c2c3ee878707ba0f8c3988c751166090c10c90170dda17f42fd832505361e6420a842b0de61a2433183ca917f0194775868500bd216e03287148fff14cc2cf858d0012001c3b6825b033a067c2c087ff10b522ce0048007039e027c457c1e710cf02ec02c405b83ce016a432c065215629043ee83f91eee0f1a431c007080e0fd4290808c90bf002420848238b5e1c523aec24313e5159e1e081048abb0024217885f1eb9144605d80a089233c747bc8ee48257037c411875d0aba1ed420a847b025616742c680091c0e14442b3849509360f8c7058c57092218bc0d18de105ca3d02248c5af0921208e3ae812b0b3e037c704475d8d6615723adc0df1ae91ba606880848abb15743574567878e1f648628f0b0dd1075e0eb87d91e161274253886509d2218c1fa455d8256167c2ae8db8882f11e46dc412b8782041409583f507e613a420a875d0eb6159c06f80651e4e42543fa90a7082d1d7609583c1020a1d6c0d083f509d20eac84a475b8ace1abe06f8d708acf04ac1f984150ace0fd22b4c4f10b5e205a20bcdc917721d6c6eb412b87f20f0408280df025637441fc80df07820414095849d10450f8653281d6825706840958065148104ae0d0812b10ce35c2095c3df07c60f840d0849d0d5e11ec23b8ba9174a01940b78ee51e56105c3a685690202041c3ae812a8eb71634004875b04b60b6c0f24897855a06b2248ce0b179238342998385112e1242453c101020e04ae178812a914b000c434c7dd0fea150a433c47b00ca3c72432c49d1e46075a208cfed02d3163412c83a108223ff40b4486387f22dda430c1e700a9217e3bb826110bb3f3405c485b83c20794181820c90af015c02a83dd03ce2a6a341c6831a0d21261a786e08107001c0448087069a020a3f2c2b108fa20aa27bc0d1000e0fd43f28fc2820b04141e284f68cff131c33f44f789ee3a1a415c0f12006300a057c0af10550f1608284f701c60f14751484787c622ba1e2c0df020a13dc1e2882b1bee31bc6d2882f87c611ec36b482b8f7a15bc2b683e508370344004800708350f1627b80e3078a3a8a414c3e3078d209e2408ec6902b0ca410b43c5882a13dc06f80af18de20546d2849d07c611ec1e2481587c635b423d83fa901f11e423d8da88ff311ec6be40af8ff2155c0c4836d015e086220dc41b02ef05dc02c47fb800e08e41d38be7063e02b43cd47f9801203444aa47f78562120407887e9a0d6)) (q (ReplayFast.packedGroup 6 0x198c63644898c3e283c2448c8a82d3038c0b480e3091e13ac5078d230a161dac29b85e1123a322a3b5c5b10b4118ae04480af010603d4071862b0fc23a9a056c58d0012001c10b82150ed60c7c2ba85770f36034405689908c57038c507862b1a9905a669e8c0b02d23972041c0e3015e36bc0418ea28113038c05780771d21010e30f81a5000e034402183f9011208e42d0404389020ac400480070fee010c08d88608cc707b408e882a810701940d08663142a03ac04149619aa6166c6aa485f80121b34213898f1eb920de10d806b042a090c04f47fb8012078c0f082c7106d1f8e74c859b1d351f864ee862b8fc234f229bcea5141e352a282cc1f0d9913ae6d18a0f19dd04ae0d08a04820b068438a40af825602bc0d281050b3a01dc74489d508f2163484284eb08663502275c0af034a04ac08289d508f2167403b8e890b1a42142cf845b0fc5041608285370b3e16740958914820b04ac03b859d0b3e3a7c28284791b36116c2478105141620b2082c42f1a6902be082812b0b1a13ac057862b13aa38bc6898479210a280442f87fb1c2232ac0d186b28c57041427580af02562604095862b0b1a42144cc87fb135a36944b08cc8935b04ac4d24999825616346d3847b086642124c0cd4119da166c23d8d4314020ac43a48f010912322233ac80d1f7e2b22057c537025611ec50780af0b3633ca275c1050256116c2c684eb0cea275430f8479210a1f8e2478a0b142119d608286750342284233ac4eb025618ae23c847b1359157e5058a1489d704142758537884e157a275c12b08f2274a082c12b00ee14dc2758e891c3e166c7458479020a36544368cbe89d703d403b867508b604ac4cc859b091e01dc3f181050b1e285c50c850505621bfc85f877b1066300c3e7862d0c56086c19d86f905fa085c10a829b052a17bc8308abd14ba2b144c0835f09d5286603b8e9a942f01dc6cc499980ee3a623f1c47b0f82166c6cd46758aba344229bc0771d0e04ac22d80f500ee14dc23d899902fa0d0c3f18ca900ca056433a47e388f61f8a4ccc0771c461f8e0d08a148a6f04ac03b8d7b1b36068450a859b0f81074e0318c88825714dc09580f503a6277469f41d383a6266429b858908f6284229bc12b00ee3a1a0e9c1d3025603d429b81a30fc6285c3c489dd1a41285e0d181a11c22217c68947e380ee34bc42f8e4e8a6f266429b89990256074c23d80770fc615a438a8e8f00c620541188cbe8fc701dc0828e1f197e087c50d41d38fc6266423d845b0b1a42140e9859f091e282c50b41d3933211ec3f1858d210a105450081d30256285c0d18001034221c47088483048605bc0524a17942e1f8e3f1807702561e2442d81a31c9d1f8e09585b10fc601dc509885a8257266423d80f50256157c50c842700ee28742d8855d0c6e205410d82311436321a50ec5b100ee157431b8105102a321c10d8a1b80c601e250cc99902561624416462f85a60eba03cc3fd02b201e41df412b8256002431788710d99285e29b899893df0ff40308f1c8c5f2664095853793de162a095c99908f6116c29b861f0a0a123c0958a170c5d282e07a808f02de282c4624a17834603d403b855d08561e240c38d1f0fff05bc462412b933214dc282841508b6187c247847b00ee163c3ff81a1142604ac42f816f1a211ffe4cc85370c5f11ec317453781ea266423d80770aba14dc2cf87891a6e395c0d18a148a6f03d42ae89990b6201dc3ff8a130a6d2856032816f1e563c743b283f907ea0fcc274841502aa291402f4a1383460684707453788f601dc41685371a2120b623d882c942342ac5004a0f8b1a00244fc40af88b6163400484790ac22ec40574a0d8b6227d2505c557030d20b603290ab105a3c72504c0d1010d28160018a00933326646d24a038eca055241bc243106d28062c689fd801227c24fcc4291366412a4fac009084e1b341f9857b0b0a066c0cf879d082527c63fa87d113cd27be23d858d00123efc3f989e7959a0ef23f1c0070eda2be43f147e18b1a002421386cd07b616142b985810daa1f8425e49e58296118a4eec00908661ddc2bf826101720db485847ff80ee1db43f185850ffe30124eccb970d99271e00486cc933301dc0048d99174e1b32057d0750852412203bc07713c202bc4ee41f581c6368a057c1f5034a01dc4e3849d01ea07d42cf80771b4a20bc75689df07fa31bc66480af0462220c69f8815062e01940b78f751d611a26071868883eb26640fa8077138d208e07188228e5f038c3974999933227924e9c47b138126664ee807703ea269430f89e683eb01dc4ec80df03ea37321e2c47d08c107d607189d900ee38ac24e8d7d0782274c0fa87f5103e0ff465583c500ca429c4cc8e1093cf068403b83c11d5a369423e81f510da1fd44f38cc893d30db40c449d993b227924f3d0ab0789279603b89e181be37da4efc49d1e7d27664ee81a1093a01dc1e08da508f6207c83683fd0fea42ac4ec49dd80ee276e0718ea293b3041466449d7862e3f623b6c76d0fc527564ea859d0b3e3aca4eace2f0b3638c24e4c9c90b3a166c72149d39c5a167c75649d19c0e166c70449cf9ce6166c73a49cb84c22f9a4e4ce410b3e3b3a4e3ceab0b3a38b24e2cebf0b363b024e0cdb70b3636e24d6cda90b36369a4d2ceab0b363ab24ccc0771331) (q (ReplayFast.packedGroup 6 0x3da444b812702d11fee0068233014e16620b4c169001a010c7b480df0256157c0858d411d6a3adc0b790ab093e13c44648fd7126d05a606f812b1bf1041e02181690ff6225c0838043001a166415082170466217c0d08d7c90bf042c0b48043001a166415082190486184442f9085082a017c676485f88f236a20b4c043001a037c004882b0fed041e00680431ed204ac6e1885f1b8213c424f84630fda1fd43a581071b060684855810b19e5041e24f812b175a00240858cf302de42ac50f81071b1e0b1c0be8168912f010c0068f488f073bf444b42e185c20dfa1d5c3ab08bd0cbe2338409047e1e0c197485f81be35ca3a7c49f0e9e1fcc42f498b847210242ef498196a23c3a4b7c6d90c99253608e8102923b08cc80948738fe64252430c0651a79216e0b781548eb71fcc83e472f88f2279a33ac76302a5197e0038233206d120e23c881687b316a40068f7283eb037c6fe41af88f6197a095c5a503ea04ac0d741f5835e010c006800901be20aa0d7c0e307b20684021800d1ed207d475485af035d07d600680431ed207d41ec81a10b6220642af84330cea42ac31e43d788f61baa0fac0e30086003400483d70e5e03d43ad81f487af010c006800907ae03d43ad84828ff7002400680f50eb716944154483890636241eb8043001a16942cc8f690c2e0a7c3088dad024e36ac2478da909e20b2c23c8ad487af1fdc2d283d689070f64241875b0e5e33bc3fd81f48eb7010c2d6800d00121d6c07a882b10c11fee2d681a100ca05bc77b870b0e0e1fec3b18efd03ce06ac10d8215042e090c18b885a90c3120c021815f0b5a0f640d08ced00ca05bc38587070ff63bf40f381ab04360a8410b475b8086057c2d683d9034200343fb80df1ed218446bb875b0b5e197a42fc9e5143d1416032816f0a0a3caa42dc05f129a05521ebc3d903420f5a3b5c06502de280c795471b81be37721ecc5a507b114de06f8de68137287c4f9809b00050536462890f029a05044968fb1115914163a6810687b314dc1ec871b0a6e141450685368e37109c40c455f88f627f229bc53707b2216c38d80431b1211ec2af8043000e018c3b5471b981e1c6a2f0c8730bc1216e29b8bdf0e36384240cc47b21091fa606f8d768ed71fa440c80788a6f14dc506876a9057109c36683db0b321b542b9858118391fde06f8d6c8fc30ab407847a988f627c23b5c53707b21e240d18043001a001c3b585af0b3213ac66788af08f2184475d476b8346010c3d484790ed622bc5d0902b19311ea60d187e11b52010c00687a88fc3010c006847b115e1ea460a902b19951e26021876d801a3da23b5c1a30ce9151611881c68a6f151429b468982de287a33ac47b001219d42c5454583460f5c1ec847b0346010c00685691ed238d21ebc009084e217c1eb854507e5198e32581630c8d17868108baf03fa30340f181c504f60dc484483ae8abf2fb48158cb08a6f00245cb86cd1af9141600489d889ef14a420944eba05608c434d448380123fb412c84828217042c4ee4489861a3eca1ecc3d901c616c400486cd13ea2f82235c1a310b50f662d280e3008600341ec85af0b32186c75443d981c606bc07181a300123974405825b053608620d7c82501be42ac4ee8d3c82fb002414f80a7045e063a0b4c87112dd04ae0218399001211ac80240ad84360842021c04301be01dc0568dee815f0fe427b40ad815a010c06f8d6d015a010c06f8168815b037c02180ad00ca341450780ae815b02b40be847b025505f60be80430012038c5e186cc82fb010c0d740ad81be010c05680091ada2e5436640ad81be02b4021817d0b3a37e402180ad07b212220bec0ad0086374c2cd848908b611ec6ea848f1b9a283c67d806502fa32841a189b914091226344859d01c6262a056c0df01590f6623d858d084e4212056c5b10b1a0f6423d9085015a187c2d0842708f6010c3c480af1bba01940d18a04815b16c402180ac87b3010c3448043141a06be0718df482d32e544e340ad815a167c4fa8dfa815b00240568dcc8217002421982610afe042c05c40af93ba3402056cbb90d99020e0d18f1c808713ac0d180430b3e020c05780f500ee17842af848101c63a1450a855d1a61010e0418043015e01dc0718e208107038c057808303ea02bc041804302d235fa041c043015e122402180af0b3a02b44d08481015e020c0d18537142a3a92056c59f091e02bc00486630b5e02b42408504815b020c0d180af035e22bc05683d88cc7167c05780090cc614162828ea68cc7167c24780af090206bc3318063015a217c69e40ad8b3a283c663823101590f6664583d91105198e041862b83461c521ecc3291aa106be04181a301ea1634004808f215605bc03287d11e560ef43a683dd07ae0f6420a84951fae017c0838243039606bc52345e181c6365a2afc0e31d29142e1ee8c9a89d7038c0414089858e2d7a041c083015e163400480890c3e123c2758d8b1cba2fbc2408a0f2096157c69144eb8c3e123c3c48083008602bc2c680091afe2f844d48e2b0902157c8254089808602bc0448789015e010c4d085b101122f843b6448980122f843668e2a82d316744fa40899c26167c7364083815e01dc72880af00ee010c3c48e20808702bc0718083011213ac31584810562187c0d2816910da122469e8cc70086) (ReplayFast.packedGroup 6 0x386430b831f001600640108f6318b637242e5811d02d21b7436388a08fc30c94153815b00122c423dfc32506521bca3dec009000a184416082a70997132c15447b38e4a07b4848803c8ebb183c23747578b261d461fa846f08e2148c3a0c4d50e811d3e18083070c8d1d26278876a8e1b05bc04f470599d6018464b46ff87ae366a277c3e303da10d21afc35f09dd05f62c9817c89a7115c26944cf84ea133a375c3b31ed1178600e85e08cbf167432f46d1876a3062357c5a710150e2e598838a870f009c1c346898022034400c80588bc720cc85245c997e615e22d9c3b3001d15a612d88b48abf10ac7ae4513889a17ea276c253075d13ae2138b0888ef08c480944758b1a109c37783f3156e180422985c92099106e2c68261085e08542fe83f3050e2bea208c4271f510f8600a84ea87bf008c208432f9ef20eea054c233042e177c2ee84050151052e01289f88107126c0a587b480b7016c04189e082c7068c0d080df1b91016e006804300b60cbc0b143ab81be37aa197c7b51ed217d437641d9800e0cba0ebc2ad1dd5058e04186ae8297105438240af8d8a02ba083c7f50fa211e437540af8436178a041c0af010611ec6d24083820e02bc23d8083093a016c021800d000e36040a58417100e22940d18a9d0dda07646c6414b80c6058a083c0af08f636940418107010612740d088a500c6019423a847708f6075c27484ed02960fd47ae83f9082a0f843ed83df0fb21d3485c88a70eae2ea43df41d781ea3f8420a8c9d189e1b44678410787c6075a057c083093a202408380af00860eac6648e2d181e40aa1d5c0af00860ff42b44163974e36048158c9c820f144c04140af8342020c83687f521561acc83687eb1dea0ef41f183dd01ea1c3428984151a7e3324637841b0f79020e04180430ea20eac0b1810700863964057855f093e0ff456b43ab8ea2020c02181a102c6016c0838e590652127c6c3877708f60eac68f40af9c1e2fa48158cae8107020c23d805b020e010c057806506521ddc67540af8346003438987871f2a1d72041c1071d0e020c03180650ea21a243c3805b020e010c05786ed048627cc2d94689820e3efc3f983bf07f21a22057c05b020e1bfc2ed877b0f0e1d2430d88150dda1d7410d82430e9e27ec4f9880918d634e40578cc48ebb1bb43ae8d9e8ea3016c021800d1f291d3e19486ed04863b6416380fb0fc20a92041c1a300061fd404183f900b6041c021800d1f2a1a2622f8461093e13a41fa8e8c8bcf0ff465c409b8ea23ccc04d45db8fa21fd437545b39c4e301c8158cc482e316bc0b84569981e3aac32f8e2c8abf39545f4865f1c1d106e2b6841a80b7010c006805b053f185c7b1405b80b607d60218162835f11ec4334163801a00242d3880b053e1662081c4f11d1d016e0d7845b020e037c25f81631b1236ac3fb849f0596068c22d8127020e010c6ca805b08e611e41a18787107627cc32d82430cfa086414d829515b2030c2788dc680b70024003845f0dae1fb41ee83e30e963b74625810300b607420b1c1af08b6041c06f84bf03ea36ec0d180df020e058c6b587e909360fdc3fa855d215633920b1c04302c6037c2ae81070abe11cc24f82cb0346010c22d83430a0a1e1c41d858b0ac233e44f9865b0b5e184479e82430cfa33cc20a82150c8a17641f9455f893e037c6d083f70fda15743a5868919d5058e24f82cb08b6117c3f6874b1dba20d408189f303a2196c08d824303ce19f480b821504320a6c14a832505422b4c18a848f0b06122c323858102c608b41d741f59b1a06be22d810701be12fc0d7855f0b6607d40d1847b020e3a34417906d093a1fd440f800307f23af463885692156018c75a8d450f6633322d9c1a308b6049c23d80df020e16cc6f5849b08be1fd40018dff00ca018c2b48d011946272c6fc45b3834611ec165849f08be1fb43fa874b1dba000c50f89f30486086414d814b15b1157e72f81af808600343da8415035e1664150855f0b661ddc06f88188b67157c021800d035e166414f87b5082a116c08380df097e10bc215880d020e16cc67f8f3d1a1916ce0d1882c8abf1ed420a80df020e157c1fc83f509d21d3c06f855f07f20fd43da854908b613fc28f8043001a06bc2cc82a116c613a410c8611091e105423d8107097e17bc1fc845b0bb616cc6f18de9029a15a20d7c7b5082a116c08380df097e10bc2fa842b0bce06bc40cce0b034611ec083870d10ce019469c41af834606bc10c829b062e1ed420a80df101a383406f810710322f9c23d907d09e21fbc3b18f0f194920662d780df1e7a37c2406c47b08b60b2c24f881f15a60fe42c187fb89fe0fd22f3c7b50bce10ac20a847b08b6041c06f84bf0086157c1fc83f509d213fc3a785830a3e176c6f085b3893e3f84495880d161a16cc72a474f8a6e3f8472c410788b61694083455f88f6207c1df87cd1e16157c24f907d1bd1157e83e8e8286871d3c38941698346068470b414786fe2a741b8830305d1041e021800d0012037c4158897020e00340218f69024e05a42cc82a1074e0d0c308848f08f6157c48788ad028e24b22afc0df001a010c08387fb0b32184415082170436217c2af8f191032105410c824300be042c68987cf1a85217e2af8f191b9a1f3c6fd47fb801a010c06f80091056010c3fd8107001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241415189410c1217b414f80df0ade15f44a284bd0caa0632026c045111a09c446f822f0212013c43886b0808b0424027887510e2068c0bf893f04e609dc46f88d7008a08bc0d881b3046223e406c80d70aee15bc02681b9040a07f444e8187075e05ac46483711162241407280f71ad10116084820f009e21c40d0804503aa095c0fc87c511f20a8c15280df0c2206144648d6700fa0134100889d075e03941a688b080fb035c06d807d0aee15f4458848d01d624b2022c04f0342068c02280d7040e1ee403e830f11f222c444e80e51af101160d081a31a1e042443a8045037237240b788c906ee06120bfc109009e06840d1845901b205fc12d85ef11063d74708417f87d621d4027845901b200440dc810910e206840d1831f064a083c7b383af11be232413788d7009a0c0c1008205113a241407b8dc8821323bc084826d04d624fc110888c821323bc111804f10e206840d18109111a091c4648095048a1e8438e87af02fe0c7c19283af05d603f44828303060a235c44e803103e103f617581a3059a0b3c07e80f70ca224dc44e8313128219544a285510f7d076e0ed852d17ce05aa0bfc8ef0346088c084888d048e232404a82450ae2065c02786ed10e2244c0a088b105a20bf44a186f90662190c175817f075d0b461a6821282ff23bc11182471192068c084888d012a0914489814111621e843d78571032e1bb41c8817f120a0b4448982fd12861be4198864305e60bc421bc941044e227217ec1db0a5a0e9c0b5417f922623bc1118109111a091c46480950dda06840d1837505ba25146878d2d130605040bf905a848f23bc1118109111a091c10c42d1920a068c07a80df059a0b4415582f305e219443088941113a139c34842fb83460e4c175818501ea0b543d342478446013c43881a3063e0c947b383af031603d417582d50aae241449482cd01321ec43d1824484470d941b1894511022322084c8ef034604241234221809e1fda084c6ed0ae220840278875042a042406d80d900222f9c03f807d046a06e448d88b1088624fc2b8882110e21bf421f86030b76250c36e86e10ad6061c46482210f320504489422183260bac15d8643066a23e2084c577086e115422c891b127e180c2d885bb1092250a027c265073a094c027888d051a0a1414488d70212232429b88810aae17fa084c8df11de06840d1819106c6091c3cf81091efe019c5f38221102a0cec19c894302ff076c4584109927e1bf446f81a10f3e15c47bf810911620ce4321822104460bd417e80710b6216f447c89411236250c31c878c8213237c0d0816b0a5614b44a188e10676088a027c25311de0e7413281a30212235c141828b11be24fc0bf88c9012a0d8c12287a500a2013c033806b00de22c4819891a82130e5408481850746042420f81e704a623bc13281a10346232404a8363048a1e943d080510e3a0bec6878c37019a07c45c4844505fa16ac48b84e31281107e01884e511390bee12988ef03460994464809506c609142b88197073a08a446f846916ea0bec48282ef0f16190a17dc8df04a623bc0d18265119202541b182450ae2065c5ba82fb051e23e419982f50c850bee12982108213079c12988ef073a09940d081a305f6107c687822911be05fc4648b750211107e12988ef012a05fc46442fb804e0b8c0ee41098f1604220bfc25311de0e547fa88810316251429885570aa610ec4948937083e22c2084c0f5032e068c04a8363048a0bec3d28571113a1dcc321817f05de14fc4828109126d1396017803509ca245a3c5c33b06720cb64a188e911610bee0d081a300620bec26781f106660cb43c588f912261eb414787a7859a241221dc56b073a3e3220fc43b04ca06840d1809906ca091c3d287a300a21edc43580cb083e1504035849b11be08a468a453d8de2384a29bc39503150d4e06d85330985063649b88750342068c3f087e91a56386c65d80bd017e318c00985370aae06344778881031625141a9853d1eb2091c3d3886e831b097c0dc818c8a6f068c0d08e1b002623240b785371bce006c2d98e648fd3068c12d82d911de23241358363012a14fc12487a31fb221ac7ac89450aaa1efa3f0c93707da068c7ae89290a76399412d82d9067a23bc45d88c904d634e46a78249093a1e943b990828ab33d742b681a30ab20b642a98945126e399432886530cb225045b589048bd70ca418b81a10002068c2f5816d1fea220416c8e130c0238747ba85a30b4a386c378c49b142517ae0d081a30fd21f842d186f10bd51fde22c900c8de3185c19288710012085437882e503be1f1415347e98342068c3f480270036343c1f5887a8fd3037c192831f10e206840d1862f1a1e21ec14683eb075e04b416a810e8fc306840d187e10bd718bc687887b051a116406c85eb042918be192831f10e2405431786ae8fc30c9418f88710342085414383af0de2169c221837d00560b4c43d87bf1a22077c67d8d1b0aa21294187889b120603dc46346f1850e06840d18d0f10f6116406c85eb80fe0fcc70845e58bd60ca40d081a3042a179410e831d1eba02e405b8019056e08c470845e5864a0c7c4388215050e0ebc2f585e506520c5c0d080010346185c37882d70fc20aec15c830b061a35e470e8679092a1fa405c816d03123dd425b8e128fd3068c0d083291c3a) (ReplayFast.packedGroup 6 0x426438901d075e0ae416a82a2814f07dc7e78126809f18242ff404d86e60aaa022c575098100c60188777008a013401880a7009d033623483ae814f0c9418f887105ae029a05fc0b112ea02d2027c325063e01140188871009e029e84b8895075d013e194804f11de029c1b283630319029e026830311ae013c4778269060a22740ca830712821bec175828f11f20ca418f8031011e068c122807d0ae2250c32181db066a22c2022c03104c20134022828f11f20c9418f8031011e21c405382e705ae0ebc10a826510e206840d18b4d050a0a1c46b888d127e0bd420f844703e203340288790814f23bc0268045064a0c7c0538031011e21c40d081a31c36085405f83af05d20a1423f810d07da24dc2bf853c817f06840d182eb0606235c13482490f421c740f940ab8082085a053c38b00610136018838b009a03a4482804f11de0d7401886ed11f20bb405381a10346387470980ab0c2e086470d831702121e843d782cd01ea02fa055c1a3014e068402680e91c2600c402786ed1c3a056c1528dc9062e02ac32880bf893e02fc49b40e98c3a1afa05fc08f034200040d1845b1eea12fc0b68ac3086602e2055c905009e23bc1ae804d11f20bb40d1817d059d013e1308030809b029c48280310342068c09a825917ae2f6c026891303f20d5470980ab0612013c46b40ab826a00c44388503212d013e0d081a3006209645ed82ad06160aec44e8e191af211f47a8846106621fac2678743111a03cc05580e8809b00c4438831f0652013c0ae820f05d60c2c15d830911be227446b804d04de1eb4321833b0672250c05f88b082ff0c9410c4135814e00c409a830910e208641928fea826b2414477835d011e06840d188d704d20bbc12287a10e3a1ebc0f882cd01fa04d4185817e826b03d401781a1034604d40bfcd79023a227207ec02303b9029e4828031011e21c40d081a3014e0af415c82c1212e23bc376835d01fa09143d0871d0f5e05fc46b82ef03e20b34167802f01ea194409a868f113a250407b81b4831b0634464417f806221c415e82b9212e06c410a40fd84d2099c46b81b111bd029e482804f014e1e8408440a782fe22744828045009e0ca447c82ed03461ebc1678651014e0c4c07e8941036b232432a818d863a2512053c905008a013c0d188f905da1ebc16680f502fe227419280a710e20ebc1148163040604d20bfc905008a013c19288f905da029c018808f10e2068c0ca817f212e0ebc47782650452091446f81630ae20ccc14586430dfa24fa0bfc905008a013c47c82ed009a05f63d887a3021300c404781a304c20934477404f80620d7413088ee809b0c940d180fd059a232407a80fb0312154c49b40458eee00c60268031008a0af405340458062241402680450212013c43881a302fa244c1bf835502fe0ae41d7837706f223244a281910dee063444e82f101ee06d4166418d8dee0644482891306aa068c0c6894105e6195416781b58f5a190c0a083310659063611384e701be1a440c3c617055505fe018890502fa244c1aa804d06fe011443881a111f20a9415182ed0c36197c06f88830dba05944a188b10df2064c159807d01ca10da0bec031009a04240278871064a083c1d782b902c607ec187889d009e21c419283af009a00c4084820f0572058c10288f911be068c0be84c901ae22340b288b100d6039464a417d8b1e010c1534163838206fc2c780eb800e0a9a018c04d0212013c43881a306e205e41d782d305720c1c182830311f2250444e88d701d6244c194820f053a07040df81a70b3e005400986dd01ae250c446862300623182075c04f02120dc4438804d02f20ebc18389410df60b5407588c906b2058a0bcc31f2039029e18f822f02f2029c151416b90e20a940be82a282c723240c8810906e20134022804f10e20ebc17582b9060e0c0c47c894100fa250c0b18329041e0a740e081a70b3e1b720b1c8c91226220c0a088b10a5a05aa075c3710309013608481a10346013412d8d0e80fb068419b8623056a29ea026c04d04b60422026c04d0212013c438807d119203ac4828163075e40d45ae8881126e155c4a2892906c2196417d85410e4621ba0bac5030545058e18f80eb202222c410b831f12260e6c48281a103462f6c5eb804d008a04244388041046a23e46538159056503ae0268109030a2d7417385570ab101f60268109009e21c40d081a302de05d40b18dc900fa0b541d7831f122605044588349069a0d447e782a9128638742c786110d3a38644a286c70bda177470b407d8342068c5ed8bd7009a0114084804f10e2241403e831f0652083c1d788df05d603f43d6864306660cec19c88f9128622c415d80bf8a5a1b7a03ec9050342068c6e4816317b62f5c4388913054620140a08e1d11620c641a483af05d6252c166404d821206840d18391064a0ddc1b8825706f2244c4648d0f128a05bc0a08dc91162201417e905b1c390116084825f008a223413a88d7021209c446f820f009a01f4489804f10e206840d187c5075e0d3411a88b101d60a8c0ea8d0f017e329a075c0df030a03a60a088c880fb06841c9839b061e0c24181889d11f20a8c06f81851192359c07280e9116224b42938f8c809b0424022888d04e2237c1078279127e09d446b804f10ea06c40da8233046207dc02683030622)) (q (ReplayFast.packedGroup 6 0x5bc1d68780826b038c30e81a1034612b4236847309c204441fd801b07c6316a022c261026a03f40a380ab065200c40ca8191017200940be81b1029a18045b285010b46011414941b1806202ac07e8191043a17942d185fc82fb05f40934195826a03f401080b9032306840d18190826b068c0d080ab01fa0c9418f803110e23f34010813505aa0ebc0ae8195042904d605583290062051c13081b101d2049c27f842f026907ce186867683630ab40d181a101560ca407e8e1d062e1624000816d02aa1d9c42a86ab0ebe1d0c192831f006221c410a81b1075e0c3415d8e191af205c470b8be7216a329c0ac8f010c4222da0d8c1a3034202ac07e80311f9a00840cac285016a06462178e1081fb051c0558325006221c40c88fcd03160b8c12c80fd0742164c10a87c50d9506460ca838b032106560558325006221c410e825b0b4e185c17281df03ca00247f58309054d064612d814701560ca4192831f006221c40d0837d0b4e17ec20a84430c5e4054004802b004e0ebc16981df06120c4407482a709fe184430b851b0f5606c40c88d111a363cf468a4191834206440ca8dd71c7a392423c8a0a832b242432986571215064646388ed012a222a0b1cf0702de233c32988cc828f00c42a380ab028e152c2a4816306fa06840d18e14831f02ac192831f10e214641d7416381c618742b6816305821c820b1c0e30c3a15b4192831f10e203a40b1818f06060ebc13e828b0bfd063e0e0859f0e41058e2b7820f045206420a3c0310a9615242b780ab028e058c1d1818f041e0646119804e831f051c0b180310a9202ac194812707e60ae40ca818f054e001c0219030831f15b40a3856b10e202ac1948031024e122c0b1854907e60ae40c78311040a0bac066854d0a9615bc18f81a30b1e184481580c10986075446e88c5126623d449a88891262064437c836704e201f20b1c0ab065200c4093854907e6051c0ca80cd0a8e15342b685310ad60c9418f887103460ebc1328229042a40e4245827f02c60b0414a8f8d0c0e0754060813911ba231445689331132222447f892706721be404b835e832b0c9418f8871051e063c1818b4d2071063e2b7856b031e167482c8413002a06fa0c7c56f0ad641640e040cd864a0c7c4388469075e0b4c192831f10e211a41d781fb057203342c68593054e001c0e240cd864a0c7c438818f000a03342c782972082071410781fb1fd50336438831f031e002419282a7057203320a3c031028e15240bac54b06f9051e0d181a11c2602ac1948031024e0ecc2a3854d0a9615242b781471b920534687816f044e168c14f8fad0c021984826414d87e6098405c80b70bfe085400c807f056d051e01885470a9a15242b780ab064a0c7c43881a10346037c0868a13028e0a3c08c811320fe008418583531a1e0ebc129887a828f037c0d181a101560ca470e8bdb17ae00c42a3854d0a9615bc192831f062e21c42c480c51c36126c79e8463118e24f447b87ed0fde0d9c41a8f4f0d56051c08c82c705aa196c1d782f904ca01f20a3c1a10346008400d8d0f06a6025c445410d80521b32055c03110e206840d18219021a1ddc0558fd903e6094c12f819501be051c1d7817505ce386c0a685490a8e140c0fb82a91c26085c2c9834f1f3e1bc4124414d80620864086877701563f640d181a103e6065406f825f04a621c40a383af02ea0b9c70d814d1c26140c0fb414d8d2e116c0938503014e10542138f3d1425051e0188219021a1ddc7ec81f3032a037c34b80ab0342068c16a81f903e20a8c7098e190616044c6bc81470a8e11f40a64195815606840d18d0f1b9208840b781948493152c2a3893b127a1a7448841958342068c6e4825f0d2e085c0ca8e1b048e384c24f88c70492151c25e857509f509261238697044d091e0fc90cb03ed06564388617032a3e12113c1a30342384c6e488711c36127c46384bf0daa0f4436641f3806208640868777015606840d18fd910e238740f980df100a3f3c1b883010447010440a41f38c3600c410c810d0eee02ac0d081a31fb221c40f98e1904a6097c11082ab1f9e0c0483d42218342068c071805b1c2507ce7ec8031043204343bb80ab0342068c68781a10346372430d887104a6097c0f982ab1f9e0c0417483af0dde0d2c19041f38c3e06840d1800901c635e4709847d03460684709816f118a146c246856d09aa13f420888c7093a284a0f8c6111e2906c60d08d1d1c7e392c6ec8147036236120edc34f217905ae313862111f5051e28d8563091902ae43880ab04ae093c0848179075d042615c82d302d502ae43880ab0212001c00680df0cbe407443e81db0c220b042cf837f028e191c334859883b7038c0d181d5203a220c85a80e3091e23144568141121d042605588710346076c0fb82a3055240741b8858f0c22220c10b80c1045204241d787fd060a40b406b848f03aa23d446288d3121e24cc444889906560d6437c84ce83b721c415c821704be01020eac1d515e2362a0eac48108f639b2055c8710c3606d47e782ab05720dc405541b58c3621c432f901d102a08a40da82b905822c141bc83ae836b001c30d8871054a0dc41d78303008607120d8c47d0ffd065644382aa831b0b54185810e821b1ddc08640a783ee3f3c053817d89fe04d628e83f2821b0864018854d16b9) (ReplayFast.packedGroup 6 0xb040d3416b800213a40d185290a4a0fd40b9413581ae05ac09a4173811a051a09ad01d0da61b7206bc13501ae21c483440d782e6035c00084e9034606342af8146831b04d40b980d70ade0004274861d01c611c40fc854f0aa206341ca83711306013a09ac17301ae000443881a3063e0c941d78469026a051c00084e90e7a023209ac173064a21c418f83af08d201e41148135042a0a047da418d88e212c425782e882e721c40b5831f064a06320b5c2190b3e0b04308887102d605cc154901d000e0ebc11481c682e705ac438831f041e0ebc13e80fc82d70c941b8837e81af21c406b8229045e0ebc12f817e81af05e4438816b01ae3ed410a8281207905ae4388469075e0c947f840d7800213a443881a300f204d40a3861d01c611c4046816309aa161c06b84551f1a1e7420740d7826a058c7c681a301ad058e00084e90346051c04680e30c3a3e2c29380d79eae035c65e81731cf9035e0d18e6119621b1c06b41479cba13c47334135800213a443881a307ea428410b8215064a0ebc13f82810322104c2958583011a02ac2788e7d197a21fc8118479115216f446e40ab834639ac73890251965023630e80e308dd01e600084e910e2068c74084f11cda398c022c61d01c61d42018c5830e81000643881a3006202ac18f83250652051c022807902c6023485a818f000204d41d78229032641140ca8cb91cf60ff4470828d02d5065602280ab064a0c7c4388135031b0ebc114818c832701140558325063e21c409a83af04520ca401880c1031b40e407e4135808a051c0558329063e00c415c81350a3e030443e84ff0b3e08cc82380e8826b011415c803101560ca40a38079031e000418f808d216a058c0d19045032a04d4074820f060603f40c68e7a826b0ae417581a3032a187409a80e9043a0c0c18382d51f9a01f455f85e71cf501f649088ab11e6239c49188d1123e230437c819306ce09a403e4195834613fc28d83ff197239ec1fe81d51231063e02280cd0155035e45c892100e22392000c0ab063e000406b80310652051c03c81630c3e030404690b5031e0ff4490418f83461b1c0b9c3fd115605646c94001808a00c40558329028e01e40b1831f0c3e0304822808d216a0c9418b88710002068c2c48b5316ae32f465b81710d8e215442588b90ece20740aa818d0436083c11485c511e20ebc1b1826d05d60ae447e83350e061e8c122808f012a05cc449418d806202ac194814700f2058c81f88e0811b00c40558329028e01e40b18045063e08c400a90c10119035e02280ab063e0c9443880d7075e08a40c740d781ae02ac18f803100ce42d40d180450652051c03c81630c3e030482282b9060e03a427f851b1372363a06bc0ab063e00c403390b503460114194814700f2058c30f80c1208a0c5c06b8d8f090205647888623117105ae46d88851155058e28e83f10a01035e055831f0062019c85a8079008a22dc06b8233042a238c830806b1121035e45b81a302b2363a03cc045028e02ac1948325063e00c443881a302fa058c1d782b901d20b4c1818079041e07042ce8e73008a02ac192831f10e2058c1d780310652051c0be82b901d20c0c03c820f037e005416981a3196a02ac18f8031008a0c944388163075e0ca40a3817d057203a41818079041e06fc00a90b5002603f418282d505a6068c06b8de51b223fcc63040d781560c7c0188045064a21c40b183af0652051c0be82b901d20c0c03c820f037e005485a801301fa030418382d3062e035c0b588b9204601c42618455124105ae0d186c702d617046c983bf13363c3a06bc8d911c6188c472407981560c9418f887102c60ebc0188329028e05f402282b901d20c0c0c6821d00f207142c6860080f302ac18f803106520114192887102c60ebc15c814702fa03a410a823310fa08c410d82d51f9a0c1c169861d0002068c0028013037a02e432380d710f634a46938c8519d2120403c416382c601120c8c0150f35063602280ab064a0c7c43880310652051c0be8135075e058e1148518826b0ae416b80e881fb0b042cf81c0808b00c40558329028e04d40be80e30c3a0c94022818b01fa06840d18d0f1c3a0c7c18b8871032208740b1819504a60ebc16a82a7031a0c24185801b0226316c2568e1107e640242e68ca701ae21da0cac5eb0bfd058e0d181a11c3637240b788cf032a0b1c174830702c5065615388bd0cb21954463848911990646071861d10e2068400081a30b12168c0b48dc902de05543b388550d5a1b947d6860105020ebc16b81f3054d05a60718194826b02ac1928147008a062c07e81a10346343c1948e1d062e00c420a814d0322372409a84271c36284c0b48495096e3c94709416981fa06840d181911b9200c40558317028e0ca470e80451a1e0c940c5814d026a386c06282ad05ce0ecc14f85a30c2e0c7c43885890cf6044c33c86e50bee0c2c33e863b0d5a08541d78e19109608b43ea81690d8e18a20cacfaf096e0b9c062907f027b04f40894191806202ac18b8329028e03f4022814d07e20c940c581a10346343c0b788c11c3a162400081550ece21543558515082a3b6c35683650ec21cc405084411dc62f6c5eb842714260f2c3c084a309323e420a6c1a10346384209ac41510e2068400081a3084e10845098f3d1c2613cc2c381351b92))) (q (q (ReplayFast.packedGroup 6 0x267208fc05b0012001c13280e317c1029e14d83b30b0a15ec82c821b07f215cc0cc839f07520e5c0ce80a7041a09c4029820f023e006c0c885b3002209042eb85d1056617ec2cc86b70509047e18b819f0332047c00280110162278c1a989e3074a0e7c1d4839716e22ee45cb8b4f02de056414c4355890209ca1a9c19f033a0a0c18c83dd1dfa20fc02e400180023d921a8c0010d3106be00081ae8137000404d434d80021aca1a1c00106850d2e000886286930004241433b8002141219cc001115d0cde00089ee866b0004775433180022faa196c0012155033e00080ce8657000438a43218002205a18ec0010e150c66000870685fb000477b42fb80023caa17cc00110490bde0008efe85eb000440842f380023b82178c0010b150bb60008f4480070004001405f8002017a168c0011dc90a66000829885670e941d485a504122732138c5850af64164053820d07f2067c0ce82b300ba00041ee827085670e941d48208841b16142bd9059073e0ea4053829b07663b7c00882410ba2175c00e8a2507e2014c1078f6b0b260a740f240a785360ecc2c2857b20b2086c1fc839f075208341f880810482175c2ec8b4105a20acc2b980a70c3a05f2159c19f033221e40af826d07761f2c39682b285a32f8c4c78bf10002086c77642b396c2214c5c341d7833e06644fb40a786521bb47b4861b013f17cc35e4081853608341f883b30b0a15ec82c821b07f2020400781d700560094014800107520e94103898f09d2029c1598b7117720bbc0b7831714823bdc10c8f610486027c01980351ed90ace000819f0332067452087071dfa27ec0d58b73177600d401b816f12a1029e000898f09d215cc59b8b2f166a0bbc18b80a683af08e40eb40a79dd60ab405341d785a200044c7821b03ae0acc0008eec85671dc45ee41d78002263c10d8b3703ae15cc053820f05650b4616882ed16710b464c782ed05a10bbe000876a85db096c15942d197d20b3e1f18282856716141d48219043b013c10e85a30c1217f214dc5850af62edc205420d80a6083c2c2857b20b2086c14d823916820fe47ae842700a60e942c283a90c12083415985a70bf60ca42b9839704461bca166c32900a50ad61948b4685373d7410d842f05350ace1368be3131a2fc214dc3f916c22d045c3800110350a5e1d9829e852b00043a442918be21aea142c66d0de509a60cf819904d10a0e0008a4084f30ecc773427580021c4a139c0011e3909c64c78a4084db2d041f18c0084d3294c134897f013a25c2134c19f03321c3a133c4e9062e014a132c19f033a215a12cc617054d0936141820a8493184456e41a183f60ae40d081c50b1a163c0f18009054d091600482aa847b0b042cf80c2809b1874071836d0099089e0d88138844b3e2c20942238b561432110c6931f66137c23641f3805609540f0828b2075058e36e887d02c61b820dec5fb08621bca0dac30b01d106c626d84e108d9068e26c86a48343001400389b503c5065626a85250b0d064e01081148323006c087418f82063a120c6c59d038505ce1148203038505ae30882c10995058e243875c829b0c0440a82910dd9042e36c909f0d7a152c28d84fc81d711f460187cf1e0203cc316826f067608947bd837a8157042c007407d8c220aa203cc06510b5011612f84ec800301f4022800109d20ca430d86c310e201e405582a506ea085c8398218815701143768079008a000427483290c361b0c4388379044501e603c8045000213a4194861b0d861bb42fb8f5d029a06d415c8fce80f3096c03c407d808a186c00084e90652076c36040798dda01160008871034201e402280ab0212058c07481f9064a05ac075807c82d7169c02241638342000403c80ab0212187427480e308e23e9402282e505c60b74169808d09aa21c4075837d026a153c1d7831f047a084a09ac5a70269042671a84f11c5502ae02285a70155035e427849d1c4d02ae06b810902c6011406688710de6185c17280ab054d058e022800109d242841fa816304b617ec10a85d10c11058e1278135a02a17ea084c00109d2157a06bc0d70012011414d86ae81d7096c02240d79fb20112066c3251fdd02ae37985ab04b601f60ef87c50429011603c800109d221c40d081a31c3a13c470880451c2501e606b82b9026a01e43088abf06220c1c07582c280f304d406b80ab05720004274807900fa03340b18303037e0704003858f042e40042df810882c7033406b80ab00fa01e409a82b9000203a410b90010213123c0b140cd81ae02ac03e800109d2068c06683f5028e187407185be819b08cc11890590892103a055c0cd021101f60b5813501ae0ae4175839b000213a40d18079015608c40b9861d01c611c40fb80e91f160bdc7d28165041e0c0c1b783f500fa39841fe8cb082e701e4055813501ae0ae400084e90346051c1fa85830eea058e0d181d5126622b447a862312620c4c44c80e51b2613c46c540ab82d604d400084e90346058c7ae83f50b060854203852b011a418405584f1197a26e46c9416b826a035c15c800109d2068c119859d208a0704291840503f605ca09ac0d705720e6c09a86dd0dbe08cc2ce816b03f6070209ac0d705720e6c30881350dc205ac4b982d301d504d630882b9034d035e43880d7026a0c7c19283af08d205ac37086df0c22) (ReplayFast.packedGroup 6 0x82c0488081013a048c1f18bdc8247067c0cd895b01021e741f18440813b02040cf819903360674019899f134e04fc091879d088204fc21d809d012a2d240ac8b6c82472f7421d809d212502460178081070e0e940cd83a9033a06940f682070122263c0888033133e05144d84111931e067c0cd895b028a25e2048c1ed04ea024204ec0df0332067424c409181be16042b98199033a1dec3c381d1039e0b1c1218215043606a415680c501d2281a040c0df070e06640ce809101020d5c0148111092a027409189e317062dcc85387f507f60fdc27482cd1725048e04080290762024406f8353001d0276048808f13c606740cc80df010200a4088849506ae02745d183fb09d213c4029832917690276048808f13c606640ce80df010200a408782c7022212541ab8387074a0e7c1d48397013a2c045aa827507f61e1c76c84f104861bb45b4409d813a06640ce80df0052043c088829b06ae15cc0cf819b0af602f40ac8959129e258c18c8123024a0f34392872b12ca00ec0398075087209bc1fc83f309fa014c4b487bf051e14244b58367066607a2040c09101022d645cf8387010205645f4806301be067c0cc819d056a2de4010847f021e090c163840a856b02740178581033e066c2c280bd07ce258a048c09d005e0244134828580ce16042c2838284d3067c0cd808703af029c34d412180ca0ee2048c19d0332037c014811100ce0ec40078091079a075c08782c7092a0d5c0cf819b0f3a02741c383a5073e0ea41cb812116da2e741348065088d04860908be116e211ec22f806506dd0486142812108f601945f787b306310a161de87d10f9a3c2c22f8bef050a2e0a04ec081056a02744018011092a2cec599835706ca2cfa15ac081056a2cec0408b5906c602041948c0901be06740cc8191062e16042b9801b0536044425c861d180e12541638b9f074211bc23983bd0f921f2c7df88350ec60bc432e86a31e1d0e8603184e907a10d8e2c0857301be006c14d819d0332044425c861d076a0e941cf857b0752014c0fb83630a0216cc10c82170026090405382c507e6166c2fa859886c716042b980df00360a6c0ce8199022212e427c8bfc856b037c2b983a503320e7c2bd83a9033a0ec41ab8029022212541b1835313c60ad400983a100a6085c27f821904823f3c79c82c4874315cc2bd832909fe0e8414183f907ea302a1d0c3a1077313c41fd43a1976a0d9623d9076856b2cfc1fd84e909e20ad402943538332067406f802902220d5c0cf85850af6075c23f83cd012226cc1a9820f081a0e821b1c0df00520d9204ec0df033e066c043869b0472106400781b900522cea040c09d0332067404082c7022612542464269833e066c5a5879d172d02760cc819d01be0204163810f0042122c2c08573140e00140c88b2f070e2dcc089849507921f4c77e80e9055a067c0cd83630f3a1a6c2188b70810310fc1c3808117de11245b98065065a0d7c3ee87d1092a0f1c149841517da11cc1dc408181be06640ce809d092a04440108b8701020a143ee83c7082a019401783c10b0216141f3841f04d10d862398292850b0194853409d810210d40f683c90fba0a140cf819b091a2dc43ce89e3214d020604083c1091610fc04e80df070e06640ce8361165e2ce424cc02114460a121b0c3b501be0e1c0cc819d0036044424a836100220d8c2248b7286c70a144f1835e86c306740cc80df0036044424a83871dce0d8c5b9409d81be16042b98199033a12e41b08b3e8103037c0cc819d091a1254401811100362ccc1c38b3900ca0204596827502b21e1c8648ed90132090c04e408181be067c0cd808701021a6a246c3c9065a1f721dcc3f307f20ee2142c0df033206740108285058e043a21fc3c10916116c21f819d0332037c2c083c10ae6122c22d84b90222008450382c7070e0f243ec87dd1e1620e4799848d0c360ca4376880104863b645fa448b833205a406f848b0fba0a6c0108499065a2e0a24cc199033a0b9c089849501be185c155832909161f6478587dd053600842464431843610c2246c3f7065a2e4a245c19905ce067454981128913105466a44878c1e11b2051c0a30d0a01ca21dc43b039d120e0cf819b0022021a224c19f0332098423f444783da0dca220cb9f02b22d6221fcc01184a126c60d443b84ea1e1a21bc9ed00da25f2218c1ed0351107e121840b84ea1442142c021033e066423f82850165101e77182ec875b16042c283c107590fee1b7846287a33c3c3b182fc875b0f9c4bb43a1833e066c4bd8a21131201ac5574391862e05c21bdc1ed0cfd0dde1d2819f0752067400d8a2886eb07b40e74373977a0c721b7c0030fe90d9e0cf819b017a05644af43658762003a1b1c19f033a015402b81e707ba10d21b0c01b02210d7e001878e86b3000c39c43538ae615ec27e8052853706640ce829a813b067c0cc819b12ba02744ac42b3967a04745d0429b85ce043a138c5730af60e5c1388052850b090c5ff4271848e13f2132c3c700061f72106c3b10b4a3da208fc19f03362f02053c3f90b0a15ec82c80a701be086c08f820d07520e94103805b033606740718b3f17c22e8c5f78bc3023a07b44fd8f6d133e1dec09f84c6841b016c10d819f0332066c0ce887901c62cfc5f08ba317062f0c08e832d00ca05bc3e88335218e)) (q (ReplayFast.packedGroup 6 0x41e408f43878452415408b438386d2071c0e2830302f50e061b7845e86ef089c2708737036905c62d782f70efa05c21b3c32904df0aa413782aa86cb2f9c4c585ef17550d8e30a846f08da13cc255811e86af0ff449c426f86020864137821686470c8c0e741238466048c10b8215038e40c413e829a85d317f417483ce86a7045417f8678867b3cec7df832f865e0f1a199c5af18ed00a625a8028822304442384323813200ea014c58f08e200a4088403187da00c4046431b9fea05a2151c2a30286085a145c28b06270c0c08b41db83b61b72174c3790de50b360318c9885930da40bd4037806e092215ac52308a2047a03fc45500fd0ace27383130d210a6e19f836b022d0a166ed8de70936377a138c271122a209a138c9151b6109be1b8804084db16b419e844b0a92047a134c159040d01de03b859884cf15342a983ec840308ec2d941ff83fe080408b416b88da1de42384037806e05aa123c0370f79011601b8044832b00dc0ca4031806e00c2122c0370ead053601b814c821b00dc086423b806e197a105c0370cc907be01b85cc83d300dc366419f806e0c8a0aec03702b9067601b823a833700dc1c74199806e425a0c6c0371fd5061e01b903882f700dc5a64155806e13220a9c0372095010601b8040828b00dc37a4143806e1f1208fc0370b0d045e01b83ae822300dc2c683db0a92112c23687590c9d0396173818680ff01fc85640d9877e02ce77a82f4814f036439f8fb880db000c4344053880e1f6a01bcc0f00a6029c2048037136602cc5b08b8700da05645d340a780a600dc05983f905060c743a580a7174e044408e80e502de045a072c3dd0222067c0cc819d0202254424a8035063603947b64117981e26cc5c340a780a60fe40598c0f014e16142bd8413028600dc4d9827308e60c743a5869b000e04445998b2f06aa11ec0b7806d168a2cfc073860f0202125423640f98e8a03b201bc0b300a60fe414182fd0ec6014c1fc826d04e611cc01b8a5b183500de2c2858107ca03e46078053014e044401b85730526130430a846f09d20fc44db8b871ff601e207cc19f033a001c00480568167263c6078053014e018c03282c902861a6c0598b2f1eba0eb459140b3981e0b2402980a7085e02ca045c317055a07da040c5af05e101b608882fb0eca0202029c06d00a604441fa83f30f2613a427c841501162e0c02d861b0652045c37682ab16f2090c12d82c7093a26f45b9408b8222021e1778a4500bd014e036805300c60bf43b1879300c604445d08b7f02b202060b7814f04ce081a029c06d0f26014c5bf811100da0bbc27482cc80a70c5c4eb8053131e0c6477e819f033602045ad808b0436120c0f74081833e066c3ce8b5a80db15cc0cf8199033615ec043806d010214040298b5b023e022c1348143041e001405885730af614040888b7f00ca05bc105831d0c3a11c43a5849505660402040c08100da04441fa84e9010e0bbc8388b48810301b408883f509d2051430e80e3010e067c0cd808b0f3a09a40a182ef031a086c4c78335055a0aa4107817b170d01b6031808703d215cc2bd8501048a02040cf819910f201b460b80f91816023412384730672304a07cc1110332067427883fb14fe03e44dd406d8222067c0ce83fd182e304c17e8763048e302c27883fb02a6055403680f912ad091e18c8743006e16041d2857b072e038c30e8471011a11cc5d084931e02166c1568599054e19cc174424582222dfc0b7829902b22e82105cc0b02220a5460b41e9a0e2044403389e3010e0fd427482ef03d1082624f83fa83d30f445b641d787c643220c6cb71166e26cc1d68bdc810f15cc2bd831700a6075c28081f7076a00dc1cb83f31fb2091c2138217074a067c0cd839f053e06ec162818d028607a4043420782de42dc17e41e984da0a120ebc0530ae615ec27f41a9893a0fea0c6c39f07522aaa0a2c5730af61fea0a1c01103ae120a059c19f033202cc002869a82833c6417c412580c2000a08bc5a50c360ec43768117102a134c1948581074a3da43808141028604941c086350d29050e01b83a5072e09c417482450821050601b85810ae60e5c1e68ab7048e12f2092c6ef0d79045e38083b1006e15cc1d2857b072e186c194881500a61694106812505d211d437784fd0d7a11742ea8116824b0ca4029861b0ae615ec04882ab09fa0024275412384660632088c03713fd03961d2819f075206741058209003e004c02b40818016020204ec61b06520aaa048c32903f102060cf819912a900de04083dd070e0ddc5a08081070e0244072809d006d039604083a9070e0e940178123040e05140488bd91736049401980e5022219fa092c081028a0e1c2b981990af606744d38143028226c44d7832909fe02761ab809c82470e1c048802f0102067c0cd879d16aa3fe40928144813b0f8c5f44091805e020406f8199033a02441ab8029021e0b1c01b8125028a048c019809d134d05160cf819b033a256c019899e824b0e1c1d283a90415048e0488357006e06640ce80df0052043c163802f070e0e940cf83a9013a082c4b6409d827e0dca01bc0810ae6067c0cc819b0af6067401a8037129e25440a1814112ae24944a940918102067c0cd819d0122027401a8037129e048c5ee879d0881048e1f18080813b0ea41c383a5005e) (ReplayFast.packedGroup 6 0x3322078c0f501e1089616380950c3e010c2c782a7055a11e42e78c3103d60aac19f81a50b1a089433c825599be0b2c078c0f11939089630f830d058907ae021858f0b1a125424e849b194a337c00d8352822310bc0884129822e01147be40f188f20ac440f84b120ee204c0f581ed087a1fac3a180f301e2145c26881290d9e1d52111c49b05e21fcc1fb41f385ca063414f800b0d5d07867d28224837b163408b81f304aa078414581bc831b096c021858f05ca088c12c82ab06120c940c64225a0a20f6a0a5c49b10d1021e032814b08e609cc1fc83f307ea105427480868297010c2c7846f08da13a424a82ef06760c5c4e140e781ce16c42c6814b191a019413a82fe81cf16340a58c8d194a039c197822519a10cbe2c6814b191a010c0738367052a3382112c0430b1e0bbc27483f52142089217fc7870ef603fc0f4801f005630c43438cb482a3010c2c7826e8223163413082150b9617f2080c4c7194903fe2c8858f0b1a336c5e58cac814b32d41ef8c8c814704bc3904095812a269204bc2c717a206b204ac4e509a6010c2c68111012e1f8c0a5801f0e6a25840a984c9138210540ac8319063a1cac39880a3012a017c4e8802905fd025e08884e509a61f443ee80430b22163c04b89611fce006426489c102b20bec18c87650e56029420a83cb092a039c1cb84e907ea11c41fc884d1389039e021858f062e09ba052cf5d07e613a41fc815100ea05b44ca40978912270426987d10fba0cbc1ee811109ca010c2738319063a1cac3988edd012e0f2c24a80e713a2006c25084c902b2028c04a8ed9014a0b1c79440e7863a1cc417d874d03ce05bc02f80a1039602ec07f811b00b9025e27283190e560bec3b2874d0222134c3e88043082a0f0c7ae83f309d20fe41df8097099212844e8816f040e039c080409782b2025a244c11109ca010c2c889cf1dbe270400884c905f60c640ac87650e56122420a8f5d07e613a41fc809782a2025c03a448989ca04442c88043139e270418e873106321cac76f801109920564051809500be131c4e840958486025410c83170531044626987d1099613ec4e78489138a044427087e282230f7c088896089130f7c4b084e509a61f443ee84d50086163c1f182cf077a0fe423983f3091211b227dc4cb13921394276c319063a3bf476e868689d71dec3c3868689cf13944e480430b1e133e18c831d1dfa3b7426744e589a61f443ee80430b221634032806312c213240a58fe70fc6132c1f184e387763de441444e187c6274c1de44db802216ca26ac7e30223270401584d30b1a044417fc7a91389044602180290222274424a82fe89a7272478c8f3309a6273c26a8687099513561968961008616447f3834d0991134e19683df12c1133e0d68bf703a1132e63f859b18f913264c38cda898f009c17184c08443038c30e846d01d21924183866b04411306021858f0b1a032606482a6872b008405c434f869e1764861428986060c2407440b7872a0a2203fc60520e210bc3bb82611f9a085403f80b683ff07fc5c444bd8426050c1544241842a405c2e58287117e16d4120442d885a047a17fc16f00ca047417f44b980ca131a144c289017d12c66018831147912be187908a89470a6c10b449980c20bea249c59d0835122e00481e88907095c08b436d86da02c223ac4f3023d117e323864d09be2daa064c0c9055509fe290900084f709ec13f879a84db146c83c826c87070aa41c18258840f0194103410b82160d1a09ec13d01d10ad621382b488bb18547a14387845e0e1a1bbc61d06ed02ae01280aa81af03d406b409388fa024a136c02b04d907ce2d381f2807f0ecc01f412f803604ba091c59d024501de00680768403066c1004135849e04d20b9c01302e5116600985e085930c0c164441f8866107a1f3c34507cd00a607080288897147c3a940e581be039216cc38b05b111260308836888f1dec2f144418cf2154433b413d803600841498ff5027910fe2a785510c010d4623d8350850b0a1421f8e59093a39ba21fc49f094a39420c5c54d06da062a205c01901710dae1b5804087a3016c69e4379989e102c6c0434787a22054306859b0db219141868347045a045c19386bd04320de402044358b5212cc1e943af8a8e13042ba8500812302440a6845c857f0aec15f811684073efc3f9872e83b313c44c0907c815f0ebc05780939e9a1f3a01fc0150126076401f88c2833b045c0ce8203037d05562ce83a702aa2f9a218c261042a01fc05a441f804a2c221f5c56f07d5106600c80d1017d0e963e88f190f923b740e881ad058e0e92208c02b0b5a0782206c3b50ed1102e0f68d8c87e30fc46ba847b1c090fc623c84811add0fae21585f887cf1ad443e428d88b20a3430443e581c2009c30e82e3079b0f3415343d18c1a166c4b743cf800a15242a680b8879b03240fc43c789ea00c21dcc24916d608f2088c58f0221032606481e521120a6a1d7c47d05623d4215ac5a507a60ad41f943ad88460fca097c0e1095a04bc08a43a981be185c08a89eb0cf10e961568a9885ff0c743a5810085b70bfc37341fb8b5607ec16d81de81b70fac06d84550bbd00de0718036847f16745d58409047e230c21783eb0bbd09a6030826883430b4c0d0439f857201021cbc06307a10d9e30d8366871f0f6c22585490a36)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec04885a50052397c6fb832d087a1f4424a827680f7024403d427781c6187413b437782de0a621a1c32d05f1017e19d884300bd0b9e1f683c30525048e0098122849b071412681c685cb02cc1de427782d609da152c2dd05a609ee2348117057a0c7c0fb42778526142c1e9425d8466085212bc72b063102de13e80b6847f0e7413d41b58c2e0e0a025c277009502a62c780a8808f15ac02341a580860fba080c2570201067e0718376832b16ac172410d8b62008a01fc03f047d03fe021871080df069403740af88fa02ba055c2e7075101ee30e80e3076a16b401580ff0219011e28f8195011900962d283b1015610cc20f8261004a17f405a821508ae011c03d90ac82173f9c6244039823a00e2037c09f06ce01bc4ed40eb93d202e2037c3670086003422d820d013e1a5c6d280df1bee3da4376824306863abc1d58e87093a01bc0758eac80df1bb4128825d102a0ca430d819f02160afc0da82a50cd201ba1efccc91fce31ba075c2b108fa28f43f587f30e863bf43ea844701d50f6600189f0835b12242bc4141828206b2106c36701c60d9c04f820c8757010c1ec420d841a34fc021800d01be3e541d5846f1d5d0eae02d8df4841b34fc021800d00ca0c743a583ab02de08347ca8e85143e3a321d5c043041a0eaa1a1c34307bd13061f1800306be1f4424a8b170d4d12f618b84e905dd12d637786130fe212ce35e851f0dc512c611581168953034c3cd44a5808a084a251c3291f9d074e03281d2894341bc18c443183da2efa03fc07f004210c2246c061035d10c6217843120e1122e7bc826488cb07a4688446385e21fcc79d849b0a8508761f1833c813f027c10e809106ce06f42328d49104611bc23185a31d8508762e9821c89130f7410d883f0d11020e23d8082869f0cb40a5409f8c36118c19488150dda3f7c1a7809e88eb322c1fe8d4a864707b441483e3064511c60318065191911be252843c88db000c08344618cde0a921b7c36f08c111960de8464843b16d4299842f0c0a1ddc130821c88cb118c2d282411d21118e04386ea88a3006c26d443d85960cea020c21700820862133c0a304ce07da203c4071051063680a818c8547095c08082a2886b009c17186ae885b09d404043cb88c63c2c17b41bd80b60d9a086c3cb0b320b74169802b04b6401c08681bc884f0ac419a43ef8a661e543888116871f12cc30a83ed052605ac5b2838f086a2d0c2b7801f07dd106e10f8334880b17243444169896e05a20a6c14d01390fae24d83fa87bf1e1c4f943db8c3616641f583de812f0be478c81ed012e0f6a200ca95042505363b6861b02990fae021814d8652053415443df813a010c7b443db83da21021eac61117f50e26087903502290b9630b82e501910e1615f807c86d7127c165894d0f0a2c6a133c2250431028e0ae8325014507361f181cc82d30fb414982e702d20e1413341fd83fa00741c4836b03b90f3611988148053038c30e8028879718741e643c38e7a2d9207fc61501fd0446088841a83170fd485084f682ef062c10b405782ee015a1a2c8bf0bf504de0d8813684cf099c5b24161868a05821dfc4230859062626e818886c70fcc1fa8421065d062626b8292809b01340c4417b8c3a05ea1b0c02507a9062e0c58f5c86b71874071826e85ff0c7c022417b81c605ec1374289823e160c1b1417b85120c7c192817b030d06d6861821882731cdc0da8138858b05646d242b5908a0bd207fc5ab0c8212cc07f846c83d3109c0f48f5c85670aac19f82a683d307a421383f30a3a0ad415985a509fe152c1f541e98b4a109c1f981e9003e100417f82c486a7008c14b42ff8ada151c1f783d2858b109c1f9851d056a0acc27f42b5858a109c2d28b431eba13d423282b4858b0acc21385a505fe15bc1a98435058a0fca1a9c42708a20fca17fc2ff158d0cbe27a847485ff13d427982fe85d3101417442ff823e12a414942e98802047a162c45305d10ace2458366851702cc1dd426d89020362131cdf308f237b212cc2b309b20452037c60d0db6191a035c06b12ce01bc515406b80d601c44c940e5818a039415c8255864a045a127d0710c0a10bc28e8395030613fa120c0e3041500a601484b50f861b441cc816a844b094412e8041094507ae13389e883470194642418d8b1a17ec2fe85550de505464478114821b010c2c7831f09790406127831f022d03fe015826c8047008c07f40f185ea0be477e8f33035a0744073c2ad058e03a2011c02319920434073408786520542011c0f119be021c0118100814b0ef424a83608047021c0e4858d1986129401184c1058e029400182d105f620f420a874d0cba1b942b38c8d04c61802052c0650149008e00e8023186232341f1848c81e3063404340a3863e3df408b4087814632d46648cdb034a03c40d183c70222010c105858d191a021c652831b0e221bcc13a87871db2090c12085fa834702546688479214e176a078c06502223232051ccb519b6010c163858f054e0ab404a861f0b1a330c07881a3052611cc1ad85cf0cf230c466f82cb014632920d1ccc3092a068c2408c9c8347068c0328c8d022233220d1c27305a20fe420a83f3199103c66618043058e163c15382ad0556025430f858d19a211e42e78c3103d608940d18255088203c465287ab13be0fe419484ff07ea) (ReplayFast.packedGroup 6 0xd0a040c0ad024a020404f8e1e824b169428280808213169428240cda14e1fd41e24081819a02b4084838d03d238947148e2308f21d6c0404109815a07a4712812519510406263832081af006c2d940cd9c6238d4064c479099102b600e80c281430c9c25a409d803a021e0148488804f07cc043401d83e6021c00e8e3703e61c0400e80271a3610d467d849f00b634741fb87ed0fea3b8c04e8851069a30dc64184031a250276013801d00bf11946894027803a009c02f84351bae1c0403284a71c99017e71381e91c65009e22d8027003a017c21a8dcc80bf007401380650e0204241044027869e00740f4805b0e0238a402f80271b95017e0f480d7024100ae248831c803b07cc015805f0039021e380805f80be1c042d383e50c3a038c014825b013a0ebc0438292813b00a41f6843f0995021e0b58086811300c425e835a810f146c0ba850080bf169c0bd805f0b8500ae048801d80560074751402b8112007401584351a0100ae015808900b600740438d45079e30ec4178cec810f00ac044801d037a351c11184f10c7a06a47c981d280570074044808700b634bc68085ad00560b8c0f180c903ce18446a182030d0233b2043c08900b6007469785ad005606546a2849f010e351c12d85690d5e1c240f382dd03c20fdc09a87eb015a045a044c1f3013a022400e81bd014210d46fe40a19d7a0f0407a849d097e0b640938624813b022400e8701013a07cc21a8dfd0b4e016c0f9825b1d1a2d7c01582dd03c20a541ec8135062e0e1475c409d8e0207cc75e40898ca2007404483c10e0210d425f82d08113016c00e825b086a02246f584350e02096c2d3865100b600ac2088b5f03c21c240f382dd026a045c18f8213070a086c0d58f1907e21372044c065093e0274044833a813b0284104809d020502b677e81ab063e02b2050c49f058e0cea01ac47b1b29007600e803503d202846984035803a00d4050c70103e6169c066825b2026251c0ff821b00be077c0f381ab0ef6087463a405f84b608644a380cd05a60a7408b818d09f500d60f485a7019a096c21a9013128e08640ff8ded04360c5c634806502de0bbc25c82fd09d21dec7b08f5d07ea06ac20a83f9014200d4141401d837a017c00e8101029610d40f98d0a829704040a581cd086a139461a414b8b4e0ecc21a8d0907aa1a0c2314101820207cc6ab4101893a156c0808d58803b017c0a58435059207cc00e834f028631620a5c05f00ca01b2080d0130436096c10c85a700a6052c2d78f19012a06ac27d81e7053a077a02fc1bd03d2017c69d81e90b4e033412d843503e6404c4a38cff1a72086c24f84f107ee08243f580631dfa321c0d5853303ce19c408b405f837a017c0f484351bdd017e0f981e900be054c7504027804e0b8c0804143865a138a080c0cd03ca164c13782a7020208540a181dc83cb0b8c01381e503c60e2425782a282a7132423d8d9e80bf127c03283fb070213c423d8da10b5a00ac02f841502a50406171802701be0404185838885a3126c12d82d900ca0fac16884f1082a37fc512816f08861c6452a450998fa0f5463f450587620f6a27fc609144913f671a85af1c5d01b624e806c86670ccc63d4125824a041a20dc0610835138e1f187dd0fa2138a27dc3b31ed513de004820a89eb0f8c63944e780c6322a272c01d0593096c80986af0ad20b2410c44e180b63a5226ec7f50fa21dba26dc3650b360e321ecc06507b1122e02d8d30815f13a405742cf87c6122c16744d981a2004402a44d788f641f20afc3e318dd021e30d808702bd132619685388807007426d43bf8726135a133c03109ea13cc1df84c904cd0eb620183ac89870ed40708eee889f113c26144d787460b5405c434985e211e4318834889ab000c0a544d387c613461768ee307922c6417244cb811a40a41f640a587c602921e7c01d032902e615f8a98809b00141e7804d0171129e27881a8891312240618e1f1c1e027c71485af1c46129c7108d7b0f6a11ec21785db065a3442253c35b00620c5c192831f09d213d409482e91af6132425383971951132630e84c8818738b40618e148993166c24282bb0d1a192a061c0c309110e3625383a68187027c72380c307660e3426486a10b360d9471b8cad1c8a115e278806307d50e360618e37071a390c196810685f7018c17d40c388ae132c2d7835b00620c9418f84f51c82166c09482e905761a3424280c288af027c22b8e468997027c723445789920d6c0188317089613a422b8bab17ce102411c871685d30ba41b144c98b5e3902263c50701b112267168e15091211ac1c6cd17071a3602253cbab08122f9c233823908961c5a067c4f1019d014e17887f3093a129c02943ab85ae0eaa244ce371c2a11ac68b860509d2038c1d982f10ece01fc1ad8fe7062e36047878cac87430c5c1d04457995a0e5c6c0444780c605641ad803105fa0c5c2748674877f0efc17483f288670f8c219443d85ae0aec0744433867a0bc2052c31906be3bd4052441f8b5e3ac21ecc47907b10fbe1a68cce87a714742908a08878707547f44277858207dc071824906d209da1d5c2bb054d00a601280288753261402183e0871f00542a2438380c60caa13dcdff0b5e37e201bc013006d09de0d0827a80f70c5c1ad402983d234fc01480910b4a038c1c78eae8053)) (q (ReplayFast.packedGroup 6 0x5a4206810d0fae09843bb80191dce03fc1a080be82ab21840a6c7d70eee08d412a413188d6352208fc40d087a0692085c3a705fe2f9a05fc7bb017d04060858cea81d70be478c8f2f02760fe40d640e783c632fa072c4790f2d03764598b0681af038c0f683e3074a0ef42398293092a13bc42882c70fa61e0c07440cf85da21047718edd03ce3b64344824307ba228a066c37b01ce0dca063c0e108a1030623d875a817b0814161407d89f2186403e86d0816f004c06b40a982e6004c10a8217205e0a6c0e340a1861e0702045c06304ae3ba203ecf5d03160a4203ac07f002601161d984c302e9001600283cd008901ae24d855a808b00141948179008a167c160807d06fe1bb40038371033a0c4c54e4045800a186c0bc8329008a01ac02182a9057206ec252406b8c361664006814c808b0ca430d817903be17cc37640378652186c0bc88150dda077c050839f08c100160e480050c22167c1608037073205e40d382c10c2201ac0228007049201f403a8669047a058455f40458582167c3088a9d008a071a01bc0050c220b042cf838f048e069c01b805b049201f41638325063e01d4062814b022e08a407e81e7016e074c1b94075858201f4124859f0c2201d201bc0371d4501d622f81610dc215d41dc406b858218440d3859f002605cc06781c7045e198c08b81b9064a0b843494045849a0c443314005806e0014119823b033605542ce8123008a0ecc10a821702f2090c03f80470382079c0c3830f0606069c1c480a903d217bc0e78f5d0f0e3ccc2748f3b1f7e1fcc0359095020e09d4063870480d706f413a40478b3a0ae40458fda808b00dc0028123091e08cc0aa804503a63a8c40780c104e60fe4822906510b20adc0358436808b001411987d6800b00dc002858f00860054022826f062e124c03a8013017a033402384170bb5033617c82f106560d343f98065116641f410440bd837a03ac1018ec1023e0e5c283835480eb01d405e8131008f0d34001802300ca16bc6494045802a00dc0728005006e049c0218591091e24340bc81db002a0594207852f008e033406e8025031a203c0ff4005808a0012075c46b0ac211d406c4005806e005400280eb00ea02f408081318fea1f442ed810707ae24542d78dc682030d34001806503d20a5c0e640bd88d615840804075837a0cac1018633066607a405e8075023f36d42d78db080eb056417e82cf0e5a3a4c1fe807481d701fc002c015006e0014072c047037e074c31e880f01820ce42648eb6800b00542078037091e05e436e812702ca14bc00280dd8042037c0bc82610eee08540f983250452060c07281170de60ae416a815b0b26165c3008ef1084a06cc08f825902620c52002c015006e011c02d80cd02f209ec13080250eee08540c683250452045c0af8005017e03742b7842501d5057e15c81c5036a057c0f381b7032903361c180cc808f070c1c18cc6808b033c02381790089039606282bd01c9011e0bc817f0429005600a823102f20f8402180ff042a066411f8046842306f4195417f845205fc08b41cd991e321c61581cd192106e62ba84df0dc20ffa067c2b9205903366638ccf1996033c64c40c1998e333c6658c9909e20332055c2d501d1029636385af0569011e15c8116806f00a401b80471b31022e140829a808f084c0148047088e3a1a023c029198500de04880470426022c01b8db919ba111c756408b808e038c30e83b5011636e4124859f0582069c0bc81631ec6117a045c21301c6187404582470492167c16081f7034e05e418b832502c61d3c55f845f022e02ac335822907da03f427480b7072e0302045c0a501160f8c63f40a584263372023c091014a004c02381b906b600c4100831709d236f40b88db683733694023c0a501c60ed40098ee70426011c1ad8031088e06e418b84e9018332341778ca4808f120410980e3076a02940098ee70c3e0b9c0e98d3f19920d5419b83f91d56011c82240a58122084c0608c9d00c636941ad803102f20c5c27480a50c3a31540b8821118a10306060808b088e057a060c4810426187c30e83b5199200c42798179018230c442387e70f92105477183f310a21254149873b20b2104c10a8fb50bd22f2a108c1a704220972045c06305f60d7c3a2849502b20a4c1f6847309d203cc0458396818f327c6298d7506ae0f8c0638dbf1b8a167414f40ab896e168c0554213802a038c0cc8231042a140c108c2b90089011e02384cc8397235448081cb11d5082666c8c93199e016c13c418d80fe0632027c3f3009e114c2ff420399b216bc66941c39d4a16bc75441bf85f2074c001419d8452070c13e821083330e3c11887950b1e06fc7c78215054e0c0c0ce90808303066408b818103e507fe0af86d704f507ce1ca844f08fd079658986d483c734bc7f38c6683c30f7c69f41df89661b0a0eec41f1d5506f603284e6835301141a28214832f018c31541959d7a16bc75a418d9d1216bc747417580fe1574773416b808a17fa0a9c01909b1052e30583aa826b00441e940478aee011a092c38b0039030e0cb8ae0815b097c11b8128813b16bc17b877d010300c41ad84e90721017e00e80c300be020404e80ad1c4207a47154081803a02040568e0f03d23842040c01d01021222084c47b09910206084808103d216941d883d509fa) (ReplayFast.packedGroup 6 0x13c2b7842b09fd020e48e812480eb004c10040738122317c2d78c64809f04942d3901304b6013c82a838703f61bca023c1c101fa011a013c03109d20d6c18b8001004e01cc0118c2d072e311a039c07500a900060028055016203940008023878e0d6c018817b063e008c2be842106c6051422a845300ba04e418d812d0f7e05aa011c031014e04bc1974001810601cc2d78ebf000a015402f81e900e6020c2d780e502f201ac07383b302be05b414f8023012a019400082b108fa0dbc419815482db05b423e84c882db3b5467184571d3d039e2d78db681cb05e42da80e5078e0d6c18f8533064a045c07380b1076614d40f480730b5e020c044816d1be105e6002805500e616bc0418d5281cf00c419780e301ce1a2c16b845c82db381c2378ed081cb001402a80730b5e020c6a9806b00e616bc072815f8c3e184404a839881cb0014058808301ca0ecc29a81e900e616bc13884c91c063a4c2378ec881cb0ecc14f8043034a052c2d04083800a02c4041805500e605b40af80e51b5e16bc1d98457069a041c0bc8095053d0396002805500be020c03985af01ca0ecc14f88650129039600283b300aa02c40af806b07aa017c04181e910ca03920b6c0050162020c02a815f03d20ecc035816d00c23a441ea846d1d3505b60f48d3282bf136c0af4083800a015426d80b10106057e1e382e90afa029c097c61d02f6038c0c481b100b9020e002805509b607a40418c87198201940d78c968107136c66884db00e604bc66f8083193904be2d784db06a502c603985af025e02c2089c4ad05aa044a097c4db18f902c6058800500aa017c0e48c75187e30c430e835b0062038c030831709d2133c1cb83788163001402a8c3f08b601ac03985af0766132423c850880e7024464080730162001402a8091035e01946ac40b181223b14039800500aa02441ad8031062e13a41cb8d5919c202240638e0c80e702446de405580aa01fc02a804d8766065413c8fe70033006405782610c0a10bc1e3804d016a3e8c0af812f05d101566d2819518de0124664877718de1f5c10d831704c200640ac806306320a64395816d00e602ec05840498eee0c941308019021a004402480d108320b54096859700aa0c240ad412f85aa04ba0aec21502ba085a051c0a304320894154419581c6010c006877700d6292a03ec3b309ee0ea403e404f8a26013a0c5c21f1929061e73d821f19710246048836700d61e220b9c1e91b0d0536002802500bd04a60028e1e824301840578d2681170fe4045406b82423a8c09080af1a92168c76185a51d2205340b9806f1d8a01ac2c9806508de380441183bf04de0c7c1928129085a3afa0c1c0af000234c20bfc05f015e38aa090c1210b463abc09085a3015e355c19681798fea1f441eb8dba8243016c1b385a502423a1c2d28121015e34cc74e81091b3105ce0a680050b4a169c244412180b60d9c0908eb1015e0d3c6ac4169863e0c94094412182d216bc2ca849b00b60fdc79e81210fda1fd420a8ee3069a21440f080af07e632342048d5282d30534002816900de118c1118eb082d3118c7164165815e017a0b0c42f081505360a685a50b4e394a0a6c14d02c205942d380831b1905962d185a71ced05862d38e5e82bf028c3bb414d8b4e39a2079ce6b0b5e39c2057c2610eee053403f842f0c0a093c00c885c80e3319c1578dea80d716942d185a700d601c40578db91b7636bc6cc849b0ab63692057c5a50b4602bc072ced302be3b02057c48101ca0ac42db80af1d7e136c75140af89020ac42db85a50b1a03cc74c80af1d0d03ce24082b10b6e168c2c680f301063b44057c409015e119a079c4810562173c02d806f00ce16540f084c91d610396002805f02d238da038ce691ca601c46c6406b8b4e01ac0028d8d0b4e01ac0028e690b4e169403580051ca600142d185a700e339dc0418e5e80d701ac0b0816502e605e415884810b4a330c74380e51a661264030874504e60cd403880f282f305cc24085a302f2020c4368cde82f321b4664417380be05a60728e2c82cb05842d285a7091212044368cd082c33b042d285a31da6057e74d80831d5901ae6dc8daf0b4a36646d285a300d636ea0aac69f0c59013e10a85ff050e013a0a6c07f20e210bc30282610fae006435c85ff016a1744146407d8416010c03e411f8aca0fd2081c473068e398a060cc1106c102fe65980011a4501de03181a2806b02fc01a829702220bc43158fbf0fe60f5c0328cf0806b02fc03780c100ee040c01a832080ef168c30b806f00ee03640a582f108d61fcc0868d4709ae33b2086c53302990366037846b05f23c6417887f3101e0364172907d07f20f7427a84051a8d030605f806f07060bc466780c1193102fe00280bf052e010c08681a502960e342d0410d821a0a5c0888211052e185c021826f02220c5c01884e9065601943828397190d043614b80430c2e01bc2d182ed1dc604342da81a505ae0a9c18686790882125407381e4821b0a5c08884710655039e2558288817f02fc74283b501c60e0c364846b01cd02fe2d1861700ee04340a580bf0a66047c0aa8104817f185c2d18077000a1b2405f862a821b185c2d18077000a1b24315846b017e018c30b85a300ee04341da81e0821b3a9c6d18c6d10c2120407540bf80c6331c61781d3076a))) (q (q (ReplayFast.packedGroup 6 0x40a01cc46913064074241402b805600041f1803900aa16c42758f3b1f7e20a442886a7077612e41a584390a7610743ef81488057013c01c8001014e018c27584b90056015467687d7004a08e465f404f800200e4275821d000200bc03f8039014e07a4015805509b61c1201cc00500c200146be802b800a07240158087000a00ac02f8001005e01fc71580050056017c0128001005e01fc00b847b1b9a125c70f402b807200ac00084eb014e3efc3f983d700aa0004017807f09b606f201cc00100de005c02780391bfe13c443984ea807300040f6806d011e13ac394901b007211143eb821b015201cc1ae826b04961e94028834b019501b6027800103da04743f2836b00560154275807509720f446a1814b1a89013e0158055009e029a015c02b000207b4066806500c6332402a82390fae34fa015c0e300520ed400281c9002e0154000802f00fe136c0168bd4802f02c40418001002e001402f8095014200ac014806d0f6502860418001002e001402f81ed012a01543bf8319039e16e40e94083802e00ac0708029010602540008d891c9e34841f1806506b20d7c2398481092a121c7314017805603841da8055000200bc3eb8eef046608e400b402b812200ac04180951cba015404a802b009e0014055404f80c621844e58cc6805702b400080050142017c0f6804f012a02ec23d8d95005633b205dc0ad000a028402f8001009e025405d80950002000c1b787d10d4e063a050c0ad000a072404a8055000200bc3eb8261047208dc11680170302037c1df8ef10142123c2cb815b101e1ee40e540ad812a0154056838b0fae1ddc7338d8904720c5c23d81d91961013e012804f015b10d404a8e671b120424690404f804a0ec404a806b00aa02b46d683d5009d02b6012800500be0254000847b015a02ee03284eb0eb6351a056c025000a02b2058c0951b4902b6053805e8157029c71540a995120002041c08300a9025604a80a180aa0b5403a4095800200bc03f805509b6025402f81e9014213ac053821d00ca0d2c64340a180aa037c05080a9078e0ba4256813c81530154000802f00fe136c035804b00ee000c1d983d503aa176c73440a789da0002050c5b3012a0154000802f0133136c00b4095800200bc03f8055047616740cd8233042a085c12f8093012a2c540bb4095821e04640448b2081270154119859d000200bc14790810381022618580a0810b07541b7407388620002036c00107c63a1a02ac091009601b402a8001005e07a403f80950286171a036c00100aa01b4275821d00aa01cc0148005013e0004017818d0c6e01b425c84ea80e7001402a809f00e607a40428e970b5e3a4a042c05500e607a4000806d09d61fcc7df80850b5e1bfa042c05503d201cc002809f000201b427587f31f7e0f5c6d0407380020154036821d09d501b6002805500c30004017807f00bd00ae03283e303ae128404c843a8003000401580558122077200dc3930036037c16a812d022a223c087402b80da048c02a805f0002012c036802b00c234840428cb10112377438d801b00e605a409682d503220c940a840738432029c03940898002012c048806502de0cd4156808903ee051c1348d888113012c0008317053205646c440858056012c0008d210122019403680611cce0e9c11c8be702160c5c0538ddd1ece05bc14a82ef066a397427486a3055a0fb45278fa501d10186690821b042a085c121831702d2029c0328ddd02de0c7414c873102ae02ac22480bb19620044042402b8002001402a802b042e086c10c8243074e01d402f80911a7e3ac4664806104ea0cd43c382ad1db207dc1638ea303e213c475680931b4900ae044821504860c5c03a839b000a01540368001014e02a4008879b017600ac6fb40ab80ca1c32015cd3f00ca05bc01540a983a634fc6648df7058a0dda053c01b01be04b416a838881130c5c10d8239000a015400081d300ea017c0488d3f1d62332419a82ad1b4a0b141cb829909e205bc75180ab1bed01d60b48073842e02b410c406d800231ba02cc80f20f9013e6768da3019236a2025c1250027404c00981a1070d004e092825b0b4e144c1be400180260004013c4770249000600980010122009c039804b01e60164063804e80b302440008027009603cc009807300220ecc07a81750112171a025c0910002009c22d80af0b8e0194025404f9bd216bc6f1404b835e009c04880011b1e16bc6c9402789b6004e0278027000239a402780010096311c0258013009e000402c801300ea013c000805500da0184674406d809e000464a40598766000c083817309aa39dc3508e748097012c0278027000230b4057848d1871012e009807500aa00040278077035d004e02780270002004c65b8e6b024206bc6c74013812200040278027015e171c2d78cbd00c239c40f480950026017c20d806d09aa0ab46f480c51d05004e0488001009e009c03980e50842004c035804b0b3e02f402c80a880970004013804f012201cc0f4809501ca105405880af0842029c215804b084201ac02c821505fe085a02cc22f070e06a2025c3dd00260bac102805900ba006c099830b060a12ec39981d5205a113416d82851546012c58640b1815e02c2072c3f31eba1474209856f02f902c603b8264812b396c2d78e54809f02440928469123a) (ReplayFast.packedGroup 6 0x406f80e3032a016c0468d028003038c05480bb000a059402d80a9000202ec071800707f20022000c05b015202ec00383f901c6001404f811f07ea005c027808d00c631d404e8001198204d4245400180aa3cec1fc83f3082a0cf43c083b719ae00046a740078166016c05d800701c6013c62680a518f1001e05d80a900b6038c0198007001341d405640078152038c05d8005013e00cc08f83f30086003404e800700ce022c308806a800f016c05d8575082a037c0718009000e01cc04680a707ba122c66080d100ad029e05d805b01be038c004800700aa01cc0468f3b07ba1e0402b8cd701a2353a019c0a900661024059808b81c6005c045806301b900ce02d80e31b5e00cc05980e3014e04ac138808a814f038c05284e0806702ec02d80e3013a02cc019808b011a120406e85611d960b2c05340bb83ea016c0718e688173004465940a983ea02a40028e5e815307d472f805b01c6010c006829f0152065430882a110c2017c10b82190436090c13a878713e636cc2138eca81671844054c0e300860034035409d801a010c14f4097893a13c404b407d8826047a009c01300fa00142cf8037015239a203ec0050b3e00dc2ce807d013a39ca03ec59d00fa001473c406b80d61662058c0a9006d000600080ea806b000401a40ad800204c2055c00106a102a60008348814f000406740a5800209b2050c0010865026600082e4812f00041e54095800204ea049c001012d023e0008222811b0004235408b80023cba044c0010641021600082f681070004355407780160aba01bce5f00ee386400a8cb9010639b401b8e81010a13c41fe83c28107038c00080291cae01dc70c83b305e208743b38c6100620d6c05b890d09d20c5c6f280791a4900de03b8e19006e39b4105823b00f900de03b8e19076602142d88083006e0f6a041c0011cfe07a42318e5680ef01dc0f48e5680ef000403b80af0686349203bcd910c3a038c018835b010613a413f831703d6379417780771a4a01241d68c61026e0cbc08e83e30312268c4d5813f0981020e0448077810632e40c380771b2102261ad831f064a00c430e80df07660abc2da853300fe0cbc08b8ff50362044a029c00100a5021673d845b01120d9c0428e808113016c7364085871a32e403180831cda13c40424083871a32e4018835b0742364203dc001080d01de03b84e901160fd203bc07b072d019600080b28083000417c402d809200ae692801b80ca005a008c063002d003e008800f001716441f0800b003600ac163808d0432405c10a8369096100ae00d8597001a0aac1598011064a00b200dc01b00160ed41d883b30726010404182bb06160c040158185091e049c03b818f1196227c483892f01ee098a03bc00100be0ecc06c807680830e8c005800d0b2e0a9c15482c7060e02240208215011b090c000894880ef0ed41d98861002d0106000802b00be0ecc1da85970b2208e4331804110c218aa020c3b5091e0ecc09383b10082063c3e0892e808300041d980d8803700342cb804100360b5404182a6808300342cb807705560aa416f804081030004082407780220c9418f802d805a045a005c00100ee002c02f8d2500ca0412005c08100160e7411580d100221e6a005c00d0b2e002c153808981120c14181815281130da40088f83022e0d04374400b81a2002c19f808305360db408b408386160c240a940818b2e003413740778b22165422c812480e70004145406d80020bb2030c077002d017600082f480ab000417840518002199a027c0010d9100ce0008196803b004430e80e3063e0c940b1801d005b08ac254401d822e1d3c05c40038006349400e81a1005a3554019804f01d207e40fe871f0002187407184d305ca1204619404f80063494152801c806700a4699402d84ee0072001c0291a660004071800500be187426883dd009e035c61f8d3f0002001402f80f103ce0bcc7a782f9005a3564027861d01c609bc018831709d21aac362800300660154238828f044212140cf832f01aa0172027cd5500a234fc1c6800105e6013c7a780811aa501462388016806703a40e480511aaa00cc6a98d3f09b611c2028c00101d20ab40fc800500be187407182bb064a0afc0288055044e050400080290c3a038c0f38d3309a211c41ee80d300b901561da853508e10146000800500be1d1c0a04033855a00cc027c02d1ab100e600081668067349400080a508e602342748171062e07e416382f505f23ccc77e800500be1f1c10d8400805f18741cc402d9a7e00b427b82c8805b038c015820b1a4100ae002820c802f0cac000c039006604940158055000200bc0f4807f09b6005c071807700b60b3c72840178072005c0f48001005e00cc092807f005a16cc04c8054806700e4015801700aa0004017859d047608cc48e8217042a07a403f829700ea024c12982b90112092406d80e903aa123c25f828507d2265c57e8033137d00e60288055009e167401c802b002e0f84119891d1bba399c65887d705f6018c0ac8d210eca081c0b786a9029d0146027802b00aa24746c4404f8056049472f4039809e0494027805503420ca401c404f809e005c0158ddd0002362408e80550c7e08ec65884a305f6056415680f8809f005c0158ddd0002362408e80551c2218fc65882fb02b21d1407680ef0562)) (q (ReplayFast.packedGroup 5 0x1a4040402180062e140228bc4802b0f8c04a80030022001c002817e80230f8c04c8007009e000c003800500be02bc3fc400b8006002c742804100120cb4698400b8022001c0108129002a008c013800b000e01040248d2f013600d4746401580220054013c02118ce008e0038021001a04a2010c0090022001c002805f001a01547df87f307ae0ecc0468046802300840088c97002201543f9805d1dea0f5c65f4021800633040018e850306015200ec0070027004c004800318da000c00a801b8022331a009c0090026006c00a8c670156312a00dc0090026006c048800300aa1fcc0c790951b29006e002801b1956024422b8e34803701bc020808f07dd004e0048013002a0044666401398e2002605780038026001c00280090036000a00cc4710101004e0038005039200a424480070c3a00b402a8013011a000a009c3b5069600e2007c47b09e20222006c04f000f005c0068007004e0e2c0e9400d800e397a004c04d00fd001e004801d002600ac0258241000e0034018835b003203fc274831707ce00540178533001e34940288037090a0afc110401d802600ac02580090482001c006803106b613a418b8019002a00bc00e80571a49006601180190085004e025802b00260f841d9802100c100ae025807f0055015e01b805180aa05c43b380791bc5003e1e381ef06c50026004804b1cd10006000800e80930004038404780020402022c001032500fe000814a807300041ef402f80021142016c00101250086000890c802b0004024400d8012012c0068055015e136c05f400d809600342cd836504ce0182006c02d009600dc006808700720ab40208f190f9e06ac00a838d078e18741ad807501d20e6416a802106f227a41078161004500b610d8015005e00860008217042a091422585e90bb90056025838d02220182006c091001a08cc10b82150b3a05ec023400d8012012c01f80b88013012c02a800d00120cc4692400d80020d9c003805d1dea01543f983d7010a1df4022831f064a0c5c00a802d08b601442398479006e13c404186c5001a361c0298d68801b00041df811700020efc308804106ce0ecc1968d251de2008412880a302ba363c3dd822b016a00342118649018a01f42ba8692808b000413786110161005600081e900ae361c23d8015195e0d9c00384f103b23fa418b86d30089015e00080a100a6317405b8de0808b32bc1fe8e54805b116c0b240079cbe001c0088cbc800f00b40038e5a805b00b40508c64805b00040164043808a02ba019c00100ed0036156818b007100262148aa120ea13a41fc8073010a0f7478580c0800f07a472f40018176) (q (ReplayFast.packedGroup 3 0x4e00480110782004c00e8007078200d2009c0910026000c43080808027010402a832d04ea074c6a38033012e3402004c007002200240f4800b0082004c0298019065a341200cc007000a002402f80330031004e00180ac8023000c0088007011a30f40048c6c8023001c00880550fe602440468c4520fa11ec6194011800602bc02a8011069630ba008c025000e004c02a87f30022043401f805880230244639400d801a00440058015829a001a008c003000e0014008817f00f601b41f180070022005403283bb0a1e10e40f68ee30e4e3b741e48323007a00ec1ba81d1092a131429d811b01f609ac16380210186) (ReplayFast.packedGroup 1 0x68007000a072400080150911000600480110026002c001801f0002024400b8063059a003c66740038016007c00080030035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31741 : (runProg 6 (evenMask 217) (s31741,get4 s31741 0) p31741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h34 h37 h50 h51 h52 h57 h69 h74 h77 h85 h89 h98 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s31741 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5120,Z1023,Z1023⟩,⟨Z1953,(R (R Z6578 u52 52) u116 116),Z1953,Z1953⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z7377 u52 52) u116 116),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z292,Z3993,Z292,Z292⟩,⟨(R u96 Z1236 96),Z5284,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u34 Z2156 34),(R (R Z6873 u52 52) u116 116),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3056,Z7631,Z3056,Z3056⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4488,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5788,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2345 u77 77),(R Z7060 u37 37),(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z767,Z4831,Z767,Z767⟩,⟨(R u32 Z1629 32),(R Z6139 u37 37),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7209 u52 52) u74 74) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1116 u21 21),Z5148,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u119 Z2006 119),(R (R Z6656 u52 52) u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2958,Z7532,Z2958,Z2958⟩⟩,⟨⟨(R Z322 u3 3),Z4113,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 Z1299 89),Z5389,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2206,Z6918,Z2206,Z2206⟩,⟨Z3115,Z7796,Z3115,Z3115⟩⟩,⟨⟨Z573,Z4613,Z573,Z573⟩,⟨(R u89 Z1499 89),Z5872,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2378 112),(R Z7099 u37 37),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4910,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1651 96),(R (R Z6202 u37 37) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2574 u98 98) u116 116),(R Z7264 u74 74),(R (R Z2574 u98 98) u116 116),(R (R Z2574 u98 98) u116 116)⟩,Z3539⟩⟩,⟨⟨⟨Z175,Z3860,Z175,Z175⟩,⟨Z1147,Z5192,Z1147,Z1147⟩,⟨(R u48 Z2045 48),Z6743,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2990,(R (R Z7552 u52 52) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z359,Z4217,Z359,Z359⟩,⟨(R u89 Z1342 89),Z5603,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2240,Z7002,Z2240,Z2240⟩,⟨(R Z3156 u117 117),(R (R Z7820 u52 52) u116 116),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u13 Z621 13),Z4697,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1547 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),(R Z7147 u37 37),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3399⟩,⟨⟨(R Z931 u81 81),Z5053,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1765,(R Z6262 u37 37),Z1765,Z1765⟩,⟨Z2754,(R Z7285 u74 74),Z2754,Z2754⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5247,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6815,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3029,(R Z7607 u37 37),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z447 65),Z4353,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1399 89),Z5706,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2281 112),(R (R Z7026 u52 52) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3208⟩,⟨⟨(R u13 Z680 13),Z4757,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1579 32),(R (R Z6078 u52 52) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2461 48),Z7170,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3443⟩,⟨⟨(R Z985 u81 81),Z5077,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u34 Z1820 34),Z6374,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R Z2784 u117 117),(R (R Z7326 u52 52) u116 116),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u116 116),Z5133,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1960,Z6598,Z1960,Z1960⟩,⟨(R Z2892 u116 116),(R (R Z7385 u52 52) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z4021,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1244 96),Z5301,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2183 u98 98),(R Z6893 u37 37),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3082,(R Z7771 u37 37),Z3082,Z3082⟩⟩,⟨⟨Z548,Z4501,Z548,Z548⟩,⟨(R u96 Z1450 96),Z5834,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2350 48),Z7065,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3318⟩,⟨⟨(R Z773 u77 77),Z4859,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1636 32),(R (R Z6148 u52 52) u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2501 49),(R (R Z7219 u37 37) u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1122 85),Z5154,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2016,(R (R Z6672 u52 52) u116 116),Z2016,Z2016⟩,⟨(R (R Z2968 u50 50) u57 57),Z7538,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z333,Z4149,Z333,Z333⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5417,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2217,Z6950,Z2217,Z2217⟩,⟨Z3125,(R Z7802 u37 37),Z3125,Z3125⟩⟩,⟨⟨Z590,Z4629,Z590,Z590⟩,⟨(R u89 (R u85 Z1510 85) 89),(R Z5887 u74 74),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2388 112),Z7104,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3357⟩,⟨⟨(R Z905 u50 50),Z4926,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1655 96),(R (R (R Z6211 u52 52) u74 74) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2615 113),(R (R Z7269 u37 37) u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3564⟩⟩,⟨⟨⟨Z181,Z3864,Z181,Z181⟩,⟨(R (R Z1171 u21 21) u55 55),Z5203,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u112 Z2058 112),(R Z6755 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2995,Z7564,Z2995,Z2995⟩⟩,⟨⟨Z374,Z4233,Z374,Z374⟩,⟨Z1377,Z5652,Z1377,Z1377⟩,⟨(R u48 Z2249 48),(R (R (R Z7010 u37 37) u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3164,Z7825,Z3164,Z3164⟩⟩,⟨⟨(R u13 Z632 13),Z4720,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u96 Z1557 96),Z6030,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R (R Z7152 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3420⟩,⟨⟨Z936,Z5060,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6270 u52 52) u116 116),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2772,Z7307,Z2772,Z2772⟩,Z3633⟩⟩,⟨⟨⟨Z251,Z3882,Z251,Z251⟩,⟨(R u32 Z1206 32),Z5259,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2116,Z6849,Z2116,Z2116⟩,⟨Z3034,(R (R Z7612 u52 52) u116 116),Z3034,Z3034⟩⟩,⟨⟨Z475,Z4389,Z475,Z475⟩,⟨Z1411,Z5727,Z1411,Z1411⟩,⟨Z2295,(R Z7040 u74 74),Z2295,Z2295⟩,Z3234⟩,⟨⟨(R Z721 u77 77),Z4763,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1599 96),Z6098,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R Z7175 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3452⟩,⟨⟨Z990,Z5091,Z990,Z990⟩,⟨(R (R Z1867 u98 98) u116 116),Z6414,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u119 Z2820 119),Z7331,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5140,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1975 u98 98),(R (R (R Z6608 u37 37) u52 52) u116 116),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7493 u37 37),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z302,Z4037,Z302,Z302⟩,⟨(R u89 Z1283 89),Z5306,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6899,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3101,(R (R Z7776 u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z560,Z4529,Z560,Z560⟩,⟨(R u96 Z1457 96),Z5852,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2360 48),Z7086,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3323⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4863,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z6158,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2509 113),(R Z7224 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3514⟩⟩,⟨⟨⟨Z158,Z3847,Z158,Z158⟩,⟨(R u85 Z1127 85),Z5167,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u119 Z2020 119),(R (R Z6725 u52 52) u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2979,(R Z7543 u37 37),Z2979,Z2979⟩⟩,⟨⟨(R Z347 u69 69),Z4169,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1327,Z5480,Z1327,Z1327⟩,⟨Z2228,(R Z6963 u37 37),Z2228,Z2228⟩,⟨Z3135,(R (R (R Z7807 u37 37) u52 52) u116 116),Z3135,Z3135⟩⟩,⟨⟨Z601,Z4661,Z601,Z601⟩,⟨(R u32 Z1523 32),Z5960,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2401,Z7138,Z2401,Z2401⟩,Z3384⟩,⟨⟨Z920,Z4947,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6222 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,(R Z7273 u74 74),Z2734,Z2734⟩,Z3577⟩⟩,⟨⟨⟨Z186,Z3869,Z186,Z186⟩,⟨(R u85 Z1177 85),Z5224,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2067 112),(R Z6759 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z7598,Z2999,Z2999⟩⟩,⟨⟨Z380,Z4277,Z380,Z380⟩,⟨(R Z1386 u25 25),Z5679,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u48 Z2260 48),(R (R Z7016 u52 52) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3180,(R (R Z7835 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4734,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u96 Z1561 96),Z6048,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),Z7157,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3430⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5065,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1809,Z6288,Z1809,Z1809⟩,⟨Z2776,(R (R Z7314 u52 52) u116 116),Z2776,Z2776⟩,Z3641⟩⟩,⟨⟨⟨Z267,Z3902,Z267,Z267⟩,⟨(R u32 Z1215 32),Z5263,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2135,(R Z6861 u37 37),Z2135,Z2135⟩,⟨Z3044,Z7617,Z3044,Z3044⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4413,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5742,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u13 Z2314 13),(R (R (R Z7047 u52 52) u74 74) u116 116),(R u13 Z2314 13),(R u13 Z2314 13)⟩,(R u119 Z3254 119)⟩,⟨⟨(R u13 Z736 13),Z4774,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1603 96),Z6114,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z7182 u52 52) u74 74) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3460⟩,⟨⟨Z1010,Z5100,Z1010,Z1010⟩,⟨Z1899,(R (R Z6426 u52 52) u116 116),Z1899,Z1899⟩,⟨(R u119 Z2830 119),Z7365,(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5144,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z6628 u37 37),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u113 Z2936 113),Z7498,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z310,Z4093,Z310,Z310⟩,⟨(R u89 Z1290 89),Z5342,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2198,(R (R Z6909 u37 37) u74 74),Z2198,Z2198⟩,⟨Z3107,(R (R Z7782 u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z564,Z4593,Z564,Z564⟩,⟨(R u13 Z1476 13),Z5862,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u48 Z2364 48),Z7090,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4900,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),(R Z6180 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R (R Z7259 u52 52) u74 74) u116 116),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3855,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1131 85),Z5184,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2032 48),Z6735,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,Z7547,Z2985,Z2985⟩⟩,⟨⟨(R Z352 u69 69),Z4181,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1335 89),Z5537,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2236,Z6968,Z2236,Z2236⟩,⟨Z3147,(R Z7815 u37 37),Z3147,Z3147⟩⟩,⟨⟨(R Z614 u74 74),Z4681,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),Z5978,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2405 48),Z7143,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3393⟩,⟨⟨Z926,Z5007,Z926,Z926⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z6238,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨Z2744,(R (R (R Z7280 u52 52) u74 74) u116 116),Z2744,Z2744⟩,Z3614⟩⟩,⟨⟨⟨Z190,Z3874,Z190,Z190⟩,⟨(R u85 Z1186 85),Z5236,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2076 112),Z6777,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,Z7603,Z3018,Z3018⟩⟩,⟨⟨Z403,Z4317,Z403,Z403⟩,⟨Z1394,Z5693,Z1394,Z1394⟩,⟨(R u112 Z2274 112),Z7021,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3189⟩,⟨⟨(R u13 Z676 13),Z4751,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u32 Z1575 32),Z6066,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),(R (R Z7162 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3436⟩,⟨⟨Z969,Z5069,Z969,Z969⟩,⟨Z1815,Z6350,Z1815,Z1815⟩,⟨Z2780,Z7319,Z2780,Z2780⟩,Z3647⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3977,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1221 32),Z5267,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u34 Z2144 34),Z6866,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3049,(R (R Z7622 u52 52) u116 116),Z3049,Z3049⟩⟩,⟨⟨Z519,Z4449,Z519,Z519⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,(R Z7052 u74 74),Z2338,Z2338⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u13 Z740 13),Z4794,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1607 96),Z6134,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),(R Z7202 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3493⟩,⟨⟨Z1016,Z5110,Z1016,Z1016⟩,⟨Z1924,Z6446,Z1924,Z1924⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7372 u37 37),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3758,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1027,Z5122,Z1027,Z1027⟩,⟨Z1954,(R (R Z6580 u52 52) u116 116),Z1954,Z1954⟩,⟨(R Z2864 u55 55),Z7378,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z293,Z4009,Z293,Z293⟩,⟨(R u96 Z1238 96),Z5287,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2159,Z6887,Z2159,Z2159⟩,⟨Z3075,Z7632,Z3075,Z3075⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4489,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5813,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2346 u77 77),Z7061,(R Z2346 u77 77),(R Z2346 u77 77)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z768,Z4839,Z768,Z768⟩,⟨(R u32 Z1631 32),Z6142,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2484 112),(R Z7210 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1117 u21 21),Z5150,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2007,(R (R Z6664 u52 52) u116 116),Z2007,Z2007⟩,⟨Z2959,Z7534,Z2959,Z2959⟩⟩,⟨⟨(R Z323 u3 3),Z4121,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5397,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2207,(R Z6924 u37 37),Z2207,Z2207⟩,⟨Z3119,(R (R (R Z7797 u37 37) u52 52) u116 116),Z3119,Z3119⟩⟩,⟨⟨Z579,Z4617,Z579,Z579⟩,⟨(R u85 Z1501 85),Z5875,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2385 112),Z7100,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4911,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1652 96),(R Z6206 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7265 u37 37) u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3540⟩⟩,⟨⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1148,Z5197,Z1148,Z1148⟩,⟨(R u48 Z2047 48),Z6745,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2992,(R (R Z7554 u52 52) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z365,Z4221,Z365,Z365⟩,⟨Z1348,Z5624,Z1348,Z1348⟩,⟨Z2241,(R (R Z7003 u52 52) u116 116),Z2241,Z2241⟩,⟨(R Z3157 u117 117),(R (R Z7821 u52 52) u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u13 Z622 13),Z4701,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1548 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),(R Z7149 u37 37),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3412⟩,⟨⟨(R Z932 u81 81),Z5056,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1770,Z6266,Z1770,Z1770⟩,⟨(R Z2755 u50 50),(R Z7286 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3619⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3879,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u119 Z1193 119),Z5253,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6816,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3030,(R Z7609 u37 37),Z3030,Z3030⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4357,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1400 89),Z5707,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2285 112),Z7028,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3210⟩,⟨⟨Z697,Z4758,Z697,Z697⟩,⟨(R u32 Z1580 32),(R (R Z6080 u52 52) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2462 48),Z7171,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3445⟩,⟨⟨(R Z986 u81 81),Z5078,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u34 Z1822 34),(R (R Z6378 u52 52) u116 116),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2785 u117 117),Z7327,(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u116 116),Z5137,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1971 u98 98),(R Z6602 u37 37),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2921 113),(R (R Z7386 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z297 u69 69),Z4025,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1245 96),Z5303,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6894,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3088,(R Z7773 u37 37),Z3088,Z3088⟩⟩,⟨⟨Z551,Z4509,Z551,Z551⟩,⟨(R u96 Z1451 96),Z5838,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2351 48),Z7066,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3319⟩,⟨⟨(R Z774 u77 77),Z4860,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1638 32),Z6149,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7220 u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1124 85),Z5158,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u119 Z2017 119),Z6713,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7539 u37 37),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5453,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2218,(R Z6951 u37 37),Z2218,Z2218⟩,⟨(R Z3130 u57 57),(R (R (R Z7803 u37 37) u52 52) u116 116),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z591,Z4649,Z591,Z591⟩,⟨(R u32 Z1520 32),Z5951,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),Z7105,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3372⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4927,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),(R (R (R Z6212 u52 52) u74 74) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2616 113),(R (R Z7270 u37 37) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3566⟩⟩,⟨⟨⟨Z182,Z3865,Z182,Z182⟩,⟨(R (R Z1172 u21 21) u55 55),Z5211,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2061 112),(R (R Z6756 u37 37) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2996,Z7565,Z2996,Z2996⟩⟩,⟨⟨Z377,Z4236,Z377,Z377⟩,⟨Z1380,Z5658,Z1380,Z1380⟩,⟨(R u48 Z2254 48),(R Z7013 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3165,Z7830,Z3165,Z3165⟩⟩,⟨⟨(R u13 Z633 13),Z4725,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u96 Z1558 96),(R Z6034 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),Z7153,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3424⟩,⟨⟨Z941,Z5062,Z941,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6272 u52 52) u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2773,Z7311,Z2773,Z2773⟩,Z3635⟩⟩,⟨⟨⟨Z261,Z3884,Z261,Z261⟩,⟨(R u32 Z1209 32),Z5260,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2125,Z6854,Z2125,Z2125⟩,⟨Z3035,Z7613,Z3035,Z3035⟩⟩,⟨⟨Z478,Z4396,Z478,Z478⟩,⟨Z1413,Z5733,Z1413,Z1413⟩,⟨(R u13 Z2305 13),(R Z7044 u74 74),(R u13 Z2305 13),(R u13 Z2305 13)⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z723 u74 74),Z4767,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1600 96),Z6100,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),(R Z7179 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3454⟩,⟨⟨Z991,Z5092,Z991,Z991⟩,⟨(R (R Z1868 u98 98) u116 116),Z6416,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u119 Z2821 119),(R Z7362 u37 37),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5141,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1976 u98 98),(R Z6610 u37 37),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2930 113),Z7494,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z303,Z4041,Z303,Z303⟩,⟨(R u89 Z1284 89),Z5309,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6900,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3103 u116 116),Z7777,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z561,Z4533,Z561,Z561⟩,⟨(R u96 Z1458 96),Z5855,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2361 48),(R Z7087 u37 37),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3325⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4869,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z6166,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2512 113),(R Z7226 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3515⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,⟨(R u85 Z1128 85),Z5173,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u119 Z2022 119),(R Z6731 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2982,(R Z7544 u37 37),Z2982,Z2982⟩⟩,⟨⟨(R Z348 u69 69),Z4172,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1328 u25 25),Z5505,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2229,Z6964,Z2229,Z2229⟩,⟨Z3138,(R Z7809 u37 37),Z3138,Z3138⟩⟩,⟨⟨Z611,Z4665,Z611,Z611⟩,⟨(R u32 Z1530 32),(R Z5962 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2402 48),(R (R Z7139 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3385⟩,⟨⟨Z921,Z4969,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6224 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2737,(R Z7276 u74 74),Z2737,Z2737⟩,Z3579⟩⟩,⟨⟨⟨Z187,Z3870,Z187,Z187⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5225,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2070 112),(R Z6761 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,(R (R Z7599 u52 52) u116 116),Z3005,Z3005⟩⟩,⟨⟨Z391,Z4285,Z391,Z391⟩,⟨(R u89 Z1388 89),Z5687,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2261 48),Z7017,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,(R (R Z7840 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4740,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨Z1572,Z6049,Z1572,Z1572⟩,⟨(R u112 Z2434 112),(R (R Z7158 u52 52) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3432⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5066,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1812,Z6290,Z1812,Z1812⟩,⟨Z2777,Z7315,Z2777,Z2777⟩,Z3642⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3906,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1216 32),Z5264,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R Z6862 u37 37),Z2136,Z2136⟩,⟨Z3045,(R (R Z7618 u52 52) u116 116),Z3045,Z3045⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4433,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5743,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2326,(R Z7048 u74 74),Z2326,Z2326⟩,Z3260⟩,⟨⟨(R u13 Z737 13),Z4778,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1604 96),Z6118,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R Z7183 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3465⟩,⟨⟨(R Z1011 u52 52),Z5101,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6428 u52 52) u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u119 Z2831 119),Z7367,(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z5145,Z1095,Z1095⟩,⟨(R Z1999 u37 37),(R (R Z6630 u52 52) u116 116),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7499,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z314,Z4097,Z314,Z314⟩,⟨(R u89 Z1292 89),Z5362,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2203,(R Z6910 u74 74),Z2203,Z2203⟩,⟨Z3108,(R (R Z7784 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z565,Z4601,Z565,Z565⟩,⟨(R u13 Z1482 13),Z5868,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u112 Z2375 112),Z7093,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4903,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),(R Z6182 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2553 113),(R Z7260 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3534⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3856,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1133,Z5185,Z1133,Z1133⟩,⟨(R u48 Z2039 48),(R Z6740 u37 37),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2987,Z7549,Z2987,Z2987⟩⟩,⟨⟨Z353,Z4197,Z353,Z353⟩,⟨(R u89 Z1337 89),Z5543,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2237,Z6969,Z2237,Z2237⟩,⟨(R Z3152 u117 117),(R Z7816 u37 37),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z616,Z4685,Z616,Z616⟩,⟨(R u32 Z1534 32),Z5994,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),Z7144,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3394⟩,⟨⟨Z927,Z5024,Z927,Z927⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6242,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2748,(R (R (R Z7281 u52 52) u74 74) u116 116),Z2748,Z2748⟩,Z3615⟩⟩,⟨⟨⟨Z191,Z3875,Z191,Z191⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5237,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),Z7604,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4333,Z404,Z404⟩,⟨Z1395,Z5697,Z1395,Z1395⟩,⟨(R u112 Z2275 112),(R (R Z7022 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3191⟩,⟨⟨(R u13 Z677 13),Z4752,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u32 Z1576 32),(R Z6070 u37 37),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2456 48),Z7164,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3437⟩,⟨⟨Z972,Z5070,Z972,Z972⟩,⟨Z1817,Z6351,Z1817,Z1817⟩,⟨(R Z2781 u117 117),Z7323,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3649⟩⟩,⟨⟨⟨Z285,Z3981,Z285,Z285⟩,⟨(R u96 Z1229 96),Z5269,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u34 Z2145 34),Z6868,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3051,Z7624,Z3051,Z3051⟩⟩,⟨⟨Z522,Z4457,Z522,Z522⟩,⟨(R u32 Z1430 32),Z5760,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2342,Z7054,Z2342,Z2342⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z741,Z4803,Z741,Z741⟩,⟨(R u96 Z1608 96),Z6136,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R Z7206 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3495⟩,⟨⟨Z1017,Z5114,Z1017,Z1017⟩,⟨(R u34 Z1941 34),Z6448,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7374 u37 37),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z5127,Z1029,Z1029⟩,⟨Z1958,Z6590,Z1958,Z1958⟩,⟨(R (R Z2865 u52 52) u55 55),Z7380,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z294 u69 69),Z4013,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1241 96),Z5293,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2165,Z6888,Z2165,Z2165⟩,⟨(R Z3077 u52 52),(R Z7769 u37 37),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z537 u3 3),Z4493,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1445 96),Z5815,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2347 u77 77),(R (R Z7062 u52 52) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z771 u77 77),Z4848,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1632 32),Z6143,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2485 112),(R Z7214 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1119 u21 21),Z5151,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u119 Z2013 119),(R (R Z6666 u52 52) u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2962,Z7536,Z2962,Z2962⟩⟩,⟨⟨(R Z326 u3 3),Z4124,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5414,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2209,(R (R Z6926 u52 52) u116 116),Z2209,Z2209⟩,⟨Z3120,(R Z7798 u37 37),Z3120,Z3120⟩⟩,⟨⟨Z580,Z4620,Z580,Z580⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5879,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2386 112),(R (R Z7101 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3351⟩,⟨⟨Z883,Z4916,Z883,Z883⟩,⟨(R u96 Z1653 96),(R (R (R Z6209 u52 52) u74 74) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R (R (R Z7266 u37 37) u52 52) u74 74) u116 116),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3542⟩⟩,⟨⟨⟨Z179,Z3862,Z179,Z179⟩,⟨(R Z1169 u21 21),Z5198,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2048 48),Z6747,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2993,(R (R Z7555 u52 52) u116 116),Z2993,Z2993⟩⟩,⟨⟨Z366,Z4225,Z366,Z366⟩,⟨(R Z1359 u74 74),Z5634,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2243 48),Z7007,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R (R Z7822 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u13 Z627 13),Z4705,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u96 Z1549 96),Z6018,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),(R Z7150 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3417⟩,⟨⟨(R Z933 u81 81),Z5058,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6267,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2756 u50 50),(R Z7290 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3620⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3880,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨Z1201,Z5257,Z1201,Z1201⟩,⟨Z2110,Z6817,Z2110,Z2110⟩,⟨Z3031,(R Z7610 u37 37),Z3031,Z3031⟩⟩,⟨⟨Z471,Z4361,Z471,Z471⟩,⟨(R u89 Z1401 89),Z5712,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2286 112),(R Z7037 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3211⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4760,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1581 32),Z6084,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),Z7172,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3446⟩,⟨⟨(R Z988 u81 81),Z5083,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6380 u52 52) u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u119 Z2818 119),Z7329,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u116 116),Z5138,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1972 u98 98),(R Z6604 u37 37),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2924 113),(R (R Z7387 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1247 96),Z5304,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2185 u74 74),(R (R Z6895 u52 52) u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3094,(R Z7774 u37 37),Z3094,Z3094⟩⟩,⟨⟨Z557,Z4512,Z557,Z557⟩,⟨(R u96 Z1452 96),Z5839,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2352 48),Z7067,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3320⟩,⟨⟨Z775,Z4861,Z775,Z775⟩,⟨(R u32 Z1640 32),Z6150,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2506 113),(R (R (R Z7221 u52 52) u74 74) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3510⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨(R u85 Z1125 85),Z5160,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2018,Z6718,Z2018,Z2018⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7540 u37 37) u52 52) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z4161,Z336,Z336⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨Z2219,(R (R Z6953 u52 52) u116 116),Z2219,Z2219⟩,⟨(R Z3131 u57 57),(R (R (R Z7805 u37 37) u52 52) u116 116),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z599,Z4653,Z599,Z599⟩,⟨(R u32 Z1521 32),Z5954,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2390 112),Z7106,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3375⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4932,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),(R Z6214 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2617 113),(R (R Z7271 u37 37) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3572⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,⟨(R (R Z1174 u21 21) u55 55),Z5217,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u112 Z2064 112),(R Z6757 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2997,Z7566,Z2997,Z2997⟩⟩,⟨⟨Z378,Z4241,Z378,Z378⟩,⟨(R Z1381 u25 25),Z5661,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2255 48),(R Z7014 u37 37),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3167,Z7831,Z3167,Z3167⟩⟩,⟨⟨(R u13 Z634 13),Z4732,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1559 96),Z6038,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),Z7155,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3427⟩,⟨⟨(R Z958 u51 51),Z5063,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1796,Z6274,Z1796,Z1796⟩,⟨Z2774,(R Z7312 u37 37),Z2774,Z2774⟩,Z3637⟩⟩,⟨⟨⟨Z262,Z3885,Z262,Z262⟩,⟨(R u32 Z1210 32),Z5261,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2133,(R Z6856 u37 37),Z2133,Z2133⟩,⟨Z3038,Z7615,Z3038,Z3038⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4397,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z5738,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u13 Z2308 13),(R (R Z7045 u37 37) u74 74),(R u13 Z2308 13),(R u13 Z2308 13)⟩,(R Z3236 u55 55)⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨(R u96 Z1601 96),(R Z6102 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),(R (R Z7180 u37 37) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3455⟩,⟨⟨Z992,Z5095,Z992,Z992⟩,⟨(R Z1869 u116 116),(R Z6418 u37 37),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 Z2822 119),Z7363,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5142,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,(R Z6618 u37 37),Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R (R Z7495 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z308,Z4049,Z308,Z308⟩,⟨(R u89 Z1286 89),Z5312,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2189,(R Z6904 u74 74),Z2189,Z2189⟩,⟨(R Z3104 u116 116),Z7779,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z562,Z4536,Z562,Z562⟩,⟨Z1463,Z5856,Z1463,Z1463⟩,⟨(R u48 Z2362 48),Z7088,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3326⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4875,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),(R Z6170 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2513 113),(R (R Z7257 u37 37) u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3528⟩⟩,⟨⟨⟨Z160,Z3852,Z160,Z160⟩,⟨(R u85 Z1129 85),Z5178,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2025,Z6732,Z2025,Z2025⟩,⟨Z2983,(R Z7545 u37 37),Z2983,Z2983⟩⟩,⟨⟨(R Z349 u69 69),Z4173,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1329 u25 25),Z5508,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2230,(R (R Z6965 u52 52) u116 116),Z2230,Z2230⟩,⟨Z3141,(R Z7810 u37 37),Z3141,Z3141⟩⟩,⟨⟨(R Z612 u74 74),Z4669,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1531 32),Z5966,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2403 48),Z7140,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3390⟩,⟨⟨Z922,Z5001,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6230 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2742,(R Z7277 u74 74),Z2742,Z2742⟩,Z3589⟩⟩,⟨⟨⟨Z188,Z3871,Z188,Z188⟩,⟨(R u119 Z1181 119),Z5229,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2071 112),(R Z6763 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z7600,Z3006,Z3006⟩⟩,⟨⟨Z392,Z4288,Z392,Z392⟩,⟨(R u89 Z1389 89),Z5688,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2269 112),Z7019,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,Z7846,Z3182,Z3182⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4741,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u32 Z1573 32),Z6050,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),(R (R Z7160 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3433⟩,⟨⟨Z967,Z5067,Z967,Z967⟩,⟨Z1813,Z6292,Z1813,Z1813⟩,⟨Z2778,Z7317,Z2778,Z2778⟩,Z3644⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3954,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1218 32),Z5265,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2138 34),(R (R Z6863 u52 52) u116 116),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3046,(R (R Z7620 u52 52) u116 116),Z3046,Z3046⟩⟩,⟨⟨Z512,Z4441,Z512,Z512⟩,⟨(R u32 Z1424 32),Z5744,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2332,(R Z7050 u74 74),Z2332,Z2332⟩,Z3264⟩,⟨⟨(R u13 Z738 13),Z4779,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1605 96),Z6119,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R Z7185 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3488⟩,⟨⟨(R Z1014 u52 52),Z5104,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6442,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u119 Z2832 119),(R Z7370 u37 37),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,Z5146,Z1112,Z1112⟩,⟨(R (R Z2001 u37 37) u55 55),(R (R Z6632 u52 52) u116 116),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7500,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z320,Z4101,Z320,Z320⟩,⟨(R u89 Z1293 89),Z5363,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2204,(R (R (R Z6911 u52 52) u74 74) u116 116),Z2204,Z2204⟩,⟨Z3109,(R (R Z7786 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z567,Z4605,Z567,Z567⟩,⟨(R (R Z1488 u21 21) u25 25),Z5870,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2376 112),Z7094,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4904,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),(R Z6184 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2555 113),(R Z7262 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3857,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1138,Z5186,Z1138,Z1138⟩,⟨(R u48 Z2041 48),Z6741,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,Z7550,Z2988,Z2988⟩⟩,⟨⟨Z354,Z4205,Z354,Z354⟩,⟨(R u89 Z1338 89),Z5591,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2238,Z6970,Z2238,Z2238⟩,⟨(R Z3153 u117 117),(R Z7817 u37 37),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z4689,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),(R Z5998 u37 37),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R Z7145 u37 37),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3395⟩,⟨⟨Z928,Z5028,Z928,Z928⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6244,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2749,(R (R (R Z7282 u52 52) u74 74) u116 116),Z2749,Z2749⟩,Z3616⟩⟩,⟨⟨⟨Z192,Z3876,Z192,Z192⟩,⟨(R u85 Z1188 85),Z5240,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6812 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7605 u37 37),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4341,Z405,Z405⟩,⟨(R u89 Z1397 89),Z5700,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2279 112),(R (R Z7024 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3206⟩,⟨⟨(R u13 Z678 13),Z4754,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u32 Z1577 32),Z6074,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),Z7165,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3439⟩,⟨⟨(R Z983 u81 81),Z5071,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,Z6366,Z1818,Z1818⟩,⟨(R Z2782 u117 117),(R Z7324 u37 37),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3651⟩⟩,⟨⟨⟨Z287,Z3985,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5272,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2146,(R (R Z6869 u52 52) u116 116),Z2146,Z2146⟩,⟨Z3052,Z7626,Z3052,Z3052⟩⟩,⟨⟨Z531,Z4461,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5768,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2343 u77 77),Z7055,(R Z2343 u77 77),(R Z2343 u77 77)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z742,Z4806,Z742,Z742⟩,⟨(R u32 Z1627 32),(R Z6137 u37 37),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2481 112),(R (R Z7207 u37 37) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3496⟩,⟨⟨Z1018,Z5116,Z1018,Z1018⟩,⟨(R u34 Z1943 34),(R Z6570 u37 37),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7375 u37 37),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z5128,Z1036,Z1036⟩,⟨Z1959,Z6594,Z1959,Z1959⟩,⟨(R Z2866 u52 52),(R (R Z7383 u52 52) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z295 u69 69),Z4017,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1242 96),Z5298,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,Z6892,Z2168,Z2168⟩,⟨(R Z3078 u52 52),(R (R (R Z7770 u37 37) u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4496,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5816,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2349 48),Z7063,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3317⟩,⟨⟨(R Z772 u77 77),Z4854,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1633 32),(R (R Z6146 u52 52) u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2487 112),(R Z7218 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1121,Z5152,Z1121,Z1121⟩,⟨(R u119 Z2015 119),(R (R Z6668 u52 52) u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2965,Z7537,Z2965,Z2965⟩⟩,⟨⟨Z332,Z4148,Z332,Z332⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5416,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2212,Z6946,Z2212,Z2212⟩,⟨Z3121,(R Z7800 u37 37),Z3121,Z3121⟩⟩,⟨⟨Z588,Z4621,Z588,Z588⟩,⟨(R u85 Z1507 85),Z5883,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2387 112),Z7102,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3352⟩,⟨⟨(R Z904 u2 2),Z4921,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1654 96),(R (R (R Z6210 u52 52) u74 74) u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7267 u37 37) u74 74),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3543⟩⟩,⟨⟨⟨Z180,Z3863,Z180,Z180⟩,⟨(R (R Z1170 u21 21) u55 55),Z5201,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u48 Z2050 48),(R Z6751 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2994,(R (R Z7556 u52 52) u116 116),Z2994,Z2994⟩⟩,⟨⟨Z372,Z4229,Z372,Z372⟩,⟨Z1360,Z5649,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z7009 u37 37),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3163,Z7824,Z3163,Z3163⟩⟩,⟨⟨(R u13 Z628 13),Z4713,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1556 96),Z6026,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),(R Z7151 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3418⟩,⟨⟨(R Z934 u81 81),Z5059,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6268,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2771,(R Z7291 u74 74),Z2771,Z2771⟩,Z3632⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u32 Z1203 32),Z5258,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2113,(R Z6848 u37 37),Z2113,Z2113⟩,⟨Z3032,(R Z7611 u37 37),Z3032,Z3032⟩⟩,⟨⟨Z472,Z4385,Z472,Z472⟩,⟨(R u89 Z1402 89),Z5720,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2287 112),(R Z7039 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3233 u55 55)⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4761,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1582 32),Z6090,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2468 48),(R Z7174 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3447⟩,⟨⟨Z989,Z5087,Z989,Z989⟩,⟨(R Z1866 u98 98),Z6384,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u119 Z2819 119),Z7330,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3764,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1070 85),Z5139,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1973 u98 98),(R (R (R Z6606 u37 37) u52 52) u116 116),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2927 113),Z7492,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,Z4033,Z300,Z300⟩,⟨(R u89 Z1281 89),Z5305,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6898,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3100 u116 116),(R Z7775 u37 37),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z559,Z4525,Z559,Z559⟩,⟨(R u96 Z1456 96),Z5849,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2359 48),Z7082,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3321⟩,⟨⟨Z777,Z4862,Z777,Z777⟩,⟨(R u32 Z1642 32),Z6151,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),(R Z7222 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨(R u85 Z1126 85),Z5164,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u119 Z2019 119),(R Z6723 u37 37),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2978,(R Z7541 u37 37),Z2978,Z2978⟩⟩,⟨⟨Z346,Z4165,Z346,Z346⟩,⟨Z1325,Z5464,Z1325,Z1325⟩,⟨Z2227,Z6962,Z2227,Z2227⟩,⟨Z3132,(R (R (R Z7806 u37 37) u52 52) u116 116),Z3132,Z3132⟩⟩,⟨⟨Z600,Z4656,Z600,Z600⟩,⟨(R u32 Z1522 32),Z5958,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2399,(R Z7137 u37 37),Z2399,Z2399⟩,Z3380⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4941,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),(R Z6216 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2686 49),(R (R (R Z7272 u52 52) u74 74) u116 116),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3575⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,⟨(R u85 Z1175 85),Z5221,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2065 112),(R (R (R Z6758 u52 52) u74 74) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2998,(R Z7597 u37 37),Z2998,Z2998⟩⟩,⟨⟨Z379,Z4249,Z379,Z379⟩,⟨(R Z1382 u25 25),Z5671,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2259 48),(R Z7015 u37 37),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3179,(R (R Z7834 u52 52) u116 116),Z3179,Z3179⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4733,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u96 Z1560 96),Z6046,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),Z7156,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3428⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5064,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1798,Z6282,Z1798,Z1798⟩,⟨Z2775,Z7313,Z2775,Z2775⟩,Z3639⟩⟩,⟨⟨⟨Z263,Z3886,Z263,Z263⟩,⟨(R u32 Z1212 32),Z5262,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2134,(R (R (R Z6857 u37 37) u52 52) u116 116),Z2134,Z2134⟩,⟨Z3043,Z7616,Z3043,Z3043⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4401,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5741,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u13 Z2311 13),(R Z7046 u74 74),(R u13 Z2311 13),(R u13 Z2311 13)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u13 Z735 13),Z4773,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1602 96),Z6106,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),(R Z7181 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3456⟩,⟨⟨Z1001,Z5097,Z1001,Z1001⟩,⟨(R (R Z1870 u98 98) u116 116),Z6422,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u119 Z2823 119),(R (R Z7364 u52 52) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3771,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5143,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1995,(R Z6626 u37 37),Z1995,Z1995⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7496,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z309,Z4053,Z309,Z309⟩,⟨(R u89 Z1287 89),Z5339,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2197,(R Z6908 u74 74),Z2197,Z2197⟩,⟨Z3105,Z7781,Z3105,Z3105⟩⟩,⟨⟨Z563,Z4569,Z563,Z563⟩,⟨Z1466,Z5859,Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R (R Z7089 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3327⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4883,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),(R Z6178 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2518 113),(R Z7258 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3531⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨(R u85 Z1130 85),Z5183,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2030,Z6734,Z2030,Z2030⟩,⟨Z2984,(R (R Z7546 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R Z350 u69 69),Z4177,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1333,Z5511,Z1333,Z1333⟩,⟨Z2231,Z6966,Z2231,Z2231⟩,⟨Z3144,(R Z7811 u37 37),Z3144,Z3144⟩⟩,⟨⟨(R Z613 u74 74),Z4673,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1532 32),Z5974,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2404 48),Z7142,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3392⟩,⟨⟨Z923,Z5002,Z923,Z923⟩,⟨(R u34 Z1723 34),(R Z6232 u74 74),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2743,(R (R (R Z7278 u52 52) u74 74) u116 116),Z2743,Z2743⟩,Z3613⟩⟩,⟨⟨⟨Z189,Z3873,Z189,Z189⟩,⟨(R u85 Z1185 85),Z5230,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2073 112),(R (R Z6773 u52 52) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,Z7602,Z3009,Z3009⟩⟩,⟨⟨Z400,Z4293,Z400,Z400⟩,⟨(R u89 Z1390 89),Z5692,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2273 112),Z7020,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3184⟩,⟨⟨Z671,Z4746,Z671,Z671⟩,⟨(R u32 Z1574 32),Z6051,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),(R (R Z7161 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3434⟩,⟨⟨Z968,Z5068,Z968,Z968⟩,⟨Z1814,Z6349,Z1814,Z1814⟩,⟨Z2779,Z7318,Z2779,Z2779⟩,Z3645⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3973,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1219 32),Z5266,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2141 34),Z6864,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3047,(R (R Z7621 u52 52) u116 116),Z3047,Z3047⟩⟩,⟨⟨Z518,Z4445,Z518,Z518⟩,⟨(R u32 Z1425 32),Z5745,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2335,(R Z7051 u74 74),Z2335,Z2335⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u13 Z739 13),Z4789,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1606 96),Z6120,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R Z7187 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3489⟩,⟨⟨(R Z1015 u52 52),Z5105,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6444,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u119 Z2833 119),(R (R (R Z7371 u37 37) u52 52) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5147,Z1114,Z1114⟩,⟨(R Z2002 u55 55),Z6642,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2946,(R Z7531 u37 37),Z2946,Z2946⟩⟩,⟨⟨(R Z321 u3 3),Z4104,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u89 Z1296 89),Z5368,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2205,(R Z6914 u74 74),Z2205,Z2205⟩,⟨Z3113,Z7788,Z3113,Z3113⟩⟩,⟨⟨Z569,Z4609,Z569,Z569⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5871,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2377 112),Z7098,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4905,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),(R Z6198 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2557 113),(R Z7263 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3538⟩⟩,⟨⟨⟨Z173,Z3859,Z173,Z173⟩,⟨Z1140,Z5189,Z1140,Z1140⟩,⟨(R u48 Z2044 48),(R (R Z6742 u52 52) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2989,Z7551,Z2989,Z2989⟩⟩,⟨⟨Z356,Z4212,Z356,Z356⟩,⟨(R u89 Z1340 89),Z5597,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2239,(R Z7001 u37 37),Z2239,Z2239⟩,⟨(R Z3155 u117 117),(R (R Z7818 u52 52) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u13 Z620 13),Z4693,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u96 Z1546 96),Z6002,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7146 u37 37) u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3397⟩,⟨⟨(R Z930 u81 81),Z5036,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6260,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2750,(R Z7284 u74 74),Z2750,Z2750⟩,Z3617⟩⟩,⟨⟨⟨Z193,Z3877,Z193,Z193⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5242,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6813,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3026,(R (R (R Z7606 u37 37) u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4349,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1398 89),Z5704,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2280 112),(R (R Z7025 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3207⟩,⟨⟨(R u13 Z679 13),Z4755,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u32 Z1578 32),Z6076,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),Z7166,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3441⟩,⟨⟨(R Z984 u81 81),Z5072,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u34 Z1819 34),(R Z6370 u37 37),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2783 u117 117),Z7325,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3671⟩⟩,⟨⟨⟨Z289,Z3989,Z289,Z289⟩,⟨(R u96 Z1235 96),Z5280,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u34 Z2154 34),(R (R Z6871 u52 52) u116 116),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3055,Z7630,Z3055,Z3055⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4485,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5785,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2344 u77 77),Z7059,(R Z2344 u77 77),(R Z2344 u77 77)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z749,Z4816,Z749,Z749⟩,⟨(R u32 Z1628 32),(R Z6138 u37 37),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),(R Z7208 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3498⟩,⟨⟨Z1021,Z5117,Z1021,Z1021⟩,⟨(R Z1948 u37 37),Z6576,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7376 u37 37),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31741 ok31741)
