import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s32146 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3277107) (lf 9224281846451064619030) (lf 2113546)) (node (lf 57727649128457) (lf 7527055291976643887128) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466157489704943750) (lf 8043708252224643252268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16242229442) (lf 747686059164614682) (lf 16242229442) (lf 16242229442))) (node (node (lf 42334217707533) (lf 3539297) (lf 9224416963235979001894) (lf 42334217707533)) (node (lf 1564847) (lf 7895918118056491204636) (lf 1564847) (lf 1564847)) (node (lf 112713566560397) (lf 7896161325630509187124) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056435) (lf 1157560357452955718) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 900827138327379996) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 6420223629252828135454) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907479) (lf 9372080998813587701818) (lf 65427317907479) (lf 65427317907479)) (node (lf 67627146502203) (lf 9076689871766028861448) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1302559) (lf 7527172381168909221904) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 7600869298665473605672) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1157516372826439688) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 891797393312530446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 7453367395972985421850) (lf 11208302727)) (node (lf 128105521160357) (lf 7527091320773662916632) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 7822257252446690033710) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361844068098120) (lf 1125988427864424474) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 918828892453707908) (lf 3457393) (lf 9224480031222948347974) (lf 918828892453707908)) (node (lf 16174686381) (lf 7379481341585722294300) (lf 16174686381) (lf 16174686381)) (node (lf 12322848423588720623686) (lf 8043681236124437119030) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 138555109834932) (lf 1157562559697469558) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 5972893719) (lf 954870335466537012) (lf 5972893719) (lf 5972893719)) (node (lf 4094124059) (lf 7822230222052832739358) (lf 4094124059) (lf 4094124059)) (node (lf 5973401625) (lf 9372081006510169096264) (lf 5973401625) (lf 5973401625)) (node (lf 1711438235534573660) (lf 6051207673089068548108) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 999903581619609750) (lf 6715317487938654404632) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 96718788214909369626001440) (lf 9297996775047603634216) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 882794047046451212) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 1107976775717404686) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110510650499207) (lf 3490121) (lf 7453232293481722200100) (lf 110510650499207)) (node (lf 1417261) (lf 7822338305145354944536) (lf 1417261) (lf 1417261)) (node (lf 58829174317131) (lf 9150548926545760272430) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980517037) (lf 1157562554194542628) (lf 16980517037) (lf 16980517037))) (node (node (lf 26939175854089) (lf 3219847) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 7822239228152575868956) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 9372062982216054931510) (lf 7583965201) (lf 7583965201)) (node (lf 140204310421687) (lf 6051207670890045292552) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 50031738740763) (lf 7895891089861657165840) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 7822320294045380313118) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 9371927890719907987540) (lf 16711884953) (lf 16711884953)) (node (lf 17114816735) (lf 9076536751577721241612) (lf 17114816735) (lf 17114816735))) (node (node (lf 95119098552453) (lf 7379409281792660979736) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445588753034933305504) (lf 9298086847040151207976) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 141298384551950) (lf 14967038111) (lf 14967038111)) (node (lf 3277083) (lf 1126035154961088526) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793297612932) (lf 3195219) (lf 9076843009546522525732) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 9371909843336049639448) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860459299010) (lf 7527172400960118521908) (lf 119860459299010) (lf 119860459299010)) (node (lf 15503843503) (lf 909834887673495620) (lf 15503843503) (lf 15503843503))) (node (node (lf 5704491033) (lf 3473791) (lf 5704491033) (lf 5704491033)) (node (lf 135802102669463) (lf 7822338307344378200092) (lf 135802102669463) (lf 135802102669463)) (node (lf 729173) (lf 7896161328929044070458) (lf 729173) (lf 729173)) (node (lf 16712130793) (lf 7453223270889304653832) (lf 16712130793) (lf 16712130793))) (node (node (lf 981871590655615122) (lf 7379409277394614468624) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091037) (lf 7527046293573482151976) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 9372081028500401651824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 9224263826554996965388) (lf 3187075) (lf 3187075))) (node (node (lf 127005875314855) (lf 7600815246673852039192) (lf 127005875314855) (lf 127005875314855)) (node (lf 954873085387358340) (lf 9372080988917983051816) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2105567) (lf 747686058896179222) (lf 2105567) (lf 2105567)) (node (lf 3227943) (lf 7305658333195195957270) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 7305649328194964455450) (lf 1204359)) (node (lf 97318121824421) (lf 8043564126041450856472) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 9371900847131911159852) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 891801247240732698) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270329483274) (lf 3260771) (lf 9076689904751377694788) (lf 9887797121270329483274)) (node (lf 3288719377) (lf 9297870667660967264284) (lf 3288719377) (lf 3288719377)) (node (lf 14027432077) (lf 8043744285419708792884) (lf 14027432077) (lf 14027432077)) (node (lf 16712097973) (lf 1107996566926999585) (lf 16712097973) (lf 16712097973))) (node (node (lf 100615985488019) (lf 963877533110681628) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639513) (lf 7895963155152276619294) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 7896161336625625464904) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140467) (lf 9076842994153359736840) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52231030431771) (lf 9371873810140984098832) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325167) (lf 7379517376979811090472) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 909815644542287880) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 1125984577425457166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 7453376403172240179226) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 9297978751853001097240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 7822320302841473335342) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 1157516374705487908) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789811215) (lf 3211639) (lf 9224480049914646020200) (lf 43432789811215)) (node (lf 3959873589) (lf 6862999529118679597084) (lf 3959873589) (lf 3959873589)) (node (lf 13893198023) (lf 7822347328837284118582) (lf 13893198023) (lf 13893198023)) (node (lf 66528440148023) (lf 7305541231908302716936) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119309428007049) (lf 981896882039767116) (lf 119309428007049) (lf 119309428007049)) (node (lf 67624193450011) (lf 7822239229252087496734) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 9372081008709192351820) (lf 8120901705) (lf 8120901705)) (node (lf 1711438235534327868) (lf 6051225687487578062860) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 270361) (lf 7600761203478323494936) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 7822320299542938452008) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 909815644810723340) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 1044942872669356046) (lf 3211543) (lf 3211543)))) (node (node (node (lf 84122371432581) (lf 3260747) (lf 7305793448880598712356) (lf 84122371432581)) (node (lf 1351112876781576204) (lf 9371864807339775852568) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 58829040082955) (lf 9372026949020989390894) (lf 58829040082955) (lf 58829040082955)) (node (lf 16913399980) (lf 891803996489564198) (lf 16913399980) (lf 16913399980))) (node (node (lf 82209907429036952849072140) (lf 3342715) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7986421815) (lf 9371765730346996776988) (lf 7986421815) (lf 7986421815)) (node (lf 14027432137) (lf 8855337977568157040698) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363734) (lf 9224047651573859532808) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10404369013426366930954) (lf 9297843639466133225488) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107765) (lf 8043708244528061857822) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978123) (lf 9371927891819419615318) (lf 67626206978123) (lf 67626206978123)) (node (lf 17114783935) (lf 7453232280287582666764) (lf 17114783935) (lf 17114783935))) (node (node (lf 94569275629700) (lf 7895918115857467949080) (lf 94569275629700) (lf 94569275629700)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 141300532297742) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 7305604289999667413014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1812045835) (lf 3342675) (lf 7453367402570055188518) (lf 1812045835)) (node (lf 12684992677) (lf 9371927857734559154200) (lf 12684992677) (lf 12684992677)) (node (lf 51132458688581) (lf 8043681235024925491252) (lf 51132458688581) (lf 51132458688581)) (node (lf 131956832059566) (lf 1107993268392067105) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 151738242203672) (lf 878288798419763216) (lf 151738242203672) (lf 151738242203672)) (node (lf 135801968320663) (lf 8043708243428550230044) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368581) (lf 8043744288718243676218) (lf 14564368581) (lf 14564368581)) (node (lf 16712016057) (lf 7231871349203642138632) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286173) (lf 8043492064049366286352) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 6715398561528040243240) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253801626) (lf 141303753916449) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3252619) (lf 9076842996352382992396) (lf 3252619) (lf 3252619))) (node (node (lf 1035923583082487942) (lf 6420241640352802766872) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762757857351) (lf 7379508371979579588652) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 1157533965952270358) (lf 2105565) (lf 2105565)) (node (lf 3424553) (lf 9224119716864478986262) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9463472261) (lf 3473723) (lf 9224110711864247484442) (lf 9463472261)) (node (lf 97318121824393) (lf 7527082313574408159256) (lf 97318121824393) (lf 97318121824393)) (node (lf 57730333745221) (lf 7527082325669036064814) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1044919782924886042) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 3211625) (lf 9076843027138708570180) (lf 112710479126669)) (node (lf 7583703081) (lf 8043537106642709839900) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 9371927873127721943092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980582613) (lf 1126010965704917025) (lf 16980582613) (lf 16980582613))) (node (node (lf 7895918115861830975622) (lf 963877533244899358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622839) (lf 8043555122140730982430) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101206) (lf 8855401035659521736776) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204578660539) (lf 738667307118739468) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550798358) (lf 9371900831738748370960) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516153) (lf 8855256902879259574312) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 1157560353292206088) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 909817289648668686) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 8560199061995336056858) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 8043618169236979400728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 7822347324439237607470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621465800) (lf 891802896977936420) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 43433863536651) (lf 3375481) (lf 43433863536651) (lf 43433863536651)) (node (lf 20535787574) (lf 7822230220953321111580) (lf 20535787574) (lf 20535787574)) (node (lf 5436465229) (lf 8043744286519220420662) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537855774774) (lf 747672307484442632) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 972878685320454280) (lf 5756068777307456864272) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845873339) (lf 7379535385880762466334) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 9371927887421373104206) (lf 14564384969) (lf 14564384969)) (node (lf 2072765) (lf 7453178237092054122508) (lf 2072765) (lf 2072765))) (node (node (lf 1319065) (lf 9150287705672744402968) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 9371846801737359360040) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 1107974028415385612) (lf 6375989279) (lf 6375989279)) (node (lf 3375385) (lf 1044943972181000206) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261111941) (lf 3391821) (lf 9224254832549881741348) (lf 110512261111941)) (node (lf 11879686285) (lf 9298086838244058185752) (lf 11879686285) (lf 11879686285)) (node (lf 58829979607051) (lf 7600878312461798129716) (lf 58829979607051) (lf 58829979607051)) (node (lf 17114734823) (lf 1044926383820439590) (lf 17114734823) (lf 17114734823))) (node (node (lf 792721505079361672) (lf 3441021) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3691307031) (lf 8043618171436002656284) (lf 3691307031) (lf 3691307031)) (node (lf 14027399313) (lf 7822338323837052616762) (lf 14027399313) (lf 14027399313)) (node (lf 9372063017957162926262) (lf 7305604282303086018568) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 120407194837147) (lf 6862891436130552741904) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 8043744273325080887326) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195851) (lf 9150666044325327929434) (lf 67626341195851) (lf 67626341195851)) (node (lf 1056893) (lf 7305793435686459179020) (lf 1056893) (lf 1056893))) (node (node (lf 30239724216359) (lf 9297870665461944008728) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521466949) (lf 8855419032465845207080) (lf 178126521466949) (lf 178126521466949)) (node (lf 761889) (lf 127554154201102) (lf 761889) (lf 761889)) (node (lf 3522847) (lf 6125057705276382412822) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033385995) (lf 3391835) (lf 7453376409769309945894) (lf 5033385995)) (node (lf 1360121175547961382) (lf 6346391615862070296604) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 100344237589254090412032012) (lf 7822338320538517733428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657395039200477232) (lf 1126007669787672644) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 47830836387863) (lf 878288798956634136) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107986675685179542) (lf 9371900838335818137628) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401671) (lf 9150566947541339553850) (lf 5973401671) (lf 5973401671)) (node (lf 69827377979483) (lf 9076545756577952743432) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 51129237069837) (lf 8043564121643404345360) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 7822203205952626606120) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967331803290) (lf 141296371089416) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3318163) (lf 747680004065902606) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 7600833261072361553944) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 7896017206044386557996) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 1107967979624341526) (lf 1777825) (lf 1777825)) (node (lf 3457325) (lf 9076680872263355498518) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221601413) (lf 3440961) (lf 8560036932408750424090) (lf 13221601413)) (node (lf 128104447402121) (lf 8043591147639215128600) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 9371756733043346669614) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 1107970178647597082) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774704907479523460) (lf 3391851) (lf 9076707920249398837318) (lf 774704907479523460)) (node (lf 11879702673) (lf 8043555121041219354652) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534087) (lf 8043618185729653817398) (lf 52232104534087) (lf 52232104534087)) (node (lf 138555110080724) (lf 1108013062487457896) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 7896026205551422750854) (lf 918841537910636588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416524441) (lf 6715425577628246376478) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 9371927884122838220872) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 909804095508955148) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 855771900802187414) (lf 6198808653873847435288) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 499745) (lf 7600896320263237877800) (lf 499745) (lf 499745)) (node (lf 14832738461) (lf 725164211797442572) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 882796790993436686) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728896521) (lf 3342663) (lf 9224416956638909235226) (lf 1188989886728896521)) (node (lf 12483674284) (lf 7896107267041817853976) (lf 12483674284) (lf 12483674284)) (node (lf 8560262142083443769480) (lf 8043735274921919152174) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621220008) (lf 909817293339967524) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 9961593105863934074890) (lf 3473785) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 434213) (lf 9371756723147742019612) (lf 434213) (lf 434213)) (node (lf 7583965261) (lf 9298140897932261146678) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672231) (lf 1044909887320080392) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 50029725442059) (lf 6641512492847125954576) (lf 50029725442059) (lf 50029725442059)) (node (lf 1126004373065261210) (lf 8855274911780210950174) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 8043744303011894837332) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893308837950) (lf 7231862344203410636812) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 160531650773029) (lf 6346391613663047041048) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105529) (lf 8043699242826365239336) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 88521021014030) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 1107996566926999566) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261243017) (lf 3359055) (lf 9224263839749136498724) (lf 110512261243017)) (node (lf 1417381) (lf 9298113859841822457880) (lf 1417381) (lf 1417381)) (node (lf 12175328519692063694858) (lf 7379535397975390371892) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 17114734767) (lf 1157562554328760358) (lf 17114734767) (lf 17114734767))) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 9371783744745506291740) (lf 65424633159703) (lf 65424633159703)) (node (lf 22683500628) (lf 8855364999165921312826) (lf 22683500628) (lf 22683500628)) (node (lf 13872528070710259417144) (lf 9224065665972369047560) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 102815008776339) (lf 6198817656675055681552) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058221) (lf 9371927861033094037534) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 9372063002007264231514) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 9224254819355742208012) (lf 2105597) (lf 2105597))) (node (node (lf 161631833538599) (lf 6641584554839210524696) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111747289221) (lf 9298239969427482083368) (lf 117111747289221) (lf 117111747289221)) (node (lf 106390194915959185433296928) (lf 141304022384654) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 8560027923010472411158) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42333143932939) (lf 3440993) (lf 8560199068592405823526) (lf 42333143932939)) (node (lf 1450159) (lf 7379409283991684235292) (lf 1450159) (lf 1450159)) (node (lf 14027432139) (lf 9371864822732938641460) (lf 14027432139) (lf 14027432139)) (node (lf 1974481) (lf 1044943972181000225) (lf 1974481) (lf 1974481))) (node (node (lf 1252047979033116695) (lf 1135014318682636312) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655861) (lf 9298140883638609985564) (lf 3825655861) (lf 3825655861)) (node (lf 6376054807) (lf 9298239979323086733370) (lf 6376054807) (lf 6376054807)) (node (lf 68727731871803) (lf 9076680864566774104072) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990879889489084556) (lf 7896026197850478526480) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325111) (lf 9297942731852075089960) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 738678858701897736) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 1125982378402168846) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128487) (lf 6641611576436974796824) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466157489772093634) (lf 8043618180232095678508) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2900074) (lf 1125988427595989014) (lf 2900074) (lf 2900074)) (node (lf 3457327) (lf 9076689879462610255894) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 1106053) (lf 3309875) (lf 9224416954439885979670) (lf 1106053)) (node (lf 89462576903014139050622984) (lf 7600842268271616311320) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 1157516374034399258) (lf 1908967) (lf 1908967))) (node (node (lf 42334217805837) (lf 3162467) (lf 9224480013630762303526) (lf 42334217805837)) (node (lf 12819226791) (lf 8043492070646436053020) (lf 12819226791) (lf 12819226791)) (node (lf 14832738507) (lf 8043735278220454035508) (lf 14832738507) (lf 14832738507)) (node (lf 16846348531) (lf 1126008769299300422) (lf 16846348531) (lf 16846348531))) (node (node (lf 118208171548823) (lf 918841536836894748) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639541) (lf 6715371534432717832222) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 9371864833728054919240) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306041455445885018) (lf 8560199052099731406856) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 17044242358287) (lf 7822320286348798918672) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 7822230227550390878248) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 882794046778015752) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 909811792090447886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 8560172040397571784730) (lf 13355786375)) (node (lf 128104447385737) (lf 7600878297068635340824) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 8043618181331607306286) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098088) (lf 1157562553523453978) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 17043571204107) (lf 3482023) (lf 9076843030437243453514) (lf 17043571204107)) (node (lf 11879653521) (lf 7822203199355556839452) (lf 11879653521) (lf 11879653521)) (node (lf 100948774286038799349235726) (lf 8855337975369133785142) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 5534653800828964536328) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210760) (lf 963877534855512118) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8254890043) (lf 7896017198347805163550) (lf 8254890043) (lf 8254890043)) (node (lf 5973385289) (lf 8043708269816829296716) (lf 5973385289) (lf 5973385289)) (node (lf 1711438235534573628) (lf 6124994649384040972300) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 1318945) (lf 6862891440528599253016) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 9371783751342576058408) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 1157532865769537548) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 1125991174495322126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92919001325703) (lf 3162443) (lf 8560036937906308562980) (lf 92919001325703)) (node (lf 26941055082509) (lf 7896125281440327368728) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435877294091) (lf 9371909855430677545006) (lf 43435877294091) (lf 43435877294091)) (node (lf 16174915757) (lf 882796790993436705) (lf 16174915757) (lf 16174915757))) (node (node (lf 26939175837705) (lf 3244411) (lf 26939175837705) (lf 26939175837705)) (node (lf 103366442524836) (lf 7896026204447548293148) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448525) (lf 9372080996614564446262) (lf 14027448525) (lf 14027448525)) (node (lf 135805995245751) (lf 7231799291609604079624) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50031738707979) (lf 8043465042451602014224) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 8043681222930297585694) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 9372026969911710318676) (lf 1794139) (lf 1794139)) (node (lf 17114816703) (lf 9224110704167666089996) (lf 17114816703) (lf 17114816703))) (node (node (lf 99517145063557) (lf 7526983234382605828120) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 9371873823335123632168) (lf 1614019) (lf 1614019)) (node (lf 17114587343) (lf 107762944606222) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 6051225692985136201750) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793767399558) (lf 3227987) (lf 9224416962136467374116) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 8855419023669752184856) (lf 11879686309) (lf 11879686309)) (node (lf 119860593516738) (lf 7600959377255090946100) (lf 119860593516738) (lf 119860593516738)) (node (lf 17114456239) (lf 1044942872669356065) (lf 17114456239) (lf 17114456239))) (node (node (lf 5704687641) (lf 3506559) (lf 5704687641) (lf 5704687641)) (node (lf 105015642742935) (lf 7896125283639350624284) (lf 105015642742935) (lf 105015642742935)) (node (lf 761941) (lf 8043735281518988918842) (lf 761941) (lf 761941)) (node (lf 16712130777) (lf 8560027915313891016712) (lf 16712130777) (lf 16712130777))) (node (node (lf 981886983952629915) (lf 7600770206279531741200) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 7600833269868454576168) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 9372081032898448162936) (lf 138003676356763) (lf 138003676356763)) (node (lf 3195139) (lf 8560199054298754662412) (lf 3195139) (lf 3195139))) (node (node (lf 127004935774343) (lf 7822176175558769311768) (lf 127004935774343) (lf 127004935774343)) (node (lf 954875284410613892) (lf 6641611587432091074604) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1826977) (lf 1157516373765963798) (lf 1826977) (lf 1826977)) (node (lf 3260711) (lf 7453232285785140805654) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 7453223280784909303834) (lf 1597575)) (node (lf 101716168335525) (lf 9371729699350954491928) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 9298140892434703007788) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023655) (lf 1157533966220705818) (lf 2023655) (lf 2023655))) (node (node (lf 86321394720901) (lf 3309923) (lf 8560199085085080240196) (lf 86321394720901)) (node (lf 3288703017) (lf 9371657643955939688476) (lf 3288703017) (lf 3288703017)) (node (lf 14832738501) (lf 9298122882434240004148) (lf 14832738501) (lf 14832738501)) (node (lf 16980533461) (lf 1107996569813041226) (lf 16980533461) (lf 16980533461))) (node (node (lf 118208171532435) (lf 981891931620196380) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 8043537107742221467678) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 8043735289215570313288) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067229371) (lf 9224416946743304585224) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 34636696838159) (lf 7896161305839299887120) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 7527091329569755938856) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 1044909887320236040) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 747687700647411726) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3293509) (lf 8560181047596826542106) (lf 1122313)) (node (lf 8560118009301034123428) (lf 9371765728147973521432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 8855337970971087274030) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 882795691481792545) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (node (lf 168229171806260) (lf 7379508363183486566428) (lf 168229171806260) (lf 168229171806260)) (node (lf 14966972619) (lf 7896134305132256542774) (lf 14966972619) (lf 14966972619)) (node (lf 69826975031351) (lf 7453115184498247565320) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828750302635278472) (lf 1135023667417153620) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8254873627) (lf 7896026205547059920926) (lf 8254873627) (lf 8254873627)) (node (lf 5973286937) (lf 7896161339924160348238) (lf 5973286937) (lf 5973286937)) (node (lf 2072827) (lf 6125012663782550487052) (lf 2072827) (lf 2072827))) (node (node (lf 270353) (lf 7822122132363240767512) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 7896107275837910876200) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 909804099200434188) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 1107993268392067086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110510650499205) (lf 3293515) (lf 7453367401470543560740) (lf 110510650499205)) (node (lf 1351112876580175884) (lf 7822347312344609701912) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 58829979639883) (lf 9372062977818008420398) (lf 58829979639883) (lf 58829979639883)) (node (lf 16107798700) (lf 1157533967026012198) (lf 16107798700) (lf 16107798700))) (node (node (lf 82209907429036952849072136) (lf 3375485) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424767508519) (lf 7379535384781250838556) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 9150485882748046737466) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968363702) (lf 6051225685288554807304) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10404369013426501148682) (lf 9371630615761105649680) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094009373) (lf 7896161313535881281566) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978075) (lf 9150666042126304673878) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881521099733975230) (lf 8560036924712169029644) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 98967322140804) (lf 8043492068447412797464) (lf 98967322140804) (lf 98967322140804)) (node (lf 46734412161093) (lf 8855401018067335692328) (lf 46734412161093) (lf 46734412161093)) (node (lf 778321) (lf 111055640731662) (lf 778321) (lf 778321)) (node (lf 3408159) (lf 7453178242589612261398) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3359063) (lf 8560172046994641551398) (lf 5033271307)) (node (lf 11611185293) (lf 9372026936926361485336) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 9298059832039456702516) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084542638) (lf 1107993271278157892) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 151738242203676) (lf 918841536031588368) (lf 151738242203676) (lf 151738242203676)) (node (lf 855785096552431766) (lf 7896161312436369653788) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832804037) (lf 9298122885732774887482) (lf 14832804037) (lf 14832804037)) (node (lf 9445854497302006923448) (lf 7305658325498614562824) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1946378253) (lf 9150296708473952649232) (lf 1946378253) (lf 1946378253)) (node (lf 8523341883) (lf 7379481348182792060968) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051418) (lf 137449759055994) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3260675) (lf 9224479999337111142412) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981128999046) (lf 6641602569237720039448) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179225630408775) (lf 7527082324569524437036) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810593) (lf 909815645481811990) (lf 1810593) (lf 1810593)) (node (lf 3457321) (lf 7305793441184017317910) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 7231871359099246788634) (lf 11074084997)) (node (lf 128104984289447) (lf 7600869289869380583448) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 7600869301964008489006) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1044923634571608090) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3309929) (lf 9224416979728653418564) (lf 112711552868493)) (node (lf 7583703057) (lf 6641602571436743295004) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 9372026952319524274228) (lf 1695823) (lf 1695823)) (node (lf 16980582581) (lf 1126010968322555978) (lf 16980582581) (lf 16980582581))) (node (node (lf 7896026205551489900690) (lf 981891931754414110) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622761) (lf 7822203200455068467230) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270018969750) (lf 9150548940839411433544) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 138005018534075) (lf 747674506507698188) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 86441664369572614550798350) (lf 9372026932528314974224) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516145) (lf 9150404808059149271080) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 1125988426656464904) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 1044925280483049486) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 9076707896060143026202) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 7527172385566955733016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 8043708253324154880046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621465768) (lf 1157533966891794468) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 43433863667727) (lf 3408249) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 7896017197248293535772) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 8855401025763917086774) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672243) (lf 882780298318823432) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1269787) (lf 5829855753602429288464) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 7527109338470707314718) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 9372026966613175435342) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 9076491715581447454732) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 9297861658262689251352) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 7600977385056530694184) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 1125988426924900364) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 1107994367903711246) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001391241) (lf 3457357) (lf 7453376408669798318116) (lf 92919001391241)) (node (lf 1450157) (lf 9371873814539030609944) (lf 1450157) (lf 1450157)) (node (lf 12175256455500821782538) (lf 7822239241346715402292) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175128783) (lf 1157552658723962918) (lf 16175128783) (lf 16175128783))) (node (node (lf 936836693155217544) (lf 3473789) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7986405415) (lf 8855274910680699322396) (lf 7986405415) (lf 7986405415)) (node (lf 16174948497) (lf 8043699252721969889338) (lf 16174948497) (lf 16174948497)) (node (lf 9372058511608756486326) (lf 7453178234893030866952) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 102814874558611) (lf 7379400270195359711248) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 8855419026968287068190) (lf 12685107373) (lf 12685107373)) (node (lf 8255135819) (lf 9298239996915272777818) (lf 8255135819) (lf 8255135819)) (node (lf 1056889) (lf 7453367388276404027404) (lf 1056889) (lf 1056889))) (node (node (lf 1324087980348211239) (lf 9371657641756916432920) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 9150566937645734903848) (lf 117111747322053) (lf 117111747322053)) (node (lf 729121) (lf 141302814277646) (lf 729121) (lf 729121)) (node (lf 3178789) (lf 7231862349700968775702) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3318163) (lf 8560181054193896308774) (lf 1155085)) (node (lf 1360121175547961358) (lf 6420178592157042720796) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12249052440094493458444) (lf 7896125296833490157620) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13577380161131920359472) (lf 909835981346619425) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47832447000599) (lf 878294296514854936) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 8043744272225569259548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401623) (lf 9298140900131284402234) (lf 5973401623) (lf 5973401623)) (node (lf 69827377979451) (lf 9224119709167897591816) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736280076) (lf 7379508356586416799760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 7895990182247599030312) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 725162012505718792) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 882787994900283406) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174565) (lf 7822194189957278826520) (lf 31338833174565) (lf 31338833174565)) (node (lf 113812943986823) (lf 8043591158634331406380) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105553) (lf 1107974029086474262) (lf 2105553) (lf 2105553)) (node (lf 3506477) (lf 9224254824853300346902) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13221798021) (lf 3473729) (lf 9076545766473557393434) (lf 13221798021)) (node (lf 97318121808009) (lf 9297969744653746339864) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 7896026214343152943150) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 1107974029354909722) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918820095555379332) (lf 3285391) (lf 9224281872839343685702) (lf 918820095555379332)) (node (lf 16174686383) (lf 9297933718055750565916) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 9150422830154240180278) (lf 43435743043599) (lf 43435743043599)) (node (lf 138555110080692) (lf 1157560359734657128) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 1253401) (lf 954870334929666092) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 6862999530218191224862) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 9298239987019668127816) (lf 5973401685) (lf 5973401685)) (node (lf 1135045111048782010) (lf 1044912086343335948) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 999887088878043286) (lf 6346382606463792283672) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 466993) (lf 8043618178033072422952) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 738678858970333196) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 891803990382395406) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989886728962057) (lf 3375433) (lf 9224480007033692536858) (lf 1188989886728962057)) (node (lf 1425580) (lf 8043681219631762702360) (lf 1425580) (lf 1425580)) (node (lf 8560262142083443753096) (lf 9298113871936450363438) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255266891) (lf 1044925284308811812) (lf 8255266891) (lf 8255266891))) (node (node (lf 9961593105864873598986) (lf 3506553) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825639461) (lf 6863008536317934354460) (lf 3825639461) (lf 3825639461)) (node (lf 5436448785) (lf 9150666024534118629430) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672215) (lf 1107960283042791432) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738724379) (lf 7379382255796850196496) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 9150422816960100646942) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 9298122900026426048596) (lf 14564368537) (lf 14564368537)) (node (lf 17114816759) (lf 7305649320498383061004) (lf 17114816759) (lf 17114816759))) (node (node (lf 160532187643941) (lf 6420178589958019465240) (lf 160532187643941) (lf 160532187643941)) (node (lf 1450145) (lf 9371864816135868874792) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 90162369667086) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 1126010965704917006) (lf 3522841) (lf 3522841)))) (node (node (node (lf 6198790635083801870468) (lf 3457359) (lf 8560199067492894195748) (lf 6198790635083801870468)) (node (lf 12684992653) (lf 9371900836136794882072) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 7527109350565335220276) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174932143) (lf 891820483057057825) (lf 16174932143) (lf 16174932143))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 7527172387765978988572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 22683533396) (lf 9150512904345811009594) (lf 22683533396) (lf 22683533396)) (node (lf 13872528070710259286072) (lf 6125057697579801018376) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120409073901723) (lf 6346391609265000529936) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 9372026940224896368670) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 9372081016405773746266) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 7453376395475658784780) (lf 2105593) (lf 2105593))) (node (node (lf 100617059377319) (lf 6715371531134182948888) (lf 100617059377319) (lf 100617059377319)) (node (lf 954875284611965122) (lf 9372026945722454507560) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827037) (lf 725164212468531222) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 9076536757075279380502) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42334217674763) (lf 3473761) (lf 9076707902657212792870) (lf 42334217674763)) (node (lf 11879702695) (lf 7526983236581629083676) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 7822347327737772490804) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974449) (lf 1044943976006484038) (lf 1974449) (lf 1974449))) (node (node (lf 87421443301523) (lf 878288799225069596) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 9371927859933582409756) (lf 3825655833) (lf 3825655833)) (node (lf 7986667591) (lf 9372026955618059157562) (lf 7986667591) (lf 7986667591)) (node (lf 69827243630683) (lf 9224254817156718952456) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 990895282853224602) (lf 8043600150440423374864) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 9371729708147047514152) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 747672307484598280) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 738675003700232206) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999399) (lf 6715398552731947221016) (lf 57728185999399) (lf 57728185999399)) (node (lf 7896134315035445444742) (lf 7822320301741961707564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 1157562553255018518) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 9224263832052555104278) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1204357) (lf 3326259) (lf 6125057707475405668378) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 7822203197156533583896) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120453701) (lf 8043735273822407524396) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 882794047985975322) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997286160605194) (lf 3195235) (lf 7453376426261984362564) (lf 9887652997286160605194)) (node (lf 3288719405) (lf 8855148809891132719132) (lf 3288719405) (lf 3288719405)) (node (lf 13758980237) (lf 9298113875234985246772) (lf 13758980237) (lf 13758980237)) (node (lf 16980582643) (lf 1157562556476244038) (lf 16980582643) (lf 16980582643))) (node (node (lf 118207768879239) (lf 927848736091652124) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825541145) (lf 6862945487022662680606) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 9298086864632337252424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13946297033705294348346) (lf 9076707886164538376200) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52228882915351) (lf 7822347307946563190800) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 7896017203845363302440) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 891801246032773128) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 1044919782924828686) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 9076680874462378754074) (lf 11208417415)) (node (lf 128104984289417) (lf 7822239225953552613400) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906183) (lf 7527172397661583638574) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 747687700647411745) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 25839664226315) (lf 3506545) (lf 9224416983027188301898) (lf 25839664226315)) (node (lf 16174686377) (lf 8043564128240474112028) (lf 16174686377) (lf 16174686377)) (node (lf 14027448523) (lf 9150485880549023481910) (lf 14027448523) (lf 14027448523)) (node (lf 69827109511255) (lf 6124949611188743929864) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 101715094462601) (lf 981891933365026870) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341787) (lf 8043591150937750011934) (lf 4228341787) (lf 4228341787)) (node (lf 8120901717) (lf 9298113888429124780108) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227422780) (lf 7231799293808627335180) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270367) (lf 7379400274593406222360) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 7527172394363048755240) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 891801246301208588) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 891820483057057806) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110511187370119) (lf 3195211) (lf 9076545771971115532324) (lf 110511187370119)) (node (lf 11068316686594672459788) (lf 8043699234030272217112) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829979623499) (lf 9298140893534214635566) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980222125) (lf 882796797234806822) (lf 16980222125) (lf 16980222125))) (node (node (lf 44533509398537) (lf 3277179) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 8043600157037493141532) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 7822320309438543102010) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 7305586267904576503816) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10404224882845128286218) (lf 8855121781696298680336) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094074925) (lf 7822338308443889827870) (lf 4094074925) (lf 4094074925)) (node (lf 8255152219) (lf 9372081013107238862932) (lf 8255152219) (lf 8255152219)) (node (lf 140204578693311) (lf 7231871351402665394188) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 99517413499013) (lf 7600770210677578252312) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 7896161319033439420456) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 141300398063630) (lf 14966972575) (lf 14966972575)) (node (lf 3490077) (lf 6125012669280108625942) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793767399556) (lf 3277139) (lf 9224480012531250675748) (lf 7379454317793767399556)) (node (lf 11879686285) (lf 9150566928849641881624) (lf 11879686285) (lf 11879686285)) (node (lf 1679437) (lf 7822320306140008218676) (lf 1679437) (lf 1679437)) (node (lf 139654084739278) (lf 1044942876494856260) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 5704687645) (lf 3539327) (lf 5704687645) (lf 5704687645)) (node (lf 135802505322663) (lf 8043699236229295472668) (lf 135802505322663) (lf 135802505322663)) (node (lf 696389) (lf 9298113878533520130106) (lf 696389) (lf 696389)) (node (lf 16712130745) (lf 9076536749378697986056) (lf 16712130745) (lf 16712130745))) (node (node (lf 981886983818403986) (lf 7822131135164449013776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341815) (lf 7822194198753371848744) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 88520082333708) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 9076707888363561631756) (lf 3219847) (lf 3219847))) (node (node (lf 819750800968704134) (lf 7895963151853741735960) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1630279) (lf 7379481350381815316524) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 882794047717539862) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 8560036930209727168534) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 8560027925209495666714) (lf 1597587)) (node (lf 92919941079177) (lf 6715425574329711493144) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 9372026947921477763116) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892551) (lf 909811792090505242) (lf 1892551) (lf 1892551))) (node (node (lf 112709673787525) (lf 3342691) (lf 9076707919149887209540) (lf 112709673787525)) (node (lf 3288702993) (lf 6641584557038233780252) (lf 3288702993) (lf 3288702993)) (node (lf 13758931085) (lf 9371909858729212428340) (lf 13758931085) (lf 13758931085)) (node (lf 16980533429) (lf 1107996567665557578) (lf 16980533429) (lf 16980533429))) (node (node (lf 118209782210711) (lf 1135014318951071772) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 6862963501421172195358) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101254) (lf 9298113886230101524552) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578857179) (lf 9224479997138087886856) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 52228882882575) (lf 8043735258429244735504) (lf 52228882882575) (lf 52228882882575)) (node (lf 9371806279240076607646) (lf 7822239234749645635624) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353243) (lf 1044923633363648520) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 882795691481792526) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 9076689881661633511450) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 7600896311467144855576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 9150485876150976970798) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 882795697723179044) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 20535754804) (lf 7527082315773431414812) (lf 20535754804) (lf 20535754804)) (node (lf 14966972615) (lf 7896161326730020814902) (lf 14966972615) (lf 14966972615)) (node (lf 1684415537923153974) (lf 9076428662987640897544) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 972865490711134344) (lf 1144046259834699888) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104751533025091610) (lf 8043600158137004769310) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 9371900865823608832078) (lf 8120901657) (lf 8120901657)) (node (lf 16980599005) (lf 7231817308207136849932) (lf 16980599005) (lf 16980599005))) (node (node (lf 1319071) (lf 7895909108658213191704) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 8043681228427855724584) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 1044923633632083980) (lf 6376054815) (lf 6376054815)) (node (lf 3293463) (lf 1126007667169984526) (lf 3293463) (lf 3293463)))) (node (node (node (lf 92919001325701) (lf 3342667) (lf 8560172045895129923620) (lf 92919001325701)) (node (lf 11068316686594672459788) (lf 7896134288639582126104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081278475) (lf 7379517383576880857140) (lf 50033081278475) (lf 50033081278475)) (node (lf 138554572898476) (lf 909818394999078950) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309031) (lf 7527109337371195686940) (lf 4228309031) (lf 4228309031)) (node (lf 14027432081) (lf 9298059835337991585850) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968232630) (lf 6125012661583527231496) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 87421711769747) (lf 5829873768000938803216) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107757) (lf 8043735266125826129950) (lf 8389107757) (lf 8389107757)) (node (lf 8255168603) (lf 9372026971011221946454) (lf 8255168603) (lf 8255168603)) (node (lf 2105473) (lf 9076545758776975998988) (lf 2105473) (lf 2105473))) (node (node (lf 98967590576260) (lf 8855148807692109463576) (lf 98967590576260) (lf 98967590576260)) (node (lf 178125984563269) (lf 9150548923247225389096) (lf 178125984563269) (lf 178125984563269)) (node (lf 761945) (lf 111061479538702) (lf 761945) (lf 761945)) (node (lf 3440927) (lf 8559982887014198624278) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1812062219) (lf 3424599) (lf 9076680881059448520742) (lf 1812062219)) (node (lf 12684992653) (lf 9372080980121890029592) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 9371846808334429126708) (lf 44535388872717) (lf 44535388872717)) (node (lf 139653413453998) (lf 1157560357318737988) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1237015) (lf 981891930814890000) (lf 1237015) (lf 1237015)) (node (lf 1107989974287311014) (lf 8043735265026314502172) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120960776315076) (lf 9371909862027747311674) (lf 120960776315076) (lf 120960776315076)) (node (lf 2056315) (lf 7453232278088559411208) (lf 2056315) (lf 2056315))) (node (node (lf 4093878299) (lf 6862945479326081286160) (lf 4093878299) (lf 4093878299)) (node (lf 4228309039) (lf 7527055300772736909352) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 725156514947497992) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 693636807732150286) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531652230) (lf 7379472332187444281368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167279687) (lf 7600869300864496861228) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777873) (lf 1044923634303172630) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 7453367393773962166294) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 13221568645) (lf 3375425) (lf 7305658335394219212826) (lf 13221568645)) (node (lf 101716168335497) (lf 7822230218754297856024) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 7822230230848925761582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 1044919784603189274) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3342697) (lf 9224480030123436720196) (lf 95118293049477)) (node (lf 11879702701) (lf 6862963500321660567580) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139655) (lf 9372080995515052818484) (lf 44535523139655) (lf 44535523139655)) (node (lf 16711852213) (lf 1126010966175072330) (lf 16711852213) (lf 16711852213))) (node (node (lf 7896026202252887867526) (lf 918841537642201128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 7895990176750040891422) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 8855419050058031251528) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663513306) (lf 882782497342078988) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 86441664369572614550765582) (lf 9372080975723843518480) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 9371765736944066543656) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 88520081391628) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 1107975676205760526) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188972293469110281) (lf 3260743) (lf 9224281848650087874586) (lf 1188972293469110281)) (node (lf 12550791341) (lf 7600959361861928157208) (lf 12550791341) (lf 12550791341)) (node (lf 8560226109437932765320) (lf 9371873826633658515502) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110232232) (lf 909817289648668705) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9961448981879765196810) (lf 3424633) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4094074917) (lf 8043591149838238384156) (lf 4094074917) (lf 4094074917)) (node (lf 5436465169) (lf 9150548930943806783542) (lf 5436465169) (lf 5436465169)) (node (lf 136905775538391) (lf 891787497707782152) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 32437673631771) (lf 6198790635077291409424) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 7822257243650597011486) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 9372062995410194464846) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 9224065668171392303116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351717) (lf 9371648634557661675544) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 7822338313941447966760) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 88520752545806) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 1126008766681628686) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187435657) (lf 3490125) (lf 8560181053094384680996) (lf 110511187435657)) (node (lf 12684992677) (lf 7896161310237346398232) (lf 12684992677) (lf 12684992677)) (node (lf 12175328513094859710474) (lf 7896026217641687826484) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16175128751) (lf 1107976778603741222) (lf 16175128751) (lf 16175128751))) (node (node (lf 936845490254913676) (lf 3506557) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 7986405399) (lf 9150422815860589019164) (lf 7986405399) (lf 7986405399)) (node (lf 6107619413) (lf 7822347331036307374138) (lf 6107619413) (lf 6107619413)) (node (lf 2039929) (lf 8559982879317617229832) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 7822122127965194256400) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 9150566932148176764958) (lf 12685107357) (lf 12685107357)) (node (lf 6107521051) (lf 9372026973210245202010) (lf 6107521051) (lf 6107521051)) (node (lf 1056881) (lf 8560172032700990390284) (lf 1056881) (lf 1056881))) (node (node (lf 161631296618535) (lf 6346436649659320827928) (lf 161631296618535) (lf 161631296618535)) (node (lf 112713432342661) (lf 9298140890235679752232) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056849) (lf 135250735710222) (lf 1056849) (lf 1056849)) (node (lf 3195173) (lf 7305649325995941199894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 15944059559947) (lf 3375457) (lf 9076689888258703278118) (lf 15944059559947)) (node (lf 11142112670088899641358) (lf 6641539521041959993372) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12249052440094493409292) (lf 8043699249423435006004) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13577380161131920359472) (lf 909835987185123398) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47832447049751) (lf 954870333587488792) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220062870) (lf 8855419025868775440412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376054855) (lf 9371927876426256826426) (lf 6376054855) (lf 6376054855)) (node (lf 68727732002907) (lf 7453367386077380771848) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 121506572230797) (lf 7822230214356251344912) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341871) (lf 8043564134837543878696) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 1157507576733286408) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 909809593067159566) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 8043555118842196099096) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 9371756731943835041836) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 1107967980363235350) (lf 1712289) (lf 1712289)) (node (lf 3522861) (lf 7453376400973216923670) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 882795696314450053) (lf 3506497) (lf 9224119719063502241818) (lf 882795696314450053)) (node (lf 128104984289445) (lf 9371756720948718764056) (lf 128104984289445) (lf 128104984289445)) (node (lf 119310502125765) (lf 9150404811357684154414) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 1107970179386490906) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891648401540) (lf 3408241) (lf 9076843028238220197958) (lf 918828891648401540)) (node (lf 11879686313) (lf 6641611578635998052380) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534031) (lf 9297996782744185028662) (lf 52232104534031) (lf 52232104534031)) (node (lf 136355683926196) (lf 1157562558757945448) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 1677910025) (lf 900827139937992756) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 7379508364282998194206) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 9372026963314640552008) (lf 5973401673) (lf 5973401673)) (node (lf 1144052310303523002) (lf 1107962482066046988) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8191210140627843104918) (lf 6420169582758764707864) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466977) (lf 8855274917277769089064) (lf 466977) (lf 466977)) (node (lf 9298154428528259072156) (lf 1157515273583230988) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490065) (lf 909818389160312846) (lf 3490065) (lf 3490065)))) (node (node (node (lf 84122371432583) (lf 3424585) (lf 7231871364596804927524) (lf 84122371432583)) (node (lf 1523884) (lf 9298059816646293913624) (lf 1523884) (lf 1523884)) (node (lf 1663051) (lf 9371900848231422787630) (lf 1663051) (lf 1663051)) (node (lf 199019792785482) (lf 1157552658589745188) (lf 199019792785482) (lf 199019792785482))) (node (node (lf 9346855575561) (lf 3539321) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074917) (lf 7379517370382741323804) (lf 4094074917) (lf 4094074917)) (node (lf 7583965257) (lf 9372026953419035902006) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 1125974681820708872) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 32437673615371) (lf 7526956208386795044880) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124085) (lf 9297996769550045495326) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 9371909876321398472788) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 7453223273088327909388) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 160532187676709) (lf 6641539518842936737816) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105521) (lf 7822347321140702724136) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 90170758299662) (lf 14967038159) (lf 14967038159)) (node (lf 3195163) (lf 1108013059601661966) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379382255801213173892) (lf 3539279) (lf 9076707901557701165092) (lf 7379382255801213173892)) (node (lf 1548461) (lf 8043744270026546003992) (lf 1548461) (lf 1548461)) (node (lf 981897982156300482) (lf 7822257255745224917044) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 17114652879) (lf 891820489163980868) (lf 17114652879) (lf 17114652879))) (node (node (lf 10335994003) (lf 3408255) (lf 10335994003) (lf 10335994003)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 22683533398) (lf 9298086856935755857978) (lf 22683533398) (lf 22683533398)) (node (lf 113643749955258445145505848) (lf 7231862342004387381256) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120409073868947) (lf 6641539514444890226704) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091061) (lf 9372080983420424912926) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 9298276037806919712880) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 8560181039900245147660) (lf 2105585) (lf 2105585))) (node (node (lf 96218610196615) (lf 7379454317788934766616) (lf 96218610196615) (lf 96218610196615)) (node (lf 7822338331541218279556) (lf 9298275998224501112872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827033) (lf 738678859641421846) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 9224110709665224228886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 9224281855247157641254) (lf 24740957921293)) (node (lf 12819226791) (lf 7600770212876601507868) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849541) (lf 7896134304032744914996) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175145137) (lf 1157552660871446598) (lf 16175145137) (lf 16175145137))) (node (node (lf 100615582834835) (lf 878294296783290396) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639543) (lf 9372026939125384740892) (lf 8120639543) (lf 8120639543)) (node (lf 5839052823) (lf 9298276008120105762874) (lf 5839052823) (lf 5839052823)) (node (lf 69827243630651) (lf 7453376393276635529224) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8117414157133615939724) (lf 7600896307069098344464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 7379508369780556333096) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 747686057956655112) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 747682203089190926) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241161) (lf 6862972505321892069400) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 7822338316140471222316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 738678859909857306) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 8560199059796312801302) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1597573) (lf 3359031) (lf 7231862351899992031258) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 7895990173451506008088) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933166964805) (lf 9298113870836938735660) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 1157532866709061658) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474236461066) (lf 3228003) (lf 8560181070686570725444) (lf 9887797112474236461066)) (node (lf 3288719401) (lf 9150296715071022415900) (lf 3288719401) (lf 3288719401)) (node (lf 14027432133) (lf 9371900851529957670964) (lf 14027432133) (lf 14027432133)) (node (lf 16712098005) (lf 1157552661139882058) (lf 16712098005) (lf 16712098005))) (node (node (lf 118209782161559) (lf 954870333855924252) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639529) (lf 7379454321087469649950) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 9371873840927309676616) (lf 135804250415255) (lf 135804250415255)) (node (lf 13946306040904549089338) (lf 9224281838754483224584) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52228882915343) (lf 8043708236831480463376) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 9371756729744811786280) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1157533965012746248) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 1107970178647539726) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 9224254827052323602458) (lf 13355901063)) (node (lf 128105521160329) (lf 8043600154838469885976) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 7600959373956556062766) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598065704) (lf 747687708901818404) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 25840603766799) (lf 3539313) (lf 9224480033421971603530) (lf 25840603766799)) (node (lf 16174686353) (lf 6715425576528734748700) (lf 16174686353) (lf 16174686353)) (node (lf 14027448519) (lf 9371846809433940754486) (lf 14027448519) (lf 14027448519)) (node (lf 69827109511223) (lf 7231754255613330292744) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119309428007063) (lf 981891933633462330) (lf 119309428007063) (lf 119309428007063)) (node (lf 8254906427) (lf 6863008537417445982238) (lf 8254906427) (lf 8254906427)) (node (lf 5973385241) (lf 9298140910026889052236) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 7453160222693544607756) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270365) (lf 7526974227183351070744) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 7600959370658021179432) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 909804095509110796) (lf 6376087583) (lf 6376087583)) (node (lf 3326229) (lf 909834881834975246) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261111943) (lf 3244363) (lf 9224119724561060380708) (lf 110512261111943)) (node (lf 1351112876781576228) (lf 9298077831044803428376) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 50032947060747) (lf 9150666020136072118318) (lf 50032947060747) (lf 50032947060747)) (node (lf 16913400012) (lf 1157532867514368038) (lf 16913400012) (lf 16913400012))) (node (node (lf 82208726765350394861289480) (lf 3309947) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655847) (lf 9150404801462079504412) (lf 3825655847) (lf 3825655847)) (node (lf 14027448465) (lf 8043681238323460374586) (lf 14027448465) (lf 14027448465)) (node (lf 135805189939383) (lf 9076473698983914684424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10404368998033204142090) (lf 9150269686876188377104) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094074909) (lf 8043699237328807100446) (lf 4094074909) (lf 4094074909)) (node (lf 6241869851) (lf 9298140915524447191126) (lf 6241869851) (lf 6241869851)) (node (lf 17114783967) (lf 7305658327697637818380) (lf 17114783967) (lf 17114783967))) (node (node (lf 98967590600869) (lf 7822131139562495524888) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663171) (lf 8043735271623384268840) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 108862456250382) (lf 17114587295) (lf 17114587295)) (node (lf 3522845) (lf 7231817313704694988822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006739467) (lf 3293523) (lf 7305793449980110340134) (lf 1006739467)) (node (lf 103915460010125) (lf 9298140881439586730008) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 7896107282434980642868) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654084739246) (lf 1157552660737228868) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 151736094523416) (lf 878285499884830736) (lf 151736094523416) (lf 151736094523416)) (node (lf 135802505322647) (lf 9298077833243826683932) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385285) (lf 9371900854828492554298) (lf 5973385285) (lf 5973385285)) (node (lf 136905775456441) (lf 9224110701968642834440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983952621714) (lf 7895918111459421437968) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341807) (lf 7895981175048344272936) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051466) (lf 88521021857818) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227907) (lf 9224281840953506480140) (lf 3227907) (lf 3227907))) (node (node (lf 1035927981531660455) (lf 9371702677753190219800) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 47834058006599) (lf 7822203208151649861676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 891801246972297238) (lf 1810641) (lf 1810641)) (node (lf 3326247) (lf 9076545764274534137878) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 106662426886276) (lf 3440955) (lf 9076536759274302636058) (lf 106662426886276)) (node (lf 128104447402149) (lf 7379508360984463310872) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 7379508373079091216430) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892519) (lf 909815645750247450) (lf 1892519) (lf 1892519))) (node (node (lf 95118293082253) (lf 3178857) (lf 9224281871739832057924) (lf 95118293082253)) (node (lf 3288670225) (lf 7379454319987958022172) (lf 3288670225) (lf 3288670225)) (node (lf 14832738445) (lf 9298140896832749518900) (lf 14832738445) (lf 14832738445)) (node (lf 16309199029) (lf 1157560357721391178) (lf 16309199029) (lf 16309199029))) (node (node (lf 6715326495144419672198) (lf 878304192522305566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 7822194193255813709854) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962077846) (lf 9371900862525073948744) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140204578857147) (lf 693631310173945868) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 86441664234464075638292494) (lf 9298113855443775946768) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516157) (lf 7896026211044618059816) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 1157552656710696968) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 891802890870751246) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3162439) (lf 9224263834251578359834) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 7822257240352062128152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035209) (lf 7822338317239982850094) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 882795695575695396) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789794827) (lf 3342711) (lf 43432789794827) (lf 43432789794827)) (node (lf 20535787572) (lf 7600869292068403839004) (lf 20535787572) (lf 20535787572)) (node (lf 999913480378728646) (lf 9371900852629469298742) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1684412239320891446) (lf 738665108095483912) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 972878685320454294) (lf 1144052856904466556) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107355) (lf 9150404802561591132190) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 9298140911126400680014) (lf 14564384981) (lf 14564384981)) (node (lf 2072797) (lf 7305604284502109274124) (lf 2072797) (lf 2072797))) (node (node (lf 1319069) (lf 8043483061248158040088) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 9298059825442386935848) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 1157552656979132428) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 909835981346619406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110511187370117) (lf 3375437) (lf 9076680879959936892964) (lf 110511187370117)) (node (lf 11879686309) (lf 8043708241229526974488) (lf 11879686309) (lf 11879686309)) (node (lf 58829174300683) (lf 7527091336166825705524) (lf 58829174300683) (lf 58829174300683)) (node (lf 16913105068) (lf 1044926379994693665) (lf 16913105068) (lf 16913105068))) (node (node (lf 97316510998665) (lf 3416479) (lf 97316510998665) (lf 97316510998665)) (node (lf 7986470967) (lf 7822257242551085383708) (lf 7986470967) (lf 7986470967)) (node (lf 16174948553) (lf 9371846811632964010042) (lf 16174948553) (lf 16174948553)) (node (lf 9150697582724241866934) (lf 7231817306008113594376) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 102815008792731) (lf 6641530507245635469328) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 9371900839435329765406) (lf 8389107741) (lf 8389107741)) (node (lf 6376087579) (lf 9372081014206750490710) (lf 6376087579) (lf 6376087579)) (node (lf 1056895) (lf 9224119711366920847372) (lf 1056895) (lf 1056895))) (node (node (lf 1368103) (lf 9150296712871999160344) (lf 1368103) (lf 1368103)) (node (lf 178126521434181) (lf 9371909852132142661672) (lf 178126521434181) (lf 178126521434181)) (node (lf 761937) (lf 111059332055054) (lf 761937) (lf 761937)) (node (lf 3490079) (lf 9076491721079005593622) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033287691) (lf 3359067) (lf 9224254833649393369126) (lf 5033287691)) (node (lf 1433647) (lf 6198817663272125448220) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458500) (lf 7600977391653600460852) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1974385) (lf 1126007667169984545) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 878287699444989976) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974287310998) (lf 9298113862040845713436) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1761367) (lf 8855419042361449857082) (lf 1761367) (lf 1761367)) (node (lf 69827377979499) (lf 8560036922513145774088) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 6241361947) (lf 9371702673355143708688) (lf 6241361947) (lf 6241361947)) (node (lf 4228309023) (lf 7600842277067709333544) (lf 4228309023) (lf 4228309023)) (node (lf 1126020867820175514) (lf 88519812956168) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293443) (lf 738672804676943886) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 7527046284777389129752) (lf 1384489) (lf 1384489)) (node (lf 179226167328839) (lf 7822230229749414133804) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105561) (lf 1157552657650221078) (lf 2105561) (lf 2105561)) (node (lf 3440941) (lf 8560172038198548529174) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 11074117765) (lf 3408193) (lf 7453232287984164061210) (lf 11074117765)) (node (lf 128105521160359) (lf 7896017195049270280216) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 7896017207143898185774) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1157552657918656538) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3359083) (lf 8560199086184591867974) (lf 112711552966797)) (node (lf 11879702697) (lf 7822194192156302082076) (lf 11879702697) (lf 11879702697)) (node (lf 44535523106831) (lf 7896044233139708969014) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980287669) (lf 1157562556744679498) (lf 16980287669) (lf 16980287669))) (node (node (lf 7896026205551489900678) (lf 954870334661230632) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622837) (lf 8043564129339985739806) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553853078) (lf 9298140907827865796680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144052860663513274) (lf 891789696731037708) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 122606218076311) (lf 5829873772398985314328) (lf 122606218076311) (lf 122606218076311)) (node (lf 499761) (lf 7379535391378320605224) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 725162012774154252) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 1125990074983677966) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989885655154697) (lf 3293511) (lf 9076843004048964386842) (lf 1188989885655154697)) (node (lf 12483674284) (lf 7822320290746845429784) (lf 12483674284) (lf 12483674284)) (node (lf 8560262138234951729288) (lf 7896161322331974303790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129196200) (lf 909817295487451172) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9961593097067841052682) (lf 3449251) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 499765) (lf 9297969746852769595420) (lf 499765) (lf 499765)) (node (lf 5436448841) (lf 9298122883533751631926) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538359) (lf 909801896485699592) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50029859676187) (lf 6346364587667236257808) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845856923) (lf 8043618172535514284062) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 9372081009808703979598) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577273406) (lf 6125057699778824273932) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 29140078370853) (lf 6198817661073102192664) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 7896125290236420390952) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 141297310679054) (lf 14967070927) (lf 14967070927)) (node (lf 3473689) (lf 1044946171204288526) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261177481) (lf 3539277) (lf 9076689887159191650340) (lf 110512261177481)) (node (lf 11611185293) (lf 8043735262827291246616) (lf 11611185293) (lf 11611185293)) (node (lf 12175328519691929477130) (lf 9297978767246163886132) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 17114734799) (lf 1157560355305472038) (lf 17114734799) (lf 17114734799))) (node (node (lf 936845490254913672) (lf 3539325) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 65425170161703) (lf 9297996768450533867548) (lf 65425170161703) (lf 65425170161703)) (node (lf 185823505596500) (lf 8043708259921224646714) (lf 185823505596500) (lf 185823505596500)) (node (lf 13872528070710259417176) (lf 9076491713382424199176) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 120409073885339) (lf 8043483056850111528976) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091067) (lf 9298140884738121613342) (lf 16980091067) (lf 16980091067)) (node (lf 8255135771) (lf 9298276025712291807322) (lf 8255135771) (lf 8255135771)) (node (lf 2105599) (lf 9076680866765797359628) (lf 2105599) (lf 2105599))) (node (node (lf 161631833489447) (lf 6420223625954293252120) (lf 161631833489447) (lf 161631833489447)) (node (lf 117111478853765) (lf 9371927866530652176424) (lf 117111478853765) (lf 117111478853765)) (node (lf 663585) (lf 141303753916430) (lf 663585) (lf 663585)) (node (lf 3260709) (lf 7453223278585886048278) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42332338626571) (lf 3408225) (lf 9224263840848648126502) (lf 42332338626571)) (node (lf 11879702695) (lf 6862900449926877265948) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 9298077846437966217268) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974505) (lf 909835985037639750) (lf 1974505) (lf 1974505))) (node (node (lf 1252047979033067543) (lf 963877532842246168) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 7986733143) (lf 9150666026733141884986) (lf 7986733143) (lf 7986733143)) (node (lf 68727732002875) (lf 8560172030501967134728) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 846764701413228684) (lf 8043591143241168617488) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523341855) (lf 8855220874082240544808) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 725164211529007112) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 1044917583901540366) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241189) (lf 9371720692151699734552) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211393151111) (lf 7822257251347178405932) (lf 118211393151111) (lf 118211393151111)) (node (lf 9445732885817342951584) (lf 1157560354231730198) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359023) (lf 8560181045397803286550) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 10134560903) (lf 3522881) (lf 7305793443383040573466) (lf 10134560903)) (node (lf 101716168319113) (lf 7379517368183718068248) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 7600896323561772761134) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 1157560354500165658) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828892453732493) (lf 3441009) (lf 9224416980828165046342) (lf 918828892453732493)) (node (lf 11879686289) (lf 6862972507520915324956) (lf 11879686289) (lf 11879686289)) (node (lf 52232104501263) (lf 7822320307239519846454) (lf 52232104501263) (lf 52232104501263)) (node (lf 138554707181748) (lf 1126035157578367094) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 3825410071) (lf 918841538447507508) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 7527082316872943042590) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 9372062992111659581512) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 1125976880843964428) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609754) (lf 6641530511643681980440) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 401441) (lf 9150422822457658785832) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 747686058225090572) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 1044926379994693646) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92918464454791) (lf 3457353) (lf 7305658340891777351716) (lf 92918464454791)) (node (lf 1523886) (lf 9371846792941266337816) (lf 1523886) (lf 1523886)) (node (lf 50033081294923) (lf 8855401021365870575662) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980517069) (lf 1157560355171254308) (lf 16980517069) (lf 16980517069))) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622757) (lf 7527091322972686172188) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 9298276005921082507318) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 5682272789415183171592) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50029859659787) (lf 7822104113566684741648) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124077) (lf 9371783745845017919518) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 9298140914424935563348) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 8560027917512914272268) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 99517413531813) (lf 6862900447727854010392) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 7896134297435675148328) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 91270269943822) (lf 17114587351) (lf 17114587351)) (node (lf 3244315) (lf 1126027458379579406) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379454313395251101828) (lf 3162451) (lf 9224281854147646013476) (lf 7379454313395251101828)) (node (lf 1417357) (lf 9298122867041077215256) (lf 1417357) (lf 1417357)) (node (lf 113263389532354) (lf 8043618184630142189620) (lf 113263389532354) (lf 113263389532354)) (node (lf 17114652847) (lf 891820487016497220) (lf 17114652847) (lf 17114652847))) (node (node (lf 3557007385) (lf 3441023) (lf 3557007385) (lf 3557007385)) (node (lf 135802102669479) (lf 8043681221830785957916) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 9371873833230728282170) (lf 1744981) (lf 1744981)) (node (lf 13872528070709319761976) (lf 7305649318299359805448) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 837756402579759250) (lf 6862900443329807499280) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12684992669) (lf 7379472340983537303592) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 9372063014101892137072) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162371) (lf 9076689873965052117004) (lf 3162371) (lf 3162371))) (node (node (lf 100616656707719) (lf 7527028270378879615000) (lf 100616656707719) (lf 100616656707719)) (node (lf 918844288368394372) (lf 9372062974519473537064) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827025) (lf 1157515274254319638) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 7231871356900223533078) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143965709) (lf 3514795) (lf 9076843010646034153510) (lf 42333143965709)) (node (lf 1433767) (lf 7822131141761518780444) (lf 1433767) (lf 1433767)) (node (lf 13758980293) (lf 9371873829932193398836) (lf 13758980293) (lf 13758980293)) (node (lf 2023667) (lf 1107994370789785670) (lf 2023667) (lf 2023667))) (node (node (lf 118207768879251) (lf 878304192388087836) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639465) (lf 9372080982320913285148) (lf 3825639465) (lf 3825639465)) (node (lf 7986667543) (lf 9372062984415078187066) (lf 7986667543) (lf 7986667543)) (node (lf 69827243499579) (lf 8560181037701221892104) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224588) (lf 8043618164838932889616) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 7527082322370501181480) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 747672313591545864) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 882790193923571726) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 7379481339386699038744) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 7822347323339725979692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1157515274522755098) (lf 1990851) (lf 1990851)) (node (lf 3195187) (lf 9076707893861119770646) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p32146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479619b87bca3c7180c31951e190460f428efc8830bf147762728e66a16717e48598454a3b70f348ecd1bf037122863bd88a0a3af1d743ad863300b218c28eac6df083222e441fc8a3107d474e01f800ea3a3088c0e451cf8eb61d641dc83b30d420f8c00d82c2a39b095c04e51cb81b6003a8e4c0290c2a46f613f81ec99830fb41e78cbda18e20ba653c29309820332564c7570eb633043ae87590bde17a43238ac90a4a14a46578ca707a613b233ac293098219d25cac3490e512b263ae87590c8e19243ab85e9077e0ecc5ca8ac9012e05fa5cad1bd0eae1d6c660875d197a1d64661874d0bde0efc1dc8587069e1ca48e388cd07360c1c1848777172a28ac44e81310cea016425e8ca6a38f0d3c2c386df0e52471645991c3919e23328e0c04f001d46fe3ec882b90e620aa3ddc77f0f7546f63ae87590c9246fc2f785e909da1d5c3ad8cc10eba32f430d8b950eb20ee41d991bca37f1d743ac86470c921d5c65e875b19821864653861b172a0ee41d983d3237b1a848ddc1bf058544fe89f88b2904717e441191b9917e220a8dbc5ef077e0ee4097801f026146d61d983ab0f7a0ce28d9c06f08a946c60fb8bda90cb13743b5c00110ca226c3b551af8eba1d643ab86650bf61c5a8d6c60d080146ae2f985ef0032004421d51a98072469e3ee8783917e1e0a8d2c0270801468e3ae87590c8d46863ab85c30bed2a6e8d08343067e2a6a8d0ca95069a2b5a8cfc7530a3e16842ec4401878a10028c4c4c9231146763ab8666a3371314007917b078610ca8ccc3ab0bc2067a0a9c153001d465e0d7817aa32b17648a0916510e9464e1ad81af02aa05ea8c8c8d911b6232a8c7c1af06aa0de41e0518d8d0218028c4c3d3086545f61e184c50b6e46248be85f708b614dc1f14da39b42368c1e0518b87a6164424851898b12162c1f1518788b612ba8c2c817074145f6262917d0bed460e1e183e0a2cf459c1d05181837e08ca8bfc67f0d9545f620e84aea2f70f141f9800e8d9b1b342fd86d0a2f317fc00751778efe22028bac1db05d545ce3bc88b4a2e317643e188cf10ed2da65ca837516d145be1d0824522db205c8b5c8cf0fd921f63be887d0bb145a62ee84ae90ab21fc42a42f985f21aac1d0914122cf20548b2c8db11b11ea646087a8a2c708c40148438a2c314f4375515f8296457643187bf91561efa6cdcd9d1b360f028adc6830c0104ae0d8812a833306b40cc51598b7615a28abc1ad036226da8aac60f0c01454e0d6837d033145464238862906702ec8a48832a29f1834300514d8c1618028a5c0bb0fc31f848a4c8ab0f25118e1e38462a28f1d3c2d5873889e713e427985d8a28b1cec30586d29017236c4055143887e11c21fcc3c507f145063a78738a27f233c3e1513d90c6230e45588c2a2770f0c20f83f8a273095c04c486b91b621aa42cc8db10b144de87981d4a26b22142fc51338fc61eae44d87aaa263155c8894b9f8be60efc1de809301a92e763ac875722621bdc37e87011ab52e5e3ae875b173e2e5c30c8b9ca2631d643ab912fa25e33d437ac6f51a0144be37d86ef19e544b64398836a25743443ee5129892642d26a5c75d0eb6352a3bac7750fcd449e3f383ef0eea20e23dec75b0eb21d5c3de86830c16449638a87170d921b2c2a1831f222b13bc16290ee8ecb1d9441883ee8f2323043c847bd8eba1d643ab91150cca19ac2fd860304de1c5438b8543063e08d487282d31c3e375c74d806d224a07543ef87650f7a1ffc4308149055e039426d512583de07f40fb8d911c7e004c0e450e5a1ca076288ac7590eae44543408714a1c30b4c87090d6a23b1d743ad86310c66100c0f783eb2237075441b88730fc94456249875d0eb644541e384a908b6447488d8e1f1bae01b43b1876510620fac20191211d36448e3018630a243100c204840f1cda364400a83dea2371d643ab82d322421d943ff911b05614486418911f89f60fba88ece811c16372403688010eb21d5c88dc31f22331a0438b4801a1ae1db6400876d222f1dac00051158bd217842b44cbb8eba1d6c30e861f1975352e30e861f1a95444e27d911187de443e26e910d9062230443048479156211a885c3d12213208c3b0875f8ebe00023edc7750fb543c63ae875921e1441e1e3801909020f8a882d0c710bd43d63ae875921e9430600090c103791e8645f87a0a20701a40b58148a2030b4c87fc4fb21dd43f600f800ea1f721cc4334889911217e287cc5f909b6222644490f79136219287ac2590c9143ce2fc87df11822212878c47f0c8d43be26e82b121db219c4398802a1d707dc0eb50e985a643362fc90cd0561439e00c800ea1cb1f7c3b287ff0561438e0b580eaa1c3076486fd0b10ffd437615687ff21b71d943ef81d6a1b30b446fb50d785a60ac286ac8890bf1434e3fe90d1917e1f4a867c2c30d351e2e45f878aa16742cc42350cd9112432e44d88008ecf22ac3b34c4b8d56312a85ad0b508b1212e439884a8ed3115c423876921931d9c00050b5a16a211a421c843218f22fc41150c583b242ee85d87de8ee317e4445876f8ee21dbc00050c3800243063e988bf0ebd42fe1f790bd906242ee3b287638ec6000285cc885216f230441850b58ed2221e44385f8a16722ac44350b191821f7a857c75d0eae09fc33350ad8c261b2a855c1db0455) (ReplayFast.packedGroup 6 0xee41d987790eae1d741d585e1077e042c10082e9033a04cc351875b1abe487453583090a5a06a403987591ac21d340a68afd0b0e0d3c0b9913f0db5042e10087570eb6042c309917e82172b240f187570eba24b41dc83b302161de600783f7802e006416191ea87eb037c57e424590320e82085c7570eb61d746af85ef0bc209143548d4d02161442122c7570eba487453585ef0bc2091406d8df70a221de2122c5e1077e0eac122819c829b17a41df83b3029a05ea122c0ed0402073c3ab875b0eba357c90e8a6b061214b43ac8d610e9a17a41df83b3075605ec57e86db0b0e0d3c45888b30f021ddc40388cd05b61c941b286ed067233ea100c1e30eba1d5c496875b1abe0fd4122800f01b608045ad810902162b246a686cd0d52387c72b87bd236a3a841958cfa84031d643ab875d1ac20ecc12283f503c624b400780db0bd20efc0bd8afd069e487453580ed0eb6357c184852d03521d341de83b907560fdc3bb87b3102e22cc09186df0db600ac30b86a304620bb45ed8ac9040248021fbc7590eae1d746b083b3048a0fd40f1892d001e036c2f483bf02f62bf41a78587243a29ac0d480730e9a17843e188cd02e61c9409b86ed0ad63552122c7570eba487453582450eba1d5c2f785e107720eac1fb82eb159203cc6a6850f240a14421fbc75d0eae17bc2f083b9075619fc179851107ed1de60798d4c87eb1d7490e875b0be617bc1de83b9002e004400c822923ee46ac219824b8c0e18ca122c7570eba4874535875b1abe0fd4122877d04961fb44678d7487eb0ef41d583f50eba1d5c3068de30bc20efc0d08b5b0eb6357c90e8a6b061214b40d4874d077200ac09187b30f6a1ddc3bc87ed1032092c6ef919d23620e840f88bdb0456109c31851b18eb21d5c3ae8d6107720ecc1a482c3192546761dc83ab06de48a26bac8b323391df66ba8de30eba1d5c1de83b91bde08c43be519d861214b43a69122a2db45b41d04db78eba1d5c30686668efb07f45ed43f58eae1d6c3ae8d5f243a29ac184852d03521d341fa802b02461ee43be88bb1b6e448e30b86de9b6f1d5c3ad875d1abe487453583090a5a06a41fa802b02461ecc3bb87ed1bc60ef41dc8def049608ac8d88dde84971d5c3ae80730eb235840da8257181a0d3412543f58eae1d742f083ab077e06845ad8db71bd2378c90e85f3077a035c91183f5132609bc0548d718c0644721fac24504ae08ea122cd751bc61d743ab83bd077208a46ef81f517b5078e3ab875d243a29ac0f187570eb61d746af85f30bc20efc1de83b90756035c00f8021008200fc0d091ff0c722d6c9158dee83c71d743ad8d7103c6011c89187570eba264c6b881e3008e347425f802100560ef41dc822b036a1d5c3ae921d14d606a403987591ac2095c606834d051a091406687ed119e1e5a0f1cd710eba0ef41dc83f5244208c40ee81e3233948863ae875b22450fd63ab875d243a29ac4c98d7107ea17bc2f9843322c618a400185e1077a0ee491084af233a12040ee809d04ae08a2910c75d243f1d5c33243f58012000c3ae87570eb617841df83bd07720eac0138029034208c45ad860707ea18c46a6917b01e234cc0548db69ae31d5c3ae89930012000c90e8a6b035201cc5ed802d051e489c8fb8d710ef21e6406684b51a6645ec90f4d71851e00b43ab875b0eba357c184852d03521d342f985ef0f6a1fa445a812301da35c421c8617040a1b740e786a3244135c600480030eba1d5c2f083bf075645ec6998d71034202a45ad52278eae1d744c98bdb051e4874535802d00061d6c6af83090a5a06a403985e1077e0ee41d5801f0046008403281a116b6489c06687990ef21ed4091922b81de48a61758ac8a44f1d5c3ae875b0be617bc2f084b5234634cc257848123c610c2912c7b5116e1e62911c5f30bde0ef41dc8231087247da910c75d0eae17bc2f083b90756145417983f79a9a03cc56443f58eba1d5c2f983bf077a0fdc01183f51a66035c68e8993005e02a46b8521f8eae1d742f983bd077e035c4c985ef0bc212d425f8d331a3a468c2578481086548768db921b243e03b43ae87570eb6357c3a680fb243a03fc07e80db16b62bf46a68ac90d9a147c35482fd06de387c09a8cfb0db646d445e82db10131dfc404521fa43e1d743ab892d001d487e2f783bf07720044098521d8bd20efc1d9921b01b605ea90dc3bf077217bc0975219834e04dc2d39171a2e205ca90bc87f0f71485620484fb1cd948061b783a0a3ff1d743ab91ff0c3248028ffc75d0eae47fc68e5181877a0ee48c051ed8c3647b2909c75d0eb21922908d20d10e9483e2ec87b5116e21e23bdc77b0f35483646d87c891532304454520b86564332904c4d9240f43b415652058eb61d5c30886caa4071d6c3ab83b907560bac176867f0c22142c36452018c3e2f6a8ffc61b176147f63ac87570eb6358c3ae8d610be617bc21d8d210c3200bc6c751fb8d5235328fcc75b0eb21d5c6b186a91a9d47de3ae875b0c721d5c6af8a6b17b6347430f80331b1d436686c8e56a19f17ec86751f58d5237da8f9c42d07bd46fe8df81baa3e31d743ad8609043218ca8f7c77f0f3d47b60168d8ea17342e42fc51eb8eb61d642f785e909da1a828b1c5f30bde0ef41dc804722c547a62f983bf077a015c06c51e78eb21d5c1698ea10e2e)) (q (ReplayFast.packedGroup 6 0x4bc3e488bb0f322654076810702021b5c0668d4f16ba05ac27b81908db301343ac87570eb6358c30c892f077e17cc2f785e90bc20ef41dc81311b1e29b4019802f023a2f844ca8def0466460406c81c30142439c24080db1d0e15a470b85551ab511c61e487570eb21fb464a8aff034e1d6c6b1892f009a1d341df85f30bde17a42f083b909e604c421c8a6d02160c2429680730032140469480a1097216148c08be10c36363c36f811d116622d46f788cf116e003c428887901b611c42ec8e17087a153c2b48d5a8a031d643ab879a89e71d643ab875b1ac613cc183830917c2016453644f3884200ac3ac87570eb6358c026874d0bde178436c8a6d0a5a13cc30d8be100ae265414984c1119a1b6c351850d1a9e140440c479b87a603846a24501834e161403f80cd0f3e1e6c41088a311021edc2ec85010245233602684c105261d643ab81a7116a22dc3cc80cd00fe20660708d2907a63512279c7590eae1d6c6b186d914da14b4210802b034e01343a685ef0bc21b7c07088b51176351445b887f07a621e43dc8d29024612e42c280ed09e6205e2878d4e8db3108401581a70eb21d5c3ad8d63009a1d3402a8059132a2f8414984c10c3639f440b8e9b0db219fc45a8699116e0f4c3cc8d2900fe033240bc7590eae17bc2f086a309f614346a747ed8eb21d5c57f875b1ac601343a683bf0bde0ee4159830323d61a841e480df14da04c401587eb009e34823f5c4bd0c3214a48ea47d185de1f123e5ce7d1bde13f46a7418f8eb61d643ab85ef0bc2143c0c78cc30d9a1b0a3e2c6c319851f0e33f87818c0a1802314c6290c011dfe3ac87570eb6358c2f785e107720eac28882ef1a9e2b2435480f51bed0f663ad875907720ecc00783d900360b0c3504777878a005421083de8217042c90946c38eb21d5c8fc86c31a9d092e43f87c483c71d743ad824a8217042c12c81e28ec319fc30046c381e637da0f1c3b3078a1d6c3ac85ef0bc20ee48d181e30c2a180433f82c30d421b0c8f541e3878a1d6c3ac85ef0bc20ee41d992030586078c350869b23d617ec361c3d307b20ffc00780db0a21042e1d983ab02160ce41fac6810db9042e2f483b3077e05f43ab86c302161b742fd823d0482468c2328761040209641fa420184022bec56c814115151d861df919887eb1d743ad8e231bfe0fd470b86330c6207bc201841f23b6381a1facb9d009a1d6c3ac87570bf2220c3b087d3037207bc30d83f51ac61be46ac47258952118a100c201167e04dc67a46dd878a453a361c7590eae4462085c5e90bc215b4361845b02151b0e1e284a908bd16b63ac87570e31147e3bf87d087ef108402f43f5809a1d6c3ab8cff0c362e8a100c13b026a2d620f1c67f2409042e3ae87570c1a1992082ce5305a63a6a026c75d0eae17a41df83b3021601340bf8afc809b013407687590eae1d746b0834f0b0e1d6c6af874d0bde17840828a6b0a5a0c2439488cd0eee22cc36d86a30a2213fc6a6418f87720eac175861305dd041602680ed2435040e07680dc809b1d643ab875d1ac20d3c2c3874d009a1ddc466872881f7010400740bf8ad61182026c7570eba069c085875b1abe1d342f985ef077e0ef43d988b3009a29ac2968309024600ac07080d91a86264c0178d1d009e448c21d404f87a6468a026c5ef077e0ee409788b302161d5c3ad875d1abe1d342f983bf077a040c6a6851f009a264c06c818f00a601545ed8639060e36bc36e816b017d01363ab875b0eba357c0818d4d009e0c1c0268bda809f1d5c3ae81031a9a1d5c3ae874d11661d6c6af851f0bde0efc1dc813101f6013c36f40fba36e1d5c3ad875d1abe147c496874d001e078c36d404d877e0ee42f78131236e1d5c3ad875d1abe147c43b87591ac2161c0d3892d0e9a01640268d1d097e17642d68b5b01f6003a081c7570eba205c3ac8d61069e069c3ad8d5f0e9a040c07f8107020a2d6c56482fd06de0e843ab875d021617cc2f783bf077a0ee409882010eba1d5c496828f17b60134007418f80a601548ff40bf90ee1f2c3ac87570eba35842c381a702161d6c6af874d0be60efc1de86a9159204045ad85ad0bb2063c05f820181aa264a0f1c7570eb61d746af80ff01fa35343548ac8809f013c02691fe82171d5c3ae921d14d6080464983f50d860fdc3ab875d02162d6c0f1921d14d606a449685e9077e0ecc0bd813302a61c940078cfb119605541b487811aaa1f242d381908e4b1d643ab875d1ac20804649834907ee078c496874d02a6003c67d81551aaa15e437c87248d871d643ab875d0eb608040858b5b243a29ac1dc83ab01da03c40778d4d15920bbc361869a8f6b228c3f5420184020fdc1dc83b30586095c0e4420187ee1d5c3ae810b16b608040f1921d14d617cc2f483bf077a0ee41d982c3036a08340df8c0d0f6a2b2407787c3100e1fb408780db02f6035c04c48078eb61d5c8bf47ed8eae1d6c3ae8d5f0bde17846fb851123f51f0e3ab875d02162d6c90e8a6b159203bc10081e30eb6357c2f785e10c2a184c2868d4d022e47d23dac7590eae1d746b0834d02162d6c100875b1abe48745358309035201cc3a681db18920dcc142916e8efb0e8409188190ef322dc3da43f787720ecc1fb410b83c61d743ab892d07720ecc1d5810b0efa0bbc08487788efb078c3ab875d125a) (ReplayFast.packedGroup 6 0x13ec49746ef8c1637646e48dc10eb217bc2f083b907560bb46eb82d31592143427d8cb70de61bbc8664a6b84de43924cac4ff1bd124b63ae892c907720ec6f182d521b1264e73e8e9b020a43fa3e8c6a70fa125c6353875d0eb61e7c3798b9719ee187c664479f8eba1d6c3ac879e925f13f46fb492d9796352c68846a78eb61d5c02691ff0d4e187468f48cd8c36187461648b58eb21d5c5bd8b790de22dd2458cc4716ee187c61540478dee1bf402348419112137240bc75d0eb6205c65d8ca30c36329241dc2d321b12066729810521c9205e3ae875b17222e4c30c8b888fdb43cc0eb47eb8de632da353c75b0eae47fc5ef46738eb61d5c33987eb0d4e1a9460d47eb8eae1d6c3398ac90d52310a3e8c3b907560bb40828ac88f9718645e647c99a8e1bcc6a447c5911a17e23dcc013001d1ede27783ee8f3f35745ec861f1a351e763ac8ac919321bc464e479b8dfe1be40234799821a14523c9c5fd00320f7a3c0c7590eae335c66f86f119b91dfe3b38969016625c23b3c0a901562c5a032c183017600043b3879280c7019400180628d171a2c30046d986be05fa36bc29f01a91b0e2df850c8ce730746258c40886f134c15380d6886b10d42f684368a53130c8c345018992162c2fb44f38eaa19ca25cc4d101a905fe0d7817e88e30d3c39343d98d061e020bdc01523e5041e083830f02f50c1e1e584b708e90bf60d284b101661764908819483c7148c1e58414831f1d442bf872882f714d409741558d061c5a0a6c75d0eb6181c20f86308117120404d40578c061992027c87f0f39011e3ac87570eb6358c026874d008e185c02791b714da0c2429686df116a22dc44f814d0eba1d6c1df85f3077a035c020803f0c71014614984c10191013e02386170eb21d5c3ad8d630eba1d341df85ef0bd217841dc83b30756013c01591f100a2109c02b817f15fe069c0458a6d061214b436f88b5117622dc43f889f0f72048c076815523d218cc302851505e61f120aac617009a1d643ab874d029b19d44ca408b8eb217a4023804f00a210b43ad85ef0115015e023804f00a210b43ac87570eb617bc2f4805714da022e8eb85fb09da1a6202bc073009e00ac02386170eb21d5c3ad8d63009a1d340d483090a5a1b7c45a88b70f32015c653899480af1d643ab875b1ac614b4184804f005606a402386170e9a1b7c45d887f0f72048c0768051084e1d741df85ef0bc20eac02b81a10c662d7430280f10a2a353a028c3b30772011c027875d0eb618e41118759219e18c2027c3bf0be617bc1dc83b302620144045804f23d610cc085814d002e0b0a0a6c7570eb229b449783bf0bde17a41d991cb02f62bfc07084ed1a89013e028804f0eb21d5c4978051029a0efc1dc85ef026229b404585e9076635141f180e115fe05ec06d83d8829b0f541eb91ce81170144023814d083e078c303808b23d6011c2f785e107720ecc1d582c3041e0bac40385108117011c0a686070eae1d641df83b90bde04c4536875b011505363ac8757077e0ee42f7813114da17bc2f0850f0eb61d5c0c7808b811619fc364408b8eb21d5c1dc83ab0fa101463ac87570eb6358c1df83b90bde04c45368309008e185c3a6852d0dbe22ec43f87b90eba17841d58d210c621814303860905da330c02885150d8501463ac87570eb6358c536852d061206a41df85f3077a03b42948122808f1d643ab875b1ac624bc02683bf0bde17a41dc83b300a205ec0bf804705fa04c4536814d1a4218646c7802f023a26546f7808b239505363ac87570eb6358c1df83b90bde0bf40988a6d0a5a0c2402383b30bd201440bf807302f624bc026874d0be610ec21c91ab0792003c0a6815501b62d746ad877f0d4619fc30886db0d321b2445983d307e2233c6948d3710a212e42bb914285fb011c1d985e9077e01440bf817b02661d643ab875b1ac624bc026874d0bde17841dc802b0022003c0a9814d02aa036c6808b5d1ab604bc3bf8369034a169c53686a30cfe0c2429686db0d3222c427688db07921f243f581911a4203c42108816808f0efc3ac87570eb6358c02685e107720eac8db8a6d05fa008400f81a116ba011c69086191bde03bc1758cc2808f0bf400f80230eb21d5c3ad8d63009a17bc2f0804717c2143c30d87ca85fb1d5c3ac91b714da1d6c6b1804d077e17cc1de86d71a42458c5f091ed05f901463ac87570eb6358c02683bf0be60ef402891b714da0c1c36b84711a4203648b1899523da2f82183c7590eae1d6c6b18051236e29b41848aff009a1d34015802309e6348430c87eb07920c1a279c5f30bde13cc21844718eae1d6402891b714da000c57f83bf0be60ef423886d71a42140406b809a8daf1d5c3ac91b714da11c41e4875b1ac60c24026874d077e17cc1de87eb0a5300bc17e44718eb21d5c1df85f3077a47f417ec0d7132901463ab87590eb6358c02685f30bde0bf4028843b08e1014617e87570eb21fb464a875b1ac601342f985ef0a52186430d8d2117c210c4028805702160ee41d991bb013114a617e8306897b004400744719a421864183c7590eae17bc2f484ed23ba351217ec7570eb21fb464a8aff034e1d6c6b1804d0e9a0efc2f783b9079211c469084bd0c3214a436c802b0fd610641c8839b05fa0c1c184883b108220f46618be114da236c43f88b700a6))) (q (q (ReplayFast.packedGroup 6 0x468a1d9cea10f021f42082c04d0eae1d74333826f0cca124c8578b8907de04143e88816817f17cc3ab804d0eba19942f084af078e02fc3e1804d0eae1d743328493215e0ecc6e083bf1c051a9685e83ea877f01b472587eb217d0ece05f804d0eae1d74333826f0cca124c88e87bd077d02fe2f98757009a1d7433285e1095e42bc3ad8759017e1a941d9868322491f2e2a1874d863e43ba1d9ce031ca60f1c3ad87590be617bc2f485e107660eac19c8e590ad60cac2ab8461179633c430c8cc708620f4c366c67f0d311a9605f875b0eae17a42f087bd236a15ac3528e85173a2d743668b748d4b01343ab875d0cce02fc332867384de124c33f804d0eb61d5c36586c9058a13bc5c440bf8be61d5c026875d0cca17842578493215e02fc7258e570ce61a0470191311cb119ce1e3804d0c0102fe02687570eba199c13787bd017e0efe7408e851516382a05fc04d215e1d5c3ae86650926199c13787cb0be6178425791b5047a1ef41e3874d017e3a8440b83eb0806448420784090a522e7c6c88e6d173a007c00a886700bd02fe02690af0eae1d74333826f0f7a1d342f986650bc212bc8da823d07560ee417683bf233217bc2f483bd07661f4427786a502fa095c05f822b0ce51a968da87bd0eb61d641698ac90d4a326c5978cbf158e1bcc09a8e22817f0f1c2f485e1017d20661e38600902f01343ab875d0cce09bc41b88730fca07540fb90f51c7d19ce21886728e9b1d3474e40bf890202fa3e8c04d0eae1d74333826f0cca124c1698b888f9746d43de883b0fa2205c7408e851c160cac3e5481787560ee4176883b159246d43de875b0eb226543e586a50a0632fc3798dfa8fa31f446e08e4b1bc6380c1f7806d030620ca3e8cb891b92382c6f4806d0306452c0ec46738ce61a9a3e5c3ab07720bb43ad85ef0bc220ec28a8ac9192e1a9464d47c9965602a44bc47b980461ee2032c06d00c91d3657d88188ce719cc3e546cd89de0b143664739913622b2377c89b118919ce3558816852315943de404d8c1a01320e0c2d3102d0136307860b0c060eac1dc82ed0bf61d643ab874d038224bc33985450fd61f2411f87170cc21e0402680db17b22f7c3e8881712e21aac2d583711ad23a0439c82c711b2236c40a86ef07ce22c419186f307420a445d748b18eb62b645cb46ef92e21d6c3ac8ba30de62e6430d8cda809b1d5c2fd87590e2e1e0437787eb0a8a0eac1dc82ed0bd217842b584630f3a2e74026886783de44da3c0ce8509f63a82026cbcd009a1aac7408e1f1d1e0cac24d87808f9319cc3f591e50f911fae5d58e568f93180c3398545125e03b40e083ab07720bb43ae87590e9a0ecc19c813301b62f645ef87d1102e1aac2d583711ad23a8439c88e310fe1f3c0c88b930eb622c445a88cd02b62c02339c92f0382180c1d583b905da17bc2f0850d0bd219cc3308867235e1fac7298e590f9215ac06d8bd917be1f2a3f5c5ef0bc214341d583b905da070433986610c0624bc43391af0eb224b406d8bd917be1f443e589931d3a04143f5492d87560ee417685fb077e17a42f0856b23321f248f3892c90cf17ec3ac875717c21c542a184dd10ce21cc4018bc097c30c7c1d983ab0672036c5ec899317bf17f41de83b9045608c45edc01321f92f662fe85f30bde10c421c8bd3802a43f2339c6030eba1d5c339866b1d02395c74d849317a524be0e083ab07720bb42f785e10a1a0efc41d81a1125e24b637783bf0be60ef460d8b2b0cc232ac054897901aa24b457ec25f047924b660d840d8eb21d745c941c18c060eac1dc82ed0eba1d5c2f985e1076609bc335823b047e124c257892d01da2f7c19c8bdb01b62f640e087d10a8a205c20686ab1cad151673e84fb1d3510362d58375026617f43a685e1102e07443558d691d021ce475088d911c6236c43f88750f9e064420685450a52056c8908b068a8b1d6c57e440d8eb61d643788545175e2f74206919e97bf17ec3ac87570e2a0cdc2a191b51c96444c72b4bdb863e0ecc1d5833901b62f644c981c18bfa0ef41dc822b0462070487e499387560ee417685ef0bc214343ac87d10f963a7408289930de232da5ecc5f30bde43c4218492d925e1bbc2f083bf0756068441d826f047e0c7c11d83b905da17bc28685fd0eba1d6c2f983bd17b232cc65a8b9f01aa118412b8543045624b44c94bd38eba1d6c61f8c4107de186c88d4afd95fa2f4c30c8bac975713ec72547cb8eb61f2c5d54bd992f2029c595492d8c362e3a3e5c75b125a352c3e546ef8c1e1bba5d5c92d1a26186c5d54bd7837a1f4e2fc91b90fa51bbe30686ee97830c7c2fd875b0eb22f02026c75b0eae01346ac861b17ad2f462f485e10acd1e763ce879b0eb22b243ce86f319712f363cd879d05a6387c2ac8e8e97971d743ac804d1aa61bcc67746ef8bf61d643ab86ef0e2e0cdc3de8dc097830abc159869a97472f0430e8d04916b1d6c45a4b93846a19225c8c0470bf122d645a88cd11612e2689381d88f931d643ab87c90f3633b43788cea96f322fc3e981b896ef42c441247c98eb21d5c3e48ce896eb3a149058e0a96bb3a147058b5b8aae210257fc49308c52bf63ae875b1a2a354430f8bd091631d743ad88b095f70cac70b4ad98c36332a4cacea11cae265470f4a8b85a6265619590e4925f24bc4ca8e80925f) (ReplayFast.packedGroup 6 0x100c27783fe992710b46494cfb8022035267bc4a70835108e008806085eb129c21183fc85e30bd41d282f099eb10241e64ced84de0762675c1fd03ad33a620f83de899f133c29b843099bf00641ef4cdda1a2326a665d0c70799330e3048cc2999344241e64cc3842e0b740f54cbf85660ab265dc40307b532e622c915109b532de304827b042607a20bac161035e05d42fb4cb587c632ce26f84da994f00a46234ca585b203e2651c0150842460a20dc41b07f93276303841f07f9326e0fa81b8992f137c87b84d8992700548c14c478c0e311a625c2d903b131263d480f885af1f3c1d042cb85ae0b2c3f34c47883e0ffa621d0b907d9310623284df07c530fe2a184dc985b0f0c3004c2b8806137c8c14c1d8d5e187c0eb4c1b88120fb245bc8b70e6d303620783ec97c3104c7684bdf835a04446f348ad915a17e25edc3df07c6100c26f8bd987da2f3688684d89783047407b87ab222d2ebe3b7880305592eae18682ee97470afc10581ca973b166c1b0817e973322cc8e18726972b183c13d820903d12e4605e80889713126c85f4b7985661a725bac40b07d92d76399866c965f13941e84b2b9c561f9a580c1ff03712bee0f781b895b31164564c4ef09261002563c55507fa0ffc24984ef08b245444474a8ba1f61f624cac2b911b1264e340872d0e3524be137892d8cde19a2471c4e51131236e05e90c90f1a022246cc2ad119f434c0de484390860f32466c3c32319231615c90c0918344d445486ae917f18348c642fd86e60bf245bc87d11c522d63fc87729163006c1f14891804e0f1444848ada1f61362455c01b0399228e3b1889ba16e0fb244cc4d9220a0f42446c3c51119225e210802300b9224600b91ca911f155426e488d804e472a445c49b07dd22163388883914221d2440c6b109ba1ccc2a1871c85f30dc417c487f8ea2471a439c57b2431078e25b81e287ef00541fb43078afa0c1a238c75108e120863a98b9490270c348ba46df8ea61b7a0b9c1a702e51cd63a787348e6f1d3c39b40c78356031a36dc7530db51c8e3a88722819b06ac06640c983560322091c1a902451ca63a887288e431d4439047278ea21c9a338c7550ce11fee41087fa8feb20843fa47c790421f1a3e7c87f0f9d00064098000900b204c40247af90261eba3d3c8130f4d1e2640987888f5b21cc3d647a590e61e923c7c8730f1d1e1e439878690b7228c42d48539146214a3fcc8a30ff11fc645187f090db22dc436483d916e20f243bc8cf10ed21c6467887090a3233c428480d919e203231ec8db0c7921be46d886e8f83226c3e047a391361e8a3c6c8ab0f1921ee46088908f0b23043c24879917e223a31ec8970c7921de44c863c8bf3222c2fc45d99102176243ac87b0bb1219e43c85d8903b21dc2ec481b90ea17621d0c81d07411dce40d83a080031dcc000483b8eba013490f48378786439a0c8c1a50321064e0d28192819706ac0654195834a065236cc0950db114a62db852890671d6c8b046d783661b5a25cc1b30971022e00c808a87c3006c1f048318692063a028c1ab00a119d63aa8674903f14dc8c448178992462a40ac017227103660d980d881a706cc06940d18366034206bc1b301ad0f7e1e183de81ab06cc06a4179835e05e20bbc1af02ed05f60d7817c88bf0f1c22f41a1835a06820cec1ad03390f761e183dc87c70f0c1f143db87860f6a1ffc3c507fd0fee1e283fa87fb0f141fe4131836204c2096c1b1025904be0d8812e88bb0f1c22e4461878e1182375c75b0dd5066e0d6819a833f06b40cf474b8eae1d2a21bc1b3086d05ee1e1817a820f06c408348079b6e011a3fbc58f23251fae30790ae8fd322dc3f447e7874217648bb881e8fbf17e45bc88828fa320541d0479d8742208440f454589f615123c0c26f047d1b4646d87f68ce742dc3ea45ef863e090411e45458aa644421dfc01508710ece03790b485230cdc11f41558c3a2e5a082c7bd066e1d643ab8154808f01343ae87570be6178433284af078e04143e18046817f00448e540478be61d5c026875d0cca178425780bf020a0ecc85782911ca6011c72c43b38eb21d5c2b286830e29011e2f98757009a1d7433285e10cce12bc85784931c96103402388c110620fac20490f11c8d0a4605f804d215e04141d980db0be61d5c3ae86650bc2199c25783c704de0a441df8e7d1d0a15142f781d50fbe230402345ef83ee07f47198bdb1b0d011e3ff8861110a011a2a2c757009a1d74333810504de0c7c87282c5100d0efe3ab804d0eba199433386730209011e2fc8105009a1d5c3ad8047173a150c15884dd058a13bc36843b3809a1d6c3ab85ef0bc20ee41d582eb0a1e1b42082c04d0eae1d7485781050cca124c72587590eae1fac1f7883111821ffc43084dd09b2150c1d982af063e1e6c38c8e588767137c3ad875905661a82082c0bf0be61d5c026875d0cca178433384af04de124c14881051ae20eca082c5f30eae01343ae86650bc2199c25780bf052209bc08283b39d023a1416981d90fce1f7c40988c1111a1ffc5c890d6820b17cc3ab804d0eba19942f084af017e0414148c7590eae0cdc1488718820b01343ab875d0cca124c2f085f3095e0ecc90981050a8a0efc169881707d643c490a43bf809a1d5c3ae8667046a42bc1d583b905da19942f0879d0a52)) (q (ReplayFast.packedGroup 6 0x940f681e905ba45da8bfc5c50b8e19b28bec25b047945ee11d9177853a0d4c1e051758c1e07a20f2c1e522e30de411f516f849e08ea8b3c3330781458e6ee8d7322c306cc0d880210026083402d5143a2860f42546c6111519452e23283d0a287441426d513f8806018a89cc4fd222144c60fa81d5224b33743ee5123803618fc34b83e2a24344b4449511d8c2a0ff288dc27f047d446607c83ef21ff1ebc41c50f5803e472a879c60b0e761b220cec37d0b76056c0ce46a9a16242dc1f686a903ad382e1688e0aa1e30a6411d50e78a661baa872c6032319436e8b58248a19f040409750c386061b6a74ec5bf070a1b143a54e9788fe117a743c5411ccf0c740984e59854e03625e5c1fd0c4e2f2c0eb4e538a6214fc08a4e478a8204ba720c01102fd2a36013850b0801045e4ec8b8301c22a32089c1130012045a71fc683229938f613f8e8099bf123466f4e2984760dec11e4dd38c0619dc3344d518cee192a023c0471aa105d602381748a03011c2804dc1808e45f26d7c047231d17de02385f68783011c1e04d9d84a608ea6c0c047047607a40f68253061a0f0257fc54315fd355e232849308bd35260f781d29a330c7c11f4af995f22d5a56bc13715ad345e033876e99fb06f454584da99f346fc1e74cd383de072a667c5b306ee1f9a540ca8101de26b2588d1650e6d2c365728b47026a334a538ca71162204ec5864cc7888e1dc25eec33704792e8618f82ae84970d3c2c38173049623543934b8f83fa0752026c459092601342004b0396062e3c07889da973f100c1f54b97a186326a59fc50b05d92be6679813515f125c63c880b8908b18ec2ac8768907707dc89b480d8aaa136a403c07108b11fae01481ea8fbf43543ded0cb05591e7e41583ce8ebb47641e7475984de08ea3abd0d103791a9e010800e8c9b1bc459f461d8902117a2f4c02907fd1786037876e8b5b095c00b81c887ef0b5446043bd86ee1cda1dcc6830a210eae0108013041a01820e0c013174105561e28600829b0f148c6410ba1aa43dc6594105834e0d2c0419170809b13bc26e40478eba1d6440390cf0216100c0a681051d0e011c74b8649046a1d5c353861d12e21bcc0aa4047808e0f14026918c820b20ec02685e90eba1d6432491a308ca1fac1fb8493020a370403790b30c76233466341058216100c41d849307ee43d43f5814d077a0ee411591a308ca17a42468807020a1d743ac8649046a090430e86a703ee1f7c5cb863b06860dac66387bd02660cb4405880d1196237439385c90e6d04161dc83ab1c52367403590b30c76390408282ed038238fa1fbc83b092605346e9806f07ee19342f090b287ef011c41d814d1ba61fac72990f5077a0ee41158e3d00de124c403826f0eba1d648d1864908ca2e7c2d68845216207546c0802307ed19360a6864d1ccd1d6e0fb81d48c3b100c3ad87590f3e187430c8bdc974308340e4414d8216100c910410b8bd2042c0a680468217042c2f490cf1d0e01348d188cd08ca123474e8daf0c76154c2f9c06b0ed116b68678e8708aa114c31d85430b5a3a722f4d0cf0eba1d642f985e92426385c323464da19e3a1c3ae875908ca11ac326825f1b5d17868678e870c76178474e4b9ba1ee136a3abd0f5077a0ee45cd410b900e1d643ab8ba10215333672382ae8217042c9098cc78482201c13790f50fd6390472c8bd583ee06e45e8d12b03a92f2e3ba889497431a0490982350e2d178686785f30bd217848d185ad092215a4206c33715f90f560f78d488217331c86785f30bd2011c085840d15fa2f2c5d083d523452f2e8bd883a974312448d1440d881a201a3cdc0230979042e403840d219e1bb45e8800921ea011c30b83bd07722bf4085879b17371fac115479b8eba1d6c3ac8b9b0f361bc467c8cfd0c362e825cdc7591796333430d8bd50de62e6a666c75b0eb2355c3798cf0998f1bb486788070eb21d5c2f485e1242608d42b38cc70f363332663c7590eae331c68c86f31a2d333666786f11999433e86780469c0f381c33850d9979a0fba61fcc3f08c5433e026875d0eae12a433250af85de07aa750c465079916b6403875d0eb22e4c2d64e9b90060ac2747c06d0edd3a1601183fe9d03097c11d482390460f3a73ec023001d39b68e1881c9caf154c26e4e4b88b6159a5c8c0671721236e03388da9c8f43b426d4e338da209c2711c1b91c3f436c3ea4e1784be1242705d0bb03ad381e45088e09c0708346fd4dff890a117a6fdc02103d137de2048d8e9bdf32f41f54d8f87d6332c4174d819bde363c0fb8d809bdf07d40ff8e529bd30c4437540bf8532035405f80d69bc716541aa817c9bbf006c1ef4dd9805207b26ebc387033d37166e18dc50bed372600981cc9b6f083c68f81eb03960c2c1c082ee9b2337bc6f683c09b0f13fc5e04d758a6a04c26b8c4ff09b135a616281ea9ac702ac0654d6185a6075a6afc2d903ad357630186009ab317140cf4d55a196354e16a82b0828f445c3e081469aa30d6414a83c09a9f18341fe4d4d85a6074a6a5c2d30559352615981ca9a870b4c0eb8cbf83de32fc0e54d1f8c12347a69bd1730dbd34a62058ed4994b13fc6524d2189f60fb268fc20f03d134768b387369a37211c22b4d15862608c2564cac9111d344e11082bf0395344626f8d058a86136a680c4d919ff) (q (ReplayFast.packedGroup 6 0x1e7c6c1811d1bca2a3c15c81b1035a043c1628bae951f000c00281ad0f3e494c0e18011002e0aac2f885e3076e0ec42fa85eb05860ae458e80a31b891e7e0e18003000a005c00882ab0f3e037c547802d154235bc1db81ad0762028c1618b1c8f3f000c00281c3002e00443cf4aa1836606bc000875f199220b48688465079e027c071824103792a3e15592630f3f06bc15583b707620b0c15c8aaa85570edc0d681af077606c46bc811d005a377408782ab14f22a3c11481db0f3e2a82155c1b1035a35e408e8ddd021e00b41db83bb01be0aac5be8b1d0452076c607879f814e36f2155c3b707620b0a0e1d253076e06cc0d681af07620eec1d48da124ba0aac4b08a7924ca2c1c06f9263163a070c6cd42aba4ba494c6d08005076e06cc0d681af07620eec1d482ab063e49840af895324b636649328d6d027a004c92b875e855749749298da1036606bc55e895323d20384155879f10052af692e92531b420edc1d883bb0752496493292551b3e469c55e925b058a35b40e980130fba495e9338d9aa4ab497493292531b420edc0d983b107760ea40d892551ada45840318d9b24c6495c0ed8abca4ab497492d91e905564954401476d8eda0ac2933d0c721a20f3c07181ba8557037c1555265836606c40f7802d00c635b2930c005035a06bc18f813502be36628f4d1a7000a000c2f885e3036606b40d882c5021e365c8f481ef00c607ac6b686130c2a36c428a8da50a0648f40168a38a3d3000c00281b1035a0b140878d9724c2469c9298da124ca08340e18d6d023a00ec507878501ca47a2932c1b1035a494c6d083b703660ec41dd83a91b36498c49d89c124a228dc07281bb0fb2495692a876ea4c7038406f8cf8a4c306b40d88b0701de277292fc6e10c6d469e8d3925d8362494c6d0925109ca28da928c5f10bd613b28d3d1a7036606c40318d6d24a617c42f580e124ba00b4928525d8be206cc2f584ed1305469e6cf8005000606b40d891a7058a043c1688d96a34f07bc0d981ad0362497449d89c124b2494c6d083b707620eec1d491a71ada004c6cd81d30fca1f7441590d1079e03940dd51a78076469c0e9525d83de494c6d085f1076e0ec42f583bb0752038406f8cf91b36070c2768c64a4b700ac9298da1076e06cc0d783bb0362254c4d2802d151e495c1378abd058a076c1148d9f0386074c55587e501c61e7a55ec1b1035e26940d68a79000a000c0878abd01de365a92bc1af035a29e40d9925712a5494e0028003076e06cc0d681af077606c400d8015003235b4929895314f2269408e802d1b2e2a3c087822903b6495e92c8aa0a4a7005400c8d6d24ae07bc9295257802a00646b6801b000a000c1db81b3035a0ec41dd81b124ae047406f8d97021e0b0c4b98b1d16fa08a40ed8c0f24b3029c6ca5257802a00646b681b3035a06c449d89c100761e143b1925581463652929c0190036494c92a83a907760edc1d88d9b03620b0c15c8a0ea4ab0edc0d983b101be00b41618972a4a70edc1d881b113ba037c1618b7ca4a313b45d4524f836606bc03b807912a5493620984091b09492e18781eaa4930c4c18581eaa48f005c13581cca48b16242da8568a487155c26e52418b1e05fa91fc42700460ff2344c6890c6548f64b380ef128148962ff86990d3a0d7418983c08a2f0c242968123244a032a289c5170bba144a5efc00b001a0f145ef523b878a0f1c26284ae88d30f0c1e285df0bba10c2233c46708d2219a91cc30d052e076c11852378b8e06823c9c55709b5099e240879284c709a413183c084c3098413383c0a46b1364882d105079d48ce309915aa4631e0c01c522f804a0b8c0f6522d89fa1362915c0d1172a082414f8003039148863078021002608340e08e03172a072c1419221008d134626880d6a45318240f551cd802e12148e65227841a004c01086091a3e072c0e0922383d60e041858046a44300840099221062a072a910c05b09720eaa90fc43b07fd363e2058d8ea43b08f411f8255049e09f41e051dd84ae477290dc65b04b208ea90cc2590c95485618883c0a3bb477411d52138cfe4532388c5b90e221d2a908c38906fe08fa8b8c38122e1482e00d91f0a40b170c901c3850e9548062e1837f0e95377e22f801b1bbd34466888460a3ff117c23183fd0802467e2da919ea3fb096432751ed8b82375a8eec281047a005c12b85ad23ba47b40e64cb98aa632e28fdc3370cc61c628fcce6d0e4d47de2a984daa3eb19dc32451f3800647c611e823b039207348f3835123e147b61a891eca3e30dec8f6c297078147ae2cc817ea3d320941e751e7839a0c4c0e4421f8026087c0e451e588260f328eec257002e16b418981cc9bbf377c6e08460a23b00a488e51d9802608348ec51db8b2217da8ecc1c906b2072a8ebc50b022947560148400a39f095411e51cb84fe0d4a8e3c3550479376630a8dd8a37f047401d519d8aa646728ddc409079d46e6304918c86a708fc1a9823aa36f09dc8dac2a1047546c613f823aa35f057c8d5c35f0479468e307866ca33f14c4280519d88b245468a884dca33309fc0f4519384fe0a428c7c4910c951ade6f486b70c01462e12e9189866208f28c3c35502ae465a8c0c615005207a4186823f06f245ee8bd823e821b0e0c08685c1034145fe13f860f22fe446c1be81a10476) (ReplayFast.packedGroup 6 0x37c58d4b9981c22cd21dec5b3077906265cc86de80a30144260829302df05bc3f34051852606240c383a1009e01421b7c927035a2cdc0d7837706de08049528c98a55f0384671529f809e4a7a956c1ad06021a5459252a1835a235c34892a0a50b17c42f183b707521aec94252ab835a244c0d7836506d62cb49528200a5530c14147802d0742013c94e52a7835a04d40d98969068217c41db86930dd64a4c5ab86170e4e234c4508674a54b17c42f183b707521af4942d2850dd54a8e0708b4ca5431c9c5ab529f805e12fc94ec16b01994a6e3498691156a038c57652998d2a2bb294bc1b3035a257c1498b3895ab06b40d78b3b026e2b5256bc1ad035e2b5a94ac1ad035e06c44d18137137d01460b5805096ab1e7445e86da95ef2bdc09a8b54a52704d42c38b56a52306b40d781b1139604d44d7528f81de0bec16b8194a51b06b40d786ff0de62be259ec1ad035e1bc456bcad716794a2e24080190c3a11846e083dea513198c38e5287843218240f580610c6e0c3c7234aff904a20a485b90f707d62bfc26d49938b16264a93cc76b09b5487e93c921e94f3069c0d581a5129a015453c4e4f8b6a143a6c5c409188535ee7278d8b03ee35ea727c1f503fe393a942d0e50e95108e06a842301ad4a0e04b91eaa5030a7c06c527f80da000293ec4e909d617da93dc47f08c1353e8d6919f1a9d49e61ff84c5080149de1ac82c2a4eb1b5c26384d30cd549ce341871ca4e311842618462a4df1a04395871aa4db445c3d190cb01d6498609d82ae9d0b1084742513d8b8e1d2a88ac82d10d213946e2d265088e0f426cfc2b91b3706f42f7c5ef055d33f618f823c99570f3422083ea87c30f0c1f04b9f8f461f5a561c4db227a1c12550c60518592606340872b0e2e258e32f86008f3f001404d43d78bd6178c1eb85670ad22f7412f84d789ae019c0378da889af37340358d9487af17c42f5854312c6124c22d8aa11586137c1eb84db10c242dc2768b9f07bd0f5e2a1896308b62a8456184df09260f1c1db83b107760ea4001800519fa1e7c1eb80151302135c27e92571ae61f0c2078d908ecb1d944304ac392c6116c3cf83e312c6116c3cf88b107520eec0d981af01160edc1d88ac31b362a840d681b10a86000c0028b2f02be0c7c15c82af100643ec26e84ef09fa04446cb4ac38f3e06cc0d7808b1542150c5618003000a32aa67ec1ad036249bc0884cab835a06bc0d88b2f02be0c7c88a92609587258c22d83e30f3f2b0c55083e512c6116c2f885e3036606b40d785f50bd6150c3cf809f013600441208005086626046558e2d1b8a01b4702815f063e4942655c241081635e42728cfc89af0fbc88684d69587258c22d879f12f306cc0d7801701351e7e2f1896315420f9424985f1076e0ea42a18b2f1586057406d823f0a1e09bc331866104fe1e7c17584db10c242c465589790cfe1b4a655cd97163a367a561cb2f07ca17c42f181b3035a06bc0d8815f063e49c46ca8da124da143c6cb84fd158643bc91e8d9f1956029413f8b14a4db06b40d8926ca4e32cbc0d781ad02be0c7c2f885e30bea17ac0d880671b8a4984936d26d058a044c937c4ef222149b659781af035a057c18f82b1100643ec932526180ce0f942f885e30a1e36d427e807521dd2a864b1926109522b6a3cfcaa100ce1e7a930c96324c249ae2548dc6a4c3258c22d81af0366026c00b8005011606b42a1806d095239747188e0909ca057c6d6c31f0572333267ec2b919f92cfe1db81ad075206c4013810f167e0442597cb2f00ce01b46cc4b2f9b2a01a46dc496388be11944b181b3035e49846e880671b5a022c5978e64a4c3117c23f9260a4d30764158926784de3462597cb2f105243dc2a1926589ca136a930c45f08ca258c2a18dff24c2019c6d09265079a20a487b879f09b549961db81b3077606c42018409082636946b6911d0046018c02e80130455498622f84650be2178c2fa85eb1b8a498455083d0a4c320a487b8aa109b525e60338978930326040e14963a49e37fc4b1525d89fe43ba92dc3b707520bba92cc10f0226009c2864cab836606b40d880a301ea48f24b1c5f10bc60edc0d981ad0752150c4b1925900ce01b46d88d9924b614441778d9709fe0b54655525b835a06bc0d880db02be0c7c8708d9f004a44560879115022149664b185e3035a06bc1d485431b2a37540348db90aca1d2c4bc80db02be0c7c92c925b0cd925e66ea85f10bc60edc0d981af075214446da82ef09fe0b544bc525b84fe43846df49638bc60ea42a1826f12c636546ea80691b72159411f874b063e19b492cc6090c0e36fc8808adaa4af13ec27e8df2a49f0f1c3e14075836606b40d781b100e92b6e6d280671b8d2b0e27e82d121dd258e0d981ad015a02c4052896280eb2a0403a923c930306cc0d7924f130201d456d497992f201d45614cab8f9232aa92ac3390479494e704840b1aed494615c88cf919e0aba8f4c40b0385469e15c82ae963b0b440ec4b078dc21a6a55ed0d71be52a862f885e30bea17ac2728dc48f3f13946d042ab8466008411541c3836606bc0d892530386254c49d80e124a2260a0c9c5b306ee064a0e1c1b1055606bc4d292530386005c3cf4a8f8be2178c30986150a291e7e1db83b124a228dc07282c3141d0aae0e18011002e494c00280030556))))) (q (q (q (ReplayFast.packedGroup 6 0x1d82066c1af00a22b441a18751018e06b45418369036226bc485854903461c9c46a88d70f3a0bec1848301158a24a455a92a5040216cc43e85272531031e0d7805115a206b45418369036226bc0d98957121615242f881a30baa173c25d84c1096a2c3457a8ae90c8618fc4c38a9b018e1c9c46b879d060a0bec1848a91158a24a431686530d6d031e2a481ad035e1bcc32b820080a315240d981ad00a24a4409a896902de05c40b6839106520d9c95589290a5a03344c3929308e2234446988d70ef21dec1b2929d024605ac25a8065018d0d962a48051026a06b40d98969252205bc0b8816d06520334949898708e2235494f8b4311a622841b38b1706ca2cb4015802d161648e430b862f0cea2bd2066c54900a24a4409a816f02e205b495589290a5a06b40d7836b04020d9c58b8365165a06cc4b483410346196457a84c1019a29c43228b4700fe16141b788a5009e215443e80c908e612743318b4886df06cc0d6896904eb130495e40cd898201f412487f322d6013c44e80cd09e600ac016861724722c2a0b8c1b3035a1524028813512d206bc3aa875115ea2d5c31f8641168e027c03f8d6482df06cc0d6854900a204d44b4828905262c5c57a8659036606b42a48051026a25a41498af5035e0a345388643168e01fc32089870e32193457e8db282db06b42a48051026a244c1a09291034606bc0b685cd0a42149c2968b51169a24a494292ad04021e749508691251905b60d6854900a204d44899291035e05b417d830906022cb44948b25254a0804349898725264a3423888d5119645940b785ab16a21afc51692a715e905be0d981ad0a92014409a8969034621f4260873515ea1a8c516416d836606b42a48051026a25a41a0929103461dcc3ce918507421fc442988a111ae4a7c0b692a902e205bc2a48051026a06b40d98969068217243388af504ea261c393864d0cae19643b38b4884eb06cc0d6854900a204d44b48341252206bc320863f14e22d1c03e824d24c611d20b8c1a300a20d048c2816d0ee622843bd81b3035a152409a8969035e032403e807f14e22c3432192bd15e905b60d981ad0a92014409a8969068206bc25d84c1161a2bd43218a7100fa436a028c549076e06cc0d681a3035e0ea40d88927166e28c44bf816d0d2a0dbc49487530a5a49bc588820106ee16cc0288cef02e2335c32d865318461d8414480a70ee64a3c3fc88ed04ea073c1764171834615240d68b37036625fc0d88a3106de24a43a9852d0d2a05b40d7892724de2c44100837700a233bc2d984b5015205c41468bf90c82261c2c3887d11aa1ca20b8c7730fce1dec0b880c89577161c394436f8a920dbc34a816d036625fc0d88a31035a2cdc49381a3035e49bc58882010e9e2aec677829300a21e742e6852711ae338c394869119e52aee4938aba8d2b06c45188309060224a462f8695255d05b60b6854896a71ca425d8e6c964f06bc0d9895715a2152414682931532190457a4b118bc60ea457cd2130e952bde31f8b3c91071304441867494eb12ec03f881d10a211ca4c4c54914ea4a5493781ad035e23fc4c4820115ee1a443498acf01c62aa257bc1ad035e29dc1bb85a715ae2cf42bc8af70e4129d69378549035a06bc09d814111f6262410086ff0b4a0dac53a8a8906861c8c57bcb11119529d60d681b1035e265c348869314e92bd60d681af15ea04d45a94abba42628b62f883b70cee1baa4c4c5e307521d2c35c8760925315244948cf0930f15240d681af15f125f612c8238925306b40d78af691db15240d681af19322c9c09b8aba9077119444c4549a4de15223c0c6130c011bde33b8d5d257e1c2432346f58e7649ca2a8c603185915260d681af02c606cc2fa85eb1c422bf46cc911b1c0215241e383c32566242c476849100fe24a22a4c1ad035e058c6dc85e30752348c3a581ad035e058c57e8d991c4217d437a8e0f0dee1e042a4860d1c1212bc24d89868a93383c2a485510bf6359c2f885e3076e06cc0d185f50362357430686eb1c1212bc24d883b0dfe307c66d8a2d12fa1954296888519b120ee0d981a3036230d44c48a531a6a195429688851a651bde0d681af02c6388437a8e0f0aa606b40d781631c421bd4707863b15fa36640338d230bc60ea43a586f704de44a433646f7835a06bc0b186f71bfa096411e46f7835a06bc0b18e210dea383c31d8d230bc60ea43a586f70926199433b883a8def06b40d7816315fa366471086f51c1e18ec03390b48deb06b40d781631a4638842f183a90e96118c11f823d08c2124c13782590c8a12a46fe8e091aee1bd489786f70dfa356a37ac7010df61bd2691c1ad035e058c710860b1a464acc3b04d238c16348c1e28760907720ec7094d23835a06bc0b18e210c163004707863b1b722bf45978e09093642d2600c3c70ec1261e0d981af130e34c466b8ae90de601f403f8d2f180219146914d77836606c489a9137216e07bc0fa83eb227e35da619c1b3035a2d244c380a718654afe33b86030ccd4af61498670a5670f1c95948858526130444252bb890a1182929ce050be217d492981c38866070a95cc6e10c614ade13f8dfaa56b1b84319515185661a7a5acd15108ad1be627d90d88c9b193437c86f316b119363268b36a567154c7074a7594ea038c53f529da3de4a72958cb350d2a) (ReplayFast.packedGroup 6 0x31e060854900a2030c09d81ad036206bc0a08997061214b40d9894d0ea6068c37f85a506d6031c544857906861c9c46a88d710fa1e7425d84c1051a29ec542864314e1031e061836b00a2169437f80c10a9204ec0d681b1035e05044cb8309036625343a981a3018e15dc53d863f0c8a2a145388293067e3472063c54900a2030c09d8141018a0dac2d286ff018206b40d881af132e14b43a981a3116d03160d781b3035a253425d84c114f618fc54240c381821d4c0288549036606b40d181af252a14b493780c3026e15ec4af890f162208042d280c5005e12fc0b6813510fa0e5c14688d50e5229c43208ad6818b01440d681af0a9249bc0618137121e2c4410085a50366257c2bd80c1252a14b43a981a3018a155453a40c580a215240618137035a2cc40d7926f121e2c4410085a50af6030494a83090a5a1d4c2f885f51666031406383c9026a18fc56b887f0c2e037c2188b1b0c1a0384300868f166904d60d681b312be068c59c9297098204d2063c1ad035e15249378051018604dc4878b11040206cc4af9295076e0ec41dd83a901c22cd41e98e710ab22cf47308645257629c403e8da2818b06b45998b310366257c29687530be217d4015802d160a031c21d83d31731030e937854900a24a540d981ad035e254453b813f018600bc56580c50aee15d42a58acd19920ca456740c580a215240d681af14ee06cc4a89295018604fc3b7802f005a49bc47f8b1104020ddc2d380c1061214b43a981a3018a05bc45d88bd10fa1e7425d84c1159a2b4c321863f153505be44983090a5a1d4c0d186df110a1892062c1af036625442a48051252a030c0d68a770b4e0304296875303460a4c14680c515a62a5443e864111aa2b5c4108170818706b40d7854924de23fc588820100a229dc2d381b312a2030494a83090a5a1d4c0d18195037e2b4c0618397051a2a543218641159a2d4c56b40c3835e068c94a81b312a206b453b85a7037e2b4c1bb80c3097605bc57b8acc837f0a4c26080c2832b06bc2a480510af215dc56b8acd030f191411e417180a2152409f80cb8ede200c15740c3818617648f780ca82df06cc0d789510346173c25d8acd0c8618fc54d8ad70f3a235c39340c7835a06cc4af81a30c2e18bc063416d805e12fc09ad29d0bb1031e4418b38818301442a480c1026e06b409d8b3b036226fc07092b0818301442a48989035a06bc56a8141150d01462a485f1076e06cc0d7805112162b444ab80c7051e0a4c5488af5018224a431680cda4261baa060c051018e15240d78ad10366255c1498af501820a3c5488289154a0e6c0d68a83036226bc1d4852d019a048c07680ef10262b12066c051018e2c9c4c381af0366255c1468a990a922b441498af50c862b942c183970f66470c09a87268187060c0c3920f024503060d781b312ae0a3c548828d153206c44d783b7077600ac01780c301822b7c317823304d63652063c1af00a22b442a4832102e206bc02881ad150606cc4ab80c7014e2a942a48187019a2b441b481b1135e242c0d1816d12521d4c18487d122ca05bc39b82010e12258a0b8c1af00a206b4541854915a204f44858170818f06bc0288ad10a9206b4541813d1216031c0b8c6ed1622080437e8770818f06bc0288ad10a9206b4541813d036226bc0d98957018e00b4548876f0fb205c419f833d153206e455a81bf1b7905c60d881af00a226bc06681b312ae031c0168a91005e2b7c0b6892906121d4c56881ad150600ac1b4890b0be20edc0d185f507760e843e887cf22ca05bc0b887090c5210e411881858c2a18020b8c1af00a22b440d68a8306d206c44d78549076e068c1d4820124e616cc0ca928f01da05c20b7c1af00a22b440d68a8306d2242c2a48b11040216cc39b416d836206bc028929b135d031e06680c7035e014456881ad15060da40d989570346032c027816d030a24a40b7869324de2ad46b5833d074106160d781b300a2255c06381ad150606c44d783b70752145c07680ef02e30bbc562416d835e06cc0288957018e032c3ca9165009e2b440d68a8306d206c44d785490d4605b4494851701de03c40c28ac515e61cd4362820082db03340d7805115a206b45418369034605bc0b883a1067a05b20b8c1af00a2242c2a481ad0e9e35ac10087090d7218020b7c1b1035e01444d7830102db1a4c55a40cd818e06bc0288ad10a9206b4541813d0366255c4c380cd0b0615fc5868aed026a05b438c816f06ca05c40654365836206bc4d781b312ae00bc56f8cc906530f4c7384171826a06bc0288ad1130e0d0c3cb91c30e4505be02881af035a2a0c0d9895701522ba40538aa50a9205b41008135018e2b4432d83bd1c0e2bd20b6c1af035a014454181b312ae05b4574816f014e198c552416f80a206bc0b68ae9130e03342bf8aed035a15242c18b0d0b922b441a18751018e2a0c1b481b1135e06cc4ab890b03464a3c56292a512520c243b983a10ef61f3c0658195005600bc0788adf15e60fc440f416d835e01444c380cd0afe2bb40d685490b062c342e48ad106861d440638a8306d206c44d781b312ae242c0d180a9251e2b14952892906121dcc3bd885b01960324015802f00e62b7c40b881f087a0f9425140cd930e033409ac6ed0bc60ea40d681af0a92261c0288ad10de608043a5860b1216)) (q (ReplayFast.packedGroup 6 0x13943544ccf85be07b2665d27f1985331e0008cc3907221a445b4cbd80da442a64cd00d01b63f6262fc291066e4a2262ac4fd221e22ea61fc11b01d130d63ed88051b35308e2048ee2983f07a40f6830d04652fe62728a7124ca150c230846517f20f4209ec86121de1ea409e80f897bf43545ef91de97f320b4535c7db14d52f7e86890cb1b3d2e7e5cf80e8919320144644bcd800249b443484da973307fc5c4c76f12c52d5e27283ce96a713f44934b3988ca2ce25a6c40b169313945934b438aaa01c493c42018402017a59ec1ff237d2cee27e83ee9673100c1ee48ff89fa23fa3b2c4fd0eca48b2574d10904f520be27e840911762ba44178465199519c62728670966f11948a14b338ed648b2413cd1b104d2cc62728409164f0f3c65e88ba8ef710240fb877b0eb21d7245dc4fd07d914fe85b88ba825704ac097853f00bd2c9629784ec8b33026404e8599232d2c8e24785f6964307dc0fa8eb896370e0411f4b1988c6117c2da858b0ad52c5e0048005084e018256bc1af036602621d7c35b06b22b5c1d7835b06b2035c04c4b118f0e1f6210bc21703cd2c36916840b2209173e0d285ce961719cc1f54b05855a23643ff8241216233b411d4affa1da13623fbc7f701412bde3b88839105a32aa57ac40b19912ba6230845f0a86124c26e910d07d12b961d383b5042642ba56fc27d03d92b5e05084cd01312b561bc83c095a708cc0f54ad186aa465a566c37b03d92b2e1568ac781e603a2562c73b0e292a9601081ea90e712cc4394a0d98aa2c640788a0c953716ec0cd4a9995322c8c0778a16953303d407989bc917b28540788b20870f0e1c0d047bd83761ef43eb451f8326147c45e426d82d20282132c26d04ca0f0254acdcd152309fc2d14a89905a1f6c4028a72950b03f40074a7f905643ec53ec3d10c5e136a53bc241236129d639d86ca94e706ec0f78d69055929c642f886921a229ae4028d9e946312a42318d4f08bd28b6038877093131f143ed81f519361d6489b498788160f3a4bfc4fb1159258e3ec81ba92bf45b412449578b1216442304927924e21a4447495195fa3a04494c31f14d5249e0388000921f150c230447b894a11ec22f490b823600ea47fc543222123b689688bba1f622de1f788a7892630fa452c409079e32f4690489d881222166f783ce9107004487e487f83ea326c0ea875984821d6240fc31f04de4382409d1e1198e43e23fac52d04b6485428b47cf8046109c1ff47978a161e5601383fe8e0f1ccc383477b88121d6c3b3cb77079d1d5627e8d8a8e6b111422492788e470b14277852c8e33154c31d90f88e2307dc2048cf88e13499c0ec46d9858a14b235fc6e70d951ae620581f519f11ade20586a995fe0f3a12dc25b23111a56195855721dd1a3e2b580508d130cac2ab8ccc8ce3117c23184650a86450a32ec8690f25193687c91e10c5f150c23284608c53094413c823a8bd313f42eac4d910c2217c85b90c707a2355c1f745cf8e9e333a2e6c071158d0be63a782f88b9717ec34445c980de2e22082c585020905be146816e8b6748ac8b09220832b180c0ca4171898605c22d3c01121e9079613e81e48b4746046ec457b84ee45ba2b8c605257108be30292b4845b08bc1da822c8adf06c45ef455984b247ca2a5c30f219d15260d6917e8a5b1a0c8a245178d0643ca263c27f23450bd630682f488e3161c23844c18702204a063c025018d12d61af9282894718548ea449d8c0e48fa23ac38b22790e6e1c59236872f18542f44393a2c2489a1c8c4d31cb10e3e18e8e4686df0dfc3884365804a330a194c5950db10a4e20486a90c4d0a3e69084fb179909ee20983ce84030c6409741bf898e03520c2c3c50309065633b8632830f0b040e34171898a0f7a0b6c3a7076a0baa09dc57d08e504de2b885db0add04d613d81ec818f184c17481ec818b0eb41d790aa818706a41809184818334dc44f4051835a06bc2a48051018604ec0a080c70402031406085c90b96168c53e813515120d0c39388d3114206bc0d981ad129a195c95e8a84826b06b40d78549018e080402880c3028204ec06280c10b4629f432e88fb16221c2430040c5835a06bc09d814111f61bb458840c1835a06bc2a480c70402030402880c3027606c40a089970a5a06cc4a68753034604d41c7836714e604dc0628a890e4e235443e84c10cb22a12062c0c10ea6152402880c3027605040d681b1035e265c2968135071e031c100836714e604dc06287f5072606cc4a681a3030e29ec0b7816d14e105be0408248826f06b40d788fb0af215d45448a7f0cbe1a2a09ac1ad035e15240608051018604ec0d88141132e14b40d9894d0ea604d4453813714e20cfc14680c50b9e15e42bb8a8914f618fc3388a84818b235c0d681a3035e176439380c5151104de0d781b3035a25340d181370bb212ec2608a7b0c862a1209bc1ad035e05ba09ac0c10a920144061813b035a06c40d78141132e0c240d9894d0ea6068c09b8a71026a05be2bc85771512191453d41358a9206bc0d68051018605040d180c10ea604ec0d9894d0362265c184813714e214b409a8a8902db19044428a84826f0cfc146879c826b03042a48051018604ec0d681b1035e05044cb83090a5a06cc4a6875303460d0c393879d11aa0a4c146887d150a29c425d864314f5) (ReplayFast.packedGroup 6 0x4b8415c8acb186a21a4416926509b24b7c27f87c5088a41ea970c4e50012411471384ff09b221a44028d53063e4b84823860d14623e2c97b9040a5bb4bcc30692dca5e737f43898fd12616036c30684e5001a4634823832b0aae1e4c431885f0f7e431c8818f3704be2bf471483390e62452e8a5864ea5c300344c0823ea55b1a7c34d895725c1496e27f82d5222e21943d590cb01f205046a94e0784be12143254dfd8c2a1c4c00484e5262237f492d832b0f2621a44028e070561496e30a92f31f2e139400492ac9bfb1854979871324b6036c6fe525b8c2a4b6492d53118c2a4aaa71bce3715214c3e16a84ff24114c36955905ea5ef18ec03792f6a6173f4406d90048e271834389515da2ba440a70cc72b0d3d1c4e70c92d90e26206270ec0671c151c4e0048a3109520ea41d885e30be2100423182590a2208f406d871306713866306886c9beb432c65f8e0a9be3047407b4b178e16193a436c3c9001a00148f88259162d119e282886b10da119c06d8e1d1c32206a233cdf11bea119a954d01701b63f8a58bc6010bd617d40e68ad709221a3432740ffa5521f3c11180ff162d4bbe2fc90fb25dd463e1e4800523e209648c74db7801200146db525587520ec492a52ef911e155403892eea31f17ac2fa8ad7231d4b4e15c92d2a61301ac3b7530784b246c2982c2d126070ae4156880525654c0672891f0a5ff1e9c95952f380124bca97ec58d0c8d4bee87d8792a5f3432488b886502971efc865814a9e6b3cc431d8f348bcf109c3e786770bcd4bde2a9800915b30004432884d15b134d61598d350d394bd64358504a5e70ae496992b2a5e30ae42728688a5df13bc8948400a3e3001412c91f0a5db0ea42f583b10d1f0ce434752eb84b20732974c4830aba1182973c55520f94b9630892e3801a456a970c53909d92e7e5cf81ba9a471dd43ed8d22a5bf139453e52dd80124b6e53592b2875f0ebc16143b98c1a0ee28cfd19f19494b360368183259a445a75cceb91991496e0048a9124b646f296cc00d25af18443b052d58aae0cac8ffc06d030647fc88b52d3900a1f6c0048a72a5a339548ee8f4ca59f136487d90ce96f31b545bc52cd8f5603e2965d00f01b63f6a964cdbf23ba3c4a2f3c6b50c6111762f385df099215ac22e52c79ffa036c81852c589fe2bfc6a94e03a2c2380a961c06f00d63c4a960c67f20893f767ee80db20214af633f92b98dc21a721dcc4a9146210043008b190bc617c41dc52b5801a1f0a959c4e51a014ac637086c8a55f3dbc06d8f7aa55b49fc68052a98446109c9548b168e5b1a7434d872d09d94aae006918ca5530e3c31b4e03a3b2380c10681c103d6072c14a838124920f02669ccd303ad488e68f820f0396488c0e452a7a492011a952ce4d23ba3d22950d1dd04ae2b5a94fc2d10fbe0f540eb529d85a6433a8a8c71f22a13526159826f1a92072a750c4031d414a6e1208236a5330b448624139857213946798a710f4a04e4932529784822f7294ac4e515d1139e0028afd04be0c7c15788030f4a20ac07584e707a14a4e18f82b0a5230b445d7476d85a21db2947c41319912c8e2448b22a51b047407450fd83de43f259ec41316794a260ff8d9aa50b0024518928389520f5c23144e788ca09b2208c41109ce0f3a6fecdfd1521371641590fb1b89209e41383d0a4f315942304d2383ee348a939c75903713c660348f1897ab09041378bd4a4db1f940eb5269a4ce0192931c4e5245548fe0368d308297052c07a82b0a3ff1f040a54acb91c60f4441687a7100a2b2a494c9290475457e0c18da3a2be136a2d1d1ff1b46168a680c869105a34041e752379cee0412915c06d1a09128e23184a308bd467e09f84dca23b187c0dc44a388b644748cf84a2a44f12d40b1520f89fa483a910c2d10ede433a90ac335047d483e2fc912d21f62cec26e844d0ee147ce7eb80db201547564298874827303ac09c8bcca35704cc06e51a3889613728c4c31f2235460662482b0a2ff13f444751538266040a54dca9b22a60e6c38e516f81f20504158516d89ca208a8a2c4e5115944fe0d381a901cd44f620488baa26f29ac67991150edd2bde0008af6a17b42f445d512f90d6206a887c06b221544364158cf4a2131dd440292689acf00046b34d659aca34ba3dbc4930f6d335e66b81f7220b1f7487ed0d11b3543d615c8d698ede35a2879c069000143b645d910d2459437e0bb90db86aa46aa869c2d1219f1f944019268a15f01b45e650ab80d2341275cc62f10c93416885800108ca21a468284609cb3434c1574e4789fa331a70fc40916ad384e034876e9c0f0b148de486f919621bc2ad4defa1be0ab26d9c791016d3596204912d105635926d1c26f092601923f0c0b50fc207626cfc56508c5366e15c81ba9aef387c0dd4d6b80da1dc26b4c7d91006366a6b3c409107220b46b2c3eb1aae33d26a7c2d11a6f0ae45824c5f8aca317a69ac6d50c4d34ce3ea87d72162432c3ad9267055d34c63b78d2e91db13ec16988ed03ad34be0fb87d90fca348e0dc87590eb5346e0ec8cf984de0a42679c8030fb2367a678d211067123b647687e491ff124c47f4cd783ee335a677c1ed061a07a229fc7ff0a7e200a624cc490ffd33b659d80f901660762487c90f24c9336e000886924c933660f78d6099af0b440eb46a98812))) (q (q (ReplayFast.packedGroup 6 0x388406d8df89a0b041426c886110d242c440284051a95227615b858d00f22b1c5d584e51a0a37146f68cd30ce2124c44e8fd89bdb13946f64fd9856e163403c8ac7175637d47ee84e5001a00240028493110a100c2058fd901b640e476c822300c2072c08d82b301d21f0c3d292dd20753f66004800520063b241118061071e180c31b4dc58b1a01e456384e50c9a17e46e28cd29beb163403c8ac71a0a37d45fc8cd29017202c1964e93a006036c81c4df589ca204c6f6c4510892450a682c58d00f22b1c0009323262a334e80080db2069333e7f480db20392eae81780db1ff52b1e56384e5166648b443490f721da29ac204857b0eca01e4004800521aa17a4227905f20fa4294749922295ff1b5431b4ac780f20adc56390591d0647c2563c079259115368ef88ad0fbe1e8456344e7841e48a2202c2b30552334a082c4fb15fe435a03dd00901b63f5203ccbab00f201ec272858d020a036c38c90ab23e5041603d84e50b1a1c648f98deb23e101e615c8bab222a13942c68c3510d220b43e2926509b20f441e793150a9a1c042788405055e139c40187a50ede03ac46780791b5604125d5d11517f219c403d84e50b1a2eac06d8d0521564abc0338df51e512eae338800d001237b47ec827f0c1e2eac0f681e9199e18048b886c122f6199c90d8ddc9bdb19c424984e5001a2f349918885081237b430186010cee381c8b391f10cfe37ca8b3cf6f00ce3c8288ac07b0b1a0adc88a8ff517f23a6288ac2b70aa649945388e989feb3fd406d9028a1a73f8406d90149d334ca406d8fd51bce47c22bdc4e5245a21a4402886121621ea485b84fd0012001416883ed03b2075c07b82ad0eca100c20580b103de046c15982b900c2072c757426d83960734105826080f701ec27e84e5245a43dc43088a910d22014967885f218e0f3c2018b31169a03b406e8009000a09b453590d3222a4a1c6db8ba31d323c2490e857b23b2459a943d061250e3b92967c2d51aa61ac437e90d4a22b411472a91f0a1a71394916886914d62cc40068781001a1f0c980904284db139403d922d21f6434a03dd33900f609b453f80ed175529fe15b932684db0ae461a84e5056e21a453e926509b2154c27f909880f74ce4272858d056e047c99282d109ca0adc00282b9132a2b2c156824108ca200c40287a50ede29fc88a80eb00f609b47ad52bb83ca0f025d5c60f00124ccc8de827f047e07a41998baa9d2b100c45d4e9189f613625e6c4fb05a64b3a2c6cbcd0b1a3a5495d84e516863a4295dc58d026643cc98a90ab20bd3a562c680051d2a498c78f92a11f2d37d66fa92ba9d2b01a49914e91a0be3a4c8ee8f66979b4c6c2c68a6b10d220b45fc84e509b22d0c1e884db079e13d42788e911d2a151c20282b9103a2f34428806908e54cf6416886925bd29f6416886914f91c4e1688712a637163415b8133263642ac82c531b8b1a4b2615b82b9186a21a4416931525be426a6fac5b7263637d22c6c58d02664cca2c6c58d0656155c978926510c621a43df927f22064b2299dd1c30e5116362c685570656440409992f124ca21a493f933921563e5299cc00d24254b269648f8aa66f139487c4df584be37d2911c60924454cd633f86e10d314cce00491cb04fe183c11f932d03d9454686586ef22a20aba6dbc6091b6d45468a88704a6633fe48ff8fb28f0319fc3c0532f84fe183c004922f1b01497616a925ca65b0de419c532b87520ce292ac2d509fe4b322c6c55724ca43dc09982b72156163492a863b21a949569789052a15747c412c92548b1b155c932885f218e04cc27282b707a219c423284610b6e15ac2f5858d23e2193c12f90ab25e23cea994ce0923e240227eccde123e23f426f6cfd91bda47c2993ce4923e240fa992ce7f23e2415a991c4e51a094c8631d8faea63f16e402bc67700ad4c768168b4321314c6e2c6856aa6333414855806d1e394c5e3958646a33f467c3b7531589ca21a441687c524ca111622283d0a62713945a1531184ba4bde197823c959307bc92f47f7a576121413587f7248d201e2aa8869109a2b2440352d98aa6499269bc2d31a6d4ab61208929925208f2897c6770c69437631d87c49bfb1cac9564df5890a193a652c2b303de4372389c0051bea445a233c1f724e50ade96c80090e2637f427282b701da0b4406e8133023e119c15c8cd7055a200c402882b21f61dbc6e292b325be181c851446789ca04cc08f82d1219e20ac87d876f1b8a4b7c82e42b789ca37f496c8009000a0adc15c846705a6352c4ca87df1006201412087a5105643ec53f92b324e603ac1e892650c0e07dc0b4808308ca11140508f6288cf0ae427283e508ce30d4434882d24ca136496f83d1079e151c2a785550a3a12dc2828e891d1a44ba233c2b909ca30d4434882d24ca136496f83d1079e14742d08577096e119c384cfff01b640ca15bc60d1bfa1c4c96c82b705a600249598775100a0b5e38490d6856f4b2c00492b324fe3e5208fc2d109fe136443088690f5242c445488050002329407b8c4b03ae1ac46a58d53034a0da408f80ad050e1d3c0c982b705ad49ce93990d7063e08f411f824104de44ae0dc912b1a9949ce3ff87fd216243449398d4ca33f13fc3d690fb233d4bce036832b0ed94b8631d92eea5bb200c6a54dfd8e264b646fe84e525ba) (ReplayFast.packedGroup 6 0x50603d813d0cfe2d4c3028819028201b47ce414180f604fe2728b32827b13f41688141027a050c09f918082830b4427e911710ca05043b643e990c2217c85b90c707d20ee66ab83cc83cb43cc661407b80f613fc16a8695259a1cf40f28029078a182409980ed231a249c1dc8fba80f701ec39e860903ca00a41e2918d0b462a94572d27f25652a967dc92e11f81168e01483c500f2003c46492d51d3e168a464cfc10aae0cac97c80691e3a005c9788f94913b0f1c8dc486d8c12086455241e58e7a079427f82d5259a1a5443689271f5d21b630483c70eaf46347da41e58e7a182403d8617026603b473f886d263a426426f80710aaa1dbc3ec87570d024634395800700161a6434f918b113a2b9418b82b3078206ec0f781e48eaf1d5c850486d878e4634436473d80f6232430383c5231a1cf427f82d50d2a4b342038fa28e7b0f14303918d0e7a420c2ab832b23fe3e8239ec3c50c0e463439e8b4906564c4c8534b498eda01c40368fb8959709bc2498dd28e7b0b441e28607231a236427787cf15962d24272873c8e0b1db4382806d1baa3e548ee8f1c96932c1c158831f065608f47e0824100da2e5a583c1f50ffe1ff485890d103a61d6464d4acb9e1a4bcc75d48d98d2a4b347e048c980f6232427f82d50d2a101c16a80ed05e2144c27f892321ca41da464c07b119241d4099931d2132137c03892910eda0acc19581c1214123261e390e501da21b685085570eaf0cac998473da4563e546ea91dd2631101e8cf87e51006312c9338d52823f01c4862407ba626047c203807a8a2f088c00981ca880f0f141ec407b823e101c73a860500f6414c28b907122b6001c00592228a2f1814168915b000e1d5c3828e13063e1f94401823f1a920ab203dc11f080e1a0c30280ed22b6002c28b8faf00da1d7c88b90d1219601ec26f92b9056629ca28bc11f080e41c41688faf259a13bc3708516880f0f1c1ec407b8dc21a0c302872b266a01ec1598407058a1b2c367873d0a5e143a203c2ad11b2200c120882b2295047e08f924f213605561e29212823f1814384867f02aa19fc09981370656155c302886d080e137c08f86010a924c840c18912880f101c7d7486d8dc219fc195860501da41c41688695056213bc40186cf0d9243ec3a4879305d6137c18592b88e130f1c909470580d21db2203c32b0aae01b48af4139878a1f0a08fc67f25724cd4159871f055e2324382407b8cfe2c1a03cc80f09ca101c99c807900f604e408f92c7114a1c2227cc2d309f1203e98a84e5102637b40004079856e04e408f8e99056e04e408f807b1fea01e40068e3f101e21b498a90d30c1e4b4a53fc72b0c9d21b615c8d4b100a4c5237cc00d07b1175627d85d480f701e437c807a901f3fe406d902c868319dc318407b801a01e41a0923309ca04e408f807b17f24b2c45291b919310d061a08139023e2fe4985434180f601e435484e50272047c006834119320f645e692ca8683139403c8139023e1bb415c8a7d0ce21ae43d387db100a124c07580e91b360ab415790d906820c1416684f1065a048c3bc880e80f704e408f82b717f201ea3fbc0050fed21ae39587a984be193a3abd2a11eb504e609c8757231e21b412c87658caa08ea3abc13900f21be6338921b0def09643958648882f1a046fe4139882e1d5c272876509f6238c23288a50df204e403c86ed001a1ea4235827f1c7a1bdc79f47a9a61a182482d44178eae13943b284fb09b221a493f8139082e3e2a37cc75709ca19c424986f90ecb01e409c8417001a2eac03c800d1c7e41123abc4170266037403c82b7027238c481f918b265d1c4e08d8112882f139420b8b4300f22f340068713027238fc82e471389ca01e420b8bcd001a2fe493185059c7e3e5220bc4e516861c4c272811f056e39dc7399053057230d4434882d24ca13641e883cf0a9e151c25b851d103621d4435883f0a0a49cc23381f5082d1c4e15b8bf924c63e3a386c00d21c9199641a883921961dd46a145e989f634122bdc4630e1a19922a6c14309b9111e27d8cca880f00348728078860709043ab420d89f60b4c8848cc283831a0470c4121a3b2458410681c1049e4aea08fc11f09fa454c07684472672147c2728b3116921d949168b330bd2101c43088690af61ea4454880514d60c0c090451f89fa112c22784512271112e85f844b10c913e68848838888f047c27e914486070b5435886af055a03e418180af0a3e1b7a090d05d20f636dc851411f80f20034090811f175629fa08fc12109ca4ce42238c4922a60adc08f909920ae37b43894121824233ca223c44709ca312415b800509f215342fc88ad056620ac27f83d12132415c23581cd04d63d7a223c4e518920adc00284f90a9a17e487c82b310560f442238acb0c2641c481f846b248e3d1a565d2e300f1111e89a90b1253e1dc4223905289f3139415c854c8243139415c8acb1892454c15b87a5105643ec07480eb079e136426d8121096e13e4079876f132a111c91b4c4980f203b433880dd0d02317a0a0c7ab028203e25d5c68122a92b1e27e82d524b604f40a1813f1892354a09ec4fd027a137244ece7f20ae488c84e458d801a38fa03cc58d00f22b1c6e282b71756139400480051bea3f7444e8ccf24463a4c204916d079e20b400088851bda124c3388cd29b8b)) (q (ReplayFast.packedGroup 6 0x4060d281a9061a26dc18889cf035624cc2e985d1073a0e644e886f30312187c25c89c081fb0f2c652405585d60bbc30981e8808b0a7c8784043847e08f414c835f078100f601e83830a9604042ee81a0807b0c3c0d381a5007a14ec097801f01fa011402a804311f6003a029c4d3169901261f38e7880871654021817902fe0d548d740459b6e0ca42ca91c71c8100f608381ab034a00f40248967035606944b28db7008a436c7204045835606942c784d512d1010e067808f1b5e08f201ec30f034e06ac0d280430746014c4a688fb007a003c07e838f008a0d7436682ee80a7436c021c30f03460484029804302da05fc2f2859b025e1a7c00f91788087068c09081a7035606940b3830f008605dc6d78afc82ef0944067809c82db069c0d581a502cf253447d8dc480a7068c090830f034e06ac0d282c302560f0456a8381070a05b40b3894d00a649d40e4416d84ae08da0b3c1772482059a095c24f04360722090c30f01fa0e3c02282c3024205b41758ad51635011634e867f01ba0bc4177827d066608fa021ca85061e174c1cf839d034e06940158045008604ac07e812f071e17941ad8053096a29e45378a870c3e1b7c45c87b5040a081c0e781b509820b0c34e867f05e113061d182ea896b02448f5931102f10d6e5428045008604ac07e81a7035606944a6805f096a130411d4043861e174c1cf839d034e06ac0d2802b003e010c01e838f12b225344b0896b096a187c0e4895b0dbe22e43da8207036e25741ad82c28257069c0d581a50256003c47d809111d104ae08f8055099a12442cb86d7169a192202ac1ab034a23a40074045861e06ac0d2805500b20114474812a950b0c3c1e1918300aa0164022812b950a04aa6f6cd1724d9374630a88969b8b00f40074db78352069c0d581a5132e01244a64ad586162b526a4c72b24de1c5c2dc8d438b1215a260ec8a9216242dc27d82d3183a3482682c283245d3406174802503d52a663038600941b2a645064bd183ea2f440dd4cd3a4c2136a0a0c281028132966528ccb8aaa155c8474ca5a04e154c8104c998c1e46dc3334c5f8036072a624cc490aae154c80b4c49a5ce407261ac60b0cd130060138a30979b0cf45e64809901223925e6c2ff0fa1138627184e110f92d3615380d496930e0414d83c0968f103c3524b258b122c92583c5890a5e16d42fb4ae580d611ac22b47038aa618ec3814ac786160c4434d4aa586a20b0a54ad18307be14bc8ed4a8b89020f7a2d8c2d1219e43ec41592de85fb16c417e42f98b560be2090c021024109b600b826c88bb131422e4913878e456a44bc0211c0503fe30380fe8f9f183c8de4797802a225a280c6070f9d03263088796809f013c06441d383ea2c1c158831f047e08f41378241224a074a212c4250a0123660c0815e827f150c0b3411f878e003a03dc11f1662236408f807b16a63edc036813e91b3047c41788d9023e2b1c1e3807b122601b43c08fbc9227391c08f48d9823e20bc08f813d00f613f46658f9e9193073465281c8913b09bc4be473d84fe45d2203c66d0297486c333414184f20f0208fc141023e101c44e84070c2a00a439e807125c205540768133237a09fc0f4830d05de0e140f78549026e052c18f855515fa08e44be82410cce190c464818324b62d1c2358f6a91930554203861500521cf49708aa51f2e13fc0dc8a8b111d227630a814c8e7b101c014861515ca2a54203d313080d1c161379298880f0554203806d24b61c1483d44079f3a05542038fb88e0b01b4910411f8e7a1c1408f8141213213fc16a92cd1f5d047e0a0811f0e7a23242aa81830266227430981370ec2152448948c98282047c96a909b0e7a2276341873b22360c7c8ff85430eaf1cac38a473d823e01b493f886902821cf42aa92648e7f11ac7b0473da44241c208fc11f02823ebc382d1890295047e0a08faf023e052c18f8071047e08f4137929904b240fa08fc141023e1cf403887048297155403889272192052c88b473d99ae41c208fc14100f6425c839807105a21db418f823f04de047a382cf9b03ee382a357cceb16ee09ea0a0c7050e7a0504357927f0052185495946af805218541e38079001e1abc39f918d05aa13fc34a83c700f2003c7cb8017267a43cc78f473fa31a2322357c61500521cfc3ab84e505aa13fc68092c509b248d43ed831f10c208f44548241223a1aba3abc07b1ba22a4239fcdd51521050693187050c1e1cf41e381410ead1cf6382861318011c1638487050e7a4c8c0368fa105aa13fc34a8fa3078e22fa39ec7050e1241d427f82d5259a3e6a382c709080e1cf4382831f047a488403680691f2a095c78e473d880e0b4403d9221125201b41208fbd0b4707dc71143e9895246b2109cf492082050e00b92a0828303b42ab832b24ba4cc203dc21300f62d4c563814109fa050c1f48b4d1e090fa643682c5259a3ee20a1c21300f62b1c0a084fd113a2364162886d07d201b47e081431d750fa64328eb90aae102c7864213a49e01ec0a083e9169a1b8433f8b530c1213f46c485a31e0e456c0058eb700da4b3459982c509be1b2c0f5873f042648922d1d2d51d6d0fa60a0860903cb086495b414388160fa49214141828201ec5a9813d158e41ec27e8143208a07949684143828201ec5a9813d158e41ec27e8a6b1985) (q (ReplayFast.packedGroup 6 0x1b3616882d51ca91b1602d8df305a6378231cc05b24ad187e02d8ddb0a06386a30dc3c7001a081c2f185eb078e15a22edc1f52352075a0e1c0730be217d400c81c28baf139491a45d383ea06ea2cad0bb03a916360d981af0022026a2b7c4e52215156e704816b1b4905de2ad81771ca1156e0fa81fd1c7510ce2f885f507ca10ca2a5d1030f7e4322219c43323d113ce27784031145134e44d87fe89830ae43de44b9835a06bc0b044b588fe0f7a234c2b91b790e7e1db81af077606c40e781f50452045a1c7c1f517110a56432876f0a86200c949805080b7016c1f285f10bc606b40d8829501b60e3c1cf800b24250e7e14a867f01b606b40d8810f02221b1c40c8206853f38fc14f4295852a0e7c1fdc3c324250e7e14a83c300b60f941cf860f06150a5614f805b07ca17c42f181ad03620a541fd838f871e49621fdc29f07f6002c71f43fb835a06c414f8295021e04443638913035a06c414f8295021e044436286810bc617ac2b48756861f002c8c6429580b60f9414a830f0df20e7e2f885e3076e06b41d481b10a1a0bb4089430f801a46e214ac5f100b60024002868107ca178c1db81b3035a17d40d8843100ba0a542c6850d0dd6044c39682c505660ab43ff90b700f23484735405b80b60c3c06d81e087331834185435b9a320aba0f0c3f5053d016e18780db053e01e40068009000a17c41db81b3035a17d41d481b11c123974185835b02260b1471f82ed03c2182402d84391b8e49fc8c1806d222e21a426f90cb09b60564158435b8be2178c71f850c861f17c42f181ad035e06c41cc830f073e044c0879259009213bc0018dc707f60d6c0b043fb9b0a0f1c2f885f51c1249fc03687c310d210e473d84d9252a137c8c18e5c873f0c3c1cc8709071f17c42f183b7035a0ea40d8850d07f50c3e1cc83b7035a0ea40d88e75061e0b141c7839f09de0fee176802502210e7e1cc8e75061e0b141cf430f835a06bc0d8811309de371c037892710ca0c3c704439f873203b41c784ef0ade484a1c7ce750bc617ac1c78e090ad215543a68050873306b40d88027167e043c08884ef058a0e621cec2b91c590e3e0d681af071d0e6630a83c5035a06bc185838f82be1f2c0b0435d883e460a1adc54306530f5c432430f8a860582185d18d053f178c9764295852a059c72e429582ce39942078d8284fb03cc07a89ba840b17c42fa8185040909260d981af0f3d08de0d981ad0efe30ca10dc49b07d5081e2f181ad035e17ac0b0815f066e159a102c6090871066e03c819a837f06cc0d88cc90ebe100c8688afb00c5066e12c819b037e116c33841bf876e0ec416183c9035a06bc1d4805102c2105c19c41a389fa21920cdc3c9033317d42f58e16831336fc6f08e0124aa39520bec3b1265505e63418ac482ef07fc0fe8e2682db00cc49f4167a49a36342058e7a82b3150c18f8050809b43ec42580090099054e01391d6825b14ec096412f881e189c89083ec82431024660410d88d6209a080d0ff07d903ee0f680210465033e2188439002a0f8a060c52f0b2617da025c383022a066a024c01f021d011626180438922165c3244041903a21c42ad403d80820e0c01e81a300862bf411f823d052a09741e0831106160c34022817f0b2a166c3504045852a0e0c0d481a7035624c436b84b90bbe012400f81a08087010401e81a9034e06ac021825f00960114498404b829e437a022c0410086094c01e81a9034e23bc06781a7035201041c1804304a6068c12e83c1061a00f418888ef04be05640228003009601260d381a9136226644d2861f021a014c0df89ad0c7226a41fd8048808b003c00f86d70bbe0682021c041070600f41cf839d073206a40d381a3005608ec0218045018223bc4cd80cf02b24c4456a83c1133e0c4418689b1133206dc12387ef0fd2081c30f89a5009603ea067c3830332067c00f81090bbe33ec00740c18706053c1aa8daf0332067c188830d003e04242ed85df084639040ca8469001d011601e85d1073e0e741cc81a9034e068c0d5802b126224dc0a783551b5e2b54188830d1272251c49a81b7048e1fbc3f887e911a6081c410861b129225142cd863f1c8202740be40438352069c0d582991262053c0cf85db15a1010601e81a9035606944998043008a033c0d4803d034e06944cb8355035624cc47881a31b5e2b54188830d137a273c4db8101137201040d481a5139e26f42e985d1073a03044e88821238a1b7a060c1a9034a175c2e9839f073a190406089cc8083187c30d89c1139a012c020864102a6378c35041018352069c0d2899706aa06ac49988f10ba20e7c1ce8399005606dc12387ef0fe21fa446982071042187c4e889c10b36012c020815302f9033e0d4803d034e06944cb8355035624cc2eb85d1073e0e741cc81a3058a00ac03980cf0122023c7408daf15aa270c4dc826f061a26f49238249136e1fcc3f781b710aa1fa46dd8473040601bc3f04043820206ac01e81a5035224cc0d181a7132e45c411f8afd047a010c188830b061a26dc0d281a9137a273c0d389970ba617441ce812113a2208446891730dbe186c32c89cc82430d7c083c59b02fd04060d5803d034a06a449981a3034e265c8b8823f053226fc2eb85d3073e0e744e98afd047a010c188830d139e26dc0808641139a186c060c0c109e5) (ReplayFast.packedGroup 6 0xe76232910a833317d42f5804d0922163404fc39f013e36840338dc2813f066470281ad035e027c2a18161000a014418f81b3013220541208e2d073a233a0ccc06d1b8505d602685f10bc606cc0d681af0bea17ac248819902ea001404c439f8bd617d4026839f09220f1c04f854300a20c7c0af876f1006354c3b68e6b0f0239121cfc09f0a86014418f81b3035e1dbc40182af102a0e7204fcdc3013e019c0af85eb0bea01340398491078e219427f84fd1cd64b5c72e409f809a17c42f181ad0bea368404f856d03322b5c002839f02ea38121cfc15f0ada0e7c0c18dc28adb17ac04f8da10bc615a425cc20702ba2bf204fc09f1b410e7e0d781ad150606c44e585f10bd613b4951423781de43ba0a2cb1501de281a04fc485009b057c0268145013e49e47028dc308c2117c2a18493046d02de0b58064813f0514730804d02be027c6d0806b016e081c19b800d00a2150c43284ff09fa39ac72e86830c22180205bc1451b86027c6d0815f035a06bc70281830ada057c0a28dc31c0a060c730809f1b4201ac2f181b3035a17ac3b1879100ca01fc05b843f0ad225a2032c15f222e1f04032409f828a057c1db81b3035a06bc0d88249013e0bcc00b8011040e49dc1ce8d831b86381408e818313790bce0d981af013505160a2839f08c108de93491fe828b06cc0d78145046e12e43f08d98846f051411b82f308d6383c25cc079040d08de1eb806b046e383a179c15f000221a42f881ad0bd606c427684e509b229040788b4482b3178c2f58568828b01340af805b076e06b40d783a9036212e403490c90f7e0514235816b120629ec4d380f101de46345718abf151e0bca0a2c06902be37340b58065830605140ac80648adb05ac53d44b98972057c2b68da91b2a15548ff456d836606bc3f044b9863e01442f185eb026615a2179c6c705e5051e27f886480cb060c0a3404d80ca013411b839f87ae150c66d4237835a06bc03c8160837f18ec2a98768809b01940af81bf1cc20134722823705260e6618f876c8527178c2f5856700a108de0d681af07ae01ac0b082491b41013613f804c840b18ec8ce404d837e39846e1806f1ce218ec03285e30bd6081430a8dd9058a081c2b380510aa60c7c0268e9a840b370c0df8e611ce2178c2fa84af0bc617ac2a98567046d06fe230854308be12a40af8493037d01961d483b10672178c2f580510ada08fc1eb827f04de117c249820502be36fc0328e00840b1c140af41bfa27239720afc05b02be037402d81bf08ca057c002829300f237941f184df222e43dc26d854300a2118419b8deb0aa637e20afc39f00b608146da83c302be37ac2f185f50bd6081c6ed85690aaa014411a8237073212ba1cfc05b040a36d41e1815f1bd60a4c0df846514fe37e4327863b073e137c345861b19710e7e25c805b040a06fc0d981af08ca027c6cb864b0c9e0e7c6ee8db507c600546b980bd0efe0ae43cf44b9837e1194102864f0c960f0c34687650c010e7e89188aa840b016c0af8deb037e11940d981af0fde37920afc15f09720a4c88b90f7103206fc2328d1100b606fc23283b7076222c41f183db1bba00541618d73040a0ae41cf8de08617136c1f584df1975057e25c805b078e0edc0d681af075217ec33f82ef061605840af8543063e016c2f185f10a220a4c0df8465076e06cc1dd81b10ede445c432880321ee18e437c84db1bce378426f8797194e00a44588ad28d8b09bc2ca44b980b612e46cb81bf08ca37944138493078e0a4c3628de7242618e485f46c5837e119402d84b91b2e3794254882689730a4c0df846500b606cc0d78979013e377412088c4852706fc232805b0be2178c0d685f507ae0a4c12481751bb601b46da429387ae06fc232805b1b2e01ac2308dea837f016c25c8d97037e019c6da41bf80b612e46cb8db51136379436288db1ae606fc02d84b91b2e36d444d8de50d8a236c6b982931bd60f1c6ee91630026445c90990f70f96066c48746c58482016c1498deb078e484c11d8a7704de37843b787e50d8a076244dc05b052637ac44d824108fe08ec22f88b98cb6192a44dc05b052637ac1e3921300b636d425c8d97052637ac0d981b10002236c6b987971bce18e466147cb80b6378436288c88f6b07f42ca44b980b60a4c6f581b3035e022c6f287b5000a36d42b7805b07ae01b425c8dda8f6b06cc0d787ca8b1b00443da858c8e5b001c56b42938526016c6da889b1bce126c8d9884d087a1cb4000489b80b60a4c44d85430aa601446fc831f00b61a041e2918d030a18446f090e91be5226e21e872d05261da230dc05b093618346f3429380b618ec6fc872b087a226c6f2861b1bba1394149461b836606bc2fa85eb102a12448fe429380b6226c6f2863b1bf236d439583d1104a42dc14983c50c36379c0bc925711150a4e43d805b076e0ec41dd83a9231a4394909860f0c1a36446f98de11bce07dc149489b80b618ec6fc8db50e561a042f883b7078623342a892130c1a37cc3758de709f61a6424d887189be4362413c05b08d6117c6f5482188d6442a3f7c46b1b2e1f8612f809e8f97026c3dac19b15ad1e7e0d981af036224e4070894e87c3100c1f0477f836606bc0d8897512aa037c49f474d81be28da396c05b1b6a01bc6f546f980b61db455e46df8c0e463236bc2590391)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac62f81c907020132051ce9724f6028c25a45119b3e0a442b291fa87e70fcc26284388a1f117c286c0a308c1135e85c8d208987180c89744b98a7a131404944a783ee3ba42048eea89473b7c6118edc88d33fac7fb84131d8910a67f084fb1fcd10965e2857d176d101e253809287e312341f143d783ea1652025c04b033d0f0621380c88777148440e43b783b244cc07c43b1868248ec6e9421583c2047a108c211042a022a1d4c59b06c2465a1cfc4c308520f7a194c52f0a190bce2a990b485d701bc24d82048587001c300429586a2022a026c04d254d050602681408527013454a40c1809a030213ec04d169109b60268b0684cb013456a4263809a3002130c04d0849095e026826c849301345914237809a488a103c04d1521078602691f08367013425141b1809a1fd20d7c04d146106b60268264831b013493e418b809a4a2a0c4c04d04c105f6026922482ef0134131415f809a15620aec04d22f50516026917681eb013490540a7809a377a052c04d1b01011e0268046814701346e0409f809a4682049c04d0bed022e02683c080eb18ec2a98b5880b7024c94040519a7e35043798ce2809b01d40af804d09fa016c18f80510a86219202dc3e50bc6016c2f8850f02be13f403a876f100606b40d781b116660a5415780e5150101961e18780809b01940d681af013e150c0b1831f00ea01341e1815f01161dbc40180a31cea154c6a9876d1d0639fc9198e48814701d403281ad035e150c3b7880302c60cdc03281ad035e150c0b1831f02be354c0518e8b0aa63a7a051c04d07864b5a045c065035a06bc04f854302c2002403a876f1006118c25481ad035e019404f854302c60c7c03a815f05621db416287cf1c9101d60d681af00ca0f5c0b080750492118426b4075811601940d681af07ae05840028163063e01341e181b300ea026426b8adb08c608ec053866104fe0ac4300867f073d01d602d85e300ca06b40d783d70be2022c2878163063e01340af81b3036208d4051848115b613f405382b100ea48f40a280a51b29029e0af84fd0a7d028e026848d09ad022e03281ad035e0f5c0b08009009a016c2f885e30116311c95a8510811701940d681af07ae05841db83b1014e4a1426b82570586058c11a860d07ca027c04581b1009a06cc3cb8009077608cc60f817713b226dc49a80a308d1029e1eb8065035a06bc0b080050366026494284d68117057c08e81b1009a06cc3cb81af014e36240458d6d00ce35ba053c54300a201942a983371b25027e053809f009a0f0c0af84ff242639fa04fc4ef02be027c07880f301ea0574306804d00b6178c1db81ad0bd60ea41758b2d119a159a07ac4ef01e905760268ca70c2a00a40d881b30f2e0eec13f9307183d0566303913a813f13bc04f80f587d2019402681af036606c43cb84ef00b60edc0d683bb0752000c004802902c20bac07a823104fa1b5c0bb40f58c0e107c1fc845b07bd027e032809f0012081a04fc04d086601342778c47036206cc3cb805b076e0eec1d4829301ea185413f87cf183e0bbc20386c1013d03d603284ef009a0f0c0af805b076e06b41dd83a903620bac118827d02ee006c007815d139603d451340a7814e0564941886482b3029c02681af0366022c56d8864814f019405383370652014205bc76f1006354a053c159036201340d9805b0bc617c40be850f0bd6159c05b83b7035e029c43284d70032205456b927708d22862053c1b30362250c0d689cb0d46057c0c6818b0152029c5278a0907e228ec32d866314c629a48a088e1114219d430c8a650d6a027a0acc5e30bd6159c028831f02be06b40d78159046e2a0a0bec5e30bd6159c028831f035e06c452e8af302b3037c0708ccc816f057c02d85f10bc60edc0d683a90362144452e8b5101de0bbc65840658bc60ec42f583a90d1e05640be806503c2382430f804d035e06cc0458b2f198d01960ac804d035e06cc0458b2f031202dc032815f0a060b5496640b7809a06bc0d9815901162cbc0be80b68313057c02681af036605640458b2f02fa07846e38dd50a06331a0acc04d02b2006424682f2816f36c405b8dd482b307840be805b0bc6057c2fa815900a212e42fd870f095e2cbc3b787e50cda09fc1378b1d031112e60af817d0be2016c2f181e10a2a01341e183b7036606b41d4860105de2cbc2ad84fd217e1d8c25c87c9216e222c168860f1c99156e597806583c238242ad80651b8d12e60be815f1baa496c6dc44338c1a23321cfc6cd02bd09f613e839e87bb0374007427d84fa057a0bbc1771b1a35e40fb8d7c873f057c0d681b1160509f613e80f501e6455a13ec15f035a06c44f280ef161105160af81ad036205140af81ad036209f214fc6071859070e65983dc833742e459d41998aa6115a0bec04d07860a7a04fc04d07864532026c04d00f2027a026c1ad035e01340b083d70a86336c04f416780264742026c167013e0134232856e82eb002402e4167965e05d41eb8167009a027c0cd80730b1a2b5c392925282eb0f5c0b3804d013e066c034806d165e163456b8d6f08c610cc93541678bd617d4026849102ce12e40ba41678332013404f819b0bd617d4248872d15ae0e7c0be918d0c1a070c6ae816682fb17ac2fa804d092205f457e439f8bea17ac026849115fa0ec41d486810671) (ReplayFast.packedGroup 6 0xf2c3a785af040605b449340ab8d221a4c4a280ab142a28745088a1307961d3c25b85af020e249c101ce2b1c8607dc731410782da018a055c94505fe0d140db890f03a2080c0558a5b020e2892101c1d1036e0d1417f894514922884083c74f06ea00f448940ab8a46251425b83cb0afa38ac8248e2f015628ac529831107ce439c53040ab86ea173c49a87e70b3e16bc5268a23138a14cc3cc402d928e182c34988f10c82071c06786910c7e183c30686550ca2194c08b89450daa00b4015810705fe0db405589ff13da28dc51f8a3514660d140db857d0b5e12c41018e25007a0eea101c3750e9e251412287e70fd214641018de90777074450f436d85160a1c5f240ab928a1a4c348810701c602aa17bc74f0b5e1762055c06317f602ac0b6c07301a9041e6328a0f181e31b45f48c6318c2149c0d48305050e0dd43a784b10b5e15f440e87e710a20cec1a5833f155631642cd8107230e01cc634804f887e11ca016c04f18ca283c6078c6d18c6318429381a90e9e12c42d7857d0bb247bc016843712e500b6143802d1ac5013e337804f06da0bdc0db816d1dca3b8c76f8621112644b4690416d81c605b21c8cedd209a07f481e436d872201cc17b828b01550bde0718bfa81570bfc1a281b7049a1fcc3f888550156343c6838d03096215f423984430b8902ae0d4874f0ee60dd46148c25184e149c2be84b10b5e21f2027c9ff13da28fc51a8a3306ea1d3c02784371275013e258828705fe06ac0558081009e0eea165c2cb15ba038c4d242cb81ca1d32122c74f06ea0912121c74f1a39045e30589450d22251c0678937129a1a4c33786530c7e190432886550c1a183c1ed81c7022e17942ee853305ee090c5da8bc913c62dc45c18bbd16ca2f1425b874f06ea16ac142830107ce0d143ce893511ca2174469873709421bb421e85668487251434882f7129a1a4c36a824316fe038c4ef42bb8706022a121c4b70afa0aec1218bcf16ce2dcc5c28bbf0e9e0dd42d78902848715f425b82cb04860f9c5b18bc316de2e041a28285060224d2121c3cb210e412484490671cbe188c44a87db0eea090a165c5a90b562f0a121c57d079612dc4938875037220fc0dd8345048610541658cea857715f41e584b713b227844ea89e713ae27942d78285068a1d3c1ba83e70fce0aec82442f7835227844f189df13ca0f2c1f38e5a822f2514348894d0d261bac6f483ad05ee1cbc0498949096e0db408b81a5035217444db89db13c6279c2e083cb11a227921b6c74f17922e1c07189e6822f12dc2cf894d06da249c039817f022e038c072899886db167c1b68bc916e22e0c5b28345050a10943f3494d8a4614ac4f144258afa234c5c685b505f210924a4c59f06da2ed45bf8b6d13be2ecc5b08b8b1776148c0d484b3050a0d1417c874f0fce2edc2da88d2819f1a4429e863f0c1a033a4a3c693054a19043078942926f24dc31f8ba4926f182c4a289dd0d222ea429381a90d2615f432986410ca2195449b49458a820c743754943863608c46e4822a926f2d7c5d38bb116d62df44ee85af09621d3c1ba8903850a0c0448149358e9e0dd42d587e686db2da41b8836d16f50af625b85230afa0af43f34933868a06dc59549278afa148c43a8853060d244e8c28247a2d6091a487d03d2086102481f4903868a1f9a0b6c90302da260a481c031005a28da47dcbc903a232ba478c29b236923be1b8914691d31a1430048d391a615dc2be8bc691a72ee42ba8bb491a316ac3a783710d5639a48ca45318a6214cc1a048c980d61dc2462c4770125175e20485d687a718745459107098a0f4a450c1f71aed1d5e3408756913704d40f692490a2917162208770895b0ffc1fe839f05250e1e2e2838685e718ec1794407895a101a419c63b09360bca413c605159120661e383c51df920562048d208feb10dc06b84cd0c951fbe242826b239a1fae21b864a8fc317b48b4477780ce02f46d987628a9701a42a543bb85160d141d043b586f6051214bc1a9077509961a8826482bb0a5c1da83a702b90a4e2de82928a5f00542808c930eee127429785910b7a0e7c04945938dc219fc95e85930d351f2e1e28a988f93181495847bf8ed613621e9c18d07a6157c230417b891a05ea3cfce811c0e196c6ff4797803622ac0e482b303de4a348df83e189be0f82268c4d103a91e0630a87ea8eff096436b8765847a08ec0e691e7052e1452363c2d319d5142630686c7234a107428480928e5b05041484725828208ea382c40f16162c0237ccbdd17aa0a42366c6cd081234a2366cbe120551a3e11e823b06660cbc34746c7804e0ff21dcd12d10560ee41f5468f84ee022a33ac46b0ed11346055803885330a642684663854a0c34045466186a24cb231cc1a10b4e067a31ac74f067a1bfc68e4229863208a20b9c587069e05ca318c33906f608ea315c3890e95187e0fa9272877f0f8c1df83da8c370de40a2461986ae022a2fbc5fd0c6a18c414b85f58636022a2f8c335011517ae19c837b1d01178e1a78aba8b1b16bc2b6c4b310f911c60d385871cda11c22adc62b106510ae21591828a4b03bc17d8122811b1494861405b8bda023402d83910c9115663a885790b4a1bc48fc453f81e2048a290c5790e5114561a8837b0115029613f823f0c1e1f3c1bc80a4809b006c014861503d2)) (q (ReplayFast.packedGroup 6 0x1a9c11940c381860e0c04582ef06be04240b240c382c60d7c0bf9247011e0254115823303be017203fc31b005a0a9426f869f0cfe1bac2ee85e521ce25142fd81c10c860f6c03f874b0cae11d41bf83a308be159c04080c302c605fc92382ab02d9030e18d86eb0bca17742b38945232e02ae04180e3135e269c07e89a481072ab455a80fd155502060b4816301ca03845088a1901fa283a03fc5dd0bca0a9432184df010215ac2b38133087a117c32d80c3007e013c06c81a7010601fc07080aa80ff069c2be84bb00fe11cc42b87c702e6039406740ab834e15f44a580ab1281036608b81ab035224c201fc2a5086e00fc0b680d481870d7c0ab8151071a022a040c0d90056080c0d681e3018602040db82308187091406185a5106246448a042458462038c26a8c8c8463135453041e3840606b411881e314d2038c64841e3818620c446591652282038c0f14231840602046ad42038aea15fc2be8d2683c716ac52e40c38186285c26a8a18818706a406184b718ce135463440c38e9e030c8ca85a5191102060f182030352038c04084b718d5080e52f84d514cd078e2d285ab1a8d06de0718c94835b06b463c80e3149106b60d68c7701c6291a0d6c1ad18ea038c52241ad8b4a1bc48a088dd11be470c3bc872710620e546398a11189e03cc0914193834a06a44e3416da48e06b456f822a81b308c4119839702ee0a0c33684610fc102ae06180e501b1020e055808281b312dc06c4117820e045c098cab301c626b208bc5ab0186450446e91c3022e020c4188aac822f12dc25d8952820f26d40718ab8819f2adc63580cf1915036663689730976030a067c4b70186038450e40c38b560202055c34f01c229245218a21140224f4508828905f1020e63b8a4701be2b9a027c04f010615fc2c08ae68107013c57085871a49013e2be85830b0a2bba018c31b054a002c018802d0c86020c1d191fd009d020e152825d0115013e052822a80630a948d88942805b00b42fe800b0d261904083835700620c6c152894301160de4566403180620a9c016800b009e150429e84228063013c2a0853d005a002c00380610d2614e408383570c7e19040e6809d01862e74041816d0062002c0038061039a0362018c00b0bfa0c4413e81e90061013e01683c30c7e001c3498641039a002c1e2843101561a4408b805f013a033c7338b9d010605b406c804f1bd1036600585fd03d600c601888f301c223f2027c1070dca0de433d804e80630f0c1e280d90062129c77b4031806200cc47340cf8016001c02f869103261b9409880c3800e0274005805f039a0f0c1e28b9d010605b406180cf0796128c01888ea8327001c04e800b00be0f0c34881cd078a17f44a28de903d62e740b680c3019e03620b6c2cb1239045e055802d078a0f0c218800b054e045c4a28422822f0a9c08b8107005a17fc2fe86e50e8e013c1bc837b0da616f433641178e5e024a083c641047902ae3208693005a002c2fe831b054a250c375804f050602ac0f640cf8186033c0db89210796247a067c91b07962462061c91707962452055c3110d260a94027864105ca250a041c90711ea037c49040818e9e4652031c2a50455013e398808a805b23a430586930d22251c067811711e2194c31f86410ca21954306860f07b6071c016806303520204041804f17d62fd45f78bed02da01cc0708b9d1525013e3498691015614ac18281a901861d3c1ba80e317fa2ffc25b85af020e1f9c43a8347067a214c54b8bf70b362e748c38073009e3012083c3750e9e15cc2bb8585180a2a5c8c383a917ee04cc0a88bcd161e483405981928187038c604408381021a4c34880ab010606dc48780e301861a4447d83110e62022c1bc823881870d143a78375048e030a041c0330a560c140d486910d2625140418c71190e31ec25b874f06ea16bc08382f70fce1eec1a5833f02462ac462e80ed0752144c0a788bd1901041e2b985770b0a320c5589187173a3174039833f12bd020e019852b060a06a434981e30f661de43dd8851040631e41838083020d080e122834b067e041c1838c6f155a316c25982f70b36461c2ba8c7483c700cc295830503521a4c070812301da041c0f18c7f18de1d3c25b89270a2616ac63e41e38a56048c07681a90d26078c1b08513040605b463980f30a7e313c58f83110575080e2598c79191a0f2c2d483e71cbe249a0b6c4b302d9078e2598aad157205b63a785af124d041e0398b9d155e2ae455683750e9e15f41e584b70b5e0bdc43388750ff620f442981e308de126c13940818d261a4405581a90102041c60c8c151822304c3a784b70b5e249c0398083173a2a72083c52b060a06a434881b7068a038c6178c3d18621d3c06f8aa306c2166c0bf8073049a1fcc8b5858d230a15dc1b58c39230e3082055c28b050e02065f380e317c5018e4a2806305160a1c4f440638d221a4c4a28063140a27e45058a0113d2280c29182ff0e9e12dc1e5857d0b5e24cc101892706e20dac04189fb13fa26741888dae80c71a44349894500c603646bd8081036e27bc05589f2810328540408a1081b30e44251841308164152040c4b707960e4410180ab036e2874509874f0b5e249c039808101b224e2055c9eb13ee27c417f874f06ea16bc15e40638d22251403180ab13de27cc4fb89f1096e) (ReplayFast.packedGroup 6 0x682041c05b0c9e020c0718c8a810706a43a785190afe038c5f88c67069a063c46588d522ca163463e865b00fa305c644807f86ea1694378873680b732340718a6080a300b418d8031007e0a9402785330a72150429e86e31286012c2ee81c10d3e17ec0408397039e14642f280510cb6076c141808b06761354041807f036e06a43a8857f031e038c02d88d518fe16a42b6407f81160cec03f808f0122038c62b40918e9e06a42bf818f01c623542c68c50811f038c626407f8d560dc417d80f300fe202416d40838106023c50f8a3d00fe46440c7408f8b56023c465818f1452299c03f856711c210f442d80ab14a1023e2d5916510b201fc5118a2707ce12cc2b3843d0941020e5348a6d00b6294c2b3857f0e5216a41f384b3087a232c42c84a080ff1aac47740518c9e073c336807d09aa014202dcc6d01c628fa028c05100b60d341a48bf280b7302c1a28c8e80a301446228a671ab6302c6478375050a06a4180874f1c661f42028c5190ea215fc39488cb23861b440288c69143232440d485ab103a12fc4bb87e1090a0352028c0e3141229a44fa8375050a09c2025c2a50bba070434f85fb01020e5c32785190bca012c0ed866d00fa01fc041805b180a295c69f8c831a8230e40d48751060216ac1ba82850f3a090c46b80510bc636bc57640838106301c1a28c8481070d341a48bee80b7020c0d4805a8107296c0418a5880b7023c6048d45190e30f43a8852106020a1446b879d06c60dcc177805b169d023e2d082a50106301c6428c3b06020dd4142863519ca36bc06140838b421bc429088cb22ca0ef439b836306ea0bbc589805b81da016a03fcd3b1806320469e8a55186e34e41a681a906020dd414285a50de2090a03ec5dd0bca392a02dc2a50706022c19d869f0bf619b432785190bba1794048823311560734923805b092210f422d819f026601f40d581a9127d01f603e808f0b56020c04a807f14ae342c017898c812b343452c802f131d02461c1803d005614642ee85290fc218e40cf843d00a604cc03e8083011f35146a089910ea216842bc85212386343c25f881c81071d3c2d5808f00fe301452b80831871023e3a78c0714b230ec041c30106ea0a143be407f8af21bc4437852080fb32146328c87190625d425f855880970a94040864f00fe196c14181dd01160cec03e82330106012c6eb81a101b60452025c3970226012c6328c7b18a6283464383e70d563fe2025c02b072e012c06a8073012212142b3808f0602025409187b32386037c577852115d9023e52d8a371496271c4d58a570e9e21ca025c193005601740628011002a124421e84630ad604cc0478a370096271c49f83e701523eca047c5a90602025409187b110b2483404780ab87ce12cc250408f9682343c1bb8190810700ac69d8c03190234f452a8d091a5632b43a881a9060212cc1b885591a72159c242805300ba262c002828d022a0e840d092170a4a2d2a03ec33b072e22ac0e69247075616cc00281150342023c055835500fa033c52a407d832603140418a371356012c4f9893f07ce01f47af40ab832602ac52d8a59146e29540258a2f14961bcc1f390a08157020c67082a91959020e04a80c501062fec64f8d0f0156260a062cbff1a5a261465480ab851a0be204ac0f101e62ca2047cc65190231ec506808387ce11a2040c2a50cb2480c03fc08103da000c0e6404f8636033201fc0310636013c01f85190199013e18d92130ab500fe152864300620c6c016803f011e1a7c0e0867f0dd6439c2f285dd128a01fc041804f012a32146388a1518ca32045588751069e1ca40d484b711aa21f42d585a9190e195c63d40958c8602540558a5b14b228dc4d58a55148228bc3a786f30b5612dc23840ab8c86013c05580c3067a1ca44659165018a033e06f8aea818b037c578836b0de616ac39b40ab809e2b3c6738cd119c2339466283470e9e16ac39484b723860a5a04ac04f0cae196423a9203012a02ac6688ce119ca2cd466a8c2101e21d4417e40c381be2bba055c0df05522b0204aca2f05522892041c08f0d3e0c6c30d83b50bf6020a047c31b0d0e14e48a686ea8097296c52a86ab144900fe152864300620c6c01684df0d3e0f6c0e085fb0cfe251437590e70bca177401f807f00960ed430d8083a3fa020607d822a80ff0d7c0bf9247011e025406781750465012e02580e5034e137c02780e11422286c5078a170ea2178c25b88d509ee21f2025c4df009e04c40259203020e1d3c2d5807f155a2adc555899f155212dc1a1933b052d01fe071874f09be013c4d389a51366268c25b83cb10621bcc7378e6c809704c402586ab020e195c23a845f0ace058c04180e30552268a025c9a101c62a9a01fc31b005a0a9426f869f0cfe1bac2ee85e521ce25142fd81c10c860f6c03f836302ee022c0a2822b04660d7c01080ab03da00fc32d805d08be00142b3816500960202055c2a506c6022c1af85dd0e96051406280ab01ca03844fc8375143902ae083836b06ea2a7a03fc31b005a137c34f867f0dd617740e0807f240600b426f869f0bf619fc18d90e700fe03640e086eb0bba17944a280c30ad6190c23080fc8103020405540c584fa09a406240fd8fc219b412e827c81b30e5c3ca82f08187186c15286430186159c22f865b047d033e92380950456))) (q (q (ReplayFast.packedGroup 6 0x456408c41b7894a06da17dc32b055d027e262809e85f3117c23085b7094a063217bc50f07bd031612c80c485df006c3bf42e5807a118a16fd0b11895055e908815685b748443a542ab800a460a154c01907a50a4e23e88c484eb15d40204263900a354a130c4df05660394071869d0d3e3a1c5ce899883d322b461584d683670f0c5e941af84b222aa095c263095219c409583f509522c64155412b8952117c23185610126146409582df05b606bc23f854303660f1c0af81e905260916909906c83d312a40d981af0046023c0f48f391c3a3e320f4c4a908be11942318543035e008c30682a9048a3ea47aa88db00ce07a2122cd231a5e21a444a878709ba13bc27f83f9080600e4313826100760c2413a8245113d0aa67598ea71dee345c697408f8552023a16fc2db0952117c23f81af03663c947b98fdf00ce04ac0af8fef1a623f4a16dc4a91bfd0aa61c882a903fe41aa16bc1ef1abd0aae2548e9705550b2e360920285570fd4254860d07d20fe4011845d08c6117c2c5856b02560aaa15ec59109d90aee5c7892f04c10aae2ee85b508760fe208ec11d0069024e241847901250aa60fa839084c307f4312412b8952374c02b867705520984315812b0db90986254805705520f1c231845f229e098435980f0855312a42dc846282a305440a082a78dce089c0ca4151a57e1d1c3a4923b02a2022c18d84c284130824105808a84af082410582570582022a152c53b02290a5e14e85f4852b13ec44542939f323d147ef8067028d0a362a9906e851301b4789428380e201bc787427d89de1e5213bc5e10fc909c60b28673181904be0ff812e84cb0fac31284931259093604581411b3904ee416883908120fac1f68cf519560f3c2d484b1027615f428d91d48497126c03786a4848f13bc60d4245a2e61b6a121ce9d240a1002118c49b0a8908ae27d8cc2842b060c108c4fd01f1080e26a845283d309041cc823c83c71f643f2887e83bf004408f41dd86f61862069cc3506dd02c626680d2815f08446fd40ad815a0edc07c91190f5602c488b40ad815a20e41f780b3015e4312056c775000202b40ec41dba4e21184241809283830b4c16b41b78956024a0d8c319249506b603790f483573fc406d902483530ae472c8d9a834f019c88b41a583de13020d0c7d31b35067669187c481d7334c07541938aa621020c7c69b0d3e14e46f4417f8b1e461a0bac09309da121c33c864682e700a430a801502e33a14210817105260ff20b8c171083505b6035846b251d05960ff81ba82af0f1c57c41518bfa0ec20a2cd49006104c60388844825717ec2bd41238c5206c2062c0c5115502968e580a4822f180c2984051878e0142016c62d0059042633f87c8820f004c6e840fd82be085207dc60d19ed03ce13b8c9881e3180c1a040e1802604aa06fc013112d03663078d0481ab1b3c2df86ca819f18043428646819b057c0f0800e818b006c1f186970c9d030e0118013023d02fe0048005007f181c01f40ab8c1e00243e7827f236207a4677861b047d02a6119822d061a376204cc60d0f290256272897e81230b442604063885213fc27e907480bf202c3e84055a5ea206a01ec5bb06fa056c0cf4031838200c4340872b0d320c5c01e40478bca17b4248403d86b2094c04583350e2e08fc1c4804680631a0439586990dda29fc32484cb01220f1c00383c50786002c031805500be02a432b85c70716025438d89930922024c2b480730a32150429e813302a200c404c867b0fea00f4055824b1256038447c40ab920e24344848901120a1d442bf87210b5212cc73640a98e561a0438b87570b1616ec0ad856880bf0154395868100be1c5c0ce875680bf0e6c02ac6810e561a6453f8649099602441e28063001600340e083170152017c02a8717070a1af4177405586a20de413e866300a902a63958681023204442a080a90e2e19ec13240a98d7a19dc6f440638a66018c3ab86bb0d85018e2c585b50125017e340872b0d32024402f83c50a2614cc72786bb0ead017e3958649015219dc048800b0bfa1cac32486810d32070418b805f00c6226c0f686590e2d017e340872b0d3229fc32484cb01220f141e180bf0016001c0e4805f0155018e003872b0c921d9403140bf8a7a10c202fc05f00c2014c2a08248815702441e18007078e29fc395864909961a0434c81c1062e02ac2c583af092102ae39586810d32070418b8aa524dd02a604885fd0e561a0434c81c1062e02a42ee87410da61baa054c091000e1cac32486810d32070418b862d0cfa072405485b9154a1c5a054c75724de1d1414a40918d0218043958681012a024438b409583821a0439586990c920d4418b867b0be1024639586510c91023e1c88ef703ee3ba2041c141047d020617282df011501fe23f84b50a6e0f8a03ec55722ba1e4a028c0170b5a1fdc8e991cc809f0f1c7f1804f0e323fa40288fc507863f7c1e38fe3081a3c8c02dc06b1041014602783c716863f8a027c3c309ca3f7a025c0290c2a07a201fc41f095900c6089811501b6067a016c2a50062013c29e85410a7214cc28c85dd007e0c6c01686e30d3e07044a1864f0bf60204025805100b6020c50b8a3914be20c42bf88cb11aa4594047865b00fa281c03f8a5c811f1d3c3368a4d050607742c681a5035627244a08dd7017e) (ReplayFast.packedGroup 6 0x79633b870f0e162e4c95f417384fa3f0a06fc25f162e2bf2067c1f501530b4c3f6408d83ea1fb2026c04d260e0232026c0df0786013404680652066079481a860f0c0238f413f8f311f06019c06782c502de012c81484fb0ede219440187010561012e13f860f005205cc121804b01e602a20b7d2bf0596374a067c0cf02de40c20f2c08d01be061630788cc82df023471e827f0f9e3e0c7988dd90042009403390291da63f2c20790bc819f023406f8609019e19dc13f87cf0cd2199c001839f0b8612ba06fd00b2042037c0c29029011a05bc16282e91f9613f4142416f81be0234309816f00161d820b7d00b2042037c0b79031030a40a4046861300f207ac0f781e509de13f47e582d7022907962eb902882df19fc0c29029011a184c37087c310da1b3c856800b1da613bc0f581ed026a102c1c4923509be05f206fd03301be4084150902909f60b140f2816e86132294107c4df006107960468609041e0794769420f89f60134111883521ee1ce426e86b10a861ccc37d87572069037e810820f2062037c81482e389f6175a06fd00b2042037c0f7808d0c2a00a46ec82e31f960b5498142e380f2086416bc11b09ca0c5a10cc10f23da0452107c08d10da3b4c16b835f2051037e0468781205213ec06f816f8bae40c206fc08d0f0240a4026860910da07ac769800b004a102c111918d1f96315441a90350e023552026c0df07f640cc026816f205105de20784d682df05bc06f801b03d10136026808d02de037c014801b07860f72026c08d01be05bc02682d705c6082416082551155037e810816f043205dc814820f2062023430980df1da6102c03c87551b161f147e584ef0f12340401282e9022a07bc485420f811a184c06f8ed30816083c2728d01164e3f2a10cd03302de05dc81484fb0432362c8184219811a0e4c1af8ed282ef05bc04681071da605dc818841322d905de046816f0052083c2738177062206520bbc08d041e00a42738d1f070205dc0c38cb7011505be046821900ca05ba16bd1c9011907a627d81e8843340cc10c902909f605bc3b881e900323cc40338f82858f00642468bda843305bc0679031201605bc04681731da606ee0ff81a0822f0b144ca40cf811a00a464e841f194e18541e1867701e2045c067848b080d05be805902102de40840c290290cfe0b1c0f78219206210243e291df10461f6c43c84df1a6a06ea10cc18520520b1c0f7808d04323b4c20587c510461f6c26f81bb05664af20c2c67f030a0232163c08d0c2634047e582c720521d54818808d0c2634047e584fd0dc218dc2018c42858f023430980290f020b14981416fa01640cc0d0808d03de05bc0f7808d03fe40c430482d700520b1c81442d7a3320232163c5f9225a088a150c2070119088e27d8b7482df3b4c010873c82cf1d1c95f40999a66366a046c08d07f60262090cbd10fae09bc865835a8133023480b903306c60d2409090291946137c04c8fcb1ae24c3c43082b321620b5c62f409986c602341a4901720660484814842102ce13bc04c416786c602341a49017206604848148ca309be0b4c90484d90566218462f90b119b104e615c92088243006c332801b0bd20f8469040e9804e00fa046d017204202340b782c7027240a4272801300f2059c8188b31081204841e78fcb09de2094416801f001e21ec3d388050bfa03a41628cbf067503a633f81150d9e046c36a80e907aa189a0b3c67f0026059c28b82230c0a1b846898359045e18dc150840301162c9c5ec8fcb09de0b9c36742c7a042402c16390290cfe0ae42728b05069a0b1481886050dc21b3c2778bd909b2100c42f90fd0c6d0b1e81080790c22008c15c84e5260a4c0c9598fcb058a1e9c61f815282df40cc80b9021011a05bc09c9029002613942f44139802604e20e5c2d3175e1dbc15987e519b2072a0b7d00b02de4084819901705a640a427d828585721394904416fa042402c819901705a602340b78345206105be01182d30c0e4c0a09cc079078a39f2046c08d06c640847699017027240c40aa902909ca07f4209827b110a20943c290b109a23e0a09cc67f0c0a1b8427281392052102c5ec84ef0d9e0b141e78825105a42c440282ad05620b0c202408da042402c80b8ed303ea0d8c3518347206208b420982850f7a1abc67585a31796176c15a87e5011a20ac45983cd22d605ba142ced320420d1c81884130cfe07d435180791c1a0b1416882cd058e3f2c1b59029086a0a1426f812f09de13545d6852d026d0a1620981f50d7209ec1a192350eba2094278828510f60c24313436b8c22142c0138153243e150436743479da607d41a387bd05664af426f81392052075c5bb8986868f1b84302867f058a0b443678fcb09de142c814840b068e48d415984df25790d8e81990171da6187c805836185a60d021afc4fb081613945ec435782be19dc12c82f5008648621a7c59709210d363888409202e0f3c309802115110d2e12e8238869340cc8058d37202d09c630780de825f04bc5bc8270868f2dd433985d2868b4ab42d1434384f62ddc5c7434184b224a215dc49305750cee0eb84090ecd0c5e15c8b9e80bb14ec29b805c85cb0b9411e420184020172146c28d20d10c263a982b516a90c1e89381d6860b3e1c24d90328603137c5a142cb8b860b2a17ed2450b12)) (q (ReplayFast.packedGroup 6 0x11fc93d8e970a86124c18541138302044a1d1d27b1d2e150c249911287430ae41cdc2d3175d0e5e27285d4872b0d7c1ca837b072e3c6c0fb88ed1e3a0e661e38e3e872f01b41e38d31061e38fc7b4439580d243d21c9c6d9219d0e4689690fb07110e363e18faa870334bc187909100da0e021c5cd1719e50e267488c2b1a410e1620583b903c50e0e3918cc2870300041beccc30e46433a1bdc3c721c90de60fb8dec85e3182c178435f82560d7a1b9c12322e214b21afc3c706be46321b6c0150145099e13380190902143430e40d381a619aa1afc60306be48fc0fb860b24e63eca1afc60b213a3ec4187c06d03bd079e23f801c83bf1dbc94e40b1803e077a054c04d005e079c14280b101520db41b940b181520f94808860b016240ea054c30f06f218ec1bd81f701520d7a1bdc60d20550de6306902e86df182c1b7435f8c16183481643398c1a407a187c60d20110a16017804d050a08cc305860f203613ec2e48f7c850b0c3c026802f06720d7c0ce860b03ee0a147c3830780de34c2142c4fb183a0b4c142830686bf0c3c017833903ee17ec1af860b205a35843f190cb06f2435a19cc60b0c1e1834807900520123074430820f1d210c3e0f3802f201a0c3c19c4379863e05121bbc87100610dce305900e86df183c80d435f8c1a00ba04ad0d5012a2f5a02fc33f00bd0d6622784491bed0ce63079018861f182c69b90368467183c306901483cf180c0174095a19617ba017c1e7012a019401741e7861e00bc026835f04660d6413f81e71bf600843e781ef058a1302119c02f012a0c3c1af804a83cf09fc1a9823f06720e941d383790466079a1afc30f06be00ba1b1c49b168d012e014804b0f9d06c60d8823286bf09fc6e992bf2402446a1acd01106de403a1a4c2d50fbd0d1e16a90cc83bb07748fa432789fe395a191c4fd05d502560178095060b1d84067c00b014902560678095204a013427d85c91efd02560268323012a40ec2a9863b009a3e1c18283b2812b13ec2e480950c763e22191c02f009a0c8c193851f1f9e00940524327809a1dc40378f86864713ec19185c90a3e02940128f6c8647083c4bf4151866202ba067c04d019e407c1878150862f11ac2f9415182a240ba187c02f061e029217ec2b905f90c462048af685fb43543e290cb0fb629ca0c9c5e10bf1033e103802f819e01340179005203a041631d8bde805f23340678193005e404c0aa9015081200c439584df079e20a487b810509b5064e0679019005e064c03c80e98d0603a48ad41938326404a178d0b1216e1cec0eb81d5058a09bc29687b70cd9033e06783c30ec200ba100c31f0e0d017602e82008543090486041938786456a09cc3c307b1033e0678139009a0d24803835f204d05ce1ac8afc82a3154c31d93368273033c017804d0692409c31d85f9110e43ec46187191cae137c277933502121c7c3998702821701bc41940cf805e0d24067810b009a408c01884df1a4634bc43487c50ede114426d410b8d06180497180e9858603a2082c54302f103a68c5800b0d061f2c39d867700ae4afc14082790fc217dc0a8919a819f401c1078243009900be0268105005e033c1b1901d203618ec86a90f701d20c5c80a40e9a00a406431d90d521ee43743ed837725123b32067c02f2036041402688cd203a18ec06782ed2029033e20f863b21aa1c6487b84df05fa000c1ae402f820a01341b1802f2076403c31d80cf033a40da067d03b009a18ec2a980cf1dae042c64940cfa07602360fa863b034100be1b1810502e604dc026802f011a02c4939855303ee07cc0f88e111c2a40ac16991010572151427d8323064e482424a849909c20e82058d02f20720b4c27d8c1d03ee0c1c43091a3226902360268171011a3b541508ed8811b0134067903905a60c44046402f805e02c409684fb01d104b631d819281d3187c1b98ed0816340bc16984fb0c3e3b6464984df027100be297841f06f600bc15c8d4b100643ec72b84ef09fe1e5475f402f8aa607d40178019068e0d72017c02f0006311c27784dd10c242c46b0402f883e14bc1ae80e919d204b416982f1016225ec513802f19410dee30f8ed886ef108401182fc86eb06fc620871886e70d1c64942a18c760a821b8c1ef15fd033e31d80ce82e70d8c082804d202218ec0b9900d06e23b2c1b9817120110dce27d8c1d10c2395a1b8c2d303fa1fb20b9d011009a154c0b9836fa0120db61188f7a82e70b4c297841f1d9605cc0378f7a82e7361c0b9886486d713ec4324363919a04120b8c015004605c2142c8612345041602681050692409c8039013050a0d7e811835b8c760672142d027204a18ec86e90d50eea43dc1428ecf06120c5c80f4359863e45421a6c50109de1dac72b4349901e01321a3c4df0e310cee31d82ec862f13ec72b42fd85fa0ffa188c04d05a61b1c4a887e526123cd2184c50105fb13bc72b42ed89f6064a16bc2410597130c7508d50854307dc054428583ea3582082c1050d021cac0a28379158e0bb2082c04d020a203c812424390261cd48858451228504160a681052026405412183092031090e27d867700621cac26f883b0c8d04161218105203d090e340918d0062051418f810509be002c03c804d05a64b1486682b11f92200c17e882b088a2492082c6810062051426f831f0209) (q (ReplayFast.packedGroup 6 0x9bc1208139117e3ec209cc1f7225503a6058805f0172039c14283f9077604e47d940bb85a61dbc1cd87e510060ad46b081d921ae07c41b3832d04e61fe440840b983e6017c1e480b101ce0a1405680bb00de126c12585e10b9214743f284f50ec61e4414886f904de02e205dc0b101ce0a1402f81f3017602b41e1829117ba1be413782411ffa44c41d48f02817702c4073828500be07cc020c6170792010405680e900de126c12585e10b921d8c3f284f109ea1e4467c80b987ae076405d80b9059a064425f83b481d30f0c1ec83c31ffe03a41d48f0481d32f74120829104de44c2020c6ed09f61724074912d21f6345c690911f07123a4426e84b3093e006429185751b56369c02040e98fca03a20f9c1ad03e50ef60a2805e83e7017c05880e7050a07cc03383fd07960fa41cc82d305222f7437c826f04823d8c0ec83bd0fba337478143fd8162039c14283fd00bd0ffe1698def01d10ff61e180b107f20eec1d043f981d21f8c86582a18572352a0f9c1f307960a841cc83e98c2223321e5c6f9212d0e6637c90a285431a8c16b41f38ede1f941e183d901d21b7c84c40e985a6346a02fc1f30162039c142805f01d2203c37c8fa881d3017c05880e7050a203c20681f301623c5403580e90731017e0f980b101ce1bb46e58dcf00be3e9a0f9c0b101ce0a1415081f3035a2f7437c825b0482422c4ca82c505a6423434186050e5a1cec35f41f383e602c407383cb05090f4626f824283e702c4073828505722f7412081bd0faa1f643eb90b10f4a432c89f81c105722f7412081bd0fb243ec19b86ed00be499474685430de9017e15c84e5079e1f644018d9b037a07cc0f8805e879f20ac87d83ce80bf0ab415782cd00bd0a8605880e7050a0a841e5c5e1079504fe0c0813e854302c4073828505720a843768f531b56369c53584e510d220b41e7d26509b20f441e785a10aee147425b80408543019c1508bdc87971f6415c92970379080e24d806f0486000412585c9109a0f2c10143e18cbe1c721efc40302b90f4e1e183a8879b00c439588170c8d0c0619b89810521039e1e680e701620c041e940df891a3a0412f80df185a0f7632a864a87a70f4c1d58fb687a700340368e3f05ad0f3638680e687430f6484c439987423eaa18dc775100a0702173c2b925210b5e69883a121450a660a09215011505ee308817a84a3119465a41e58c1a05ee01192ee82bb130c078815d0636462c04581410e864afa09ec60524bd04ee0f782d681cf039c05883a5060205ec7db813d1eea34c4034837b1a461f146e78dcb1d02097c09d8fa70786337c246801917a6027614c809c82f734dc7dc86830c0a04f47ba86e121ea0dec12d8a75058a0b84173892904a2022a074c60501d1039e1d280e7026602c40bd8e8104de0c047d78fb7077a3adc5c787e321960e620bdc25f03ca1f2c7d78555079a3e9400c848d02f61fac04e43cd90d600c423284df22850ef61e2879a83cb079457e43b1841e0f3a0a2c3c321c9039e05880e707ea0c047ad40e787ea039c09980b11f5e15543408031028a137c6d640e781ce02c41fa83b087770f0c36f43b187860c041d843b984de4a6a1dbc40300710ec668b87e50762425c0fb8e3f1ac242621d8c80302660f6484c90d7063e03ae340814481cf03ac05880e706023d4a073c0eb01ce0fd47d240e781d602c41bd83b10602345c401875f0f4205ac15c80e725222ebc6a5811b1fda0b140a9908c87630c04842429789860a5c0784399878a1a040a2918d063e184486b8fb881d702c41bd911721ee1d7c3d0876f1006139415c80ea86030c04018438589ca438a1bdc07100da3c621b9c46b09ca443a154c0bd081e07f40e1d2310ebd02c61af80b0815b13f416880ac8163070c058812b201208341cc900e81630dcc15481c306e60dec058820d07324092058c3c70b620ec403c83e501620e1436683b919e50ec66b290e51f990e1603c80b1070a493c1d8437b82560dea1dac419107a1f321bec4fd05a2330c86787af0eea44b4676437386be070c1b98f291ef6019c1da820d0ede00041be900e876b0d7c0e18373025640221d9c1f51c450ec61068ed687570ae404c437b97f2407a1b9c35f06f60dcc0e183ab041a0fec79943ab83860dec5fc8f2c86f70d7c1b981c3041a0eac87a80671f0e1a0c5508f851a460dea1d5d0f500ce2fe47bf437383860d7c1b943a981b62f4a1b9c12b1e5e3e0403383c703be34c481687c320550d7e93c8bdd0c8a1442187c06726450ac6824807b1fa9070e158830f06be0ea400c84810c3a118424985432226444427781c306e63e520e1c06d24fe070a1d4c30f05620d7c1d4839380020dee434883906150ac6187837b06be0f1c1588505027a0d7c036876f24fe330c27783ab0726413a1d5c07907263f6c05883831dc90dee1af83a9061e00043b782b1219e330c16284ef06f614b48278d6720c10c3e1af83af06be0c3c1d543af82563e3a1d5c3c7025638fc82b43a980d201b478843a78bf20e5687d912d09f622da1c6c40b07710e0e2058af51aae1a921c0ce3f1f790d7e1ca82a906be0f1c1588bf9071a0e047d58fa9057229ac1c188a087033a3c1c0438d871a0e967478cf283871a94434840303850ac615881de813307dc04c42b1845613ec169929d100a0ac487d854c8617) (ReplayFast.packedGroup 6 0x4172011c0230c1a0c6c95940558046033402c8055009a03e4082908d0192422c28084270a1603fc7f640c980460f140fb8cd709823fb416280c901b647040a9410580b20ae407c8041211e073c35182d31a960f5c3ff88030a0222a487d84ef0d62137437f86fb21d103fe1688827098103e602c8023040e41a482080cd8c1a4b6a03ac233005d01660b8880f067a0fd402c8075078a033407c861101fe041431d90930bce1802082c6a307ca0414083806b1eaa3d6409d85010aa60ae416884ef240e1372083c1070a021274277850b092608141738ff2820f424c0c88553069503fe01183c5097a03fc95a904c81ff0f142d380ff00de041c28084ef1f5a29c472b41079fde0b444a840ff80460f1425e85a7256a064207cc3f501f218ec8288cf30bc23eb207cc0f901fd04168288369069a413207fc77100de01ac78a40f980b203341fa8075078a169c86a90cb01f24134150909081f3435487b86070a02109c18484ef212a0b647f940cd82aa01d402c83f50c2e0f1406685f901f21dc40ce836881f3169c0ce8fd31c56413c27f85e101f1033631d83d480b301d402a83e5019a004c0f086d706820b1416882d31f8e409402c80c8819b0ce40174075819a081c01183c5056e12f41fa800f0026183496180ff00ea4b6c82340ffa5b63cda078c46b037d03363068207078a03c481e8013019903c60a6810520dd01d631d855308d60f0467f807480b301640a9405582e2055417f810701e20f1416b805505a605ec303850101fe13bc8c6869520bd05ee08382ff01e20b5c02a817b00460f1415b84bd06f6072c1bd83bb20bd015601183c5056e12f403d80f107ca3a2474683d91eca3ee493f8869105a13949328411197a13642a7854708da01520bdc1070dda03c417f817b05ae008c1e282b7097a0dec0fc81cb8026072a0fcc023078a0adc25e837b05a638d471c8f3d20b63e446f6880110ee07ec0fc83250642461216bc023078a0adc25e804105ae181c98182d3214e01f47b242d780460f1415b84bd06ce3d9403482d686cf008c1e282b7097a0b4c1bd83bb00823eec7b38379214905ee078810705fe05ec1b38d6b1f710d9e16983671ad63e421b3c013070105ee01183c5056e12f402083670c0e1404277817b16b6429a0bdc02302f50d9e02090d50f8a1f041b390a71eca0cac2ab910286cf0104874831f06560ee485242ff878a4b5c08380f100464234169836720960fd4847869509de0bfc8d6436785a60104847832b0d2a435c27787ff0a0242c4875908a820f03c41f48367020e410430683c5056e008c00984bd1e924bfc1c2410781e2041c1f4c3e9040e1834078814d20fa1394143c1b5050e1a2203ec4e5065601f21c2d2eb05660e12083c1071c6d0fa6078820720d10f6682e80ff21450d9e834810720950ad6682808a81e303c40b8c60d02e103c6078801325d61b7430682b30aaa01c415f82c10d1a03840a091fd011625f4232837f063e19b4157849307b2200a0f2d18d20dd03c640780f082f70b4c98140f187ea332c103802301e241447c6903d0c7605ec827861124fe201a0bdc32b0c76435c40282b481e3079403883c502f618ec8378d31212614042138d5d0d6a03c20f2c1e51f323eac1b38fac83cb01c40f2863b212a41bc16989511eb221946f684ef03ee1404849434ba2522a320a8c33504fe0542057c27f01b202bc198834a87b3212c22943d7a11a41a4845846720950f5684a909308ce41421e5c76f0fb22c021b8cbc11fd10b663e2877505b2357c1b888c087731dd43ed81f71a9a0ee40dc43699e7201ac8254287857241020e0c2d50fbe2de41fb40579ba618ac02b40f985a243a446087ed0bf21f7c89a87530f5a42c407c81d906d20a1c0e043c188d6210c57243bd88d604c21ddc32b10010ed668b929c87531bf435643a185720bea1cecf9d00823e421cccfd700823f8a1c0c7ed07aa1f7a1b3c63b065643a219ec0130efd0bfe90d804584b2050c022921883830cf417f81c0865b01ac78842df803600fa07fc0ff05bd0c0e18f889c85bf0f143dc42a980ce0aa2141c06b0505014602887ee859b184c6804041836a010215ac60d100d0ab687c8c410ed109d615c80ca824307d415c81211b3509ce26f8b43050907ce27d884083e30cdc14241c1916a09ca0d5c51f241d051622784491b1d04ee7a88f2507823d5a073c03114fe137c1ce40bb800220b4860813b171102b63b781e280bf181c20f85cc808302c4073828500be010405680db057202ec16882ad0ffa0c0c5ee40bb8df23dda056c05f00f2010405880e7050a036c00681451ee60ae41688291055a0f6413787ff05be3eaa020c0b101ce0a1402f804121ea01bc1fc83990df24b9496380ad0795010605880e7050a017c0068009000a01e405d806f035600fc02083f9074106ae15c83d907fe423205dc0e700be051405d419185ce3fba05dc76f10061f9403c800d01760f640e080ad035503a603780671ea502ee00683d90ede1f9440181c10dbe422205cc497093e148c13a405f8162039c142805f017203a41de819101760f0c37c838081771bb405d813905a61f143ba8d1a82731144227911281d303a405c80b101ce0a1409c81f10df202e402f83e91f7907c637c8fb083231be47db413981d202e402f83c30162039c142829117ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8a063c277015e04d403290510216412c05280c7004a41347e983c704fe08fc18f80cf0f86413a067c2630455031e82880a5001200940108fd31dba13f496a840f0096401c62a80670a860a7c79c40af815e033c87240afa326031c0b3813500ca09dc0f2927f10d220b4057816f0406416a057c60f209645fc0578fd2818f464c0b380c682df10241d840c780ca09dc09a81e500da05bc000883900f201ec1018fd7018e080c82d881520b905be8268edd06c6412a0b3c3c7175504d6145809d026905867738ee106463b0209ac161030a019424d806f087a09dc30783e50ec642dc14a82f31e863b9c8328153168e418c09a826f1ba605bc0b381ed095e000c1cf416184ee0614156905f1e7a3b8405e806500ce43243c6827701561524052802523623f5c12092d5034602140f2854302c10ab6052800301450a4e7ba863b1ef1085e39c831f0409081e03680671e590206307827f239618a411f8333010103ce41c80f2840310ac14940818102085c045417f87a200c20b1c26f02c504d63078c2c81ff2bd431781a281af1104352409b893649fc4268b430aaa137c2298b39049501961458277040e04d47c7806520a6080482c406584ee081c76f8135055a402405280030012009403290491f1e152413f91b109ca08fc1878f3b08f618a404b80d70a8605fc59b809a80cb3f547c780ff0316150c79d8067028e019482b42ad9f1e4164052802525aa3f520b4c2f50085058e2a1875f0f161d8c3c880bd02a602d421f8181010e05a40b1416182d20582150ccf1047d08062a9863b00de178485a88c7092609fc2638201047d0a7e2a4809723610a7631d88c885170084052427d82ca2c4459e4277857209da04bc09708c109de13f91b1048234644674097812e058203bc4130f0e20ac01c807723c906b603381ac8387101c28441b180320fc20d6c0bd038504d6055813482a3019c0368f2e826b06b41038185026a414c13f82910362402209ac35f20120ac4012811f0c1e05448e58135003906b61038185035a0d7c5fc8fa5074a407a0d6c2771f4a06b484242778dda0ae489b8e731cee3ebc27290af079e33ca0a8c60f04fe054411f4135804a18a413f8135183d072e05a81cb010908e635888a9226907e627e85f9115a44b40fc420589f622020fdc553055907e626f8e9505550796307802e820304046f841d3a4fe19720e5c16911b106ee372808a83634c4c824414983be415a072c06d0656155c93f876f222e21a440187c10f26052407282fa81ff118423184650902124c79d806711b61d6407f41a589ca40f20cec4e5209d066e29c86c8832301ac025417b80de0cb20b8c4f90529056693d88ff1d2d04d61b286090569027600c848d19be097c04e8e80818f184c17480c7059a009409a81b10431054e03380fe829b0c6c457413f9f16019c79b40ff817a25c43b140bf865602fa07cc005014503ce43483888193255c1df4075881e01d205fc5570a9501fe2fc90fb09fa229c0cd407585760faa02fc09308bd01660018e9700fe0fcc25a404b881e228a014c43d00b200a40208075009618ec78681e30bc23f02025c075009600a402080ff019207d402f806f017e000c1ae8fc109be033644491f6817f01ac05f8c47106e13bc7b58e57057243ec4b1405f800221a442680cd000633a41ae846509be017a066c41f188e3274277849302f5032621e8059019201bc75d40c9808210f402c8f0d083e181c15c876b2522395c13e8ec680eb03fc025841f00520b4c0d284c2809700a4020804b0c7601d485483071f8101d631d82d303a6010421e80591e1607dc75e82771ac1012e0258029087a01644c4819d1e11012e014819305a610f402c8b210fd900a607f80c90052081c025863b053e1a04841404b8192081c01480ff0096000c674835d1f42119426f814c80bf136422a84ef027d012e064843d00b2081c77880ff005202fc1f28c9d007e017c249801900ea0ae47a68fa10bc203e4066402981920f1402580290c7622fc84140298052032402581bb20fd00a606480ff087a016477886150052054c31d80f31e19054e064843d00b23bc4014861505f9053603780010f7e213427791b3027f124c0ac40c982e2009c01481530322053409f80c882e303fc0e5803f0032311c64e849309de064410381e502e24b0c10241e5835a06f20b8cc4709de3274249841f02e23e8a0e5c04b0322054c15c81cb037a06840ff8f9e839701bc5cc90810c76154c3068ad8837b18ec7d1404b8322012c07f417180de05c20c8c43301fd05c64568171216503ce0798c2c82f7136422a817189be11941ed4153887a01641fa81530c76081c779415387ea10f402c85f921aa477c3d290fb21961bbc86882b9034244fc3ef82af037a07bc16282c9059e0a2c19f87811afe3bcc8c287191cae470c27186ab0e521c0a079c27f0e7a307c14e80f30e1e08e207fc80f01fe01040a990950c7610f402c89891df1054e07f82d303a603fc21e805900823bec31d81931d6505367d1806f1fd20b5427f8370827f43ec2f08fa31f420c9c7b8413b80de2b62083c8691cad041616a8d8681ff203c10383c50c1a3e64037800121ba0792021c6770086354207cc803174103360358777027e42d2064c63b0bf10156235856e80470cf40b880f900b20154825802302aa) (ReplayFast.packedGroup 6 0x87c28a81cc830b0c640e3417f9eb6008c755417d84b205ec15981c703de1b1411d417b84b233f4065410d802e04320bccead1a2e3aea0b8c4e50e321cfc8f0416f9dfa2ba484b414d8e5605340184167808e29fa0aec74102e9053630581790e761624592819b09d9052634082c30e5600c40238a7f262e071434d853909da16243288756814f11fc0534047808e0af209fc1ef0566071a089c6d7039a07bc1598112827b01bc0358f1c819f0504067413584aa4bda07fc0ff1f71048e1bd82830099033e067823a82271d8c88b90b12196075418182ae80cb081c0328f14821b06240e44109841a422a083c249014103fe78290a305523d9206acdd30b864afa067c23f049e0ccc04540bf80d60432058c021073900a60da8028812f0a0412e824c806b00d40678f8d012e00c426f80bf1f1e02c47ca88a5051e0f7c7c940b1806a033c7c680970062137c39580210d023e2c058839d0e7605e402d87171e220cd419b92450245033e01a8021017e3e3c04b86811f1602c41ce88cd07f6037c06a8f9502f60daa05fc021006a3e2c04b80b1073a02fc0bf8f8c817f10cc04bc021006a3e2c04b80bf1f220f1c10692131f2902fe01a80bf101e3e3205fc0351f2e025c31d83fb05da3e5204bc0351f2e00847c58f8f075e3e442a9863b012e3e34932886302aa211c7ca8ae505a625447884097806a3e5c1d78f910c763e3c30680211f160fec7ca80b500e205ec0678f7b0032025a057c4fb0636041a04bc88d1edd00d601a8021012e40fc1e2812b208201bc05780bf207a0694872904315d2008c76d40bf886640fa057c021012e00d481f812b208201bc8238553015e336c81e40afa08e04ac057904100de183405a4097806a025c07f80b120a601bc0589053000221a405f40ffa0b203fc8298109209213943849057063629f2084c3fb20ae4a7468b818b1e7503fe0378553000221a4932904907f6052205fc03109be2d0c26d90090a8602fa063c4e503a5025e1fa80c702560f1404b921320b9025e1698951012d033e18d8869064d031e03783c5032618ec90980c6816b154c0008ad910d22134001825108ad02a639586770c92097c1e6815c806b02a424d80b5006a0084067904509f60dda067c021006a02d4054873b019e126c1f280310eae137c2a190d909b613bc4308109216e243c10d40cf89361a0446683fb208a035488940b5806a008482380a9093601bc2a9863b08b2212487b80b524ca40f205ad0470462411430592c1185902a6010803501524114820822b0f3e008409f800081531c248204035806a02a405a849b01fe033c8898203209d03fe340849b119a037c06a91131e8200c426f8b9b034d035621e85430aaa0a1419b83e10521033e21e85430aaa0a1405fc33724dd02d601a80a9087a02e424d8112815302a40b880fe8153080c1fd843d02cd00d6010803501621a04054905d09f60b4c05a904b017e416c30190cf063624a489690fb115e447c10286b1092608d45ae40bf85a6307440a87ff10c220d410b90d6816b0b4c05886810aa2416c60e87ff10c2435c18f814d040902a60588e351c720fec39d904b01523cf4033876305e2033c0f7905b027a13cc08440a98e76182c05886810dda18a412d80b505320e6437282e10d9500d601a80a9017d03060b08134817f02fc82f905d09f60b4c18d8869115e137435886fb0dfe433205fc79f041a413c1878f408153182c33f80350e1205bc31480a90dc21f0c33b895104be06543258649058a38a40be84890d9e035406040a9806a1c240b786292096417c305867f20b610244a8825f058a38a42728bd903a613bc05486cf017e06ea0b7d04b0c1619fc79e80671a2e000441c8869019e416c37087c3219e0b1436786cb09de1d2445184d916ea100c26f8ee1027a08940be40cf9e7a019c000882d1c3d02fe197917c806b0fec01a905d05a60c6c86780f30032033a01ac20d20ca062c106837d1fb63d04033816f0926118c2a18d17017e433c01a886482df08347a0806706fa3f6c68b80bf219e42fc01ad00f006a0f4c7724113a22213bc29682c50bc2433a05cc5430aaa07c437a40b585a2433c27e912d0f5a43ec59d88bb042a136405c84dc806f126c0a9403589de0b143af87832192452405e803507ce00e401b81d10236044c05a4035858a019c3af8783017a054c3bb81d103021c4c01a4167a0a2042c8254161895619dc0ca84c30a7a12e404992fd03b504d6231931f00ad03fe0859064819f345c79e40c783be4192057d0470c76410204bc3b51e7902066e992bf09560b6a032c0691efd008604b8277014a00947b780211d5e09dc05780971f2201945a981e509fa09fc8c9823f1f2e0c7c2a98e5703464974430817b1f2a42dc0408c0d1f2502be04b8277055a3e3405280251ede0194067882f1f25025e307830500ca09dc13f8097018e02bc0528025004208fc0b0831f0816092c82e81671fad025e07f806504ee031c09a809682cf140c2698d52812f029401080252362152405583c7019e3b0404b87c31fb5025e205844709f6088c4518fc3106a019c87b8f2109ba150c04b40cf84fe08fc18f80a500420f1c06787c31dca067458640ff80ca09dc06380a5004a008407f8ec10706019c71e8f2081ff029401080ff00ce20bc71e8f3e81ff000407f8839227a)) (q (ReplayFast.packedGroup 6 0x26415c8041215218ec04a4149825e43d4305807b04ce180c025808d025e04c41d5814881330ae404c90a282630ae427d927308ce0e6c6a581f50ffe200c85b90fb072a0e441f784dd002a1134781408d809618343058603011a04bc02081312132060c84e41318c1a180c15c84671a96425c40185e11f6104b684f863b212d023603d836d009604b409786030c1a04c43059273011904c60fb8180811b010484c8f01011a4282097c0bf009504b60258007006a1834305804b00f6099c301812d1f623bfc7ae81f508fe06b417c8cba825b34bc09684671ebd04b668b84671f6502be0338f22809704b402580af00f600c4275872b09d2042c26f817502ba1d5c2a1855f050a136c434927f016104b603d804b087a02bc0188273021700c4275872b09d205d40ae85630ead012e057807b0c1a180c30785fb009641cc81f9077021641c486e87db0e3204b400c80151dd608b40ff826102c904b638c84df0c760f8c0fd848d01e9042e307807b04ce183402580f5015e43d481f404b80f6182c307804b0746099c7a68fa101e7019c1c9404b815e01ec30586030c1e17ec0798019002a012c83d9083053a3d32025c4fb0216012c8208edb03223cda025c4fb025e012c0968ef2809713ec025410b89f641e48408f4b0aa601ac432404b82ee04e402540f381e6182c30781312106042c7d0413181e601ec30784fb026217247d141318c7607a2079c0af00f6182c307904120f629ac079412f89f63bb46068835192e04ba084c4ab0ac2118a057c2ef00f7063c305807b000e04c48278041212a183484480af06b642347d58d2f1a2e1e7c02b40af831e01ec003860d0c16180c8489087209a010484980af0211063e03d8007006a01ec0c781310c16180c5fc819b09ca1dea0cdc80f2145063e098807b000e1834305860320ae42740c790991a5e3ecc3cf8d171ebd063e00390570082060e1ad90a0830307d477f4171808200d2098c07b000e00d469b807a817f001c01a407b8c1a183c03d8f9b0c1a183c03d90670bfa066c838806f026208cc18090770c7606fc05f846b207e050c7a341318c1e1834838806f0c1601e430190730bf604cc2aa813120ee05c439580eb09be0c7c5748da31dd606040c18ccd031a0acc00f818f0d36251408741318c1a183c1de81311e8e1194740825f07b9066e306860f20ce139453e80010f3e03d203dc60b0c1e01ec0cd906d1f3208ac00080670f3e3d120cdc3970c16180c30786a920fd01ee30586030c1e06740cd860b0c1e01ec0ce85fd034613ec1b784e50e320c0484141a3833a139426c885f218e46ec301860f0b923e7a0cec60f20d2182c307906d09f617247cc407b8c16183c301807b20da41a427d888f10c242dc14a8f9880f717f42fd807b033741ec171907880f701ec0cd8a2d0c760b8c841419b833641fa03dc07b00f2067420584091dde41fc7f2888309f600c47a584df08d622620cec0710aaa01ec099803101d61cac26f831f101a368c666886110be060415990b7218e1a6c0c7821b128a3e7c03c88a504f63f9c0248ef083370cec8404199a4f215946cf833705222f741c39226831b3f840c6812b1fc506360cc8fd11fc206341fd802883330bbc0c6cfe1025606647f4818d1fbe3f8c31d855302860c5c7914199831a3f84095814302cd06367e88fe1009e04ac7f1818ba42600a20bec04519e505ee83783c302f502fe2a980be82f71f0c84040bf8572139466680bf063e2bf47a3417989be05c6018907682df3e840338f4c82273d140338f9881eb3d1c0338f9a81c303847be80671e5503860348288813f3cbc68b8f8080ef19dc6e992bf0b26027c2b84055800220e433b8571045e100c0f783eb15961652022d12d21f60c2a003c143000e04ac12c823d0476011400380ff04b208f402a81ef030e071c31882bf019d015612c8055000e038449482d301ea044c11d826f03aa1f943b7817900ee05267b480671f7901de03b838d1ebd044e49482d321223d5c8448ef905523eaa07fc25901ea08f411d86f7082e0a6c15f8514808b011403ec27903b9015e1068f5680ab1c24003404388ee0634100403b8c760662003c3610076001c01183c5028609640aa8f651e0a0bbc0b3908d214e139403e804d262208ec11e826f06660d0c85186070c020114045821d0cfa172c0e3403b800e0f1401d8607231a050c0af82df0085011615f8221038d00ee0a1803b04b208f411d831f04de4384022403b828600ec00381550efe006c0a4800103be21a484892d9215100ee0038023039e015c02a8017248e16b4135889100750156003802304b205543bf801b047609bc3da81df1d5a015477c40578286001c01182590efe006c11e823b02920c7c137876d0f6a3b2476180f11d4500ee1608d1505461662003c143000e015c01d825901fe08ec11e881f213103fe33f860505861dfa01dc057000e3d6c01d80671f5d00ee003805705de421484b80ff1dfa05bc3af817b082607f43c180e3007503fe12c80130225015e177816705de001c02b83731ec218ec0b840579ea201ac0be400785de059c177805700860d043bf82d3000e004c90980fe80af0d04169817d008b04f43bf80072425010e12c86771aa2010c02285df099215c402b416784b2059c01841899a2604d609a80ce81c30384009823b047a) (ReplayFast.packedGroup 6 0xd2009c097047a0c7c009863b006a0084005802b01ae3d2404e906905720abc0d4880303de07fc41582cb20f1035e5ee823d063e025c0108081006a019c13a4013806a08f418f8bdd0042035c009808120fa01bc13a40138016004c11d40d7801608ec1378bdd0f3e004407540cb84764c440a040bf8706002a050c6b70015025e04b81348137002c1218ae920f1025e04b820b06260c3418c809b248e001c06d815f04b206bc08a8bdd09de020405090690c7641ba050c4e509b2090c87b81a71e91026e04b8313248e082c1868319014e001c06d800b02be09640878115047608f417284ef04de00f4249846108ca238c7a281531f31025e12c82bf038d02460038081019601bc03392a4811b41dc31d9070810306f47ce404584fe472c150804480ab499c92840498016048405f401f802e2e8c12b810c802b102c06b8af4802709bc008c2b917a1002e008808d002218ec02a80fd0026002c7d1806f003e41bc00a802320ee01247f481b30136333a024c00b01fa0154008863b0026008c28f9076803f015419e8035001603f4008863b1f46004c03782b9004641dc18880808023004c07e8055067a00d4024801101223d247ce802320e243d40368afd063e06a40f780bb05720abc401882b1d024c440a0801f21f613f491682c709ca41a200fcfe32552007c0d9812500c241a42018b568123012407e801300aa0cf47ce838b0069004602480fd0026015419e8f9d006a0044031c38b1e91017611e8097047d01260858013000e017405d9311006a0154005809100c6028416282d100923a0411f80e906660932024c0a105a60b44162800b00260154003803500ba02ec988809100c609bc0a080e915fa097c008812d21463ff4963801f024a012408a8197029e141c083412d83ee44143ad40e980ce3d8c0bf8f271a5e007c06d83d3024a44b408a824701d10286005801300aa001c01a805d01764c44048806700c625441a28f6280c7018c0a0822701331ba40ca40918026001c02e80bb2622015400580911f6e0264031c063047d0266009800701223edc0058fbb00ba02ec988805504de050415382271f720654169831b21c21b5445783a88123001c009805500463ebc02e80bb262200d400581f7068a34bc6918091058a0b4c896889505263ee400f80db07a6182c7d38409183609942778141024a045202ec013000e01540118035001604cc085837b00da2bf412f8e810bd600447d783ad06aa0284232848d00fa3e9c0968fb680ab004c097805d000e00d475b809900ce015204cc013025e017400380351d562bf404e825f063e3bd40d491a703de07dc40180991e0501560ef8d311e0a3c0c9098055103104be046805c817701ec01740818176420202ec0fd0026002c02e8eec808b008413f860f0296131a009c79f002603f40228ea502563bac75880f300ce4c8c77440138016020402280fd02560db4009906701ea4c8a009c013006a0db4097813100ce2fe47cc41319e8a1aa47a5412f802603ba07ed3070041004e00980fc81d73e8c1c58f4e8183001c6a7803480af001c0754045800e00d41d5800b008a020402b836d02561c24060812f00ce4a74000933d212104be7d8820d1f79030668b8fb1072a3ef2041c45f0c8619a2040c081054e020c11f835300c502060408083044e0302041c281049a097403e823c80af020c3cf80450e1204ac1b680571ea104a60db845e8217001c077d0f50069011609583c701de011477f820d24263c22022c0070f3e04ac01a8d2f008a3aa468b8eb4808b001c01a879f1a5e3594022876f1d66019c75340ef800e03bc0958eb5006a33cc5fc80451d6503be003803521ea001c0338083025600d433b8e071d4e05f475440eb875600d2041c00717f200d2031d2bf06fe0934113806280ef4afc03b837f01a9018e0ca86e701a9017631d8ef28017002c027c3c7009d002e02e800b04b2050c8f3801b02cd0176005805d239e020a02ec00b06620174127872480bb0cc42f8400b82e2002c029c3c3009f01ec8c6400b8152018c00586830299002e01080ef0046462c03d86810e5600c4075918d066a0934563800b1d0221ac247804f025213b2005c72b0d022b1c03d918d001603ac19a82c3255600c40238a7f262e08d426780530cda1c542db8d4280a71d04194819f0232014c02e40ef85220cdc20686810e5600c40858717008e196498b406380423bb40548eef1d620fd40318ee900962332031c06f06223baa027c00b001a08642898063009e2a6c49188f701de244204cc82b059502360468041808202fa04ac13909f6112a046c09501320232096d10d1a5d035606a874b257d02660038035057218ec04c814500de01c403583591d7a3efc7c48f1f0cee4c444a88e8102820b4c113822f1f8102660038d690069023604680950c7610f400390590572026469880bb025902660378fb4812b18ec04a806f00d63eb404c82d3000e24a44a88241132a3d0a04cc63b0786484c7e040958c7610f400381df0ebe434404a9051057234c46cd838f2182032c84981ef1df6090418f84c323ea354457e842f069d02563af90d10c76001c1fd9065057234c46cd838f215207bc786842d098502361e2818b017d01ee301860b00f6012c046812f008204c40a48099012a07dc69881a100de18ec7e040958262))) (q (q (ReplayFast.packedGroup 6 0x41a200fc00b0026006407e80492082050c7a482591f3a02f40088fe30ec61e1411e831f012204fc08e401d84b2039a00cc0fd0092007400c803500a204ac07a803702250076053803480334c8c00c8049207a096411e831f016e1c248364019809200440058fd1014e00740c64013809200440da802100263f8c00c90f4803b0e0c7ef4019836a008402480111ee21e7c0574013836a0084024801902561e7c87a80f5002605640894019a1ea0ae40da80210092002c0158f9d00da019c0268f4926223a0457e809d02820c7c83481a904fa07bc04c90788027002c0958049036a00843cf80f5071a200c070801103320f1c075800b0816012462a92130e02354c0b740118026010400980fd00320074008820f003e01348348f9d00da02a404d401f81fa00640088b430486404a009c0fd0032004c31d801f101e41ba00fc0190c760074008800701762d0c038803d09ca4142009c01f0026006400e8011009a41a483e80c70101007e00c801d0022013400f908f01ca3e9a00fc007006a004400e804d0016139400f806d03c64bec7dd401f800e0112009c021002609a406c801d0032007c39882c1030e009432484cb008e00b43504015802a05140054015802a002a00cc053005e001c00c848d003a004401a81230079011601e8034805f00bc00c848d08ca0074022804f003a0044026863b2039013e034800b02d61d7c3c58087017a0202022cf490c763d3a01cd0810c7641e2017c0210036004c13481cd06a209fc4be4019805e00c401788b10042007400883e30032000c1ed90df006a011401c808d01f6107409b81c30e5e167201cc01d002200bc45880bb07b600e40108035008a02043b788030806092c1d0907c808b00e401e402f80a600bc26f801d0022031405d8021008a410400e828720f9011626f801d00222d0c05d402f80f600ba01cc01d0022002c015809d024500be1e18007003a0044017800b0d16193c1208035172e097c1bd40258042004c134864e803b00741628025006a01149568054803b002c01c801d0006028c3cf8025006a04ac008804503c600f4032838d013e05447098f16808b0094008804f0f3e011407080ee80731e7c0128035002203e401c90f4807b02b4005403980f2019200ec025001600ac3cf812b0022047c01c823f00ba08640938319063a065400e847f1d2e129406481b6807300e4129811f001600ac3cf80250256013c008804500b2129402f8461007a043c08c82290a6a09b40b0843907b6007202fc00b0056079a02cc23508be118c32180d28073047c012800b00561e7c11d80d700390096005802b009e00440f0815f04b208ec11e8281007200946ac82e4804b043c08c80251ae900e612c800b005619840e3830d00fa48e2012c3150309004e0128b9501b2022c16e8012806f139405040138c1e036410481ea8023004c1af80370026004402f803900b204ac12081b90faa42c43ec825f078e35840318d1724263eca031c12b078e484c7af40598026004412080370072015416280630016017c0dc87d9071a01643ea90b103aa09bc11f833310f642dc988800b04be01ec041807509260fac20182971a2e3d5202cc01300be00e40088241006e06e43ea90b100aa0b141e380631ac2484c7d5403980220904005803700be06e43ec878f0faa1e1412f8013087a025c010812b00b201dc7a7863d20ee019c05e8b91010a213c1c68039096e161423740598026025c00882410016008401b825f00be06e43ec812b0f1e02fc1c6805908ca11fc0498f991e8a019c044405980160044120803700be06e43ec80130056025c010825f0faa04ac05f838d25d204240479311016208fc199824d024e42dc06d845f08c2124c0ad870507de0fac277840302220a5c02c906a817f3e6c68b8f468163025c01080130022090401b825f00be06e43ec812b0162024c08b806281630a0400882352622004c0848241001600dc02f81b90faa1e1412f802b04a6034404b8021016208b41db8296816325b437e815712dd024e0058093071a3e6c05e8f4681273e6405e8f44811f024c094405f8022097c00580370026025c01081ff03ea07bc005802b0256042402f8f9f20e63d2c05880f3011d02c603380be80bf19dc26191e302c214f402f407780220904005803703721f5485887d9002604ac04b80211f6a3e8c1c681d71f5a0b14031c0db1d2e11fc93d80a3094a157400181b71ca60f6c13682a480ab0ecc00540138022004c005803703ea090464d87d5216201540ea4037812e00d2009c097006a025c01080110482036c009825f0102018c961863b00ee08fc19990c100160acc01b83cb210101de005825f1e9e02f4988824104de050411a807703722c040f78099210101de03387d50fb21e443c781ca80c7025c01080130102004412f8062806f03546e9807702aa1f82009c00b012e008400882410026097c7a480b100ce236c1e5846520f219dc98b4013812e008400883f500160904054825f052209bc9618013079641ca009d2c30ede1f645808f9f006e3d2a008c0cb012e004c008823b01ae002c015879f025600d411e831f004203a415c82af21ea06a440180f5071a023a074c23d063e19dc30186e90c6607bc0d440118476025c01a826f0022002a06bc47f11723a5a009c097047609bc009800b0022) (ReplayFast.packedGroup 5 0xce081802a803700ac168801b03b2075c00c81ef005613f416880790012001489687ad07da2cec10880f7080602cc08d803300c23aca00dd0b1003501c60d5802a80db002400282370041017602e802a801b0034909907480c7018c0154067818200aa02bc12b0049014603c80090256016c012402b815600ac0038050805700ac003c007003d00ae055805701b601e480980672616050c0154067836a03e402b80db0175015e06e813300ae019c00480a51fc6001c01691f280af015c0048005014a007c00381891fc9015e004801d014a015c7b84067800a028c03c80671fbe001c0168fd280d3184c006876080cf01e48d58021000a3f1c032cba304b21a3a028c0510029016e0148611087a06d47cc805901720a32025c04b091a06c41e1868b0f51013e774805b1d49013611e831f09ca013c232804c809f193c230871f0a86013a026c4e50099002e00580b480c7002c1a4405f801608e202ec00b03f10166005813a80ab002c0e0405380160d1a028c00b1ad5013e0058ac2809b002c8f0404980161f7a023c00b07ed011600588ac8083002c86a403d801619d201cc00b00fd00c600583a6804b0094039802d042500be00a80670021009600587711e92019c00a401f801600ba00ec00b0325006e0059134802b00747d1803109be006c7cc801504863e7200ec01b1f3200547ce8025078a007c00e4025802a3e7400d8f99004a002c7cd80151f3a154c0f98fa10072137c33f800b0aa605cc86a4039801600540668f9c806f050c01a402d80162f7a00dc00b002a3e740298fa30aa60f0c177803503163e6c90981f31f41005600a800b005a006c017cbdf006900b601687091f4100b6005812b03d23e6a015c0e10021005600a8f98804b3c4c96180f0803f002c2a98143062e3c4a00cc00b0bf10056272800b0c99004e28182d5020100463b8800b81fa00641fa801f0032005400980490022002c7f090670786037c71f8f4720ea01ac082401f802a004c31d8049003e05e4121401f87ea006600a8013087a012407e808d078a006400ec18b0069006607e800b002618ec00880491fd210f4040806f0ebe1e0c88b87a304b200643cb906e8033012407e80130c76050c7a7825902be10f400a808d00160f240b6816900710056009801501fa004c31d80490022006428f8fe88033004c21e8049002200642068143050a2d4c06f8fde8033004c024801100323f7c7a284fd00d6112a00cc3c3002601240088e3f003202547f340198a3e004e0248013003203f482081431e9200740338f9c803b002c009801901fa0124820825900223f8c3b1875f0f0a1e8400f801d0f2e)) (q (ReplayFast.packedGroup 4 0x14055800900ce004c0069339210601ec0958143004a04f40054013800a02ac00480672672006c82240058056001427f82d50032011c0098049008a1b5418f82b309be1a8411e864507c50066055800900ce01e4028903d00ce02ac01582d509fe01e400280470026017c00c80490082011436a8681056643dc26f86a1039a137432286ff07c641ba00dc02900ad006601584ff008a137c02a401380a600aa006c07b25550026033801300f200ac0028009036a0084833804b01f23d1c012806b001a13fc022837502f1003600981b50042019c006400980ce004c0048005014a1dfc81f4013802600cc02e801a802701740108271005613f400c8045225a1eb403c80690026303477c82d500c6038c07b4013805613f400c90fb09ba010486587ad002601e4848803905aa45ba01cc01300f2408c010800500c900ce0388025007200aa009c70d002600d4002802b01da062406e401380ce01b430b80790086004c0bd90828027010c033806d006600ac01f8a71245a137c6498ef30556100c0094043807e019c015803300da03b40028073004a0bdc021810901b901ce015806709fa01b41758014807f00240028033007e019c036802b20ee03e402580251e8e154c0358147001901860898010806700cc002818900da019c03c802d2079) (q (ReplayFast.packedGroup 3 0x607e801f04b2029c00080ff009a0012000c01f036a000483383c700620912002c005005e3d3a002c143005a411a000c009006a096401a8015006e0014095802500de0004434884d105a4c4c0058bdd001a11ac01d91e506ae4202006d2d91e9d002e012806f1e5600f41fa8c48800b00140058025018600bc752400b887a008c272804e801304ac306802500123f7c0068f4500d6008c774800b0aaa0a348098291066e058c7cc400b804e002a006c00500123f7c0138025078a003c00b805b006900260128023002a01bc77483c5020a1d848364005800a019c03c80ab0012014481e814300c1002e02c8014800b) (ReplayFast.packedGroup 1 0xe00440028001014a38f48e580210006048c5d180ce800b0054000801d0049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32146 : (runProg 6 (evenMask 217) (s32146,get4 s32146 0) p32146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h41 h50 h51 h57 h69 h71 h74 h85 h89 h105 h114 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s32146 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3559,Z7376,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1008,Z4970,Z1008,Z1008⟩,⟨Z1817,Z5483,Z1817,Z1817⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z6298,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z263,Z3764,Z7622,Z263⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5067,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1957,Z5632,Z1957,Z1957⟩,⟨(R u122 (R u113 Z2924 113) 122),Z6596,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z544,Z4152,Z544,Z544⟩,⟨(R u32 Z1425 32),Z5194,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2208,Z5752,Z2208,Z2208⟩,⟨Z3125,Z6854,Z3125,Z3125⟩⟩,⟨⟨Z724,Z4859,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5344,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z5980,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,(R Z7073 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7445,(R u65 Z117 65)⟩,⟨Z1030,Z4993,Z1030,Z1030⟩,⟨Z1848,Z5535,Z1848,Z1848⟩,⟨(R (R Z2649 u50 50) u51 51),Z6346,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z298 u69 69),Z3829,Z7796,(R Z298 u69 69)⟩,⟨(R u96 Z1242 96),Z5105,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1998 u55 55),Z5667,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z6712,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R u10 Z569 10),Z4444,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u25 Z1472 25),Z5240,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2249 48),Z5788,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3179 u54 54) u58 58),Z6918,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R Z775 u71 71),Z4909,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u32 Z1642 32),Z5371,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z6062,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3412,(R Z7105 u71 71),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z174,Z3658,Z7493,Z174⟩,⟨Z1095,Z5022,Z1095,Z1095⟩,⟨Z1874,Z5574,Z1874,Z1874⟩,⟨(R u118 Z2775 118),Z6400,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z359,Z3868,Z359,Z359⟩,⟨(R u122 Z1351 122),Z5131,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2050 48),Z5706,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3038,Z6765,Z3038,Z3038⟩⟩,⟨⟨Z634,Z4745,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5270,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z5846,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3251 119),Z6957,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z921,Z4927,Z921,Z921⟩,⟨(R u96 Z1658 96),Z5395,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R Z6120 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3446,(R Z7172 u71 71),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z191,Z3699,Z7555,Z191⟩,⟨Z1133,Z5046,Z1133,Z1133⟩,⟨(R (R Z1922 u69 69) u117 117),Z5608,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u119 Z2832 119),Z6538,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u10 Z472 10),Z3884,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1396,Z5158,Z1396,Z1396⟩,⟨(R u41 (R u10 Z2140 10) 41),Z5732,(R u41 (R u10 Z2140 10) 41),(R u41 (R u10 Z2140 10) 41)⟩,⟨(R u122 Z3080 122),Z6798,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R Z666 u69 69),Z4774,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1561 96),Z5318,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,Z5871,Z2336,Z2336⟩,⟨Z3318,Z7008,Z3318,Z3318⟩⟩,⟨⟨Z971,Z4944,Z971,Z971⟩,⟨(R Z1762 u114 114),Z5417,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2475 112),Z6242,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3501,Z7323,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z7402,(R u65 Z25 65)⟩,⟨Z1016,Z4974,Z1016,Z1016⟩,⟨Z1821,Z5493,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6314,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u2 2),Z3771,Z7739,(R Z270 u2 2)⟩,⟨(R u32 Z1209 32),Z5071,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1966 118),Z5638,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u122 Z2976 122),Z6621,(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨Z550,Z4168,Z550,Z550⟩,⟨(R u32 Z1432 32),Z5202,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2233,Z5768,Z2233,Z2233⟩,⟨Z3132,Z6872,Z3132,Z3132⟩⟩,⟨⟨Z740,Z4882,Z740,Z740⟩,⟨(R u96 Z1607 96),Z5353,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z5998,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3359,(R Z7081 u71 71),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z7453,(R u65 Z130 65)⟩,⟨Z1036,Z5000,Z1036,Z1036⟩,⟨Z1856,Z5544,Z1856,Z1856⟩,⟨Z2664,Z6352,Z2664,Z2664⟩⟩,⟨⟨Z309,Z3852,Z7842,Z309⟩,⟨(R u25 Z1255 25),Z5116,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u119 Z2015 119),Z5680,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3009,Z6722,Z3009,Z3009⟩⟩,⟨⟨Z611,Z4604,Z611,Z611⟩,⟨Z1482,Z5251,Z1482,Z1482⟩,⟨(R u48 Z2259 48),Z5816,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3184 u54 54) u58 58),Z6932,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4913,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5375,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z6070,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,(R Z7131 u71 71),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z178,Z3666,Z7522,Z178⟩,⟨(R (R Z1119 u21 21) u54 54),Z5028,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1881,Z5583,Z1881,Z1881⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6414,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z377,Z3872,Z377,Z377⟩,⟨(R u25 Z1364 25),Z5137,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R u112 Z2067 112),Z5713,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3046,Z6778,Z3046,Z3046⟩⟩,⟨⟨(R Z643 u9 9),Z4749,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1532 32),Z5287,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2303,Z5856,Z2303,Z2303⟩,⟨(R u119 Z3255 119),Z6963,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4931,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1712,Z5402,Z1712,Z1712⟩,⟨(R u48 Z2456 48),(R Z6136 u71 71),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3460,Z7298,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3706,Z7589,(R u1 Z199 1)⟩,⟨(R u118 Z1139 118),Z5050,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1929,Z5612,Z1929,Z1929⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6561,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3984,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1406,Z5167,Z1406,Z1406⟩,⟨(R u122 Z2176 122),Z5738,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3093 122),Z6808,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z671,Z4779,Z671,Z671⟩,⟨(R u32 Z1575 32),Z5328,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u105 105),Z5946,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3322,Z7025,Z3322,Z3322⟩⟩,⟨⟨(R Z985 u81 81),Z4952,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5433,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2479 112),Z6260,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3510,Z7331,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3594,Z7410,(R u65 Z62 65)⟩,⟨Z1021,Z4982,Z1021,Z1021⟩,⟨Z1832,Z5512,Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z6325,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z288,Z3794,Z7757,Z288⟩,⟨(R u32 Z1219 32),Z5083,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1972,Z5646,Z1972,Z1972⟩,⟨(R u122 Z2984 122),Z6625,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z560,Z4232,Z560,Z560⟩,⟨(R u96 Z1446 96),Z5217,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u105 105),Z5775,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3147,(R Z6887 u71 71),Z3147,Z3147⟩⟩,⟨⟨Z747,Z4888,Z747,Z747⟩,⟨(R u32 Z1628 32),Z5359,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),Z6024,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,(R Z7087 u71 71),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z160,Z3644,Z7462,Z160⟩,⟨Z1040,Z5007,Z1040,Z1040⟩,⟨Z1865,Z5559,Z1865,Z1865⟩,⟨(R Z2675 u114 114),Z6366,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z316,Z3858,Z316,Z316⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5120,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2032 48),Z5693,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6735 u71 71),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4733,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1501 85),Z5258,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),Z5831,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 (R u118 Z3202 118) 122),Z6938,(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4918,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5381,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z6094,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3432,(R Z7139 u71 71),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z183,Z3672,Z7530,Z183⟩,⟨(R u85 Z1124 85),Z5034,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1891,Z5590,Z1891,Z1891⟩,⟨(R u119 Z2818 119),Z6426,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R Z400 u71 71),Z3876,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u25 Z1374 25),Z5143,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u112 Z2074 112),Z5718,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3050,Z6784,Z3050,Z3050⟩⟩,⟨⟨Z648,Z4757,Z648,Z648⟩,⟨(R u96 Z1546 96),Z5298,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2309,Z5863,Z2309,Z2309⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6992,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z941,Z4935,Z941,Z941⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5408,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2464 48),(R Z6146 u71 71),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3467,Z7307,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3735,Z7597,(R u1 Z212 1)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5058,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1946,Z5618,Z1946,Z1946⟩,⟨(R (R Z2864 u54 54) u55 55),Z6566,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,⟨(R Z1410 u89 89),Z5177,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u41 Z2191 41),Z5744,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3108,Z6816,Z3108,Z3108⟩⟩,⟨⟨Z680,Z4821,Z680,Z680⟩,⟨(R u32 Z1579 32),Z5333,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2347 u105 105),(R Z5960 u71 71),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3326,(R Z7055 u71 71),Z3326,Z3326⟩⟩,⟨⟨Z990,Z4958,Z990,Z990⟩,⟨Z1796,Z5437,Z1796,Z1796⟩,⟨(R u112 Z2483 112),Z6285,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3531,Z7360,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3616,Z7417,(R u65 Z68 65)⟩,⟨Z1025,Z4986,Z1025,Z1025⟩,⟨Z1844,Z5520,Z1844,Z1844⟩,⟨Z2645,Z6341,Z2645,Z2645⟩⟩,⟨⟨(R Z294 u69 69),Z3803,Z7774,(R Z294 u69 69)⟩,⟨(R u96 Z1235 96),Z5097,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1988,Z5658,Z1988,Z1988⟩,⟨(R u122 (R Z2993 u114 114) 122),Z6666,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z564,Z4336,Z564,Z564⟩,⟨(R u96 Z1456 96),Z5235,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z5782,Z2242,Z2242⟩,⟨(R Z3155 u117 117),(R Z6893 u71 71),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z771 u71 71),Z4905,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u32 Z1634 32),Z5365,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2389 112),Z6042,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,(R Z7097 u71 71),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3651,Z7478,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5015,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1869,Z5567,Z1869,Z1869⟩,⟨(R Z2680 u114 114),Z6371,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z323 u3 3),Z3862,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5126,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R u48 Z2044 48),Z5700,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3030,(R Z6742 u71 71),Z3030,Z3030⟩⟩,⟨⟨Z627,Z4738,Z627,Z627⟩,⟨(R Z1515 u89 89),Z5264,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2280 112),Z5838,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3236 u55 55),Z6949,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4922,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5385,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z6110 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3437,(R Z7150 u71 71),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z187,Z3680,Z7538,Z187⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5040,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R Z1897 u33 33),Z5598,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u119 Z2822 119),Z6448,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z405,Z3880,Z405,Z405⟩,⟨Z1380,Z5147,Z1380,Z1380⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z5728,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨(R Z3074 u58 58),Z6792,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z656,Z4768,Z656,Z656⟩,⟨(R u96 Z1556 96),Z5306,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,Z5867,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7000,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4939,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1756,Z5413,Z1756,Z1756⟩,⟨(R u48 Z2471 48),(R Z6168 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,Z7314,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z256,Z3760,Z7606,Z256⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5063,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u118 Z1953 118),Z5624,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6577,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4116,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5185,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u41 Z2202 41),Z5748,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3115,Z6846,Z3115,Z3115⟩⟩,⟨⟨(R Z719 u74 74),Z4843,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1599 96),Z5338,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z5974,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R Z7067 u71 71),Z3333,Z3333⟩⟩,⟨⟨Z996,Z4966,Z996,Z996⟩,⟨Z1812,Z5459,Z1812,Z1812⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6290,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3540,Z7368,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3560,Z7387,(R u65 Z19 65)⟩,⟨Z1010,Z4971,Z1010,Z1010⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6300,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z267,Z3765,Z7632,Z267⟩,⟨(R u119 Z1192 119),Z5068,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u118 Z1958 118),Z5633,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2930 113),Z6598,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z545,Z4156,Z545,Z545⟩,⟨(R u32 Z1426 32),Z5196,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,Z5760,Z2209,Z2209⟩,⟨(R Z3126 u57 57),Z6857,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z735,Z4861,Z735,Z735⟩,⟨(R u96 Z1604 96),Z5345,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z5990,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3351,(R Z7074 u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7447,(R u65 Z118 65)⟩,⟨Z1031,Z4994,Z1031,Z1031⟩,⟨Z1850,Z5537,Z1850,Z1850⟩,⟨(R (R Z2650 u50 50) u51 51),Z6348,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z302,Z3830,Z7806,Z302⟩,⟨(R u96 Z1244 96),Z5108,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1999,Z5668,Z1999,Z1999⟩,⟨Z2999,Z6715,Z2999,Z2999⟩⟩,⟨⟨Z590,Z4492,Z590,Z590⟩,⟨(R u25 Z1473 25),Z5241,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2253 48),Z5791,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3180 u54 54) u58 58),Z6919,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z777,Z4910,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5372,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z6064,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3417,(R Z7106 u71 71),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z175,Z3661,Z7495,Z175⟩,⟨Z1107,Z5023,Z1107,Z1107⟩,⟨Z1875,Z5576,Z1875,Z1875⟩,⟨(R u118 Z2776 118),Z6409,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z365,Z3869,Z365,Z365⟩,⟨(R (R Z1354 u74 74) u89 89),Z5132,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2058 112),Z5707,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3041,Z6769,Z3041,Z3041⟩⟩,⟨⟨Z638,Z4746,Z638,Z638⟩,⟨(R u32 Z1523 32),Z5272,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z5849,Z2295,Z2295⟩,⟨(R u119 Z3252 119),Z6958,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z923,Z4928,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5396,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2435 112),(R Z6130 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,Z7293,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z192,Z3701,Z7556,Z192⟩,⟨(R u118 Z1134 118),Z5047,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5609,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u119 Z2833 119),Z6545,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u10 Z475 10),Z3885,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1403,Z5159,Z1403,Z1403⟩,⟨(R u41 (R u10 Z2143 10) 41),Z5733,(R u41 (R u10 Z2143 10) 41),(R u41 (R u10 Z2143 10) 41)⟩,⟨(R u122 Z3081 122),Z6800,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R Z668 u69 69),Z4776,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1572,Z5319,Z1572,Z1572⟩,⟨Z2337,Z5872,Z2337,Z2337⟩,⟨Z3319,Z7010,Z3319,Z3319⟩⟩,⟨⟨Z972,Z4945,Z972,Z972⟩,⟨(R Z1763 u114 114),Z5418,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2476 112),Z6244,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3503,Z7324,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7403,(R u65 Z27 65)⟩,⟨Z1017,Z4978,Z1017,Z1017⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6316,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z284,Z3773,Z7742,Z284⟩,⟨(R u32 Z1212 32),Z5072,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1967 118),Z5641,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u122 Z2978 122),Z6622,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z551,Z4172,Z551,Z551⟩,⟨(R u96 Z1440 96),Z5203,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z5769,Z2235,Z2235⟩,⟨Z3138,Z6873,Z3138,Z3138⟩⟩,⟨⟨Z741,Z4883,Z741,Z741⟩,⟨(R u96 Z1608 96),Z5354,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6005,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3372,(R Z7082 u71 71),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7455,Z141⟩,⟨Z1037,Z5001,Z1037,Z1037⟩,⟨Z1858,Z5547,Z1858,Z1858⟩,⟨Z2671,Z6361,Z2671,Z2671⟩⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5117,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u119 Z2017 119),Z5681,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨(R Z612 u74 74),Z4668,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u25 Z1485 25),Z5252,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2260 48),Z5817,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u122 (R u118 Z3189 118) 122),Z6933,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4914,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5376,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z6071,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,(R Z7135 u71 71),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z180,Z3668,Z7523,Z180⟩,⟨(R (R Z1120 u21 21) u54 54),Z5029,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z1885,Z5585,Z1885,Z1885⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6416,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z378,Z3873,Z378,Z378⟩,⟨Z1369,Z5138,Z1369,Z1369⟩,⟨(R u112 Z2070 112),Z5714,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3047,Z6779,Z3047,Z3047⟩⟩,⟨⟨(R Z644 u9 9),Z4750,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1533 32),Z5292,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2305,Z5857,Z2305,Z2305⟩,⟨Z3260,Z6965,Z3260,Z3260⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4932,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1723,Z5404,Z1723,Z1723⟩,⟨(R u48 Z2458 48),(R Z6137 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3462,Z7299,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3716,Z7591,(R u1 Z201 1)⟩,⟨(R u118 Z1140 118),Z5053,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6562,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4016,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R Z1407 u89 89),Z5172,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u122 Z2179 122),Z5741,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3103,Z6809,Z3103,Z3103⟩⟩,⟨⟨(R u10 Z676 10),Z4781,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1576 32),Z5330,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u105 105),Z5951,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3323,Z7036,Z3323,Z3323⟩⟩,⟨⟨(R Z986 u81 81),Z4953,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5434,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6262,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3512,Z7353,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3613,Z7413,(R u65 Z64 65)⟩,⟨Z1022,Z4983,Z1022,Z1022⟩,⟨Z1834,Z5513,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6326,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z3799,Z7758,Z289⟩,⟨(R u32 Z1221 32),Z5089,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z5649,Z1977,Z1977⟩,⟨(R u122 Z2985 122),Z6626,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z561,Z4236,Z561,Z561⟩,⟨(R u96 Z1450 96),Z5228,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u105 105),Z5776,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3150,(R Z6888 u71 71),Z3150,Z3150⟩⟩,⟨⟨Z748,Z4900,Z748,Z748⟩,⟨(R u32 Z1629 32),Z5360,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6026,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,(R Z7089 u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3645,Z7466,Z161⟩,⟨Z1041,Z5012,Z1041,Z1041⟩,⟨Z1866,Z5561,Z1866,Z1866⟩,⟨(R Z2676 u114 114),Z6368,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z320,Z3859,Z320,Z320⟩,⟨Z1307,Z5121,Z1307,Z1307⟩,⟨(R u48 Z2035 48),Z5694,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3026,(R Z6738 u71 71),Z3026,Z3026⟩⟩,⟨⟨Z618,Z4734,Z618,Z618⟩,⟨(R u85 Z1506 85),Z5259,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2274 112),Z5834,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,Z6944,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4919,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5382,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z6098,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,(R Z7143 u71 71),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z184,Z3675,Z7531,Z184⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5035,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R Z1893 u33 33),Z5591,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u119 Z2819 119),Z6428,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R Z401 u71 71),Z3877,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u25 Z1375 25),Z5144,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2076 112),Z5720,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3051,Z6785,Z3051,Z3051⟩⟩,⟨⟨Z650,Z4758,Z650,Z650⟩,⟨(R u96 Z1547 96),Z5303,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u41 Z2312 41),Z5864,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6993,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4936,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1749,Z5409,Z1749,Z1749⟩,⟨(R u48 Z2467 48),(R Z6148 u71 71),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3488,Z7310,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3756,Z7599,Z247⟩,⟨(R (R Z1172 u21 21) u55 55),Z5059,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1948 u54 54),Z5619,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2865 u55 55),Z6569,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,⟨Z1411,Z5178,Z1411,Z1411⟩,⟨(R u41 Z2193 41),Z5745,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3109,Z6817,Z3109,Z3109⟩⟩,⟨⟨Z695,Z4828,Z695,Z695⟩,⟨(R u32 Z1580 32),Z5334,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,Z5966,Z2348,Z2348⟩,⟨Z3327,(R Z7058 u71 71),Z3327,Z3327⟩⟩,⟨⟨Z991,Z4959,Z991,Z991⟩,⟨Z1798,Z5438,Z1798,Z1798⟩,⟨(R u112 Z2484 112),Z6286,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3533,Z7361,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3617,Z7421,(R u65 Z71 65)⟩,⟨Z1027,Z4989,Z1027,Z1027⟩,⟨Z1845,Z5526,Z1845,Z1845⟩,⟨Z2646,Z6342,Z2646,Z2646⟩⟩,⟨⟨(R Z295 u69 69),Z3823,Z7775,(R Z295 u69 69)⟩,⟨(R u96 Z1236 96),Z5100,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1990,Z5660,Z1990,Z1990⟩,⟨(R u122 (R Z2994 u114 114) 122),Z6668,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z565,Z4344,Z565,Z565⟩,⟨(R u96 Z1457 96),Z5236,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z5784,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u117 117),(R Z6895 u71 71),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z772 u71 71),Z4906,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u32 Z1636 32),Z5368,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z6046,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,(R Z7098 u71 71),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3652,Z7488,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5016,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1870,Z5570,Z1870,Z1870⟩,⟨(R u49 Z2698 49),Z6378,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z326 u3 3),Z3863,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u10 Z1321 10),Z5127,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u48 Z2045 48),Z5702,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3031,(R Z6746 u71 71),Z3031,Z3031⟩⟩,⟨⟨Z628,Z4741,Z628,Z628⟩,⟨Z1519,Z5265,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z5841,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3248 119),Z6950,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4923,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5389,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),(R Z6113 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,(R Z7151 u71 71),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z188,Z3684,Z7540,Z188⟩,⟨(R u85 Z1129 85),Z5041,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,Z5599,Z1899,Z1899⟩,⟨(R u119 Z2823 119),Z6533,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1385,Z5148,Z1385,Z1385⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z5729,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨(R Z3075 u58 58),Z6793,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z660,Z4769,Z660,Z660⟩,⟨(R u96 Z1557 96),Z5309,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,Z5868,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7001,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z967,Z4940,Z967,Z967⟩,⟨(R Z1759 u114 114),Z5414,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2472 112),Z6234,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,Z7318,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z257,Z3761,Z7610,Z257⟩,⟨(R u119 Z1181 119),Z5064,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1954,Z5625,Z1954,Z1954⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6578,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z539,Z4124,Z539,Z539⟩,⟨(R u32 Z1419 32),Z5186,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u41 Z2203 41),Z5749,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3119,Z6847,Z3119,Z3119⟩⟩,⟨⟨(R Z720 u74 74),Z4844,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z5339,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z5977,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R Z7068 u71 71),Z3335,Z3335⟩⟩,⟨⟨Z998,Z4967,Z998,Z998⟩,⟨Z1813,Z5466,Z1813,Z1813⟩,⟨(R u113 Z2512 113),Z6292,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3543,Z7369,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7398,(R u65 Z21 65)⟩,⟨Z1014,Z4972,Z1014,Z1014⟩,⟨Z1819,Z5489,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z6310,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z268 u2 2),Z3767,Z7733,(R Z268 u2 2)⟩,⟨(R u32 Z1203 32),Z5069,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1960 118),Z5636,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u122 Z2973 122),Z6600,(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z547,Z4160,Z547,Z547⟩,⟨(R u32 Z1430 32),Z5197,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,Z5766,Z2214,Z2214⟩,⟨(R Z3130 u57 57),Z6861,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z737,Z4876,Z737,Z737⟩,⟨(R u96 Z1605 96),Z5346,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z5994,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3352,(R Z7076 u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7451,(R u65 Z128 65)⟩,⟨Z1034,Z4995,Z1034,Z1034⟩,⟨Z1852,Z5542,Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),Z6349,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z303,Z3831,Z7807,Z303⟩,⟨(R u96 Z1245 96),Z5110,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2006 119),Z5669,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3005,Z6718,Z3005,Z3005⟩⟩,⟨⟨Z599,Z4496,Z599,Z599⟩,⟨(R u25 Z1478 25),Z5242,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u48 Z2254 48),Z5800,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3181 u58 58),Z6922,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4911,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5373,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6066,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3418,(R Z7128 u71 71),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z176,Z3663,Z7499,Z176⟩,⟨(R Z1116 u21 21),Z5024,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1879,Z5579,Z1879,Z1879⟩,⟨(R u118 Z2780 118),Z6410,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z372,Z3870,Z372,Z372⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z5710,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,Z6770,Z3044,Z3044⟩⟩,⟨⟨(R Z639 u9 9),Z4747,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1530 32),Z5278,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u41 Z2301 41),Z5852,(R u41 Z2301 41),(R u41 Z2301 41)⟩,⟨Z3253,Z6961,Z3253,Z3253⟩⟩,⟨⟨Z926,Z4929,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5397,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),(R Z6132 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z193,Z3703,Z7566,Z193⟩,⟨(R u118 Z1137 118),Z5048,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6546,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u10 Z478 10),Z3886,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1404,Z5160,Z1404,Z1404⟩,⟨(R u41 (R u10 Z2145 10) 41),Z5736,(R u41 (R u10 Z2145 10) 41),(R u41 (R u10 Z2145 10) 41)⟩,⟨(R u122 Z3082 122),Z6804,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R Z669 u69 69),Z4777,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1573 32),Z5320,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,Z5879,Z2341,Z2341⟩,⟨Z3320,Z7014,Z3320,Z3320⟩⟩,⟨⟨(R Z983 u81 81),Z4946,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨(R u112 Z2477 112),Z6254,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3505,Z7326,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,Z7405,(R u65 Z32 65)⟩,⟨Z1018,Z4979,Z1018,Z1018⟩,⟨Z1824,Z5505,Z1824,Z1824⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6317,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z286,Z3774,Z7746,Z286⟩,⟨(R u32 Z1215 32),Z5075,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1969 118),Z5642,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u122 Z2979 122),Z6623,(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z557,Z4184,Z557,Z557⟩,⟨(R u96 Z1444 96),Z5211,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2236 u105 105),Z5772,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3143,Z6883,Z3143,Z3143⟩⟩,⟨⟨Z742,Z4884,Z742,Z742⟩,⟨Z1624,Z5356,Z1624,Z1624⟩,⟨(R u112 Z2377 112),Z6006,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3375,(R Z7085 u71 71),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3641,Z7459,Z158⟩,⟨Z1038,Z5004,Z1038,Z1038⟩,⟨Z1860,Z5548,Z1860,Z1860⟩,⟨Z2672,Z6362,Z2672,Z2672⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5118,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u119 Z2020 119),Z5687,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6729,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4720,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1490 u21 21),Z5253,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2261 48),Z5822,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z3190 122),Z6936,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4915,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5377,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z6078,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3428,(R Z7136 u71 71),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z181,Z3670,Z7525,Z181⟩,⟨(R Z1121 u54 54),Z5030,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1886,Z5588,Z1886,Z1886⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6418,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z379,Z3874,Z379,Z379⟩,⟨(R u25 Z1371 25),Z5139,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 Z2071 112),Z5715,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3048,Z6780,Z3048,Z3048⟩⟩,⟨⟨Z645,Z4751,Z645,Z645⟩,⟨(R u32 Z1534 32),Z5293,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u41 Z2307 41),Z5859,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3264,Z6969,Z3264,Z3264⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4933,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5405,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6138 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3463,Z7301,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3719,Z7595,(R u1 Z205 1)⟩,⟨(R u118 Z1141 118),Z5056,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1937,Z5616,Z1937,Z1937⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6564,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,⟨(R Z1408 u89 89),Z5173,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2184 u74 74) u105 105),Z5742,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3105,Z6810,Z3105,Z3105⟩⟩,⟨⟨(R u10 Z677 10),Z4788,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1577 32),Z5331,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2345,Z5954,Z2345,Z2345⟩,⟨Z3324,(R Z7053 u71 71),Z3324,Z3324⟩⟩,⟨⟨(R Z988 u81 81),Z4956,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5435,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6270,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,Z7354,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3614,Z7414,(R u65 Z65 65)⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨Z1840,Z5514,Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z6327,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z3800,Z7768,Z290⟩,⟨(R u96 Z1229 96),Z5091,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1978,Z5652,Z1978,Z1978⟩,⟨(R u122 Z2988 122),Z6627,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z562,Z4280,Z562,Z562⟩,⟨(R u96 Z1451 96),Z5229,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,Z5779,Z2240,Z2240⟩,⟨(R Z3152 u117 117),(R Z6891 u71 71),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z749,Z4903,Z749,Z749⟩,⟨(R u32 Z1632 32),Z5362,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),(R Z6030 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3392,(R Z7093 u71 71),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3647,Z7467,(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z5013,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1867,Z5565,Z1867,Z1867⟩,⟨(R Z2677 u114 114),Z6369,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R Z321 u3 3),Z3860,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u25 Z1312 25),Z5122,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u48 Z2039 48),Z5695,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3028,(R Z6739 u71 71),Z3028,Z3028⟩⟩,⟨⟨Z621,Z4735,Z621,Z621⟩,⟨(R u85 Z1507 85),Z5261,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2275 112),Z5836,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,Z6945,Z3234,Z3234⟩⟩,⟨⟨Z883,Z4920,Z883,Z883⟩,⟨(R u96 Z1652 96),Z5383,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R Z6106 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,(R Z7144 u71 71),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z185,Z3677,Z7533,Z185⟩,⟨(R u85 Z1126 85),Z5036,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1894 u33 33),Z5592,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u119 Z2820 119),Z6442,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R Z403 u71 71),Z3878,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u25 Z1376 25),Z5145,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u41 Z2084 41),Z5725,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3052,Z6787,Z3052,Z3052⟩⟩,⟨⟨Z651,Z4761,Z651,Z651⟩,⟨(R u96 Z1548 96),Z5304,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u41 Z2313 41),Z5865,(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6995,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4937,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1751,Z5410,Z1751,Z1751⟩,⟨(R u48 Z2468 48),(R Z6162 u71 71),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3489,Z7311,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z249,Z3758,Z7603,Z249⟩,⟨(R Z1173 u55 55),Z5060,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1950 u54 54),Z5620,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2866 u54 54),Z6570,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z531,Z4096,Z531,Z531⟩,⟨(R Z1412 u89 89),Z5183,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u41 Z2200 41),Z5746,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3113,Z6840,Z3113,Z3113⟩⟩,⟨⟨Z706,Z4831,Z706,Z706⟩,⟨(R u32 Z1581 32),Z5335,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z5968,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R Z7060 u71 71),Z3328,Z3328⟩⟩,⟨⟨Z992,Z4961,Z992,Z992⟩,⟨Z1800,Z5442,Z1800,Z1800⟩,⟨(R u112 Z2485 112),Z6287,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3534,Z7362,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3618,Z7422,(R Z87 u74 74)⟩,⟨Z1028,Z4990,Z1028,Z1028⟩,⟨Z1846,Z5529,Z1846,Z1846⟩,⟨Z2647,Z6343,Z2647,Z2647⟩⟩,⟨⟨(R Z296 u69 69),Z3827,Z7785,(R Z296 u69 69)⟩,⟨(R u96 Z1238 96),Z5102,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1992,Z5661,Z1992,Z1992⟩,⟨(R u122 (R Z2996 u114 114) 122),Z6672,(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨(R u10 Z567 10),Z4432,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1458 96),Z5237,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z5785,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u117 117),(R Z6899 u71 71),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z773,Z4907,Z773,Z773⟩,⟨(R u32 Z1637 32),Z5369,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2399,Z6048,Z2399,Z2399⟩,⟨Z3397,(R Z7099 u71 71),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z172,Z3654,Z7491,Z172⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5019,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1871,Z5571,Z1871,Z1871⟩,⟨(R (R (R Z2705 u21 21) u54 54) u55 55),Z6380,(R (R (R Z2705 u21 21) u54 54) u55 55),(R (R (R Z2705 u21 21) u54 54) u55 55)⟩⟩,⟨⟨Z354,Z3864,Z354,Z354⟩,⟨(R u10 Z1324 10),Z5128,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u48 Z2047 48),Z5704,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,(R Z6747 u71 71),Z3032,Z3032⟩⟩,⟨⟨Z632,Z4742,Z632,Z632⟩,⟨(R u32 Z1520 32),Z5266,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z5842,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,Z6951,Z3249,Z3249⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4924,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5390,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),(R Z6114 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3443,(R Z7161 u71 71),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z189,Z3688,Z7544,Z189⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5042,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R Z1919 u69 69),Z5601,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u119 Z2830 119),Z6534,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z3882,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z5730,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3077,Z6796,Z3077,Z3077⟩⟩,⟨⟨Z663,Z4771,Z663,Z663⟩,⟨(R u96 Z1558 96),Z5312,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2330,Z5869,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7003,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z968,Z4942,Z968,Z968⟩,⟨Z1760,Z5415,Z1760,Z1760⟩,⟨(R u112 Z2473 112),Z6238,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,Z7319,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z261,Z3762,Z7611,Z261⟩,⟨(R u85 Z1185 85),Z5065,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1955,Z5626,Z1955,Z1955⟩,⟨(R u118 Z2879 118),Z6580,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,⟨(R u32 Z1420 32),Z5189,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u41 Z2204 41),Z5750,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3120,Z6848,Z3120,Z3120⟩⟩,⟨⟨Z721,Z4851,Z721,Z721⟩,⟨(R u96 Z1601 96),Z5342,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z5978,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,(R Z7069 u71 71),Z3337,Z3337⟩⟩,⟨⟨Z999,Z4968,Z999,Z999⟩,⟨Z1814,Z5474,Z1814,Z1814⟩,⟨(R u113 Z2513 113),Z6294,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3553,Z7371,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7401,(R u65 Z23 65)⟩,⟨Z1015,Z4973,Z1015,Z1015⟩,⟨Z1820,Z5492,Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z6312,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u2 2),Z3769,Z7735,(R Z269 u2 2)⟩,⟨(R u32 Z1206 32),Z5070,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1962 118),Z5637,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u122 Z2975 122),Z6608,(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z548,Z4164,Z548,Z548⟩,⟨(R u32 Z1431 32),Z5198,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2225,Z5767,Z2225,Z2225⟩,⟨(R Z3131 u57 57),Z6862,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z739,Z4878,Z739,Z739⟩,⟨(R u96 Z1606 96),Z5351,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z5996,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3357,(R Z7080 u71 71),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,Z7452,(R u65 Z129 65)⟩,⟨Z1035,Z4997,Z1035,Z1035⟩,⟨Z1854,Z5543,Z1854,Z1854⟩,⟨(R (R Z2652 u50 50) u51 51),Z6350,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3832,Z7817,Z308⟩,⟨(R u96 Z1247 96),Z5115,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2009 119),Z5671,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3006,Z6721,Z3006,Z3006⟩⟩,⟨⟨Z601,Z4536,Z601,Z601⟩,⟨(R u25 Z1479 25),Z5247,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2255 48),Z5809,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),Z6924,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4912,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5374,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z6069,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3420,(R Z7129 u71 71),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z177,Z3665,Z7500,Z177⟩,⟨(R (R Z1117 u21 21) u54 54),Z5027,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1880,Z5581,Z1880,Z1880⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6412,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z374,Z3871,Z374,Z374⟩,⟨(R u25 Z1362 25),Z5135,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2065 112),Z5712,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3045,Z6777,Z3045,Z3045⟩⟩,⟨⟨(R Z640 u9 9),Z4748,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1531 32),Z5280,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u41 Z2302 41),Z5855,(R u41 Z2302 41),(R u41 Z2302 41)⟩,⟨(R u119 Z3254 119),Z6962,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4930,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5398,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),(R Z6134 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3458,Z7297,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3704,Z7588,(R u1 Z195 1)⟩,⟨Z1138,Z5049,Z1138,Z1138⟩,⟨Z1925,Z5611,Z1925,Z1925⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6548,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3976,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1405,Z5163,Z1405,Z1405⟩,⟨(R u10 Z2151 10),Z5737,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3087,Z6805,Z3087,Z3087⟩⟩,⟨⟨(R Z670 u69 69),Z4778,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1574 32),Z5321,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2342 u105 105),Z5895,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3321,Z7015,Z3321,Z3321⟩⟩,⟨⟨(R Z984 u81 81),Z4951,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1770,Z5424,Z1770,Z1770⟩,⟨(R u112 Z2478 112),Z6258,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3506,Z7330,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3593,Z7409,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1019,Z4981,Z1019,Z1019⟩,⟨Z1828,Z5511,Z1828,Z1828⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6318,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z287,Z3793,Z7747,Z287⟩,⟨(R u32 Z1218 32),Z5078,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1970 118),Z5645,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u122 Z2982 122),Z6624,(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z559,Z4212,Z559,Z559⟩,⟨(R u96 Z1445 96),Z5215,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u105 105),Z5773,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3144,(R Z6886 u71 71),Z3144,Z3144⟩⟩,⟨⟨Z746,Z4887,Z746,Z746⟩,⟨(R u32 Z1627 32),Z5357,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6008,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3378,(R Z7086 u71 71),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3642,Z7460,Z159⟩,⟨Z1039,Z5005,Z1039,Z1039⟩,⟨Z1863,Z5552,Z1863,Z1863⟩,⟨Z2673,Z6363,Z2673,Z2673⟩⟩,⟨⟨Z315,Z3857,Z315,Z315⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5119,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2025 u71 71),Z5692,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6734 u71 71),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4732,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u85 Z1500 85),Z5255,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2269 112),Z5830,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u122 (R u118 Z3201 118) 122),Z6937,(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4916,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5380,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z6080,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3430,(R Z7137 u71 71),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z182,Z3671,Z7529,Z182⟩,⟨(R u85 Z1122 85),Z5031,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1887,Z5589,Z1887,Z1887⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6425,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,⟨(R u25 Z1373 25),Z5141,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u112 Z2073 112),Z5716,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3049,Z6783,Z3049,Z3049⟩⟩,⟨⟨Z647,Z4755,Z647,Z647⟩,⟨(R u32 Z1535 32),Z5297,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u41 Z2308 41),Z5862,(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6970,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z936,Z4934,Z936,Z936⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5407,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6139 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3465,Z7305,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3733,Z7596,(R u1 Z207 1)⟩,⟨Z1148,Z5057,Z1148,Z1148⟩,⟨(R Z1945 u54 54),Z5617,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2840,Z6565,Z2840,Z2840⟩⟩,⟨⟨Z518,Z4052,Z518,Z518⟩,⟨(R Z1409 u89 89),Z5176,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨Z3107,Z6812,Z3107,Z3107⟩⟩,⟨⟨(R u10 Z678 10),Z4798,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1578 32),Z5332,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2346 u105 105),(R Z5958 u71 71),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3325,(R Z7054 u71 71),Z3325,Z3325⟩⟩,⟨⟨Z989,Z4957,Z989,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5436,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6272,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3530,Z7356,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3615,Z7415,(R u65 Z67 65)⟩,⟨Z1024,Z4985,Z1024,Z1024⟩,⟨Z1843,Z5515,Z1843,Z1843⟩,⟨Z2628,Z6328,Z2628,Z2628⟩⟩,⟨⟨Z293,Z3801,Z7770,Z293⟩,⟨(R u96 Z1232 96),Z5095,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1984,Z5657,Z1984,Z1984⟩,⟨(R u122 Z2991 122),Z6628,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z563,Z4288,Z563,Z563⟩,⟨(R u96 Z1452 96),Z5230,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u105 105),Z5781,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3153 u117 117),(R Z6892 u71 71),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z763,Z4904,Z763,Z763⟩,⟨(R u32 Z1633 32),Z5363,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),Z6038,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,(R Z7094 u71 71),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3649,Z7477,(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5014,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1868,Z5566,Z1868,Z1868⟩,⟨(R Z2678 u114 114),Z6370,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R Z322 u3 3),Z3861,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u25 (R u10 Z1313 10) 25),Z5125,(R u25 (R u10 Z1313 10) 25),(R u25 (R u10 Z1313 10) 25)⟩,⟨(R u48 Z2041 48),Z5696,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3029,(R Z6740 u71 71),Z3029,Z3029⟩⟩,⟨⟨Z622,Z4736,Z622,Z622⟩,⟨(R u85 Z1512 85),Z5263,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2279 112),Z5837,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3235 u55 55),Z6946,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z894,Z4921,Z894,Z894⟩,⟨(R u96 Z1653 96),Z5384,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R Z6108 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3436,(R Z7146 u71 71),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z186,Z3679,Z7537,Z186⟩,⟨(R u85 Z1127 85),Z5037,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1896 u33 33),Z5596,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u119 Z2821 119),Z6444,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z404 u71 71),Z3879,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1378,Z5146,Z1378,Z1378⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z5727,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨(R Z3073 u58 58),Z6791,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z654,Z4763,Z654,Z654⟩,⟨(R u96 Z1549 96),Z5305,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u41 Z2314 41),Z5866,(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6999,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4938,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1753,Z5411,Z1753,Z1753⟩,⟨(R u48 Z2469 48),(R Z6164 u71 71),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3493,Z7312,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z251,Z3759,Z7604,Z251⟩,⟨(R u85 Z1175 85),Z5062,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1951,Z5623,Z1951,Z1951⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6571,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4100,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1413,Z5184,Z1413,Z1413⟩,⟨(R u41 Z2201 41),Z5747,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3114,Z6842,Z3114,Z3114⟩⟩,⟨⟨(R Z718 u74 74),Z4833,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1582 32),Z5336,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z5970,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R Z7062 u71 71),Z3331,Z3331⟩⟩,⟨⟨Z993,Z4965,Z993,Z993⟩,⟨Z1809,Z5457,Z1809,Z1809⟩,⟨(R u112 Z2487 112),Z6288,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3536,Z7364,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3619,Z7444,(R u65 Z116 65)⟩,⟨Z1029,Z4992,Z1029,Z1029⟩,⟨Z1847,Z5534,Z1847,Z1847⟩,⟨Z2648,Z6344,Z2648,Z2648⟩⟩,⟨⟨(R Z297 u69 69),Z3828,Z7786,(R Z297 u69 69)⟩,⟨(R u96 Z1241 96),Z5104,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1995,Z5665,Z1995,Z1995⟩,⟨(R u122 (R Z2997 u114 114) 122),Z6710,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨(R u10 Z568 10),Z4436,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨Z1466,Z5238,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z5787,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R Z6900 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R Z774 u71 71),Z4908,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1639 32),Z5370,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,Z6050,Z2401,Z2401⟩,⟨Z3399,(R Z7101 u71 71),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z173,Z3656,Z7492,Z173⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5020,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1873,Z5573,Z1873,Z1873⟩,⟨(R u118 Z2774 118),Z6396,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨(R u122 Z1348 122),Z5129,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2048 48),Z5705,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,Z6764,Z3035,Z3035⟩⟩,⟨⟨Z633,Z4744,Z633,Z633⟩,⟨(R u32 Z1521 32),Z5267,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z5845,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3250,Z6953,Z3250,Z3250⟩⟩,⟨⟨Z920,Z4926,Z920,Z920⟩,⟨(R u96 Z1657 96),Z5391,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),(R Z6118 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3445,(R Z7162 u71 71),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z190,Z3697,Z7545,Z190⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5045,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5603,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u119 Z2831 119),Z6535,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u10 Z471 10),Z3883,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1395,Z5152,Z1395,Z1395⟩,⟨Z2136,Z5731,Z2136,Z2136⟩,⟨(R Z3078 u58 58),Z6797,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z665 u69 69),Z4773,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1559 96),Z5317,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,Z5870,Z2335,Z2335⟩,⟨Z3317,Z7007,Z3317,Z3317⟩⟩,⟨⟨Z970,Z4943,Z970,Z970⟩,⟨(R Z1761 u114 114),Z5416,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2474 112),Z6240,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,Z7322,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z262,Z3763,Z7621,Z262⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5066,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u118 Z1956 118),Z5631,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6594,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z542,Z4148,Z542,Z542⟩,⟨(R u32 Z1424 32),Z5192,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u41 Z2205 41),Z5751,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3121,Z6850,Z3121,Z3121⟩⟩,⟨⟨(R Z723 u74 74),Z4854,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z5343,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z5979,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,(R Z7072 u71 71),Z3339,Z3339⟩⟩,⟨⟨Z1005,Z4969,Z1005,Z1005⟩,⟨Z1815,Z5481,Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z6296,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3555,Z7375,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32146 ok32146)
