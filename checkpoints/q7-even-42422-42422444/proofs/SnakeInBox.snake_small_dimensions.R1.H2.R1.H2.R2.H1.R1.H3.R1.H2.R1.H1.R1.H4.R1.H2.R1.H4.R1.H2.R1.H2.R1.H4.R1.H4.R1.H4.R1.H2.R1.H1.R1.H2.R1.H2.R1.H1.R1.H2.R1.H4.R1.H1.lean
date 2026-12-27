import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105473) (lf 909817289648668698) (lf 57349)) (node (lf 1026915284316102788) (lf 7527055287578597376016) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125908377215173) (lf 7600959370658021179432) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853205) (lf 17248977012) (lf 14832853205) (lf 14832853205))) (node (node (lf 5033287691) (lf 3408159) (lf 9076707901557701165092) (lf 5033287691)) (node (lf 3154436111) (lf 9150368770466037219352) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162635) (lf 8043708259921224646714) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443613413) (lf 9076743914961557405704) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 3359055) (lf 111063962566726) (lf 44531361882121)) (node (lf 11437260579666835849238) (lf 6862963500321660567580) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14027432137) (lf 1157515273583230988) (lf 14027432137) (lf 14027432137)) (node (lf 16174948529) (lf 8707773006888699510796) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738724379) (lf 3506557) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 8043564129339985739806) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 891802896977936420) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 9224317870850037137422) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1122437) (lf 3285391) (lf 945863679390810138) (lf 1122437)) (node (lf 12215189671) (lf 7379400274593406222360) (lf 12215189671) (lf 12215189671)) (node (lf 47834057990151) (lf 7527109346167288709164) (lf 47834057990151) (lf 47834057990151)) (node (lf 8523604055) (lf 9076428662987640897544) (lf 8523604055) (lf 8523604055))) (node (node (lf 81000834017453136196747268) (lf 3162411) (lf 8707745999584586399782) (lf 81000834017453136196747268)) (node (lf 3288702993) (lf 9371765728147973521432) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629963) (lf 9371927886321861476428) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846250187) (lf 9224011624975863758860) (lf 16846250187) (lf 16846250187))) (node (node (lf 12147990681) (lf 3359067) (lf 9224480031222948347974) (lf 12147990681)) (node (lf 1515577) (lf 8043600157037493141532) (lf 1515577) (lf 1515577)) (node (lf 1089990970819895490) (lf 1157507577135939598) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 66528305913909) (lf 7231799294908138962958) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958028) (lf 878304192388087836) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 9150422816960100646942) (lf 12819325087) (lf 12819325087)) (node (lf 5973286937) (lf 909818394999078950) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 6125057705276382412822) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 2617434119) (lf 3211535) (lf 1126015363751493658) (lf 2617434119)) (node (lf 792726454291169416) (lf 8855148807692109463576) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12101460473106039078920) (lf 8043681231726390607918) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778333) (lf 891787497707880456) (lf 778333) (lf 778333))) (node (node (lf 7527046286980976582794) (lf 3350935) (lf 8707809049979369701414) (lf 7527046286980976582794)) (node (lf 16308986039) (lf 9150512885654113337368) (lf 16308986039) (lf 16308986039)) (node (lf 43435743043599) (lf 9372063014101892137072) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 1098955282677186572) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836387863) (lf 3375473) (lf 9224435001823744327762) (lf 47830836387863)) (node (lf 16711622837) (lf 8043708243428550230044) (lf 16711622837) (lf 16711622837)) (node (lf 14295916741) (lf 1157562552718147598) (lf 14295916741) (lf 14295916741)) (node (lf 139104664330421) (lf 6125057700878335901710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572614550798350) (lf 963877535123947578) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 9371864810638310735902) (lf 466993) (lf 466993)) (node (lf 52232909905995) (lf 1062957275004371012) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372076526007534436538) (lf 7453367393773962166294) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 92919001391241) (lf 3408153) (lf 7453367401470543560740) (lf 92919001391241)) (node (lf 97318390243469) (lf 9297915701458217795608) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486230763086635018) (lf 9150485880549023481910) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1810641) (lf 107761266884616) (lf 1810641) (lf 1810641))) (node (node (lf 96216999387275) (lf 3342663) (lf 111063828348996) (lf 96216999387275)) (node (lf 1548469) (lf 7379409283991684235292) (lf 1548469) (lf 1548469)) (node (lf 14966972559) (lf 891801246032773128) (lf 14966972559) (lf 14966972559)) (node (lf 16174932143) (lf 9076545758776975998988) (lf 16174932143) (lf 16174932143))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 7822176178857304195102) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215151126) (lf 141300532297754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 107761669537806) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319065) (lf 9371648630159615164432) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 9150368779262130241576) (lf 1450145) (lf 1450145)) (node (lf 999920078253867210) (lf 1126008766681628705) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445872513900345131228) (lf 115458787917846) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138821) (lf 1056881) (lf 1107975676205760538) (lf 1138821)) (node (lf 30239724216359) (lf 7379535378184181071888) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 9150485872852442087464) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 17248993398) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3227941) (lf 9076743930354720194596) (lf 9597722763)) (node (lf 11879702695) (lf 7379508360984463310872) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710733) (lf 9150566947541339553850) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547813) (lf 135249057988616) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429036952849072140) (lf 3195219) (lf 115462009143366) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 8043555121041219354652) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 891801246301208588) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 8707809035685718540300) (lf 16846332147) (lf 16846332147))) (node (node (lf 10404224882845128286218) (lf 3408255) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341815) (lf 8043591150937750011934) (lf 4228341815) (lf 4228341815)) (node (lf 9076770979996205891734) (lf 945846092506480676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872528070710125068344) (lf 137448483930126) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 909835981346619418) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 6198817661073102192664) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 118211393167559) (lf 9371864818334892130348) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 7231763262812585050120) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293049483) (lf 3309867) (lf 7748524314949199642662) (lf 95118293049483)) (node (lf 7583703057) (lf 8043618169236979400728) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323533) (lf 9372062994310682837068) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 7305586270103599759372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295670937) (lf 3408225) (lf 134153975529546) (lf 14295670937)) (node (lf 3825639465) (lf 7600896313666168111132) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045637) (lf 747686058359308302) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675405039931916340) (lf 8707538820807587446798) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1302559) (lf 963877533244899358) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 7600959365160463040542) (lf 17114325175) (lf 17114325175)) (node (lf 16711885015) (lf 11141390374) (lf 16711885015) (lf 16711885015)) (node (lf 139105067229371) (lf 7748371183765775745046) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 13745036271623) (lf 3375377) (lf 16778215450) (lf 13745036271623)) (node (lf 3959808045) (lf 6346436649659320827928) (lf 3959808045) (lf 3959808045)) (node (lf 114912455614601) (lf 9372080992216517935150) (lf 114912455614601) (lf 114912455614601)) (node (lf 761937) (lf 6125057697579801018376) (lf 761937) (lf 761937))) (node (node (lf 17043571204107) (lf 3473729) (lf 134151559610406) (lf 17043571204107)) (node (lf 16241868980) (lf 8043744270026546003992) (lf 16241868980) (lf 16241868980)) (node (lf 114912858300615) (lf 88520216551438) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590605) (lf 7305649320498383061004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777031044749778950) (lf 3482023) (lf 137454792163436) (lf 10256777031044749778950)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 16443416773) (lf 10805755926) (lf 16443416773) (lf 16443416773)) (node (lf 9150688575524852891828) (lf 90169483231246) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 855771900802154638) (lf 981902379597906006) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564861) (lf 8043744273325080887326) (lf 1564861) (lf 1564861)) (node (lf 50033349713947) (lf 1126007669787672644) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 9224254824853300346902) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 756688309946753156) (lf 3522841) (lf 9224254832549881741348) (lf 756688309946753156)) (node (lf 130304812884133) (lf 7527046284777389129752) (lf 130304812884133) (lf 130304812884133)) (node (lf 113813212455051) (lf 9371900852629469298742) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105561) (lf 7748524298456525225992) (lf 2105561) (lf 2105561))) (node (node (lf 783713206245908618) (lf 3490121) (lf 8707809066472044118084) (lf 783713206245908618)) (node (lf 2007221) (lf 7895918118056491204636) (lf 2007221) (lf 2007221)) (node (lf 7583965263) (lf 17248092168) (lf 7583965263) (lf 7583965263)) (node (lf 17114456239) (lf 107761535320076) (lf 17114456239) (lf 17114456239))) (node (node (lf 10268893321) (lf 3539321) (lf 10268893321) (lf 10268893321)) (node (lf 4094074909) (lf 6420241643651337650206) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415303) (lf 115457378631706) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 7453376396575170412558) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 24741763391493) (lf 7526983229984559317008) (lf 24741763391493) (lf 24741763391493)) (node (lf 1614019) (lf 7896017203845363302440) (lf 1614019) (lf 1614019)) (node (lf 1126021967331868874) (lf 1062960573539254346) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445872510601273245884) (lf 129752439291926) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1089541) (lf 2105585) (lf 909818389160312858) (lf 1089541)) (node (lf 3691372583) (lf 9371864802941729341456) (lf 3691372583) (lf 3691372583)) (node (lf 8412634141899923931268) (lf 7896161319033439420456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832738461) (lf 1157562559026380908) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3162407) (lf 135250937036836) (lf 1155085)) (node (lf 11745419407) (lf 7379517368183718068248) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 9372080998813587701818) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974887) (lf 639588114645499916) (lf 974887) (lf 974887))) (node (node (lf 97316511015049) (lf 3342675) (lf 134153707094086) (lf 97316511015049)) (node (lf 16577454263) (lf 7379481341585722294300) (lf 16577454263) (lf 16577454263)) (node (lf 1522266157846528083) (lf 10805673996) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880275) (lf 129751768203276) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 963877532305375248) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 9371765731446508404766) (lf 4228309039) (lf 4228309039)) (node (lf 5973401685) (lf 1098968479837356068) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 9224470993237368012814) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 1098987168514752538) (lf 13221798021)) (node (lf 101716168335525) (lf 6715326495137909162008) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661570228418) (lf 9372062976718496792620) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587355) (lf 9076437670186895654920) (lf 17114587355) (lf 17114587355))) (node (node (lf 95118293082253) (lf 3457325) (lf 9076689888258703278118) (lf 95118293082253)) (node (lf 16174686383) (lf 9150485864056349065240) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629901) (lf 9372081009808703979598) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639371844329504812) (lf 9224047653772882788364) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 116558702772356) (lf 3514795) (lf 9076897073632771997770) (lf 116558702772356)) (node (lf 8120639529) (lf 8855274910680699322396) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 909815644944941070) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664576181) (lf 738668406630465550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 34636696870927) (lf 963877534184423468) (lf 34636696870927) (lf 34636696870927)) (node (lf 9371806279240076607646) (lf 9150485867354883948574) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14564368537) (lf 1157554857747251238) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791611) (lf 7231871356900223533078) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 40133315338245) (lf 3490065) (lf 7305658340891777351716) (lf 40133315338245)) (node (lf 163831125229578) (lf 6862945483724127797272) (lf 163831125229578) (lf 163831125229578)) (node (lf 972891882211819716) (lf 7822320306140008218676) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1056849) (lf 9076536749378697986056) (lf 1056849) (lf 1056849))) (node (node (lf 43432789811215) (lf 3178821) (lf 9076897053841562697766) (lf 43432789811215)) (node (lf 64325524299813) (lf 9372026936926361485336) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448463) (lf 137449759055994) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007368016167116) (lf 8707601870102859120652) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171548823) (lf 3228021) (lf 9076897092324469669996) (lf 118208171548823)) (node (lf 67624193450011) (lf 9372080982320913285148) (lf 67624193450011) (lf 67624193450011)) (node (lf 48934106488855) (lf 1157559254720086038) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 7305658328797149446158) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843072142) (lf 6346364587667236257808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105535) (lf 9371927861033094037534) (lf 2105535) (lf 2105535)) (node (lf 121510733439179) (lf 1157536168196784198) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 8707754997987748134934) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 900812294652559497) (lf 3293467) (lf 8707755005684329529380) (lf 900812294652559497)) (node (lf 1062952877965025444) (lf 6715398552731947221016) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120410416439435) (lf 9372026953419035902006) (lf 120410416439435) (lf 120410416439435)) (node (lf 9445732885817342951584) (lf 9076689871766028861448) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 927837191354310794) (lf 3244363) (lf 129755526299716) (lf 927837191354310794)) (node (lf 134702859460773) (lf 9297870667660967264284) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448785) (lf 1125988426656464904) (lf 5436448785) (lf 5436448785)) (node (lf 139654084542638) (lf 7748524300655548481548) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 119307280507017) (lf 3277179) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 7822194193255813709854) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068499) (lf 2105370) (lf 135804653068499) (lf 135804653068499)) (node (lf 135805995245751) (lf 9002902898769591320590) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1315079681179164676) (lf 6346436645261274316816) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1613893) (lf 7896026211044618059816) (lf 1613893) (lf 1613893)) (node (lf 8389369947) (lf 1157562556744679498) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893577273406) (lf 9076861016248450646038) (lf 14093889002893577273406) (lf 14093889002893577273406))))) (node (node (node (node (lf 2483134469) (lf 3219847) (lf 1107976775717404698) (lf 2483134469)) (node (lf 100617059377319) (lf 6198808653873847435288) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435608825863) (lf 9372026945722454507560) (lf 43435608825863) (lf 43435608825863)) (node (lf 6376087631) (lf 7231754255613330292744) (lf 6376087631) (lf 6376087631))) (node (node (lf 42334217707533) (lf 3408169) (lf 7305793449980110340134) (lf 42334217707533)) (node (lf 3288719401) (lf 7896026202248525037592) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082829) (lf 9372026963314640552008) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 7748272099076415275020) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674566190327676371080) (lf 3539285) (lf 9076861042636729712710) (lf 7674566190327676371080)) (node (lf 105015642742935) (lf 6862999529118679597084) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410953392339) (lf 1098966829160628236) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990867) (lf 9076897039547911536652) (lf 1990867) (lf 1990867))) (node (node (lf 10478020867438799962124) (lf 878297595049787416) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8523341871) (lf 7822257243650597011486) (lf 8523341871) (lf 8523341871)) (node (lf 5973385289) (lf 882796797234806822) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 891795194289274902) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 4764803079) (lf 3178765) (lf 14093533210) (lf 4764803079)) (node (lf 97318121808009) (lf 7600770210677578252312) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 7527172397661583638574) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 7305586267904576503816) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552966797) (lf 3391797) (lf 9002920926362240368678) (lf 112711552966797)) (node (lf 16174686377) (lf 9371864807339775852568) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 9298276023513268551766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 891789696731136012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519273092) (lf 3244397) (lf 134154512400466) (lf 954862087519273092)) (node (lf 12416639129) (lf 7527172387765978988572) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 1157554856136638478) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205941) (lf 945833992576516110) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 52228882882575) (lf 981891932828155950) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056831) (lf 7896125284738862252062) (lf 1056831) (lf 1056831)) (node (lf 9150562459341049888920) (lf 891820489163980868) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034555501134042) (lf 8707610882799672016918) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 40134926082057) (lf 3227927) (lf 8707610890496253411364) (lf 40134926082057)) (node (lf 7315234853) (lf 7822176175558769311768) (lf 7315234853) (lf 7315234853)) (node (lf 972891882211819656) (lf 9372080995515052818484) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1827025) (lf 91268592222216) (lf 1827025) (lf 1827025))) (node (node (lf 81604190059559036492267526) (lf 3293509) (lf 8707755023276515573828) (lf 81604190059559036492267526)) (node (lf 12416622757) (lf 6346391615862070296604) (lf 12416622757) (lf 12416622757)) (node (lf 14966972619) (lf 88519813054472) (lf 14966972619) (lf 14966972619)) (node (lf 9298226494919463764140) (lf 7231871351402665394188) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117658348617879) (lf 3211639) (lf 117658348617879) (lf 117658348617879)) (node (lf 16845889723) (lf 6715371534432717832222) (lf 16845889723) (lf 16845889723)) (node (lf 65426781003799) (lf 91270269943834) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 9224119712466432475150) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270361) (lf 6862891436130552741904) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 7527046293573482151976) (lf 2105533) (lf 2105533)) (node (lf 138003676356819) (lf 13288611910) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067180253) (lf 7748542320551616135190) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 106507) (lf 3440925) (lf 7748542328248197529636) (lf 106507)) (node (lf 8707709976289488437388) (lf 7600842268271616311320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058123378647646346) (lf 8043681238323460374586) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990891) (lf 9076707886164538376200) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 3391821) (lf 9076861041537218084932) (lf 44531361898509)) (node (lf 65424767508503) (lf 6862945485923151052828) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027448525) (lf 88520081489932) (lf 14027448525) (lf 14027448525)) (node (lf 1657395039200477232) (lf 9076689873965052117004) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 32437673631771) (lf 3391869) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 9297933719155262193694) (lf 16980091067) (lf 16980091067)) (node (lf 135804116164759) (lf 141303753916442) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117028513516011702) (lf 9076707889463073259534) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125906229469349) (lf 7379472327789397770256) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463588810756) (lf 7379535391378320605224) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6241820701) (lf 1108000967859552338) (lf 6241820701) (lf 6241820701)) (node (lf 17114816703) (lf 9224480004834669281302) (lf 17114816703) (lf 17114816703)))))) (node (node (node (node (node (lf 90117) (lf 1056895) (lf 945846087204503578) (lf 90117)) (node (lf 1026919682362613892) (lf 7379508356586416799760) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111478853765) (lf 7822320299542938452008) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853197) (lf 16509747233) (lf 14832853197) (lf 14832853197))) (node (node (lf 221195) (lf 3490079) (lf 9224281854147646013476) (lf 221195)) (node (lf 4228243471) (lf 9297942723055982067736) (lf 4228243471) (lf 4228243471)) (node (lf 51132458688581) (lf 8043735281518988918842) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676933) (lf 9224317867551502254088) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398537) (lf 3457359) (lf 9002920943954426413126) (lf 44533509398537)) (node (lf 12416639143) (lf 7379472334386467536924) (lf 12416639143) (lf 12416639143)) (node (lf 16174948557) (lf 747686058225090572) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 9076707888363561631756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673615371) (lf 3539325) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091053) (lf 9297942726354516951070) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571270) (lf 909817295487451172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 129751902421006) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 13153894426) (lf 11074084997)) (node (lf 12215238823) (lf 7526974227183351070744) (lf 12215238823) (lf 12215238823)) (node (lf 5302181895) (lf 8043618180232095678508) (lf 5302181895) (lf 5302181895)) (node (lf 6376054815) (lf 5534662808028219293704) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720907) (lf 3195179) (lf 9076680881059448520742) (lf 86321394720907)) (node (lf 7583703085) (lf 7379535382582227583000) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849485) (lf 9150666036628746534988) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 675616911664529420) (lf 1941613) (lf 1941613))) (node (node (lf 14295474329) (lf 3318163) (lf 115462277578826) (lf 14295474329)) (node (lf 3825655861) (lf 9371765730346996776988) (lf 3825655861) (lf 3825655861)) (node (lf 1089990970954113218) (lf 88520215707662) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 7305586271203111387150) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12684861581) (lf 981891931620196380) (lf 12684861581) (lf 12684861581)) (node (lf 17114325179) (lf 9297996769550045495326) (lf 17114325179) (lf 17114325179)) (node (lf 8120901657) (lf 945847186716147745) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140459) (lf 7231862349700968775702) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 4764917767) (lf 3244303) (lf 15838576666) (lf 4764917767)) (node (lf 828755251310133384) (lf 9150296712871999160344) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455614661) (lf 9150485876150976970798) (lf 114912455614661) (lf 114912455614661)) (node (lf 778329) (lf 945830694041632776) (lf 778329) (lf 778329))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 9076743931454231822374) (lf 7527046286980775231620)) (node (lf 12483739828) (lf 9298086838244058185752) (lf 12483739828) (lf 12483739828)) (node (lf 12322848423588720623686) (lf 9372081028500401651824) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104396091597) (lf 1107962482066145292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 3408241) (lf 9224480037820018114642) (lf 47832447000599)) (node (lf 12416524441) (lf 8043735265026314502172) (lf 12416524441) (lf 12416524441)) (node (lf 16443416787) (lf 882794047717539862) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618513108) (lf 7231862345302922264590) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86441664369572614550765582) (lf 981891933633462330) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056825) (lf 8043708244528061857822) (lf 1056825) (lf 1056825)) (node (lf 52232909840411) (lf 1157554859760517188) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072701) (lf 7748515298953851863062) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110511187435657) (lf 3424537) (lf 7748515306650433257508) (lf 110511187435657)) (node (lf 130304007577765) (lf 9371702677753190219800) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486237360156401674) (lf 9371846809433940754486) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 2105565) (lf 9076680864566774104072) (lf 2105565) (lf 2105565))) (node (node (lf 113811198713999) (lf 3408201) (lf 9076707919149887209540) (lf 113811198713999)) (node (lf 16443220149) (lf 7526983236581629083676) (lf 16443220149) (lf 16443220149)) (node (lf 8191291231262545068174) (lf 909815644542287880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114685647) (lf 7305793435686459179020) (lf 17114685647) (lf 17114685647))) (node (node (lf 10330573028833030774806) (lf 3449251) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124061) (lf 7895963155152276619294) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 111061479538714) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086666477617206) (lf 8707745986390446866446) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 1319057) (lf 6346391609265000529936) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 6715425583125804515368) (lf 2105521) (lf 2105521)) (node (lf 1126021967399051474) (lf 1157540566511796298) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345131196) (lf 8707809041183276679190) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597573) (lf 2105599) (lf 1125990074983677978) (lf 1597573)) (node (lf 25841275035655) (lf 8043618164838932889616) (lf 25841275035655) (lf 25841275035655)) (node (lf 125908377182341) (lf 9298059825442386935848) (lf 125908377182341) (lf 125908377182341)) (node (lf 16980353237) (lf 16778535034) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624254603) (lf 3260709) (lf 9224317882944665042980) (lf 13624254603)) (node (lf 11879702671) (lf 7600869289869380583448) (lf 11879702671) (lf 11879702671)) (node (lf 44535388872717) (lf 9298140900131284402234) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369543845) (lf 137448081276936) (lf 15369543845) (lf 15369543845))) (node (node (lf 82209907429036952849072136) (lf 3227987) (lf 9076743949046417866822) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 9297933718055750565916) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948497) (lf 909815644810723340) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 9002956940865608237068) (lf 16443662547) (lf 16443662547))) (node (node (lf 10404368998033204142090) (lf 3473791) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341807) (lf 6863008537417445982238) (lf 4228341807) (lf 4228341807)) (node (lf 9076798002144061472918) (lf 11007172644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 9076861011850404134926) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 945864778902454298) (lf 13221601413)) (node (lf 10920724719606218145800) (lf 6346391613663047041048) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 963883583378350274) (lf 9371900847131911159852) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 105785658223678075989245982) (lf 7305550239107557474312) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 112710479093899) (lf 3326251) (lf 108862791794726) (lf 112710479093899)) (node (lf 11879702701) (lf 7600959361861928157208) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 9372081008709192351820) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 7748308127873434304524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670941) (lf 3440993) (lf 135253487173706) (lf 14295670941)) (node (lf 3825639449) (lf 7822257242551085383708) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429731908) (lf 1157516373229092878) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1675407238955171892) (lf 9002686725987477143566) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 17044242358287) (lf 981891931754414110) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 7822320294045380313118) (lf 12819226783) (lf 12819226783)) (node (lf 14564384921) (lf 11141128230) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 90170020102166) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40133315338247) (lf 3408145) (lf 1108019656671526938) (lf 40133315338247)) (node (lf 1342104577880981514) (lf 6420223625954293252120) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 119310502125705) (lf 7379517383576880857140) (lf 119310502125705) (lf 119310502125705)) (node (lf 1056861) (lf 7231862342004387381256) (lf 1056861) (lf 1056861))) (node (node (lf 25839664226315) (lf 3506497) (lf 135251071254566) (lf 25839664226315)) (node (lf 16241868982) (lf 9150548914451132366872) (lf 16241868982) (lf 16241868982)) (node (lf 14027448523) (lf 10805583898) (lf 14027448523) (lf 14027448523)) (node (lf 139104127590573) (lf 7453223273088327909388) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777044238889312262) (lf 3506545) (lf 135256305746036) (lf 10256777044238889312262)) (node (lf 4094124059) (lf 9298140883638609985564) (lf 4094124059) (lf 4094124059)) (node (lf 9003002018649834406084) (lf 17248206870) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 8707601871202370748430) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999887088878010510) (lf 1080981571400237142) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1564857) (lf 8855419026968287068190) (lf 1564857) (lf 1564857)) (node (lf 67626072694811) (lf 1157562556342026308) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 7453376400973216923670) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 900803498022609028) (lf 3195163) (lf 7453376408669798318116) (lf 900803498022609028)) (node (lf 130303739076749) (lf 7600833261072361553944) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314784459) (lf 9371909859828724056118) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777825) (lf 108860778528776) (lf 1777825) (lf 1777825))) (node (node (lf 927828394321764490) (lf 3539273) (lf 9002956971651933814852) (lf 927828394321764490)) (node (lf 12416622757) (lf 8043492070646436053020) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 1062938031873163272) (lf 5436465169) (lf 5436465169)) (node (lf 139654084772046) (lf 9076680866765797359628) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 12416393367) (lf 3187075) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 6862963501421172195358) (lf 8389107765) (lf 8389107765)) (node (lf 119311441649815) (lf 141301337702426) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672183) (lf 7748524301755060109326) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10773132750418941878276) (lf 7895918111459421437968) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1630403) (lf 7379517376979811090472) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 1157559258209747018) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 134150485868566) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 872488965) (lf 3162371) (lf 945847186716147738) (lf 872488965)) (node (lf 3154436103) (lf 9372026932528314974224) (lf 3154436103) (lf 3154436103)) (node (lf 8412670170696942895236) (lf 8043744278822639026216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353181) (lf 1108019657409740916) (lf 16980353181) (lf 16980353181))) (node (node (lf 15944059559941) (lf 3211559) (lf 137449960325156) (lf 15944059559941)) (node (lf 12819226767) (lf 7527091320773662916632) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 9371864833728054919240) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 581671) (lf 6051171644292049518604) (lf 581671) (lf 581671))) (node (node (lf 97316510998665) (lf 3391829) (lf 135253218738246) (lf 97316510998665)) (node (lf 12282290327) (lf 7527055294175667142684) (lf 12282290327) (lf 12282290327)) (node (lf 185823237144659) (lf 9396297740) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023667) (lf 134149814779916) (lf 2023667) (lf 2023667))) (node (node (lf 33537051025421) (lf 981891930814890000) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309023) (lf 7379535385880762466334) (lf 4228309023) (lf 4228309023)) (node (lf 5973401673) (lf 1107975679092113444) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 738672804676976662) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1107994367903711258) (lf 1006706695)) (node (lf 92919941079177) (lf 6862900447727854010392) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 6051207670890045292552) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479126669) (lf 3506477) (lf 9224263840848648126502) (lf 112710479126669)) (node (lf 11879686313) (lf 9298059816646293913624) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132676) (lf 9372026969911710318676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441399271468) (lf 738667307118837772) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 116560313417880) (lf 3539297) (lf 9224471026222716846154) (lf 116560313417880)) (node (lf 8120639513) (lf 9150422815860589019164) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 945844441963970574) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028069) (lf 747675606019424270) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 52228882915343) (lf 878301994572759086) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 9298059819944828796958) (lf 516157) (lf 516157)) (node (lf 16711885001) (lf 1157559255793827878) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 7305658333195195957270) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 22541666230281) (lf 3522833) (lf 7453232293481722200100) (lf 22541666230281)) (node (lf 1417261) (lf 7379454317788934766616) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 7896107282434980642868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 106390194915959185433296928) (lf 7231871349203642138632) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43433863553039) (lf 3195205) (lf 7453376426261984362564) (lf 43433863553039)) (node (lf 1387141674337476644) (lf 9372062965723380514840) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 122609439695047) (lf 725156514947497992) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007368016167084) (lf 9002749775282748817420) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782161559) (lf 3277173) (lf 9224480052113669275756) (lf 118209782161559)) (node (lf 8254873627) (lf 6346436652957855711262) (lf 8254873627) (lf 8254873627)) (node (lf 52232641470487) (lf 1125988427595989014) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511255) (lf 7453232281387094294542) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1318945) (lf 7526956208386795044880) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 9298239963929923944478) (lf 1548473) (lf 1548473)) (node (lf 138003542139091) (lf 945864784204152902) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 9002902903167637831702) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1138699) (lf 3326235) (lf 9002902910864219226148) (lf 1138699)) (node (lf 1062946280693858444) (lf 6862972505321892069400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8634058124478226456770) (lf 9372062982216054931510) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925349) (lf 9224263824355973709832) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3260747) (lf 134153572876356) (lf 1187857)) (node (lf 16443154597) (lf 9371657643955939688476) (lf 16443154597) (lf 16443154597)) (node (lf 7583965257) (lf 725157614727577612) (lf 7583965257) (lf 7583965257)) (node (lf 139653681889454) (lf 108861046964236) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 12416393353) (lf 3309947) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 7895981169550786134046) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631447) (lf 141303082745882) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310192311) (lf 9076689875064563744782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1315079681447600132) (lf 6420223621556246741008) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 46734412161093) (lf 8043600163634562908200) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869853) (lf 14093533217) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893308837950) (lf 9224434968838395494422) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 4630618117) (lf 3227907) (lf 1125991174495322138) (lf 4630618117)) (node (lf 100067236446375) (lf 6346382606463792283672) (lf 100067236446375) (lf 100067236446375)) (node (lf 5839069255) (lf 9372080988917983051816) (lf 5839069255) (lf 5839069255)) (node (lf 8523604059) (lf 7305541231908302716936) (lf 8523604059) (lf 8523604059))) (node (node (lf 42334217805837) (lf 3424553) (lf 7453367402570055188518) (lf 42334217805837)) (node (lf 3288719377) (lf 8043600154838469885976) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 9372081006510169096264) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726091) (lf 78074720927756) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252850316) (lf 3359063) (lf 9224434995226674561094) (lf 7674638256168252850316)) (node (lf 135802505322647) (lf 8043591149838238384156) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206034056162730178) (lf 1157559254048997388) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 9224479999337111142412) (lf 2007157) (lf 2007157))) (node (node (lf 10478164982626875817996) (lf 927848735823216664) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8523341855) (lf 7896044219945569435678) (lf 8523341855) (lf 8523341855)) (node (lf 8120901717) (lf 891803990382395425) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936701104218) (lf 10066542614) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 1543626759) (lf 3244301) (lf 1062964968028782618) (lf 1543626759)) (node (lf 101716168319113) (lf 7822131139562495524888) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 7600959373956556062766) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114587343) (lf 82472499068936) (lf 17114587343) (lf 17114587343))) (node (node (lf 6346382602072256233604) (lf 3424565) (lf 9076707902657212792870) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 7822347312344609701912) (lf 16174686353) (lf 16174686353)) (node (lf 8707854107422429315212) (lf 9372081014206750490710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 945832893064888332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3309933) (lf 135254024044626) (lf 1237015)) (node (lf 16711622839) (lf 8043681221830785957916) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 1157559254183215118) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641074869) (lf 9529671694) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52231030431767) (lf 963877534855512118) (lf 52231030431767) (lf 52231030431767)) (node (lf 499769) (lf 8043699237328807100446) (lf 499769) (lf 499769)) (node (lf 1794139) (lf 909834887673495620) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134010) (lf 9076545764274534137878) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 79791760605864921497911300) (lf 3277079) (lf 9076545771971115532324) (lf 79791760605864921497911300)) (node (lf 7315234829) (lf 7895963151853741735960) (lf 7315234829) (lf 7315234829)) (node (lf 972891882211803272) (lf 7379535399074901999670) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105567) (lf 8707610875103090622472) (lf 2105567) (lf 2105567))) (node (node (lf 81605370651179753903570950) (lf 3342661) (lf 9076689904751377694788) (lf 81605370651179753903570950)) (node (lf 1515701) (lf 6420178592157042720796) (lf 1515701) (lf 1515701)) (node (lf 13893197967) (lf 738678858701897736) (lf 13893197967) (lf 13893197967)) (node (lf 9298240007367613317292) (lf 7305658327697637818380) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117659959230615) (lf 3252619) (lf 117659959230615) (lf 117659959230615)) (node (lf 137451705696443) (lf 6862945487022662680606) (lf 137451705696443) (lf 137451705696443)) (node (lf 65427317907479) (lf 107762944606234) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800663) (lf 7305793436785970806798) (lf 8523800663) (lf 8523800663))) (node (node (lf 270353) (lf 7379400270195359711248) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 8043555127638289121320) (lf 1515697) (lf 1515697)) (node (lf 138003676356811) (lf 17248600134) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067180221) (lf 111060741341206) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 5033271307) (lf 3473693) (lf 111061680865316) (lf 5033271307)) (node (lf 1433647) (lf 7822203197156533583896) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 8043699252721969889338) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925315) (lf 115457848393736) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854089) (lf 3457357) (lf 9076897070334237114436) (lf 26939175854089)) (node (lf 34638307581975) (lf 7379454319987958022172) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448521) (lf 141296639623180) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132188794928) (lf 9224263826554996965388) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50029859676187) (lf 3416479) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 6862972508620426952734) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068487) (lf 141304022384666) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371592886) (lf 115458251046926) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 125905424130181) (lf 7527046280379342618640) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459212463857246212) (lf 7600896320263237877800) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8389369933) (lf 1126015366369067090) (lf 8389369933) (lf 8389369933)) (node (lf 17114783967) (lf 747687700647411738) (lf 17114783967) (lf 17114783967)))))) (node (node (node (node (node (lf 90119) (lf 1056893) (lf 11006148634) (lf 90119)) (node (lf 1026919682631049348) (lf 7379517363785671557136) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907571875973) (lf 7896107275837910876200) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980353243) (lf 16510099574) (lf 16980353243) (lf 16980353243))) (node (node (lf 5033385995) (lf 3178789) (lf 115459727441956) (lf 5033385995)) (node (lf 11142112670088899641358) (lf 9371729699350954491928) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551710789) (lf 8043744288718243676218) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676901) (lf 129751499767816) (lf 15906676901) (lf 15906676901))) (node (node (lf 82208726765350394861289480) (lf 3539279) (lf 9076707920249398837318) (lf 82208726765350394861289480)) (node (lf 12416639127) (lf 7527046286976412385308) (lf 12416639127) (lf 12416639127)) (node (lf 14027432081) (lf 882794047046451212) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011597390000) (lf 9224281840953506480140) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 50029859659787) (lf 3359103) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091037) (lf 6862999530218191224862) (lf 16980091037) (lf 16980091037)) (node (lf 8191327264458147414166) (lf 909817293339967524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950812216) (lf 134149948997646) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1107993268392067098) (lf 13221568645)) (node (lf 1384489) (lf 7600761203478323494936) (lf 1384489) (lf 1384489)) (node (lf 5839052807) (lf 7527172396562072010796) (lf 5839052807) (lf 5839052807)) (node (lf 8523604047) (lf 6051171642093026263048) (lf 8523604047) (lf 8523604047))) (node (node (lf 95117487743115) (lf 3244331) (lf 9224254833649393369126) (lf 95117487743115)) (node (lf 3288670225) (lf 7600896311467144855576) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871693) (lf 9372026965513663807564) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 6124994649384040972300) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147957893) (lf 3342687) (lf 9076743951245441122378) (lf 12147957893)) (node (lf 3825655833) (lf 7379535384781250838556) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 141296773840910) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768852) (lf 7748308128972945932302) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14832345229) (lf 878304192522305566) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 9371783745845017919518) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 945847192018108454) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140443) (lf 7305649325995941199894) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 4765048839) (lf 3293455) (lf 16375513114) (lf 4765048839)) (node (lf 828759099802173576) (lf 9297870665461944008728) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119310502125765) (lf 8043744282121173909550) (lf 119310502125765) (lf 119310502125765)) (node (lf 778321) (lf 9127018504) (lf 778321) (lf 778321))) (node (node (lf 7527046286980976582788) (lf 3408193) (lf 9224317884044176670758) (lf 7527046286980976582788)) (node (lf 133053390700724) (lf 9371873814539030609944) (lf 133053390700724) (lf 133053390700724)) (node (lf 100948774286038799349235726) (lf 9372081032898448162936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 6125057699778824273932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3441009) (lf 134156257230956) (lf 47832447049751)) (node (lf 16711622825) (lf 8043744272225569259548) (lf 16711622825) (lf 16711622825)) (node (lf 14564368581) (lf 891801246972297238) (lf 14564368581) (lf 14564368581)) (node (lf 9298276040563618513076) (lf 7305649321597894688782) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 105014031999119) (lf 1144026468625399884) (lf 105014031999119) (lf 105014031999119)) (node (lf 1056817) (lf 9298086841542593069086) (lf 1056817) (lf 1056817)) (node (lf 67626341195803) (lf 1157559257807093828) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084845) (lf 107762206408726) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 110512261177481) (lf 3473689) (lf 107763145932836) (lf 110512261177481)) (node (lf 130304007577741) (lf 6420241640352802766872) (lf 130304007577741) (lf 130304007577741)) (node (lf 1486237360290619402) (lf 9371864823832450269238) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1810593) (lf 9224254817156718952456) (lf 1810593) (lf 1810593))) (node (node (lf 113810124955787) (lf 3424585) (lf 9224281871739832057924) (lf 113810124955787)) (node (lf 1482917) (lf 7600770212876601507868) (lf 1482917) (lf 1482917)) (node (lf 5436465229) (lf 1157540562082611208) (lf 5436465229) (lf 5436465229)) (node (lf 17114685615) (lf 7453367388276404027404) (lf 17114685615) (lf 17114685615))) (node (node (lf 84628054252200188107210760) (lf 3473785) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 8043537107742221467678) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415315) (lf 141300800765978) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672243) (lf 9076680867865308987406) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1351717) (lf 6862900443329807499280) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 7379508369780556333096) (lf 2105505) (lf 2105505)) (node (lf 1126021967399051466) (lf 13557309514) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445872513900345000124) (lf 9076743922658138800150) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597579) (lf 2105597) (lf 882796790993436698) (lf 1597579)) (node (lf 3154452519) (lf 7527172381168909221904) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 9371864816135868874792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832803997) (lf 17249026170) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624270987) (lf 3309861) (lf 129753378816036) (lf 13624270987)) (node (lf 105015105872015) (lf 7896017195049270280216) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 9371927876426256826426) (lf 59928551661581) (lf 59928551661581)) (node (lf 1099008066820014244) (lf 9224470989938833129480) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 82209907429036952849055752) (lf 3277139) (lf 9224317901636362715206) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 9371720694350722990108) (lf 12819292327) (lf 12819292327)) (node (lf 1728595) (lf 945844441829752844) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 9076743917160580661260) (lf 2007283) (lf 2007283))) (node (node (lf 10404369013426366930954) (lf 3506559) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341791) (lf 7379517371482252951582) (lf 4228341791) (lf 4228341791)) (node (lf 9076798001593970114710) (lf 17248321572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315055288) (lf 9224434964440348983310) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1351813) (lf 3449251) (lf 13288128538) (lf 1351813)) (node (lf 10920724719606218129416) (lf 6420178589958019465240) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 113263121064130) (lf 8043744281021662281772) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070935) (lf 7748272096877392019464) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835723) (lf 3391789) (lf 8707755006783841157158) (lf 112711552835723)) (node (lf 11879702697) (lf 7896107267041817853976) (lf 11879702697) (lf 11879702697)) (node (lf 121509793800333) (lf 9372026966613175435342) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441600868428) (lf 82472767504396) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 14295670917) (lf 3473761) (lf 137452510462026) (lf 14295670917)) (node (lf 8120639541) (lf 7896044218846057807900) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230546) (lf 882794047180668942) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641320629) (lf 9076473702282449567758) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 34636696870935) (lf 878301994170105896) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 7896107270340352737310) (lf 17114325167) (lf 17114325167)) (node (lf 14564368585) (lf 17248337958) (lf 14564368585) (lf 14564368585)) (node (lf 140204578857179) (lf 9076536757075279380502) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 13745036271621) (lf 3440913) (lf 1126035154961088538) (lf 13745036271621)) (node (lf 163830319906826) (lf 6641584554839210524696) (lf 163830319906826) (lf 163830319906826)) (node (lf 114912455598217) (lf 9371765743541136310324) (lf 114912455598217) (lf 114912455598217)) (node (lf 729169) (lf 7748371176069194350600) (lf 729169) (lf 729169))) (node (node (lf 25839664226311) (lf 3522881) (lf 137450094542886) (lf 25839664226311)) (node (lf 1482805) (lf 9298122867041077215256) (lf 1482805) (lf 1482805)) (node (lf 14027448519) (lf 141298384551969) (lf 14027448519) (lf 14027448519)) (node (lf 130307497500845) (lf 7748371178268217606156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044239291965446) (lf 3539313) (lf 137455329034356) (lf 10256777044239291965446)) (node (lf 67624059232283) (lf 9371927859933582409756) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 1062938032812687382) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 9076536752677232869390) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999903581619609750) (lf 1144046259834699888) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564849) (lf 9150566932148176764958) (lf 1564849) (lf 1564849)) (node (lf 67626072629275) (lf 909835981346619425) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419804) (lf 7748524306153106620438) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 900812294115631236) (lf 3244315) (lf 7748524313849688014884) (lf 900812294115631236)) (node (lf 130304812884109) (lf 7895981166252251250712) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410282221707) (lf 9150566945342316298294) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105553) (lf 8707754990291166740488) (lf 2105553) (lf 2105553))) (node (node (lf 927837190414786698) (lf 3162443) (lf 9076743947946906239044) (lf 927837190414786698)) (node (lf 134702591025317) (lf 8855148809891132719132) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 1157559253780561928) (lf 5436448841) (lf 5436448841)) (node (lf 139654084772014) (lf 9224254819355742208012) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 14563877015) (lf 3219847) (lf 14563877015) (lf 14563877015)) (node (lf 4094009373) (lf 7379472335485979164702) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415255) (lf 270362) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775308983) (lf 108861181181966) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1315079681447624741) (lf 8043492064049366286352) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663171) (lf 7600878305864728363048) (lf 1663171) (lf 1663171)) (node (lf 6241869909) (lf 1107996569813041226) (lf 6241869909) (lf 6241869909)) (node (lf 14093889002893577470014) (lf 135249997512726) (lf 14093889002893577470014) (lf 14093889002893577470014))))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 11140382746) (lf 2483101701)) (node (lf 3691307015) (lf 9372080975723843518480) (lf 3691307015) (lf 3691307015)) (node (lf 8412670172895966150788) (lf 9150548923247225389096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826911) (lf 630578716367486984) (lf 1826911) (lf 1826911))) (node (node (lf 24740957921293) (lf 3260711) (lf 9076861023945032040484) (lf 24740957921293)) (node (lf 855780697969049742) (lf 7600878297068635340824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082885) (lf 9150539933640156676168) (lf 114912724082885) (lf 114912724082885)) (node (lf 196820500791334) (lf 7305550241306580729868) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 114908697043081) (lf 3424597) (lf 137452242026566) (lf 114908697043081)) (node (lf 16577388711) (lf 7600842270470639566876) (lf 16577388711) (lf 16577388711)) (node (lf 185823505580115) (lf 17248124940) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315731) (lf 135249326424076) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237069837) (lf 878288798956634136) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 7527109338470707314718) (lf 8523341879) (lf 8523341879)) (node (lf 8120901719) (lf 1125990077601628196) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 747680004065935382) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1126008766681628698) (lf 1543577607)) (node (lf 97318121824393) (lf 7379409281792660979736) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 7379508373079091216430) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967038159) (lf 6124994647185017716744) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552868493) (lf 3359023) (lf 7748542329347709157414) (lf 112711552868493)) (node (lf 16174686381) (lf 9371846792941266337816) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 9372081013107238862932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 747674506507796492) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 116560313385092) (lf 3424615) (lf 9224480033421971603530) (lf 116560313385092)) (node (lf 12416639157) (lf 9297996768450533867548) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 10805690382) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028053) (lf 882783596853805070) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52231030431771) (lf 900827139535339566) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 7600977379558972555294) (lf 516153) (lf 516153)) (node (lf 14564270233) (lf 1107976778603741222) (lf 14564270233) (lf 14564270233)) (node (lf 138005018534075) (lf 7748380190965030502422) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 40133852274697) (lf 3162391) (lf 7748380198661611896868) (lf 40133852274697)) (node (lf 3288703013) (lf 7527028270378879615000) (lf 3288703013) (lf 3288703013)) (node (lf 936859236700815496) (lf 9371864822732938641460) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1827037) (lf 7305658325498614562824) (lf 1827037) (lf 1827037))) (node (node (lf 25840603750407) (lf 3227973) (lf 7748524331441874059332) (lf 25840603750407)) (node (lf 1387172460931514421) (lf 9372080980121890029592) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 13893198023) (lf 1157502079175065608) (lf 13893198023) (lf 13893198023)) (node (lf 8855504637150434525356) (lf 9076536751577721241612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 3309941) (lf 9224480056511715786868) (lf 118209782210711)) (node (lf 11585104751533025091610) (lf 6420223629252828135454) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65426781003847) (lf 90170758299674) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 7748380186566983991310) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270367) (lf 5829873768000938803216) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 9372026940224896368670) (lf 1548465) (lf 1548465)) (node (lf 138003542139083) (lf 13288128545) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 9076689879462610255894) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1006739467) (lf 3375389) (lf 9076689887159191650340) (lf 1006739467)) (node (lf 1062952877965025420) (lf 7379481339386699038744) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8043708269824413548682) (lf 9372080996614564446262) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990885) (lf 7748542312855034740744) (lf 1990885) (lf 1990885))) (node (node (lf 9346855575561) (lf 3293515) (lf 135253084520516) (lf 9346855575561)) (node (lf 1499191) (lf 6346436651858344083484) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 725162012774154252) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 8707754992490189996044) (lf 1974385) (lf 1974385))) (node (node (lf 14563877001) (lf 3342715) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 8043555122140730982430) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164807) (lf 141303619682330) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371822294) (lf 111060204470286) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 99517413531813) (lf 7379454313390888255504) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 9150404808059149271080) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820749) (lf 14094180434) (lf 6241820749) (lf 6241820749)) (node (lf 17114816759) (lf 9076897045045469675542) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 4630814725) (lf 3252619) (lf 891820483057057818) (lf 4630814725)) (node (lf 100067236446375) (lf 6420169582758764707864) (lf 100067236446375) (lf 100067236446375)) (node (lf 4899528711) (lf 7527055302971760164908) (lf 4899528711) (lf 4899528711)) (node (lf 6376087583) (lf 7748263089678137262088) (lf 6376087583) (lf 6376087583))) (node (node (lf 80999653353768227677749252) (lf 3457321) (lf 7748515307749944885286) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 9150404799263056248856) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 9371900864724097204300) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056427) (lf 8707502790911056789516) (lf 2056427) (lf 2056427))) (node (node (lf 7674638256168252850312) (lf 3424599) (lf 9076897071433748742214) (lf 7674638256168252850312)) (node (lf 135801968320663) (lf 6863008536317934354460) (lf 135801968320663) (lf 135801968320663)) (node (lf 981902380739748034) (lf 1107974028415385612) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727597867093) (lf 675618011176157198) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164998020239958042) (lf 963877532842246168) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 8043618172535514284062) (lf 12819325111) (lf 12819325111)) (node (lf 5973385241) (lf 891803996489564198) (lf 5973385241) (lf 5973385241)) (node (lf 1702428837122097210) (lf 1098960780235325462) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 1098993765584617498) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 7895918115857467949080) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12101460473106039095364) (lf 7822320302841473335342) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14966972575) (lf 9076473698983914684424) (lf 14966972575) (lf 14966972575))) (node (node (lf 7526974222789667537028) (lf 3359031) (lf 9224281855247157641254) (lf 7526974222789667537028)) (node (lf 12550856885) (lf 7896134288639582126104) (lf 12550856885) (lf 12550856885)) (node (lf 8707854109071898083468) (lf 9372026973210245202010) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 9395453964) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 17044108140551) (lf 3342701) (lf 137453047332946) (lf 17044108140551)) (node (lf 12416622761) (lf 8043699236229295472668) (lf 12416622761) (lf 12416622761)) (node (lf 14832804051) (lf 1107974028549603342) (lf 14832804051) (lf 14832804051)) (node (lf 139104664461525) (lf 1098956382188814350) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 52231030431759) (lf 981891933365026870) (lf 52231030431759) (lf 52231030431759)) (node (lf 499761) (lf 9150503881753393463326) (lf 499761) (lf 499761)) (node (lf 51133398278171) (lf 13154656324) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034554964132026) (lf 9224119716864478986262) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 92918464454789) (lf 3326231) (lf 9224119724561060380708) (lf 92918464454789)) (node (lf 59926403915789) (lf 8043537104443686584344) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 8043618185729653817398) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 7305793433487435923464) (lf 1826977) (lf 1826977))) (node (node (lf 81605370723237347941498886) (lf 3162439) (lf 9224263857341322543172) (lf 81605370723237347941498886)) (node (lf 16443187381) (lf 6641539521041959993372) (lf 16443187381) (lf 16443187381)) (node (lf 14966972615) (lf 747686057956655112) (lf 14966972615) (lf 14966972615)) (node (lf 17114734799) (lf 91268860657676) (lf 17114734799) (lf 17114734799))) (node (node (lf 963870386419859607) (lf 3277175) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548349) (lf 7379454321087469649950) (lf 1548349) (lf 1548349)) (node (lf 65426780905495) (lf 141300398063642) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 7453367389375915655182) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319071) (lf 7600761199080276983824) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 6641611585233067819048) (lf 1515681) (lf 1515681)) (node (lf 138003407855819) (lf 1062958374515998790) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 9076707893861119770646) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1812062219) (lf 3490077) (lf 8707773020082839044132) (lf 1812062219)) (node (lf 3288719375) (lf 7895990173451506008088) (lf 3288719375) (lf 3288719375)) (node (lf 1679437) (lf 9298077849736501100602) (lf 1679437) (lf 1679437)) (node (lf 1990851) (lf 8707809033486695284744) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898505) (lf 3490125) (lf 9224480030123436720196) (lf 44531361898505)) (node (lf 65425170161687) (lf 8043537106642709839900) (lf 65425170161687) (lf 65425170161687)) (node (lf 16174948559) (lf 738678858970333196) (lf 16174948559) (lf 16174948559)) (node (lf 16175177937) (lf 7748542315054057996300) (lf 16175177937) (lf 16175177937))) (node (node (lf 32437539397643) (lf 3441021) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685058205) (lf 7379481342685233922078) (lf 12685058205) (lf 12685058205)) (node (lf 122609976533143) (lf 747687708901818404) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050111280234678) (lf 8707809036785230168078) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125906229502117) (lf 7600833256674315042832) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 8043618178033072422952) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 1157562557281550418) (lf 6241755165) (lf 6241755165)) (node (lf 17114783935) (lf 882795691481792538) (lf 17114783935) (lf 17114783935)))))) (node (node (node (node (node (lf 141837671120900) (lf 1056889) (lf 1062939679260966938) (lf 141837671120900)) (node (lf 1368103) (lf 9371765723749927010320) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 8043681228427855724584) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 16509837430) (lf 14832853149) (lf 14832853149))) (node (node (lf 614411) (lf 3195173) (lf 8707809048879858073636) (lf 614411)) (node (lf 97318524477583) (lf 6715425574329711493144) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 8855419042361449857082) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845))) (node (node (lf 82209907356971112272592904) (lf 3162451) (lf 9224281872839343685702) (lf 82209907356971112272592904)) (node (lf 16577405111) (lf 7895981168451274506268) (lf 16577405111) (lf 16577405111)) (node (lf 16174948553) (lf 882782501436162060) (lf 16174948553) (lf 16174948553)) (node (lf 16577896691) (lf 115458116829196) (lf 16577896691) (lf 16577896691))) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 7379508364282998194206) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571222) (lf 1157536165915082788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259286072) (lf 135249460641806) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 1155205) (lf 3326211) (lf 1126007667169984538) (lf 1155205)) (node (lf 22542605918217) (lf 8043483061248158040088) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664488512367419398) (lf 9298077842039919706156) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6375989279) (lf 6124958618387998687240) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787531) (lf 3260715) (lf 7453376409769309945894) (lf 112709673787531)) (node (lf 7583703081) (lf 7896044216647034552344) (lf 7583703081) (lf 7583703081)) (node (lf 114912724033677) (lf 9298276018015710412876) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 7231799293808627335180) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295441541) (lf 3375457) (lf 129755928952906) (lf 14295441541)) (node (lf 8120639543) (lf 7527109337371195686940) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 738678859104550926) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768820) (lf 82472901722126) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 990895282853224588) (lf 900827138461597726) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 7527172388865490616350) (lf 12819292319) (lf 12819292319)) (node (lf 14564384969) (lf 11140382753) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140411) (lf 7453223278585886048278) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 1122313) (lf 3326223) (lf 16509747226) (lf 1122313)) (node (lf 828759099802157192) (lf 9371657641756916432920) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 110514274869385) (lf 9372026949020989390894) (lf 110514274869385) (lf 110514274869385)) (node (lf 761945) (lf 1107960283042889736) (lf 761945) (lf 761945))) (node (node (lf 1171471) (lf 3440961) (lf 129753513033766) (lf 1171471)) (node (lf 16241836212) (lf 7896161310237346398232) (lf 16241836212) (lf 16241836212)) (node (lf 12322848423588720590862) (lf 88520082333708) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057627309) (lf 7231862344203410636812) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256632915856673923078) (lf 3457393) (lf 135255768875116) (lf 10256632915856673923078)) (node (lf 16711622809) (lf 8855419025868775440412) (lf 16711622809) (lf 16711622809)) (node (lf 14832804037) (lf 909815645481811990) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618382004) (lf 7748371179367729233934) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 122608365592727) (lf 981897981551394894) (lf 122608365592727) (lf 122608365592727)) (node (lf 96718788214909369626001440) (lf 8043735266125826129950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694859) (lf 1107993271278157892) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084797) (lf 9076680872263355498518) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 110512261243017) (lf 3490073) (lf 9076680879959936892964) (lf 110512261243017)) (node (lf 103915460010125) (lf 7379472332187444281368) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 9371873831031705026614) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 7453376393276635529224) (lf 1777873) (lf 1777873))) (node (node (lf 113811198697611) (lf 3457353) (lf 115461874925636) (lf 113811198697611)) (node (lf 16443154597) (lf 7822131141761518780444) (lf 16443154597) (lf 16443154597)) (node (lf 5436465225) (lf 10805641224) (lf 5436465225) (lf 5436465225)) (node (lf 15772278959) (lf 7748515293456293724172) (lf 15772278959) (lf 15772278959))) (node (node (lf 10330573028833030774792) (lf 3506553) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074925) (lf 9150341752166807830558) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748119) (lf 115459526115354) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538359) (lf 9224254820455253835790) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29140078370853) (lf 7379409277394614468624) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 7600869298665473605672) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126020867820241098) (lf 17248632906) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513899808129212) (lf 9224317875248083648534) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 13020250244) (lf 2105593) (lf 891803990382395418) (lf 13020250244)) (node (lf 2751782919) (lf 7600977371862391160848) (lf 2751782919) (lf 2751782919)) (node (lf 7822338331541218279556) (lf 9150512894450206359592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353229) (lf 1157559260491448428) (lf 16980353229) (lf 16980353229))) (node (node (lf 111060205011083) (lf 3326245) (lf 134151425392676) (lf 111060205011083)) (node (lf 12819226791) (lf 6863008534118911098904) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 9372026955618059157562) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974919) (lf 9224479997138087886856) (lf 974919) (lf 974919))) (node (node (lf 79724190736521) (lf 3293523) (lf 129755660517446) (lf 79724190736521)) (node (lf 12819292311) (lf 6862972507520915324956) (lf 12819292311) (lf 12819292311)) (node (lf 50033618231379) (lf 1157540562351046668) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846348531) (lf 9224317869750525509644) (lf 16846348531) (lf 16846348531))) (node (node (lf 10404369013426501148682) (lf 3539327) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341883) (lf 8043600158137004769310) (lf 8523341883) (lf 8523341883)) (node (lf 1777753) (lf 1157554857613033508) (lf 1777753) (lf 1777753)) (node (lf 1153058410180837560) (lf 9076897040647423164430) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1613957) (lf 3482023) (lf 1062958370958917658) (lf 1613957)) (node (lf 97318121824421) (lf 6641539518842936737816) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661167575234) (lf 9372026947921477763116) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070927) (lf 78074452492296) (lf 14967070927) (lf 14967070927))) (node (node (lf 112709673787525) (lf 3440941) (lf 9002902911963730853926) (lf 112709673787525)) (node (lf 11879702673) (lf 8043681219631762702360) (lf 11879702673) (lf 11879702673)) (node (lf 130305886822541) (lf 9298276019115222040654) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441600868396) (lf 9076473701182937939980) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 98966516727940) (lf 3490145) (lf 9076861044835752968266) (lf 98966516727940)) (node (lf 3825541145) (lf 8043618171436002656284) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262509879364) (lf 891801246435426318) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576213) (lf 9224047654872394416142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 52228882915351) (lf 900827139132686376) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 8043681222930297585694) (lf 17114325151) (lf 17114325151)) (node (lf 16711885013) (lf 1062940782329954342) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 9224110709665224228886) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 22541129293829) (lf 3457297) (lf 7231871364596804927524) (lf 22541129293829)) (node (lf 163831125213194) (lf 6715371531134182948888) (lf 163831125213194) (lf 163831125213194)) (node (lf 119310502109321) (lf 8043618184630142189620) (lf 119310502109321) (lf 119310502109321)) (node (lf 1056857) (lf 90169080578056) (lf 1056857) (lf 1056857))) (node (node (lf 25840603766799) (lf 3547567) (lf 9076861025044543668262) (lf 25840603766799)) (node (lf 64325255864357) (lf 9371909843336049639448) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858267791) (lf 2105377) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 90169349013516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985504407) (lf 3178869) (lf 137455463252086) (lf 100615985504407)) (node (lf 4228341787) (lf 9372026939125384740892) (lf 4228341787) (lf 4228341787)) (node (lf 48934106587159) (lf 1157554856673509398) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 7231871352502177021966) (lf 2023543) (lf 2023543))) (node (node (lf 999903581619609742) (lf 1144052856904466556) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564833) (lf 9298140884738121613342) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357961290) (lf 909835987185123398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419772) (lf 108861718052886) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 900812294652502148) (lf 3277083) (lf 108862657576996) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 6641611576436974796824) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314800843) (lf 9371927874227233570870) (lf 129207314800843) (lf 129207314800843)) (node (lf 1712289) (lf 9002902895471056437256) (lf 1712289) (lf 1712289))) (node (node (lf 927837191354318991) (lf 3195211) (lf 9224317900536851087428) (lf 927837191354318991)) (node (lf 12685058213) (lf 9150296715071022415900) (lf 12685058213) (lf 12685058213)) (node (lf 7583965261) (lf 1107974028146950152) (lf 7583965261) (lf 7583965261)) (node (lf 131957100495022) (lf 7453376395475658784780) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 101715094462601) (lf 3244411) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 7527046288075924013086) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 1318938) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421719) (lf 8707754993589701623822) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1315075283132653572) (lf 9297870661063897497616) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1728707) (lf 7822239234749645635624) (lf 1728707) (lf 1728707)) (node (lf 6241869901) (lf 1126010968322555978) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634616894) (lf 137449020801046) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 4630585349) (lf 3195139) (lf 1062940778772611098) (lf 4630585349)) (node (lf 10846928735012546469894) (lf 5829873772398985314328) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1630279) (lf 9298140890235679752232) (lf 1630279) (lf 1630279)) (node (lf 6376087639) (lf 6124949611188743929864) (lf 6376087639) (lf 6376087639))) (node (node (lf 42333143965709) (lf 3309863) (lf 9224480012531250675748) (lf 42333143965709)) (node (lf 3288719405) (lf 7822239225953552613400) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323595) (lf 9150548940839411433544) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941739) (lf 7453124193896525578252) (lf 1941739) (lf 1941739))) (node (node (lf 114910844559501) (lf 3473749) (lf 9003074066341757288518) (lf 114910844559501)) (node (lf 16577388695) (lf 8043564128240474112028) (lf 16577388695) (lf 16577388695)) (node (lf 185823505596499) (lf 1157554856002420748) (lf 185823505596499) (lf 185823505596499)) (node (lf 2056435) (lf 137448349712396) (lf 2056435) (lf 2056435))) (node (node (lf 51131384569883) (lf 878294296514854936) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228243487) (lf 7600896314765679738910) (lf 4228243487) (lf 4228243487)) (node (lf 5973401625) (lf 1157562554194542628) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 882787994900316182) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 13556596762) (lf 2617319431)) (node (lf 101716168335497) (lf 7526983234382605828120) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 8043618181331607306286) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587351) (lf 7231799291609604079624) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552835717) (lf 3522863) (lf 111061815083046) (lf 112711552835717)) (node (lf 11879653521) (lf 7600977376260437671960) (lf 11879653521) (lf 11879653521)) (node (lf 8707800064226900869260) (lf 9372026971011221946454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 882782497342177292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 116560313417860) (lf 3178861) (lf 129756465823826) (lf 116560313417860)) (node (lf 12416639145) (lf 9371783744745506291740) (lf 12416639145) (lf 12416639145)) (node (lf 14564368595) (lf 17248141326) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028021) (lf 891790796242763790) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 34636696838159) (lf 963877534318641198) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 7822338308443889827870) (lf 516145) (lf 516145)) (node (lf 16711884953) (lf 1125991177113255974) (lf 16711884953) (lf 16711884953)) (node (lf 138004481663163) (lf 91269531746326) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 40134926016521) (lf 3211543) (lf 91270471270436) (lf 40134926016521)) (node (lf 3020201997) (lf 7600815246673852039192) (lf 3020201997) (lf 3020201997)) (node (lf 972888033719779464) (lf 9372026952319524274228) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1827033) (lf 7748380183268449107976) (lf 1827033) (lf 1827033))) (node (node (lf 43433863667727) (lf 3260741) (lf 108864805060676) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 6198817663272125448220) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 113813078204559) (lf 725157614459142152) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368015970476) (lf 9224110704167666089996) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100066162573463) (lf 3342709) (lf 100066162573463) (lf 100066162573463)) (node (lf 16845873339) (lf 6641584558137745408030) (lf 16845873339) (lf 16845873339)) (node (lf 47834326425623) (lf 141298250317850) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 91268994875406) (lf 8121147479) (lf 8121147479))) (node (node (lf 270365) (lf 6420169578360718196752) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 9372080983420424912926) (lf 1548449) (lf 1548449)) (node (lf 122610245066955) (lf 13288874054) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245805) (lf 9224263832052555104278) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1812045835) (lf 3391773) (lf 9224263839749136498724) (lf 1812045835)) (node (lf 1062952877763625100) (lf 7527055291976643887128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8634004080183119200394) (lf 7896107285733515526202) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876163) (lf 111059801817096) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854093) (lf 3342667) (lf 137452107808836) (lf 26939175854093)) (node (lf 31339772698647) (lf 6420223628153316507676) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965201) (lf 1157507577001721868) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132188794928) (lf 9002902897670079692812) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7969822190145161576584) (lf 3375485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 9150359766565317345310) (lf 12685107357) (lf 12685107357)) (node (lf 118211661586583) (lf 135250735710234) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371822262) (lf 8707773007988211138574) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 125905692598437) (lf 6420241635954756255760) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459208065542299652) (lf 9371765736944066543656) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369941) (lf 17248698450) (lf 8389369941) (lf 8389369941)) (node (lf 17114816735) (lf 9224470997635414523926) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 9463472261) (lf 3260675) (lf 909834881834975258) (lf 9463472261)) (node (lf 11678318759) (lf 6862891440528599253016) (lf 11678318759) (lf 11678318759)) (node (lf 5839118407) (lf 9371765739143089799212) (lf 5839118407) (lf 5839118407)) (node (lf 6376054863) (lf 76974940848136) (lf 6376054863) (lf 6376054863))) (node (node (lf 81000834017446539126980612) (lf 3522857) (lf 107763280150566) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 9297978751853001097240) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 9298140910026889052236) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925323) (lf 9076437672385918910476) (lf 1925323) (lf 1925323))) (node (node (lf 7674638256168252833928) (lf 3539287) (lf 9224471024023693590598) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 7379517370382741323804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1089988771796639938) (lf 1125988426924900364) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 68727597867061) (lf 6124994650483552600078) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736280076) (lf 878288799225069596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 8855274911780210950174) (lf 12819325103) (lf 12819325103)) (node (lf 8120901705) (lf 891803994342080550) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936633724986) (lf 1107967979624284182) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 4764852231) (lf 3326221) (lf 1108000964973576218) (lf 4764852231)) (node (lf 828759099802173604) (lf 8043492068447412797464) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12101460473106039095304) (lf 7896107279136445759534) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114587295) (lf 747672307484540936) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046280383705464964) (lf 3359035) (lf 115459861659686) (lf 7527046280383705464964)) (node (lf 16308953269) (lf 8043708241229526974488) (lf 16308953269) (lf 16308953269)) (node (lf 1695823) (lf 9372081016405773746266) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 1062926485121351692) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650343447) (lf 3285391) (lf 9076861049233799479378) (lf 30238650343447)) (node (lf 12416622745) (lf 9371864809538799108124) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 1125988427059118094) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 1107963581577773070) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86441664369572614550798358) (lf 1144021519950659638) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056829) (lf 9298077834343338311710) (lf 1056829) (lf 1056829)) (node (lf 67626206978075) (lf 17248583748) (lf 67626206978075) (lf 67626206978075)) (node (lf 9298289549712696230074) (lf 7305793441184017317910) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 110511187370117) (lf 3375385) (lf 7305793448880598712356) (lf 110511187370117)) (node (lf 90673421238059478307602444) (lf 9150341748868272947224) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033081294923) (lf 7822320307239519846454) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 7748515291257270468616) (lf 1810649) (lf 1810649))) (node (node (lf 81605370723245044522893318) (lf 3211591) (lf 7748542345840383574084) (lf 81605370723245044522893318)) (node (lf 12685058213) (lf 6862900449926877265948) (lf 12685058213) (lf 12685058213)) (node (lf 13893165199) (lf 882794046778015752) (lf 13893165199) (lf 13893165199)) (node (lf 17114734767) (lf 8707610877302113878028) (lf 17114734767) (lf 17114734767))) (node (node (lf 117659959279767) (lf 3408249) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094124085) (lf 7527028273677414498334) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215151174) (lf 108862456250394) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 7748515294555805351950) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319069) (lf 8043483056850111528976) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 7379481348182792060968) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675210) (lf 1107994370789785670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527037) (lf 9224281846451064619030) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 122891) (lf 3359007) (lf 9002920925262728740900) (lf 122891)) (node (lf 4228243495) (lf 8043564126041450856472) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 9371864826031473524794) (lf 44535388921925) (lf 44535388921925)) (node (lf 133056612303042) (lf 9002956938666584981512) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 26939175837705) (lf 3539277) (lf 7748542346939895201862) (lf 26939175837705)) (node (lf 65424633159703) (lf 6420241642551826022428) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448465) (lf 738667313360044044) (lf 14027448465) (lf 14027448465)) (node (lf 16175177905) (lf 111060070252556) (lf 16175177905) (lf 16175177905))) (node (node (lf 50029725442059) (lf 3473789) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091061) (lf 7895990176750040891422) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068439) (lf 882795697723179044) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440393817) (lf 9076743918260092289038) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 810742502202318980) (lf 9297933711458680799248) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907840344261) (lf 7527172394363048755240) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369885) (lf 17248911468) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 891802890870751258) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p40053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2c1ba91c920c2413c252821aa39309ec24f84af20a6086e10d8270a36b064407980110176094c0c081ab009a000c00091cf1c270bd40a388571032228c12748418e2e19fa17bc19102760054023801105ee172442086750e2e1c646fd91b5211521060c081ab009a000c00091d305ee17248e8800d030216ec0c881ab0276013407980c7002a004416582c723962104062847d239e000c00082512392228c25f84c11032215c0a4854d0a46384a420c051009a013c02380030002094c05691d908be037c42088191146092a8eccb5f146e2e9c19e91d783c216d40bb51d583c205da17bd1d1011606040cb81ab002a00448ea82f70cea1c5c85e908304460b9410282c304ce0e7c1ad51d5809a000c00091d385ea051c42b8819114609426c2c00304a6092a17bd1d1011600342f981810356013407e81db002a000c00082c705ca361412888a31032210442b80df029212fc30c854d05ee10c48354d8785960b1c1b991cf20a6420c6c38d8306b20b6c1f382ab04370acc10d51d1830206440d5804d01e6005c00a80110006000405d82530496228c40c884110ae037c0a382f5001e0fa41f583ed07de19f48e885c9098243528e8d061239f0b9416351cd87d2003a8e5c1dd074207228e4c0030002037c230884112da23ba8e3d187025e0c0c8d851c58e2e46a28e1c3e92383004400751bf8a2a46f623191bb91e2242a8dcc003031e1e7443891b7924625ca8dac2e5230e04bc10185b1068605da8d9c371120946c62d88176a35f0fb400751ad92b6210a8d5c3e923531a2c33f51a78aa6153c32951a58d16468e1f4906d8e2e3c6634e867e9da71fd43be4e13886241b2215c3eb085525be3fa869d0dd524de23e84628fe7200c31287f29243200c3f94905900a17fc1e381a1118a22564bd8876902b202437c83c7128e2524464464b900a2024357461f8a8214822e7c003031e21bc41088f308c9157e4bd89428aa3242c261c95b12dd0bde2ab85510b9e194c4908987124d065e0c881ab009a013c07d80fd03b6004c00a800300020a0444a82f505fe192c17b83bf06960da41b881970496228445188a7102a20644108937129e210442b886f01be05240c784bf083e187c2a684c30abe241470982c70e1a1c4c78c4e1385ca0ba47694d078d1219fa482c0f3002e005400889051a0e02f470991a307d20fac82f51a3a11a12bc36686bb20ce4686389867e9c2709ac00783e907d64362683c00d015a10c486b8d0720e60ba42a481369a0f09ac34591170a921052482c0c501762414393c00d0861157e393872b0b2a143c329855f124e246e4c3891a920b435c2579071095e1a2c42a911689872414357845f0df2130c4a08901930e240267fc3eb08610bde027804d03560a0444a82ff05ea005417b834906a60b0c16587130e2e0b9484b49518d5e228417dc96b126d0bde325804f009a06ac140889505f60bdc17f80fb01fa076c00980030002092c45188a7103224fc420885710de037c0a4818f083e187c2f981a110ea21dc41a882b1202246c46284c3078e1724327855e920b000c12688a1102a24dc359464b809e01340d58281112a0bec17b82ff05ea064407d81db01e6005c00980150022094c1b68d6505a6192c0d0887710f620ac41788c511620f1c12f8805100e202467f80c5120a11f43568939103a25443934cff9a0e33fc3458d1385ca0812482c809100a03cc00880c508fa241416583492336228440a89370d59241638687131c25215617982048c9706ac0268001009e0a0444a82ff05ee0bec42a814906da005400981db01f603f432086470c9617cc2fc85fd0bfe0f1c46188c5119220d4415882f123622b44a3825f0d261be42af86ad0a2a24dc4b5890690ab0db400a801303b603ec1298281032203f407980110006000442a885710b2205440c881d126e228c477884301be1a4c1288181120a068443b887b105620bc46288b1078e097c40288090d5a11f40628d12920b190432585fd078e45ec46684c3106624126b2c8b9117620ac41688c510f20f1c32581a0912b000410b8147112a216e49f885a9ac30f8c1ec8031005609e2073c2071022203440586630cb60f8c1e8869d0e2e1ee43dd85bb0692358437586ed097e09ec14a80e709b617841f7800f0022467c6b2517fa2fe11928cfc083104a457240dc81b000d35966b2919d810e11948b98250a33701fc1408250a31345f44364dd181124622414c829115520964548823800e20944114d61808a001434e880d10161c5c3dd83490f7216ec103881107c60f4437586ed097e09ec14a84db09be37446b0919988ca45cc8ae519792da21028cac02d001d464e4b6890891e3256c4785191803a07ca452c8a503de2074444488f9052223a8c7c885114146368b58906a2c3001c8b081f2921f248c487518b927e24328c4c02b001d461e0168136910b25ac442483992d620e28c2c02f0a8204da8c1c80f101a150c3a1518188c645fe00388f122fb256c40d517b810e118a8bcc01d03dd45de407880d05ce1d128bad16d07ed45ce4549171924623d28b7c48508c545b6476916b92d623428b4c80f101615d43ba51678112043c076516583e2458e0039161910a25ac409515f8112003a8aec08304a1237e4b688dea2b7256c452489392da224a8acc4f3054e1be28abc42908a1) (ReplayFast.packedGroup 6 0x9240c4521386461d7c908c3c71242483e461920d930e26128e9c4fb0ce216b409a508b802a000c0008801101620344078a47148a290c1b5871f065a0b5c45c882b118a0f1c1c783950312051c841c86b175b25b442b4b879002202c406880f148e2914521839916db0dac1968a258e3e47aa0e4c047002a005c0ed80fd01f6013c02680510356065c4d3813b018e07740e481cb074e0eac1d791d3070e0f2432a86570cb218e431e8a1d034e2db45c3880305a628948418bad1496034c52b508394ea034c5554bad879a011c5d68d65844608f25d9c7550ebe2b2a5d8d08b0b92420a5d6c12b008e00440fc8bab19fe114a5d5c3e9239a02ac20a42d386be0c8c1e38d6505a52e9e4bd88b8970f2a140698ac496db29c40698a94944b29bc0698a8a943b28740698a24934f04ec06381e123aa163c32b865f0cd216c42da85b70b56072c5ae8bad17562ec4570880702422e1c390832d134e2d6c2fa85f7174e2ecc1c283e7034e0e1c05c8b6d06ce47ae16b83c71acb22e44bd88c496b7201c2988913105624a44af86530ab61e124d3c2b3055a2db4410836705ae22e441588c505060f1a0cbc1ab0276013402780fb03b6031c0098015032e1e444d3832107960f4c8ee8b5b14520cf419b8a2f146235941ad91ce96b70f4c1e5834323d60d6c5ad51e98b661e328efc5151daf063c485886d92b621b24d3c047009a04ec8ef81ab00a20044009801703b603f40278197134e3b5c0ed81ab0276477c4d38a29079a086c8fd4ed7808e01348ef8191241647a41b98ed6a417004409751e98f220d6c76bc3531465269e0c8813b23aa16c42da91e9026e2d741e6821b85ca091a0cbc197032206ac09d8051009a013c07e81db018e005c00980150022086c4d383cb07a60f6c1ef91dd241628a451a833d145e0da490682311dae3b1a906ca2f06d2064476c8ed79dae04e2905c3db07a60cfc1a18339241607fc1108ec4a41709bc10192098d0a09d2903c59b0a6148161ac8717061a0b1276bc54707fa152451b85fd034221ec41788fb09261a8c3f48a450d4a2904680c5070e09269e0088047002a004c00b81db01fa013c0268051032e086c09d91df1a0206440d589a71dae04ba901c6990db148061b6854707fa28dc2fe81a110f620bc458825f0d461aac3f48a449daf0b9476b91f51d8947ee0c8812ea3eb0d641868ed18e2e0b2a4d3c191027647542c785b10b6a16dc2d58137134e2d745d68bab176217e44038ed116da0db48fa4ed1879a0f240fa8ec704f2104c366840e9a0306ac0c891e9145228d48fd812f145604c417282e11a0233f47638ed707ce0ff420082b9146e29043548ed123ff1a6436a51fd9a0233f41f351fb825e47e6159837b03ea09ba8fbc375059147a60c8813b23aa47a42c785b10b6a16dc2d58b6d175a2eac5d8836d0bf2201c8fac1a110ee21e4415882d125224548d3852a9acb0da46b24d979b2a365c1f351f383c2475433483e6a3e307d412351ef83420b5c43c89631175477e06381dd23be07228f6c0ad001d477e8e9818123bd47ae1b18321067e0d0c19c8b5716b235961c48d6505a547a60f091d50cd216c42da813716ba479e1bd82b307cd47963428204a3c7088c12251e18d0a1a2c25951df879e031c0e583ab0cae18cc31e91d514fe034c55f51dd83ba07228edc5ad0a0247661fe845aa3a70f3c06381cb07420eac32b863d23aa2a940698a72a39f2d6c1a18a32a38f21f41e388311195470e30787e8981729848eb8c0aa36b07740f08a28a3631fe437651af831e24dc127519387d6003a6c2c2eb0462080a410cb7d23ae28b230fc3e90c3d086e10d8191035604ec0268015008e004400088210cea1c4c38b87191b0a425c84585590292145c8c988569b0b0b94097918704060d0c6f7493790de24fc4534821a35e086c0c881ab009a000c000882101a624dc17a814710ae20644778464926f0b2c1a485ce9043013407980110006000441082f5028e215c40c88a311de24dc001825304992086079801100060b2c1a4818f10de208445388f31b0a24de49b80c49b0b0d246c251af802a46c48d7808b20f546be8d88017002a00448e191af20c146c610d81ab009a000c00091cf05ea051c42b881910d6063c1a482f785ca0b2210dc197032204ec00a80470022086c2e482f70cea1c5c38c908b218a0b94101812f230e08c46f7c5b123a90bde10d85c905ee034c13d81810b76065c0c881ab027601340638017002a011c0088def001a46d48d88d7f209e418c290853704460c0c18691d5039204bc15e8a32a363034c13d804d01e600540088003000246c430f822320a946d60d5819103020bdc069821b009a03cc00880030002473c8d8c2f5028e215c40c88a311de46d4062847d08c1384e172812e9bdf03cc00880bb017a094c23e80031b0f1184689d173049d086e17b827b032e064409d8015008e004410d87171b0e022c85e8def210646c46894d878cfa003a689d0bd1bde087417282311c25086e0c08197032206ac09d8017002a011c008821b0116361c83d91cf1a261a2c6dd909b23630b948e34e13825e46c48c34d87809a0054001800104a6384c6c351d18d0619fa8dac2532391086e17b8181032e06440d5804d01e6005c00a80110006000405d80bd04a646d4709821aa393000c127421b84f6)) (q (ReplayFast.packedGroup 6 0x54023801123b604ba8f2c4fb23ca19c2538ca31019e29c290dc2df07cd483e0688a78a3b703cc09891db1aae33ec6ae81f507fa03128edc0f3192a476c06291e385ca3aca64ac1f51aaa479a61dc26707cd2d8609d8047002247542d88b61079a091c17281368a3b147428f87150bc92d86023813b0396051c02880170026005400891d50b6a16c407980c7187604dc5b08ba8987747542d585b50b6219a4333865703c204dc8f38c9501760034045842f09c52ea65d480d301a22df25d4cba9019e30ea5b0c2ad16c247ca64aceb31d6e07e442bc3e90825072e09d80c710ae072a45fc7ef0e47483c1e341cb8e46077409d804d009e031c64a83ab117e292c06981cb14ad2eae812900903f22eaa45fcc9507560e9c02383cd23c5072e31e81ca86ab288455a8aa31522200c1b1819910ea21dc41a882b117e23141e3832715620d543c887990f2a2abc55987370c0a1f92459c8b31569484e0ee81caa3cb111427151c789c61a7c3764c958276031c8ee4c5f863e314638982c896c30bbc123472d8f1e1e34396877c96bf29940698a6a95a7200c4038ad2948320cc49948b3900621ae5488a890a5e2a8a391c13b018e011c39188578796477240cc22105291ea641689608337066c3d3c65310ee25ec494472383ba04ec8ea8657039514ae64a8c5118be201c16941978bda065a247d1c703310bf62f586070c1a28fc51d81978c2e14aa0a3c1db01fa03ec027804d0356065c0a380c702760f2c8ee82fd14520d1452180010006005419e8a2f066e28c4403852f031221ac40c8857029216548e78a1707be0f4c190848f03921c6c390871f1476291430687e50f520b1a297c38905a5123e0ed80fd01f6013c02681ab032e051c063813b0796477417e8a29067a28bc50b83dd07a600441b3836b1456291430981a7077f02a44ca800e85fb0f4c1908017002a000c000833f06860ce41a38ad716b22d5c5b3812316c21c842cd81c906ce0d7c5a98189076221ac5af88190bea215c5ad81488393201c16b88b9105623144af83c705fa1e120a3c1470f4e0f441e683c90356013402380150026005c0ed80fd01f6013c0288197134e072450b81df146a28a40958a3b23e228ac2478a370a5e0dbc1df8a450c26069a297c5f5243a290428387050d4622ca1dfc0f3091e00440238015002e013402881db01fa03ec02781ab032e269c0e48a1714521e9c1e6814723e202fc04581a5025628ec51b85f5145604ec0018001077e0d841b78a33031229141d1839f10d6291c410881901a6215c51c81490c4214ac51f862f0f561792247c1ab009a011c00a801703b603f407d804f00a2065c4d381c90022285c3d383c903be265490d43b183be184405c81a6828f011c00a8013002e076c07e80fb009e013402881ab032e269c0e48a3502761e9c517921f1042034c51c84fb07a20f341e48a1703be28a4008814714560d9c1d88a412426474c0d3860d0c2228ec90e8a368763091c8f28704828f1e9c1e481ab009a011c00a8013002e076c07e80fb009e01440cb89a70392285c0ef92211476051c0d385eb0c0e18443098a3f146e291491288050e46489c3cb87d112fa25fc416882f122a23ec29785c9091d051e0d5804d0392011c00a801703b603f407d804f00a2065c4d39221147628d409d87a7243e20840698a3909f60f4450b81df000600040d280b9146e17d49129227069248a452383b110060bd40a38857103221ac0c5861b0a5628f42d386350ce114ae2c8850f0ca614ac916c929245725ec489522989f60f441c383a90c7628c433882d30b66201c5215227870e000c0008a3303120e741d1886b1462291c40c83231006215c1e3814911961644310892f906224bc329521f873e487c51952258bea1e9c1c381c9008e0054009801703b603f407d804f009a01440d58197134e04ec0018001077e0d7c5198189073a0e8c1cf886b1462291c410881901a6215c0a485910c421d7c3298927125220d4415898511f21fbc24792238b9a173a910c7a7079206ac0268047002a005c0ed80fd01f6013c0288197134e072450b81df132a004430681a70152003a90fc387074a0eb45188a472117200c16947a78356013402380150026005c0ed80fd01f6013c0288197134e072450b908b06fa077c5148995002204ac51d9217145622bc1f382b914821e9c90e8a372437184490d81a6a43b17d435488b2a43702ac00752198cae138a3d3c047009a013c5148a1706fa077c1f382ad0572485c515836106de28cc522861305d21fa43f286990f4e1bb2457c80d101e20445228a43148217dc1b7871d0b361a9c298825f122a258c4575217856647c2845c1ab009a011c00a8013002e076c07e80fb009e01440cb89a7039228bc51a8a29142e0044845835d07aa0e041c28a2b148a23f451b8501242a116c1ff8205048d48562c785a70b6616b451e8a4314760cb439085f716b523f62fd86ab1167097c24988b3126223f2845c1db01f601340d58197008e0054009801701fa013c02889a7039228bc8458a1703be28d4514813b00220f9c15982b9055a28ac520882106ce20240698a392426474c0d385eb0c1a18443098a3b146e291439186ab04be1f54458894912fd474e0ef81a523a5484e40483670006000430a863b0c6a291c51e83992426051c42b881910d6) (q (ReplayFast.packedGroup 6 0x332a532c2ad03be051454e8a6514332ad41f34821957a269c555481d855a286441084fb103a20644d381df14e62a6456588070a5e2a9c1bb839f07ce202c3bd8acf0eaa35e2539c145153a2994539880b15421dec3a98d7894e7077c1f383ad073e2a8454787530fe62a6c537c607241d2996196880706ba0e141e38a9f118a1c7c512c82b117f22e416b4821855a077c4d38a95064628944108ac1100e14bc552837707ce203445f8ac2944b0eb41cf8ac521162a9250cca8b103222c65468145134e2a1a40ec2ad101e1e3c41088190f1a1c1c1d683a50ef9185606781df0276076c0638c9514de13ec30a858f0cae197c33485a70b6616b453e8a8114f6201c1968721032e2d6c53f85f70bea2a0c53b846723ca12d425980b90d9208147fe461589f6033c0dc81b703b618545408807065a206453e814514e222c440e880d150622fe1b58a24903b077c40e86709163181c3068a7f032e29ea40ec32d100e18bc31d8a7f150a1d4c3f98a73136a0acc4588a648fe70cb440388be8c2b13ec06781b9036e077c0ed80c7101e1e3c40c878d08b61c6c53e874f0d0e05149008a7114fe1dac5428803032e29ec39a861515050bf60088047002a005c07e80fb009e013402881cb03360b4c0a381db145e0bf413d82ad243e269c51887f3148616cc41047f38336077c0e5804d01f6076c00a80030002201c196852f0fe628cc06f837710860f9c40e880d10b229140a4836b0e3e16540e449a7855a086412247f3865a201c0ef852f14660ddc1f3880b101a291c52283950eaa0dac39187f29043077c407878f07ce091c344838104090bf609d81db018e325417e88208c2b0dac2f887930a571fbc3e88985130e25da17eca2f170e077c17e86570cbe4854522838523a6069a1aac5f5076228da17ec1df145e2e1c1aa8a43100e13ec40c8a3d0a56185417e86708c2b0cb440386150c5e18ec51f8a470ea60e644d389b5146622fe1af8799117d26d60ef8377073a0f9a4d3c399065a201c1598a2b11630d9c908481989f622c2295ca2f03be2e1c1aa8a43100e28c42978a33065a13ec51e85950a5628ec3908b5b032e17ac9078a3e8a57290c5188a3d0eb213ec0ef860d0ce218ec3bd83770c1a077c0d39009204a473420080a904090d5627d89950b661e3c22d84590f1a1a1c2a484290e0e480451d8a3d0a3628fc2878d69032d0b4e09d81db23aa475c09081230b1e195c32f85b70b560d5406781b710320ab429589b5134e0b4c191832d18c126d61d2821918bd0b4e4d389b505a6201c64b814518c114ae1bb839f23e50b4e169852b06be318439091ea936b316c0a28c76934f312c0a28c529033076c5d48c3d187e26d461a8c430e420cb44038b5b032e17d46208c390a3b119c247c51d0bc10d560c889a68337066c1ed83cb0642072c0a3804d009e03ec0ed80c700260d5456b8a291432033c0db80d11496295c5ee848f06d2293419a881897bb200c3748a6295af0c84063833f06720d1c56b83db079620625aac3d307960d6c57bc717058d2b5e0ed8ad7019e06dc5ee8af71aae2f8256bcad716ae2d9c5ac8b5506d2201c1c8848e9aaf0da4403848e8f07034c0688a2c86ab066c1a1833d2415066e0e5814702760144026804f01fa076c009804706aa1e0c5298b5d15f647540dc858f0b6216dc6018c090bf2201c0cd478386aa072c0a3813b009a013c07d80fd03b603cc063801700260054023801123ae28a406781b703720344525878314ad332e1cf83e6943b1c2433f47838276475c5148783143929461558274943b3acc75b868b05ca080a3c1c13b23ae1e0c27d83a5149e051452d85a7116310a422c47838276475c50c812f1aae29441b1819910ee21ec415882f118a24a4458813b23ae28640978d5714a20d8c27d8131244a022c8d382ab143a02b4665854914aa20044078d750bfa0f1c52f87830ca5469e52480c504be0ff430486a30965332e04584fb055628741bd80ad23b60f9c2a08a5509c6359c66585fd0852469c52d4d5786e604c41728d551aae3ff41f383fd05560312912c5ad09f6464c05e922187fa114a907c62f0ce1325664a8a78a4030fa427d862f1876479433884670b5a10528f1c62d0ce134064088d00a3b7196c32e83e69abb0ff430484b48e0b20443824c9581a603444104c3b8c02180c20a4b618e1e3c62459c3ad073e0e944594a799472033c53c4b5f8502085a533c8c5078d28766ae8ffd1d6e356c61d435596c2072c0a38051009a03ec0ed8013002a299c1c383c907a2287451a80cf14ea0eb41cf83a506aa22ca50ecc9514ce2d840a380f3002e004c00a8047002228748f184fb026216b41e883cf23b63ff422981f5018a182426e8670943b2d840088131192a299c1e681cb028e013407d80170026005402392211d663adc0fa82f3156a0f441e481db143a2d7c90080cf241d488609885ad07a20f3c07991db1ffa07d417980bb018a003428086090ce2114c2a5856f0861476e1e683fd23e2031264acb6124152ad614782449557051454a4a6796c2072c0a38051009a03ec0ed80c70026005400891db146a288406781b70372034453a8aab025e2ad453381f51aae325255ac2ad06da066443a8877106a20ac4c288c5052a08643748a91156a200c49082f9078d48761338204a3b72d840a380170026) (ReplayFast.packedGroup 6 0x201c5aa886a83930d1419b833d07be0c841df852b091e0d544108a99151a2b2c2cd872103920d9c1b58a6d159a0d145658337153226741ed83d307960a5411886e904de09c43bd8acf01721b2c3aa841520cd123e1a28337067a0f6c1e983cb0642266c5458a9515822aec2cd872103920d9c1b58a6b091e2b0a295c1df0a9a05144108a95150e2a742cd872116b613ec40385eb0bee17d43968a9f152618bc23391e5096a12cc37480b90d921dec55082050ea640221dfc345066e0cf42d6852b0dce206454c8a8d1596201c29783bf154d1b9e1a28337067a2a2c54a8ac1100e14bc1df8aa48a5716b43068345066e0cf41ef81df028a2a545438a9d09f618543388a9b0c762a843a987f3077e2a3a28ec345066e0cf40ed8a2f1462290c403852f077e473a247c295046209bc13880b90d9610547fe43bf866e0cf45aa42fd866e0b4c3c18a7114f20bf4067814514ea29f41aac5a710310bf6169878314f20cdc5388345067a0f7c1e9832103b628d45178a43100e0bf451d859b0e4207241b38a2b077e169c51e835516b50efe27d88190c2a28f40cb8a3e85fb1e0c53c84fb066e29c41a283df03be18342d68671103218ec51e8a470ef61d7c306833d07a6077c0d39025201210041df820485a7076c19f834306720d1c16981b901a20bf45f28beb1812201c2978b5517f10bf61a3833906860cfc1ef83210b6a048c17e84fb0c2a123c40c8be9182a304460988070b361c842f6881c891f05145f98be317de2fd42f6859b0e422d6a17ecc0f17ce2fb4403852f16aa2fea169c34706720d0c19f8b5716b22d9c403852f16aa473a10dc19b0396051c09d8051009a013c07d80fd03b603cc063801700260054023801104360b4c5148a53019e06dc0dc80d11496295c17e848f100220344078c0b14be04ac4c28a58891f0df44cb81df17ba04ac52c83870cae197c2d38a5b028a065c5278a5d074a0f9c15581df091e069c2388467017d0bf609d8a4d05fa2004406880f18162db452f42fd949a294c27d899703be04ec5ee82fd14b20e1c2c786570cbe169c2d98a5b14be05140cb832d0e42293c52e8b5b074a17dc2fa8a6114aa0e1423383e723ca12cc37382890d9219fc389831e870f296427d8615103229740cb8a5a85fb294c2d68a4d14a613ec0ef813b0c1a19c431d863514c6296c4018145149e0e9417e83e7055607fc5248367070e297c196875324210e1e7fe85490f1d0bf6529835d07020e140ff8a49181623f452a83fd1ff90b4e09d81db23aa475c09081230b1e195c32f85b70b562d744d78be51806302460280d10e42201c196819718022d6c60385f50a3a2ffa10dc19b03960144026804f01f603f40ed80c7002e005402382d305fa28d406781b714ea0e1c156821a870f0ab40ef8a8911660e1c1f38801101a203c5598b6d15610e1e45982ad06ee0e14559880510d60c8e10c829485fb004402380150026005c07e80fb009e013402881cb03360b4c0ef814702760bf41be8323070e195c32f86690b4e16cc2d6852b055a2862295c0cf0276076c64a899914fa2a0453d8807032e22bc53f438781a206e40db81db070e14ac400880d101e04ac458881915822b0c55d89858b362612458c9a7101e202c3bd88b115322b3c5d98d789163203c4058663028a2a8454e875314dd208654b8145158d14ae156837d03be0f9c1d6839f074a14ac569882110322b145528a9515821d540958abb0b3622c455f86070c5a19c42808a65156d20861be81df055a0f9c1d6839f074a14ac569882109f61854095872d15322b2c5678aa7158e2b242cd8bb311611cb60a28a97032e2a6a295c78f0e761cb43c6871b0e6e20643a78ac3158a2a9455d88050a550e1e0dc80cf0276076c64a881914fa04ac53d8591070e2004406880f15062a044c2c71d0bee2076329922d0a610e1e27d861514fe065c402880715062a0439b878e86470df40ef81db132a207415689a714620c8c32b865f0cd2169c2d985ad07ce28f45218a3b075a201c3ac81970ef628fc0ef81a7091e409404591cc864726544d38a31070e28e440c832314790e1e4d38a31055a0e1c400880b101a203c5238a45148618941ca83270eaa24844c2883511860f1c1b791f114550e1e4d38a31055a0df40ef83e7070e0eb41cf8a47146618945398a7714861d540958a3b0b3628dc4588a3f0c0e478a458c8030bda1e6432988b10fdd29de401878f0e761e3438d873714761d3c522852b86ca1e542fb852a94e70df40ef82ad07ce0eb45238803134e28c451e875f0e5a1dec0958a3b032e28fc3038a6f86fa077c5d581a6946f18944018501146e29962fa8653124222c69068926903b26540ed8c95103a195c32f85a70b6616b451e8a431476201c0cb8a3f115f003c238848e903b13ec40c8a3d103a290c403812b1476065c51f8615115e485c515481d89f6203c3c7873b0c2a1cdc51d8a3f148a20140cb43238646290c3ac881d10161dec6bc481d932a206451e83231486201c27d8615147e065c0958a3a8c2b077c537432389f6077c407878f0e5a1cec39c845b0c761054308867085fb00440238015002e03f407d804f009a01440e5819b05a6051c0ed82fd036e06e40688615103a163c33485a70b6616b445889a7055a077c5328a9915962b1c19188070e4214bc0e48aa706ba)))) (q (q (ReplayFast.packedGroup 6 0x21ac0ec884d164602c450382a9021921ae048880b102231c44078c73024a318c2cf880d18ea200443588fd0d4a281c05a8c648a5f1c6c201880b102231c44078c73024a318c2cf843d101a31d433686631bfe1a9c3528c1f18ca14bc25e8091016a02e45038b2311fa0ccc1968aa1130b04a4626452f8a92100e405881118e2203c6398125087a203463a89bf18d21c74201852f1ac2244e60f86e78d4e37fa297c4130d0e3802201c80b18d2198c336843d1016203463a881118e20494631840318ca12f4259808b137e37fc3538999183d100e35283f31b85049621e880b101e31cc4088c71101a31d43368669024a011c2978c650d4a100c634871d1c1e116c407880d0d0e1c343a144038cda0494023866908b2244c20186e7133a2612373c80b0a5e319409280470cda0f941f1811f0dce281a4cec80b102231c44068c750a5e31943528125008e10f433683e507c602240288d73023a34e45c88a07035603446a78c670852057a489c125008e19a4336845a8a5f0494023866d0cd24764297490d804e003a297c80b102231c44078c730a5e2fdc198843d101a31d44df88010cda198c634871d0b3617dc3c4895f1056244c48686a7183e14c41f884b3097a022c4ccc0b7001d14be0928047087a203c406866d0cd20f8c1ef852f1332383c22d824707fa0ffc179874c9337005c1fb4999887a202c4078c73101a31d44df866d0cc61c7463483fd096612f44cbc027132b022c007452f824a011c33686690a5e116a4c2c80b137e003a47ec80d101631d41b885ff102231c427b82a903b6203c639880107ca1e244af8961105620b443b884d1256067c08486530366031c0288b908a5f20344058c7507fa31a42fb880f18e6166c38e83ff102231c409280470d4e307c40c8a0709ee076c21e880107ca0f8c1ef83d9048e09140fa8223189a1d341b5829104ea34ec29780b9164635d4028819703662e42373c80b102231c44068c750d4a10f433183e507b2345c04b86e691670434426882d10c6059a0ddc13b101a202c63a88010cb60f941e885ff06e2194c1e381bb039a2e42092c43d10162044638880d18ea19b4331890d0d4e1a9460f8c65024a23f445984bd012202d405c8a071646076c15485ff06e21d4c425882b10ee0682092c80b102231c44068c750d4a31943538c1f087a203c63989bf07c60f641988333065a2fdc5508c4d03ea04948f6827891fb33a4405880f18e631a42cd880d18ea1c74400878912ca20bc44e8961105a21344088c71121a1a9463286a7183e10f4336866307c60f6447e8753097a09e41ff81e51c0208b43a681f517ed1d4e04880b5140e076c3a9490d887a37fa47ec2a705522fdc0328a06916710f4405881118e2203463a83fd115f31943528dfe8ea713dc086443d9016203c639880d18ea20041ec83d10d4610f433a86810eee333c7048e010f021c7438f877f18d23134095812916460b2c55085ff06e21d4c0b38861105625e43e9875f8f220d6a3a9c80b101a31d44078c73087a1a04700871d18d21c7c62686830cd204a455086850cda0f8c1ef80470ea510f634b86a31016203c639881118e2203463a88010cd2198c32d86d30da21d7c21e86470c9a16542cd859f0b4631ac6348c6315420ff42a5871b024604a4591874506e21c1c3ea858712f205a441588191286281c15486fa887b1d7c408880d0d2e1b44351880b101e31cc63a88010cd2198c32d88af0e361c7438f8c69189a152c094812b07e212741fe8aa11646318c0ec85ff06e210f4415887712f206743e985e118de172c2e68de2887b202c4088c7109e6203c639833303b22004334865b10c2238c4af8163087a1e1c09d855d0e9e161c63548af8d46202c4078c73102231c44068c75100219b41f283e3115e2c8c0eb85ff06e221ac3ea83c106620ccc4bc898117ee2a844158831128621f437d81a109e613dc0488c63140e019c08f48af9022203434b86d10da61a8c405880f18e631c440088af0f12257c4b08967105620b44188979128a219c4598aa103b2059c0238819140e236615484f70df522ce406880b18ea2004091812118d231342fb88b186d61f52457c333065a2a840908c4c90d70dc42ff87890faa20864af881d92f625e240cc66d07ca0f8c05a811e8fe700741fd87a791b6223c0f94783911a1dee49188d88ebf1a5c40589bf0e3219fa3aac83310d11d4e22d824718c601645fb472d8bfe0682390cd1704ae363a373c1a7164517ae34e87bc8a5f34ec405866d07ca0f8c676811d01ea281a295c675059514760408460891f1a243869176877f204440686970da10e1e28b8367800e243449f881e86ab19b4334802b003e116a190c57719fd0bf62e3851485a7202c31d86708437181c0d341cb8742073a0e4c1c906ca0d8458541c996020dbc59a419b8a0248820cbc7a70341051e32d880b238d01461e8865b039d013e028804d009e03ec07e81db018e005c00a80470022051c0e5819b03be086c19083df05a607245148a53019e03445258a5717ba13ec17e8a59070e163c32b865f0b4e16cc52d8a5f028a065c5278a5d066a29343908b5b0bea295423391e5096a02e40ff8ffc85fb13ec1ef81df0c1a16b4338863514b6051452783db07960c0c14a41c985a6076c063833d066e0d1417e851d036e06e406881c91562) (ReplayFast.packedGroup 6 0x330432d83d1011207445ea8107169e08a60918833015602a465980b10dae30bc38e81bd8d56383a083c1d50112011c048880d10162044661880f198220041f183d10bfe0dc45088877105622644628107185e06f460c8331053e0f1c1cb8393071a311c05c8c8f052a081c15e822903ce315a0dec80b101e2044660806700c2326450982a10379041e406880b1022330c2ff81d50122284443b882b11c6212c0458089008e203c660866d0cb602940568a13016213c40868107054a034460c8cad00ce138c64c84170b3e10fa0dec8111016203466185ff09ea20042cf81d71252194c3118cb7118a212c1b8866907be0434084804700aa06f456883c723aa0c9c0a980b8947b2044405866d0cc60f941f183d9096a11b40468469197a046c0d38051195a284c5a78bd501a205ec6924a3b8d4612f251cc3330f0a059c4b38a379262219a518c6970da528be046800e9457204440582910dd928a6408880b0d2e1baa512c15323a9286623e83be94230dc40d048b18e3e22c237dc6fb1b7d281e408880f101a1a043a186790da527161f183df23e126fe32989af90c6258c495482f905e213a4cec6970dd926161f4868312db00bc20a496185d210f24acc1670e9a068240cc96d12b114be058848f05d2206429786a51bfd1cb60b4815a8df71bec67446a59022203440586a50e5a330a45fc80f101a1c341748744915b047c50948538d12080a419c80f101a048c090843c8f0716143ba472d8d5230ca352c81110161a9237dc4391bb50166408880b15a2306464c805919d11a9635286ab185d1b9e38f836b05aa1e2445c897b12bd1b6e3c181f08abf20cc42942a3844e36b212fc05319d107f60d58d36816302c436d852f0db6202c4068cab102207f465240b18db6202c4068cab1022329405881fd8dce30a2058c48f016207f440586db138a20346558e011bfe1f148368e0c8163203c4058ca9016222fc014880d19563154101871f0d123802058c8bf01220794405880f195220346558811194a20040588c930b3e13cc12f8c2903ea315438f836b065a1e24512895e84bf0a8c353836f04be1bec2af88ac816322fc04881e5101620346558811194a02c402380651422076c15484f7021a212c41588ad0e5a31540fa8c290d4e0dbc12f472d901602c40338ab900ca28444078ca9101a32ac38f8960816322fc014880b101e32a44068cab01621c7c38e8c55193a07d4095866d07ca0f8c06280c301120472058c8bf005202440f2880f101632a44068cab0cda0f941f1872d1422047404480b1167e030c2ff837103ea315419681d723dd02c645f80290db6202c4068cab102232940588c290d4e383c42ac68910a91cb636d880b101a32ac4088ca50e5a07d461486a705e6383a396c8111016329427b82a903b622fc04881e5101e32a44068cab100231541b5832d12c22ae416b88b9117620ac416884b118a21e408483c7130a1cb459f4985818e203c406880b07ca048c028843d178206c46ba4961901e202c65485a3065a2034655836b1022329427b82a903b622fc04881e51002196c1f283d105ae22e4415884b10c223140848163078e031c09d81b703a22f024a2c5a302cd244e34482f3005a081247ec66d07ca0f8c032811e917f0f6436d83e310162044652880d195637fc353827518511b6e36d88af915e1a141df48af901a20443a3c7470dad21ae3c181ee90332044407880d0d021d1433c86d08db71b6c34083be8db7024436d80471c02203c4058ca9101a32ac38f871d18aa32740958129167e2ae40eb85ff06e206842d1833302ce1d3643b897b10c11b6e407880b19522034655874d0e3e1b6c62a474d901a204470086810da21a6434d874d1c191d4e41789468db7203440886d701221b6c40589c5101e32a4655871d193a04ac0948b3f1572075c2ff83710342168c1998877105621840b38753181a014c50880a5001d1d4e40683df10221b5c13583e3048d1d363c8880b101a32ac331865b07b20f441ad85e518fe1e5c65046db901a204436b80270e991b5e36d86730dad1d36016874787c60f64137452f87c60f64138443d8e9a19d43a3440384d61b4a0ddc7130eed049600f800e8173202c4088c71024a318c279880f18e6203463a80b9183e1a9c40082a30df6251c417892d1192251441688630a5e10f4707871f189a21ac550833303b2100c2cf812b02c606ec59140b990162044638843d101a31d4457880b101e31cc4358aa1066607640928c630b3e204463884f3103222fc05c80b51646281c1548753109a213c416882f10c6232449681bb02c922fe40c880b101e31cc4068c75117e1c7c626886b15420ccc4088c71024a318c2cf84f3087a19b433183e307b212f413c83f103ca07d42208bf711d60a9c1168833113d22fe405880f18e621ac55083330a5e2044638812518c6167c279843d101a31d4400866d0cc6383c3c486a512ca319441788e71032110447e83f109792066405886b15420494631804700aa2064503486b8806202c4078c73024a318c2cf843d101a31d440083e307b2244c4b0812902463134591836b065a1e24435895f04f220ac0f288be92c3100c405880f18e6203463a871f1309244e405881118e210f4406891318e923f6048880b102231c44078c73024a318c2cf84f310020ccc3c48961105a)) (q (ReplayFast.packedGroup 6 0x1dc43dd4127901e20342928126853f202c408880f1982041c4068cc3037a32cc093c71d12c235d2083c8111016049c65983d10cb6029409d83e5039a2f540bc8c8f035e0f643af8106824f202c40883d10cb6029409d83e5039a2f540bc8c8f037a2b440d58835024e0a7c046846d0a5e34ea14fc80b1022273400741bd901620441e8865b014a04ec1f281cd17aa2034661880f1982200433486630b460ccc0a0813f196e02e428c85870bc61d3c3c881bd0e3e0af462b41bd86e217fc3e888210f09041e406880b1022330c1b885ff03ae01644078cc1100219b41f283e30e3a166c3e8897912fa2604415882d10622184494891510fa194c2988a11091602c42338cad09d6139c5098c99023e23f4031804718322b44198816681fb0dc42ff88010cc6196c38d8687148e0a7a052c80b102201641f183d9020e02941378c2e814b20344058811198617fc0eb80a5105621dc400880f198225e407e86a31162315c1b887d514221c74659812d0b2a01644e6866d07ca0f8c12980951426046c00781bd080e28f207ec10700b2204440583e307be0f641e88279185e1c8407e825923f903f6390880b102201641ec83e3020e09e407e47219016204402c83d907c6041c13c8721185d165608380591022202c1f183d90162165413c8c2f0d4a026c68b4595820e203440880590e8d0c9e345841285af12e435280b0837b2034405881119860dc42ff8059100219b4331865b07b20f4404684b90d461b4c3e986990bca0d6c45e410783ca029441588b9101a202c4088cc306e2203c66080f705ca315a07ec25b185d03de38f832d05ad0296405881103ae203c6608861014a2b442d1833302c502964058811014a315c07b883505d2354207bc0591016204433683e507c603dc5098169023d03de405880f102233040838cb70b2a24a4440880d198617fc0eb8059100203dc1da83270172053c0b48bd50c46194c0e180fd01f2335207bc95f101620440528c57101e33040838cb70b2a03dc462880d19860dc40eb8801078e20d43c287590172053c5ea838d057a323a083c80b1022029462b88c5101a330c1b881d700b2203c66088010cda0f941f1815102a62f5405c832707260f1c0b4811f14260a941508c19138a30ba07bc0591022202c15282a1183247e461740a5918a2204430880d10162044661837103ae01644078cc1100219b41f283e30e3e0cb40528ad1037a190c2ca859b0b3e32dc6598c99020e05440a98bd501720e4c1e381c3018e046c50980f710c5041e02c8811101627346a88127020d03de408880b0cd20f7c1db82a501ee30640e1806717aa05448ea4863901620444078cc1037a167c64c8595196e190c43080a515a20cb44628881101a330c1b881d700b2200467b815102a62f5405c8393078e070c15280fb1832019c66a41bd9016203c4088cc1065a2034661871f1002257c3c441078a5e152451e800e814b0cb40eb85a302c50166406880b1022330c4078cc10122041c56881d90b460ccc05288b31016204402c89cd001e203440588111986203c660886318ae1c7c05480ab185e1b5c058852f03790296408880b020e2b444718bd5028232dc09d880d1986203c660886318ae1c7c02c80a5139a19a432d81bb0b0e1c64007808b23f62d3c05480ab185e1b5c0df81bd016106ee407880b062a06ea431c0591016203c4088cc1020e2b4419985a303b202444068cc3139a0b94525800f011229540b3886110c620ac4168877109a28445a780a9014602ac6178a1301620a84278810c94ab2044405866d07ca0f8c1ef8047048e047460c805314252936432889d929222724acc1d912b1292e406880b1022330c2ff85f7169e04ac6594a49808e091a523c80f101a14fc3858742948b0f1c0b288c71487258c431405987c60f7c014805891c7204440589cd01ce243202cc01f048e007c083805891672d3c2ff8a110e9a058a1aac8c7078d039e1f2808900a10296408880b139a0d540078811101a202c1f283e307a20224073829500a2311c5ea80cf1426029c05280b10dae1a944598db086ab041c1f183df0052007c11e805986aa0162073c80d1016204466186630cb60f641e88089011634ac073835b0bca350445ecc8f0f2e32f2459c81110160f8c1e880c705020a5462341479022202c33681470de120ce0ec88b28453218c4b1884c837f19b4331852f23061a0434384b2820f0244083802702762044405880d198627344078cc1100219b433183e5001e0224045822900a22d3c5ea81d70bfe0dc4508887910fa20b44188915130220d40df88330faa02e429786a302a612cc65b83f10a9216542988cb2906b203440588111986203c660871d0e3e32cc0948c56837f2034405881119860dc42ff81d71002198c32d8393117a067c43a887d106a20c443f8981037e1f4430e87910bca32f245ec3931016203c4088cc1064e203466183710bfe2004331865b02f632f42f2879101ce1f4418089771133261c45e4833901a202c4088cc306e217fc1f2805117aa04ec4078cc11002198c32d8d751a7605ec0d88cbd0bca1e4407387d11b6625dc1898835017222f41938300820f0f8c1ef83d907a2041c8f94229901a202c4088cc3101e08a46604107803e204440589cd020e003a14fc5e30f221f42083c3e5101a202c4088cc3101e) (q (ReplayFast.packedGroup 6 0xf8c1f2825f023a285402c88110cb6022c05480ab09c630cc36b8cab19621aa407e44ef834e2d42220c5f912b102ce023880d1016203c662805907ca19b41f1864d0c9213dc2778a151956046c0328063016a02cc0488c1b15aa30cc5a8833106da256212fc44110560164406880b10020f9433686690cb60f8c228825f0df213dc27484ef142a32c4655811b093e138a12fc047101a202c4a3894904be2b540b4883484bf21944b28ccf1bb62034405880f198a2004334865b0666168c3c381650e9e157409d825e90570164406880b054e0aa460d806514291106406880b106a20ac406880b101e331440083331936167c0238835027607640b2805909e621a4467893307ca196c1e884410ca6213c428c1cf17ad213e69b81b31ae1110602c880d1016326c2798047101e33142cf813b03b20ccc0b28869119e23ac2208161139e0f9433683e3004201ac007811b014e022c65584831bcd20d6406880b0cb60f441f281d117ae34dc6a58831835635c2416c80b10221bc2390c94b0b3724c4428452f855213dc084425f8b1632ea0feca1504be306a073c80d1016039c0448bd703fa35c21d9cde70bc235c41b7c5c9197d07060338ad4837f166c6c641bd901a202c4e7866d0cc614bc0e081bd0ce619d43438681037e265c25941bd901a202c38d81c10a5e0ecc1b7802110aa011c0de8c3308fa203c66288010cda19a42288c9b0b3e36346ed8ccf1b7e007439085250a860fec6fb88d112d6241c28985550aae28e46a5882b82d22b52390ca070b3709646ff43b3838206f4406880b101e19a4331865b0f6a152465a87430e121c1c2f18583197e32ec2878df686df07040de880d1016273c336866908b2326c37d8549005e104a0e0c1c10b3622fa0e0c52f101a202c4e7802723d906660ed80d10c4e0424424884f130e252443f887b03820ecc0cc42d79262252c37c41bd8a5e1c840138091101a202c418808b0156029c0de8c3310aa0b5c12c8d8c85af0b5c6ff41bd8e3601644058801105a2c344f0836f0d4e06f44bc882b12862362416c52f0e360164407880b100219b433181d70bfe0dc40d0877110f21a8c353882d096630c448a83f10a92481c615483187d6243439047718bfe28443b887d4904315dc0ac41019022203408080b08f6b1a1c523477193021d7e498887c8eb31c1c33f474d888e01ba3a3c70d0cfd1c861ec83d10ab60d6c1f5866d0cc61c242978721037e1a8434c84b8837f19b433181bf0cfe1a1c25e47218e120fac39086990b3619fa096c12d001d1c861f183d904e91a96343867e824f049c5a68b37030e2bca093c127174a05ec646459b87c60f64344868104f116561f5867e8ab71c34245c2e905910b5e34088be853f0ff425e41bf9022203434086d2837b20344058b511002198c32d87d50f9e17c43c885e5169904e6223806c824f06040bc8bd081ef0d4c12740a59022202c37540599022202c33183e507b2016405281a7169d02e6223806a814b0164406880b1022330c4078cc10cda0f941f183df07b20f44052813b01ee047c8f98a1315a202e4058809719aa014c60c852f1a361c7c62b89c502031b5c3528d168173202c407881119820f8c1e883d907be029409d80f723e62b4419985a30cda0f9402c811f142602e44068cc306e217fc080871d196606f46ae8c9900aa049a080c1010cda016405c8663096a00bc405881107c60f441ec83df014a04ec07b91f315a20f9408f8a13032233b468d805500a6025464c8c19185e35744e28138820319b402c80b90cc612d425c86830d46202c407881119820f8c1e883d907be029409d80f723e62b4419985a307ca047c509880d19860dc42ff81d7100219a432d871b148e1f544bc882b1252257c3c2874f0b0e32dc2ac855b1a1e3394080865281ef202c4088047091632cc07b8ad1101a330c2ff8371037a203c66085a3053d049e0eb812681ef06f405c880d1016204466183710bfe075c02c880f19822004336866307c60f6441a812918ae067443c887d105a20c445d898101ee1f540f286a304f20b5a0dec0b9014a04ec02c8811101619b4331865b07ca0f440e68bd502f205ec6478cbd0bca17843da81bd15a220d40df85411a3637146f584b5090e02c2245c0b9014a04ec406880b1022330c1b885ff101e330440086630cb60f941e8871d0b36122c0e68bd502f632f42f285e10f2214343e8897d105a2454296448b9016203c4088cc10b362034661871d01720dc42ff81d700b220043368663033a21e443e882d106224544c085310faa0fc425a80b10a5e123468d429f83ae0ccc093c1670e9a0672083c021001d03f60688d388173029409d80591022202c32d83e507a207345ea80b9197a05ec30e8cfb01fa2b44405880f1022330419985a3101a330c1b885ff03ae0164400866d07ca0f8c0ce88771056218449481670ca6011c08088ac81fb202c40883d10cb6029409d83e5039a2f540bd880d19860dc42ff81d700b220043368663106a06746ba887d0a5e20c44c087d50d4612f434388be81732034405881119860dc42ff81d700b220043368663020e02e45688835033a35d443e852f106226043ea80fd147502e6083880b10220f4432d80a502760f940e68bd5101a330c4078cc10cd2198c0a0813f196e02e414f8127196614642f185870d42) (ReplayFast.packedGroup 6 0x1f9e40687e68fcb20343f247e3901a1f8a3f0c80d0fc10ec61c083b09137369c6d5822b84560f1c4638963113523163e187be91871bd425f86ee917f0f1c3298a41119922f646183c691770f1c46788cc9173137c67f48b58112043c05f47bd8d3a1ef43e186af0dea1bb23bfc07d0efd22ce4a088af930e22d2456c49f04f11e0e3bb831d0f0522ae8db88f4903f207c00348479182211a422c9231089227e406880b0bba1ee2440c93f12b921fe49f897090fb376c70485551bed21de331865b0bc921ae28b8869810a0d9a433cd711bce218e04285cd08c92156189815e90a3021c8cc484f8f3e154428b484391561e7c4608974906b1e643cb8050906320340588c7d0f2631ea416c0871b0d20ae5008a0f01ae27a2400c0d101a62e023dbc2e5230d1dfe0d5803b0e7b037c003917d10851cbe0eb832f02cd1be602a82a1012a20ca2cfc72f0e7a19fa277c6370b0505ce0b9813488af0c3c16583a102ad115622a866708ad10fe1c287e68863140430186708827202437c43e58a12046a1d9c7410c161f921b7c80d06821cdc3c543278e26148a16bc3710fa50a8e341841083fb1a0c20a41c18caa196425c41bd8b4e18d427d867083731a5c37941b783b6025c2fe81a08333075c1b68095034105de00391890311040638583ef0a861482073c3330b46194c4d7816280c7044411c806c80a3018c0138051011205da031c0e70042198c3368063020212d4028808d02ef203440589cf001d0406406880b07ca198c1f183d9195622bc13a8c330202026c27740e780c62034405881107ca19b41f183d9023e28540738cab02ee09d413786850da21a6c6f38dbf090e34520bbc80b101a32ac61980990201039e336806300a2198c25a84bd0d36039c26b80a481cf202c406866d0332018e031880d1016273c05ac02f001d018e406880b0cc6014404483d907ca069c00483e31a2a02d42a0813705ca018c6c640b580a202346f38d71101a202c331865b1bee17841b740b3881e104c34184b880c709bc12b8c3280a3014469b405990d60fe202bc26f096a1b5a028c05100c6203440583e50cd20f8c1ef8d8d00ae2b5402c8ce902ee091c05982a31835015e406880b101e33142d180568167018c0de8e01101a202c4078cc507c60f7c0dd83131c1208843bf824700ae070202cc80d10160f9432d83d102d207446a5883117ad015e02c80470166015a02cc063101a202c1f2866d07c60f7c08e824703f9015e406880b101e33141998ccf00b22004674816710560b5c433405180a2105c406880b101e331402c8c9b09e6167c02b843f11ce25244328ccf016a2b541998166816b202c40680b518b201644078cc51936015c6678ce909e6167c0288417087e23944b1892b10020f9432d83d102d204a409081d11a9632d45a88bd7037217e432940b580ae0164406880b101e331464d8ce900c6008466781bd1c023634279859f00a2105c21f88e71292219447489311196273c40083e50cda196c1f183d1065a0b440b38ad502d2003c0e88d4b01ce2f5c0db811b078e0aa450a4057901a202c64d806307ca19b41f183df008e047450a8057048e306a031c80d1016273c1f2866d0cc6196c1f1802d00c6047450a80b5001e10c469b80f51a2a0c9c04583b31bed10c6218882d101a202c4e7802d001e02d433683e307ca018c08e8a150cd20f7c22d82450d16080c10081291a6e105407a80ad1a2910c633683e500c60144334865b07a2116c2188429039e1a2c416880d1016273c01687b7001e02d433683e307ca018c08e8a1517ae057c69b80f5019e312410c8203040204a468a80ad082910c6028882d0f6e202c406866d07c60f94031811d142a273c658843102a22f5c0688d36905b203440587b7016a19b41f183e500c6047450a80510cb60f4456a805500a6326c60d8835109e10a44168219039e055a427c3e50cb60f440e78158906b202c406866d07c60f94031811d142a02d40298c1b07be09123dbc0b51016203433683e307ca018c08e8a1500a219a432d83df07a205dc0e88ad517ae01540298c9b18361edc2148cb1105a0344690813f064631d23dbc80d101632ec0a08d4a816b33a4031c1e5101a202c4078cc5008e02d441587b700ca018c60d8ad5066208b40ec85a3149a059a3dbc80b101a28540ed80b5016620ac02381e5101e331402c88010df2251c4a68949119e219444f822d1836019c56a8333128908b6198822c816b011c0288417101a202c4078cc500b2200464d84f30b3e10fc4748931129602d450a82a90df102d6406880b193600b44e783e50cda0f8c08d83270f6e1a2c05a432780a2203440589cf106a10ba05ac02d064e104405380b5025a08123dbc80d101606f433486631b7e152c3db8cb4906b0144406880b005a273c2bb800f01ce352a3dbc80d1016273c1f98cab014e003a12fc71122d10146028880b101a19b41f183e504be047450a8d3719d203d468a41998cd21eda028c80d10160f9432d83d110a2014433683e307ca097c08e880d101619a401381990c9a1ede22986fb19350666406880b00a22d4404880590cda0f8c1f2825f023a285427b82a91022198c32d84e3196206640bd8179197e32442f287b70dd5193624f80fd811602f2028c80d1016273c0288bd701fa2432028c3e500a103f6405880d0cda))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc3f587f70ff21bd416582c90d5e0bd41898303059a0b843e187630b1a07b41f387bf0f020a6415a85e10c0e2304583464b90fa1b9c3259065200a12144b0c5c90eae46ec8bd464b8dce21f41f5869d010e0964520864b12c21d5c8118485141e25aa325c01d0c961d5c8114a4184b21a740438a4112c21d5c7cd902306261c5c24282c713c20b3444481f2948300747e28717062619fc1638a3d85d21a32373c74f10fa1a74043850d129e1b9c80285c90eae1c5c48588f122f6119424484bf1d9e33fc2168a41088a161c32a87f70c5a25e63e087b906ae1fa2373c69d07d621f4043825912f21b9c4b087570e2e19fc0178a4b007600d479d8a3d09be0ffc2164a4b9036001c8ad8885148f093c0f987bd869224b2373c13b07d61a74286874f0022006400a87170cfe192c3ab8a3d1c8a0ffc216842f001e13742c385ab00d6029c75e464b802a000412c80871212242c4838bad1032456c4788925110a093c126864b069209ec1c58223043e1ef417a82250fd605340a581ed0ec6075419585a302ce0d7c3738a430d5e0a741aa4a3d8eae144c7228525088e103a4bcc259010e25e451e89610eae3e6c6b88d6f06261c5c8fa8223058e0884165828906e60cf41f349619216241c8ad888512c128f61f5845d0022005451e83131482003c1118291011d28f67cd8a3d1c75290638b857d062623ac8fa8223058e08840e78289067a055c0b48246947b111c2e48757147710b448584bf11e2119251cc0351045285641e88a894270a4410f4a11890a25ac00e8a0f93c212fc46a842d08660fda503c4df08592786043915b11e2249412684610d6209ec46149c58446088413d82251389273e21989cd897e10b24e2c8a5049926be1448235043d220637786eb04f61fac12687631102229a43ec68f0a1a1d3c2a6855912f221f47e78dd70e2e47d41898223058e0b2c0ad828906e625ee19f83e692f3021c67f842f097e137426f89870b92119447b882912f609644b58979049a111c13d8fc5132f0c4c111497b92f63eaa4bcc25912f1261e7cd897ba3ea0c4c0e7815e92f3021c47b8963105200548e48e3b12e30d244b6c71706260b2a4b5c259010e121400e896588c2258e47688f7110a20a44b0c1ef12bb09344adc22504f6087a4a9c01903dd253e1f487090d49252634e83eb1261251e2938512928b05a4098493f925e263249cc68b082924d634580310829226e12d84890d650cc619880870d1e42ac82b90c707d61a7444d87170cfe1a2c84f8485202a17248de87569267144c8c683fa92631c24683492b89121182494c6ef0dea1ac244dc69d0d1e42ac1f580870a9a33fc21784bf08661c5c33f86890d16432484f84850a4e11843b0d16d07e90cc6863833105ea096404387610e2e226c127834905951ef634e87bd0de616ec25f84648e9b0b340f9433184b2021c34e874d11360934198824e913722a448789288eaf172428b43318e2e1a741a4892b125a1d5c13d8259010e119425f86f30dde1fac37a85170716242448589071032249444287630d5e07b40f9833106ca0a6400a889a925b0b34164492b91e6462c494c5170eaf172480a474d8d1e42ac1f587170cfe0964043854d0ab21d5c7db8cff097e1d341a4824f202a22a42e4888ba2e211923a6c71705920b343a6888d111645c449384650b76143c3df87290e7e4322491c6f7120b1d4c47e474d83da07cc112801d002a427c72c81690e991be630185e2832f075c0cb41d989ea1be2059c3e90165039e0ec80e68ee3075c3b846e7900a1b9a467c1d7120911062ce84409183075c8d9472f8b3a1cba0b9c02102e51d36012874c8273009409c42d7900a0b5a458c80711611fc619e91e68f13201c3c44787900e1e1a0cfc1d7033d06760eb819c8343075c0d047ef90061fba3f6c8030fe1076e40187ec820b076c0824785900e1e123e7c8050f9d04360ed810c8213076c084416783b2059a0b1c1d902c505960ec81648fa320143e847d5900a1f523e6c8050f991f4e40287d28def202437b48b7919e22da441c9311105209e460882690e72304439485d9182217241fc8c1107d20de460883690e3248c438483d924620f2481c949120523ee4a488fa8d2b258c34a491d92c6247247cc97b11f1249e49f895290df24fc437492592b624e241dc95b107524564b5894e8d2b24d434a46539266194a47ec92d0ca523d64958652919724a432948c9924e194a315c9250c550f1e46583c6902723241e340079026001a413c827000d205e40b800691d70fa46e8410b83b6042a0e1c1d503850ece40683b291d3203c8f4443f901a10fa1f2c1e307c91936015864c864f0fbc19342a387d20a8a473c37514a1018e011806283fb0fa40fe452f83b614ba472c3e912d9238e1f48c3a833716b40cd421b83be086a0e5c1dd039523662808d5c91a320348e148cd805a361208fc1e3023d04660f18118823b078c08e441187d2104208dc1e30235069e0ef81a688ef0fb423b41d183ba07420e6c1dd0399103e1f4840e882b0fa420a451f87de147a28dc3ef0a35231e4049158881b0fa4206442f87d610ba216c3eb085914861f785208a470fbc291447387da11ca23dc3ed08f511d61f6847488f30fb423c47e9901a1fa23c7c80f0f1d1e36407878c8f17203c3c541cf83ba073a3ffc80b0ffd) (ReplayFast.packedGroup 6 0x1c54043864b091600bc2a08087081e11f42318a118b761482245c68f0d3a1c541f7867f04b2021c3a78401091639ac00a89c5118a176428f85a70626162a462c7150a41122e3478dd71bb61c54227844d14210b4e27384810e2a0fbc34e867f04b21a8c04382d30d1a0ffc5468433091623140238aa7064233fc7e2856308b6141c377827b049a2a544544aa7897e1334214846508b616ec2d6851a951b021c38a825907fe10b421784bf099a13742b1896b08ca36fc6de85bb1519122e38a83ef0d3a19fc35182d30d1a10cc24580a519fe158c2b788c51b7a39842248ac3151b19c429d8520918b0964546448b810e09641ff84bf099a1374214896b08ca36fc6de8e610b76112c565851a87ff23dc414824f0692122a169c71507de1a7433f82590d46021c46283ff085a10bc25f856308c2119423e84890b76148420582d287ff1a7438a86a3010e2af4202844508860ffc20080a50a4216ec561917b1582122468842d38a720b4c5608d1085a7133434e8715118e0b4c40687b894232b0c29048c58e2a192e47688f7110a20a4127824d069209ec10f822511891206273864b0902192c84248c585920b340f644818d1e120434e82592212284487344818d1e1c5c24046af885a2a9c21744818902442422e86af004a111c21684dd0bc21804301840e89032b442409109010e37d46fb86af088e2314216842f0b4a133426e85470ce12b4e444915b049d1abe73d82590d5d2316223842d097e1184012847d081d1abe0438015138a0c4c7f080351495120634e8259010e23b447b888505f620a4462824f049a12041a4827b071637cc3df87c3043e40e4357822506960a740f682cf10292b4634e894f22712b3e223842e959b061c06f44e78d22139a565c53b0ce12af634e84bf085211942dd8abc89cf139c82b4ac78b7614842928a87950e0fea542c53d0a41231e21684dd081e10b429c8533099a19c2279c7150a82147c290840f0ac6110c56144e78c96021c12c8a85090a00743478691158e367c6cd869d13c22a2c44488d503e607bc1fd859909e622a4450917105f6118423186b109ce18642f68905118d13ce2cc8329090a0964043824f049a0d7c1c584f3053223b4115846108c610ec30c85ed117d2b1e043801d090a2b14563871504b2021c126824f003a121434e8a8b086610b421784bf099a158c23088ed05f613cc46281d3199a2b0a563c259010e0934127801d090a368c34e84f3151623b44e74ac591521dec8b883f7139f273c2304a858d222a1455d4ac38ba617643384ac187c20f5c0ef81e304e2031255ec71507de146c200867e95771a3c8554ab980561042542ca850c96021c55e842d157622a43488ab9157e15dc2238fb7152a396255dca85157a10b42d3869d014a09643518087049e09341a4827b0dde1bcc68085070fee0f843388abb0e2a174c3df860b0a412af626686351576158c55e8abf8d22427a55ec7150d2236a46d686710ba614e42904abb8c962ae634890be950b192c22e8a84956f14fc28f4ab58e2a148a542c69119fe10bc85f8dad1b52427c26e84df0e2a47942e985390a35192e54286a30c952ace289890b120e23c48b58461139e0fd2558c43308592aae54383f692871a3c82f488188ca46ec28a44e98d3a253a153c08704b2258c23084bf138a0bd43c8869d13c222240f781f3044a087c13d824d11420bec35886b30dea0a9c274836b1102104c38f8942954f13742c346e78b921b9a422c84511512a96126918f12a52a861b38512907f20fc46d44f387160074442916b05f607cc0f783f70d620d7c194829909e6205254fc82904992a76012844710ad2a6e19988be9533110c2164a5d844e2972459c8b305092a5e01c8e34952b005451c4a9391060f1a4a1c7d1103a250a545c48515152a3e010806e951b121400e8a8b87ee278446a4a89803a00547294a87a2d6001a542c6a30d220cc2541c2f505952a06140824c94ff043c0364a7b846605a403748c5849e1acc1a488c494f308941104a59846607fa52bc357059125ee3a9841285db0bb411888528ec3192c4b8869d010e1a3c3b08ddb1bae1c5c81685c912f61d5c48588f108c612148d590d692f71c5c2a68a5714b20c4c4b6828f02b60b1c1ab897a94ef16dc09a4a7185de0812536c7a10cfd1d86325876112920fac4b8869d010e14343a78a7114ea12fc53688f323161d5c82287170cfe144c3458527204529d634e8cff085a169c680858714e71fdc3754a7187d61a7438b83130cfe08840fc82c694db118423284850b92471481149878692093a4b8c289045e087a3b0c94907d61a74043854d0ab210bc67f8433097e25c47f587170cfe3e6c34585c91f8a119424285270ec125c62a68cff09be137425f8971130e1724536885094df12b420a4a6d84f6265a4cdc485133529ae07a809e94cb38cc00b8fa294c715542ac8fa494c313f415c870494bf118446186b094bb00540f74a59932e295e2aa85591f9d295611281ec949b1194520c54d141f12fc67f487d8b9210b421784bf0a9a1b9e23291bb0ead192e347869d10fa192c83782590dce435c24289e112161d5c81646e784b21a3c38b8dd71bb61a74043845d0a1a1d3c4a79111205a17243ab89091216241c40c915b11e224944f08885049e0934232848906920d3c13d84bf0de6)) (q (ReplayFast.packedGroup 6 0x259629284031b1a00745fb8de7133a09ec38d89650cea2f5c28f85771ae21dfc6a54bc1810e267413d8811101a456c478824d17822f72608cbf7133a19b432d8ddb1452138c14886931b5928c61298a30981f12fc5144c0d8e262f9a54fc087153d302e00e917498131a0433f4c078da612fc23e808704a62a7e54f8460980b2674408880b07c60f4414a869709be1baa4b2c0871022203436986d104a611f44b2440390222034342840297572fdc408880d0cda198c25a8bab00ad300e34b867e980345ac1fc498b93161bda5ffc81110160f8c1e8829509b61baa5fbcbf717f7376c34786931c1206ec6d64bf9904a09425fbc69b17e5227e38a889e97eb06ac06f47a78f4e0fda5f9c811101613543754843908609425f7c87f114d2fb603e882297d3149c2884be78d0a19fa5e0c25317812f9640e88ca97c71d4c43d488b911622a25f0c5c70a2d2f76043846097af37dc2938e0094d701d45354bd584ae22144a94bc188fa1b5a4c5c75313152ece119821e97571a14368405790222034336866307c60f6402b4ba98d36022c2528476972301e4126499d9022202c4ce4b878d3611da5b6c33b0f192d9e0d3837d02692d563068b4d86ee069a55dc6010bc92a2e38b82f694f700c42084a5f870209d2508c3ab039d27862d685a508552416157811e903300dc7344599806e010471c44e7886610ba245cd4b1a920f9a205c81d14cd0fd68ad840a83f712141fd84630a4a28420a8c825049d03e607c802d054d03e63488b55090a1a740fd80870d1e054412d801b049a2a2c4f08ac51152228452f88d5157637546ec883d22e20bec1fd82911616118423186b10b3217b47b680f9055218640fcc905082505463478b55090a05445a683ef054e1a7449881fb0e2a1a8c043874f03f2139c454877b22e2118423184bf0b762ad4290852507ea0fec2198017085a39ac55d8a7b0915139e1f7869d0e2a19fc49886a3010e1174126825104a60d243b082c90a560b6453a83a510161ba440c897107ce139c68848198e9e2aec190831e89cf199433781df03c612cc06041f996aa121434e808703f2297c129881883f305441f782a70d3a24c438a867f03f61a8c043874f04a20d24164852b03f20b6453a821f0ff22aec18f84e706412d561538151169a427c4b88dbf1b7a2d54147876107ce2d6e118830304412d5e31e81ce96ab05445a682a7213e0fbc34e87150cfe087c0fb881883f71a4413d869d02a21c541f782a70cfe2d54129825b103200a40fd821f1db92066153815107de1a7438a867f0d1e206455d8ddb1bae25c410f823103f22d5a40cc2a7169a0b9434e871507de1a8c22e81ff1032137c26682c90ec20b1c1ac800f066e023c273897104661c1408e86ed101626d41f380c10cca12ca40cc6ef103210b2273cda91b5a13342738a8c96ab0a9c1728151169a0a9c13d869d010e2d541278a5f090a427c6de8971043e08c46df8b57a40a1d841f34a5f91420bec454917114bd2d560a8871516a30d241644b4d8d3a1c541f791a9054d2b2e40f886f03150d760e680f086630dec15583e682a32d341ae8331054e1a8c043874f0d1e2b2c88490e70466121473d801702a23dec01980c482a30a440a8435d969a0d7253ac7c10f7618141ff435d86620d7415386a3010e1d3c3478acb2212439c2428a75002200a45628f0704b6093253ac221043e0a3c4b88df71bea439c53a825303fe0cd490d4a75890a1a8c043824d115245c423084bf062629d25a7cd6b1ace0f9a5a6d1a5054d2cfe34e828f23612cde2dd917a86631a44198494980621a2c4a482b908222c362818704956712242428ed894af2c3446a88f108c212fc5598cfe8ec31c5c16f8a5686631a8c3b0833096470bd41624ad789fa10b2391c7230fd92b46478846293370b9c16341518d3a137c2168cff0dde1bcc2d38d010a0e1fdc22d82b90576161c011806902a203ba4a4c0310d16340415c82b50401206615c8d0086bb1a8c347835d10321d84884481986ba1e063488aba8ec70bac101435d84f60a9c351835d15a2087c11787611ef61a7421dc4df08751ab6014915e86bb09ec15386a3010e09f41418ad715a2087c111822f046208cc17a876121ce37d46fb8df31cf61a744a4848522720d7423084bf087710b468086ee86bb005c242869d0d4623bc476881922d60bec4cd88c7086610ec216842f099a153438286ed0fd61fe43b183e70e3a1e041ae88150d592c361fa8433085e2ace2a68ab29617096c04f4b078a262bce219854d085d2b5e153868b15ab0fac8364ad18d462b2e3488331217d2a7e54f88f69583005c7244abd9aca0872205c017006a206a153c40b054e2a9e347906e918f12141fd44e78a7a14dc27340c590362aac47889ce8183031400480c0890309ec3bf440b89021c541f7869d0cfe0a9c3518087081641943468543090a362c6c687150a422a342dd84cd08c610b44768433089245ac4cd8e4e8817362c6c6864b154e101c2058401118d2a9e6c58d8d151b1c54290851f0ac62b0a325c4cd1531139e56186710ade2ad2245c69d0e2a14642d2858b0caa1fdc4bc43ff86fe1fa2169c33b0f150a9e16984e709021c541f7869d0cfe096435180870d1e122c34690d707fe121400e89e108c623541fd85250bda147c2a682a689170b4c27382590902) (q (ReplayFast.packedGroup 6 0x2db43c7876718110c2e18583e698bf23c428e4c5b893611143384c59866e315262bc3a702aa18e40e84c5585660dd41f34c538a0e1162626c42909c531260f181e11891312e6818c1119e931260118c48982307740f08c10989308cc0344c47805a077c0f08e12988730fc1fd4c4180fe209a61fd18d0a2930f60f181dd01d130ee3478d5e987300bc0984c3583be07840984c338e32147a49cc03106fe1b0c1d98938986318e49094c2f8b4a30ae31a867098531fd43ba4a618dda1bcc530821e9843177423c4c1f8e2e0b2260dc48517b9016600e8058983302343508478982b0cec3c742d38eda0b4a5fdc5a90f192fce2d285190b0d2fc61bd91f6970f15e4388851e96eb0d143c7419f8bfe207444a87d306a6067a5acc63716b12dae077863902aa0e9c0e64b5987521dcc3ff4b05893a2e1a581cb03012e026c4fc4b03960602644ed4ac38346009c0974ab98c72072a50ac25b161628545c84a8d8b6e1e3a398c73106fe19fc34e87e6918b17744624a4f895e2ae2520c6030c121482198c65f034a14f409b8131067e475206fc03b232e2eb406f8a4102990146028833089e7014427949b580a22a32499c051158510c60288430837b01440de489f80a2480230ac0510c291fc602887f090ef01444da483580a24792338c0510ce10f9e02883e6814b096441a4051814a19e40288bf30e26227a433c80b179d20460bd8b34814b01441f680a5101f1a7c33f46db803a1b6c1fc480d8466088212fc4d708f5014612f80511c191ed612d8b908cdb0e6c3f646638a4e24ca32dd20d0fd9123e59e8bbb02f231ea201cc21160a05e45b743d9982a2c121e8cad916ea06045b543bf8a32178212fcbfb014a2b520dfc0d1019e2a7a058c10f00d5015e23284bf077e33fa028cde7010e2fec05280571bfe014425f8cff0a9a097c1e881bf08fa122468a802b082a14942a08df710ee1444485915b098602c20dfc25f1bce021c23188f7105223cc43f825f1bce021c0df43d184be015c6ff8de70f2219b4331865b07b20f442598dbf090a35c41ad85e506a631ea12fcde70b9a35c2028c8671bce021c47988f710fe20a40288df70b8e06fe43b80b180ae37fc3ce824f0f8a06fc2478e0080a323dc41488ed122a015c6ff8bfb101e203412f8e0901621ed42018e010f8a01443a88cae8163015c6ff8de7010e2044407880d0cda198c2598dbf090a02c43a88ca719461e54353824e88072fec12f8e0900ae37fc052880f101a1ed470087c500a21d443ad8cb90e4a10a4292840292cb0d4c128487786a635c241ac015138920c65ac8bf10282293a405cc8b02f22d2a1efc259149502961ef80a51bcd1bee2bb852287bf19cc408880b0dda09ec37584bf014a19b433183df08fa47840df8a9e87bf021c339880b10221bac25f86750dda09ec37d883512ca2a7c5ee83df11ee20a412888771061259641a80870ce6202c40886eb097e19d4376827b0df6029460c83df12ca093445488771af645c423285c90c3e37f260cc80b0ce6204437584bf0dda09ec6b888518b9a0d4c42848358ce6202c40886eb097e19d4376827b0df6029402b868b10ee20d44b28c19183646742e68d729837015c1a98d72983312146df496580ae25947084835810e19cc40588110dd612fc33a86ed04f61bec5ee88f7105209447068831869220d44184877814a21da418c80d0162327c3ca8830982b05ec5b74c1385f623b2608c31302ad22d600f88b4981f45c44464c078b921452602c08508c92ffe00e83f697ef149c1fc4bd7810e2eae689917a913f38243478dda8f0711f406040a58ce62fcc05246698cee003a295c47d0b7611ca052cddb0ce6204440586ed014a19d43398bff0a561a3c704452b901e202c334865b0f0506fe02b81be81bb01fc06e41bb924a1ac20a3d08302990296052814708e219cc295889f0cee19d4334865b07b20f441ad84d503760b242c5812d0a3d051e3398bab014a14ac33a86690cb611e4046852309aa051c5fb858a90fb211406f41bb9022202c0dd887c97572f5c5d58673014a136c0a38bf783762ffa5ebcbab0a56196c05284670cea19a42c5852297832e6c5c5814314652eae3398bf2974b1e4c5d24ab180fa2aaa052c673014928c6045849f08ed14ae339889f1022202c1ec83d106b614ac189887d97fe1bb21f1c08510f90f7e02b83e307be0f641e88e1104b2365a515c74f0fdd26760118a3092cb37c42428dca8807015c336866310ae103401584b8877f153428b40e383ea09c202bcbf71bce2674071840309be1a5c25f8bf704f6204440680871782301446a83bf0cea1a1434186810df6015c6df8d8d1c1a34dc700801d12ca0fec23e86d704a6258c4334a29803a0fea37dc80d10161ee43dd85bb06924672201cab10805038e20183bf0ce61a1434186fb1756007c514840308662fdc4ce866d0cb60f8c1ef84e301c628ac11f806c946308cc1004a2b97ee19b432d84e30d2e28aa1dfc99d04f6204440686971452301c1df4a19806e2092201c4030d0628a425f8a19095e0efa50ccd151432100c341899d04f6204440688f7105228c45c84a1997ee379c201868314322f72201cc0f17ee379c5e088d5111230446028dbf1022203c406869714562eac69b84031b1a00741fb83f908fa149436b825303e60b344b2843d1c01) (ReplayFast.packedGroup 6 0x32142c8893e9acb19bc1f087049ac3042c4178812952704fc1928a93038535760ee81df0f321e544334d5183ba077c3c9881190222e8a637c3150e260b1c38983150d3a1fd46a887771da60d046b08d5d0f720d643168c6f0e7219fc1f683ef0bc2088c332828907cd35863fa83150e261ddc39b8c6f862a1c4c3fa877718de3b4a6aec3151aaf1c4c1654d5186ae343c1bf82c49a9f0cd418f4d4b885a33fc219854d196d352612b81ee994334ac6504a8180fe2a026a0c3410e761e3a69dc07d104d34e624e84789a6f020c41346e7810a1b9a695c42f09f633fa692c24f1a43463c0f94c098e0e302268dc70f0d321f0253cca79084d21f643e82509a2f09dc2e58ed699eb11e427c847a98b31a6438487d70f7d312e012840e975701e412d8489175524e6135868519ee12bc36a89390db130be47b846497d7149409b4a6f805629ba5f4c6a112f12e361ce820518b2214a5bec44510ad2ad627c871514821c5455a8c2f0a412c7e2ba8cfe96231a7c23d4ae1803e457a2a8c5150aa21e72038c07100d6008c11f4a5383c6078400f806a946b294c51a4aaf8a4e32d45f44aad8a9a0562551caa31bbe1a446ce4aa38d261a3c6da4a918006326a529c07700ea348a51accf300fa33e2510c1e303ba03aa502c1e303ba135c0754a03844a01a2233c9e703c607740ef807300fe280c041807919f2281433581e303be0f5c33783e10c9a119c13884a50d3602f4659801f08a6016c6ad8a099abe10e466c446783c607740ef84670181281601480bd08cf119c0754a038106348a4fcc027017920860ee81e11041279e04380831ac5276e5888d0291bf021c03c8d0a8f4f00743d348dd9abe1a3c6bb405b804e016a469ca4306a922461eb83cf06b5221e1b887d083cf136c07540cb8d2233ba064c70d058d016e0f181dd00b6279c44888d3171a288451a8b5d04322df400480e919e60334065802f1a0a00441ee83d707c20f3c01691fd03be0784413800711b6346a02dca2100b604f45488cf480b7221c510802f1a0a00846698ae11122294c103805b146a312c1e783e107ba0f5c01691fd0042334c00881df03c205040648a95104e223446d8d1680b7234c0f18a051412016c15e8a0280b70084669802f1a0a00b400881df03c20b34099852503ce016c1fc41e7879e0f841ee83d723fa078c0f3826f13f1221e510802f1a0a00440f181df03c223748b58887044a28d403889db19a6234c5298beb14120fe429282bd0265221e46f802f110e3412548cc111121221e00883dd07ae0f841e7802d110e47f251ac1e303c20894029807119a528860ef81e1146a288253ccc0111b928d644888d303c22a4455782070cba304462583151a3a29e45f98a3494f30784556842f0aba342251ac1e111a62a440ee8a3503be04cc15e8aa314a705e467c48d391220bd453c802d14a6008466940c98192234c6794a5387c20f740f081dd05ea055c67a8a4914a5234e00481e303ba03ac25f8427010e342426b8d0a910f077c0f0888711a6345a529c1dd03c22d7409f8a52912300bc682801107ba078c0ee83d707c20f3c0f08d0315f601c46698037005a47f411389f516ba294c58f8891042e0bd409f815719e922460ef81e1112e22443bd8d1b910a345e1fc81f11a2b14941668132963f00240f181dd163d2abe0f081dd146a2abc0bd8cf897d7078c0f08beb1522014c5024b1f84f6033c0748cf296231a4c6844afb87ba0f84016802104792b8602383dd03c6077c1f081e113b628840298afb16222b8410c802d04792b860f081df144207745708157163e04fc67a4b1183be077457081e313b600240748b11019e33ca689c6911a39343e38b83570f75341e19e8335044133ee33a867906f60dfc36c4cf7805209ac10243bf8c0218b41df42778b96145a139c27307aa09da62fc03f0982317c40d4ced87b60f4c19a8203241207fa674c06f00d2169c284867099cb003415b82ad01d9163615484f7082508a619985a302ca08a408545898b1a195c2c44cd587de0fac1f6863509c6199c2c14ccf8cde19ac2284ccd8b4e160a665c47f090623d24d3c337134d18fe199878483a318fc0e84c578e32315c16591cb0742073c2b98cca98af1c641d38c57039e332e3198522998b172c28a4cc38cf2088c11082c705960e7c156833d05c60f9a660c5ad0b4a10ba65fc5e70bca18bc65ec56f19fd32ee3be87770ad21e3a134c26904c60f9a65cc26104ce0f9a65bc513196b46341fc43b386fe0eca659c08d09ae11da658ccff0dde1bc434e8b5895af340456b8704995f10b467f8cad8b4e116a655c69f09b611da18cc319044532a62ab8512994f1a2c1014ca586720882651c42d19fe169c2c34ca188b610ba64fc6050fcd327634487589937149c6214c998c621ecc3ff4c978bd61f0438487e88c7718ec1d487fe992b1bac649c6f319230ac43824c8f885a33fc218c62d0861323624383f6942318e45084c7f97ca1f4263ec205067a080263bc5a50b1531d631c81ce98e7008c11984ba906f0a44111405b906e016a561c2ef158512ee100837b040512de25d8661096d29660118a5898e31ddc3be8c6f8b521e3a41bc83711b522b624e88ac98d70d0c0ab4c638b8e318a634c5550dcd319e2ee8ab498cb0ae410f44318b4e10c2631c46518c346ec28b47678676)))) (q (q (ReplayFast.packedGroup 6 0xf1c5338a37103a1d045fe80530e5e320c116878e8e8305f444e87c903b6078c50583511aca1d0427b8c86913b07745ce81df07360e4c093876b18b91f260ef817d165e07745ce83d70cca0da41b88c4f165a202a3a0c1e11552077c59781dd173a19ac0e983c714ce28dc40e8b75045a320c2fc859d117e06bc0b146a7946e1684498422d8e361cd440585ff0fa1076e0f18a0b05523594643417d86a2078c0ee81d303be24fc0ed817906c627b40be86430c9e191c2ce85970b462f1c5e48bcd045a09e40938389076a1d0445d43b58cd60774197832b16ca2e2439d8b74871319ac1ee81dd131e260c3f7874f0f161c6c39a86a684f319ac1ee87690f1908b60ee81df07120e3c5c7876b024d05f60ee81db02f2078c4f68363127e074c0ef817d16ca014c152832f076a049c48f8bcb101213dc3e48389171e1dac5e68833065e0a9402981dd03be0f5c1f08091012a0f440b3827910ca079444e822c8f930cbc3e4491f83c607744f681d30dba1b7c5e180ef170213ac400838b199235821dac93f065e078c0ee817913da0d8c0e98803071e1f220bec1dd03b605e40f189ed127e0d440e981df07ae199448f817d076a0c94199832b171e2f345c48d65179613dc3b5812712321d3c3b68bc90c421fbc4c6892f147e2cb639b87e8923319ac1ee878c8ed719ac1ee876b0f1905f60ed817903ba26ac1a881df02fa0e2c1c4838f17022e3c09386230dca246448ec65d079e1ffc48dc7170f7d24663fa8e0a8c4708641ee83d70cca0f843f387e90f46188a0bec1db02f2078c0ee89ed02fa1d06154891c82fb076c0bc891f03ba0d8c1a8866b03a622ec4c1891b171205f45e68b750e361cdc51f86a78fa22f3a0bec1db02f2077448d8b89127e078c4f681d3123e0d8c1aa8a43078e24c46b28bcb0ebe22ec48c898302fa0f5c33286a70fd21c6c3a08bc70bf21c7a48dc1d303b605e448f836306aa290c49f891b02cd1c7e0b381b70a6201240268aaa8d4f076c1b1817906a207740ef83d707c228fc5e782d70fa21c7c3538b8901c60f42498c05502cd247e0ee8809123b35945e5491b83ba076c0bc866f07c2246c40487051795246e0ed81dd02f224fc0f189ed00aa2ebc02382cd06c619ac0e981df0cde0f1c3af81b7091e17148ec8bc68b8b077c0f085250265076e0ef83d70cca07840ed8b4b0fd21714469c7370e6a04ca3e4c053054a234c0b345c58cca0f5c0ef81db16961f9c3f4870903ba2bac1c689a3127e19bc1f08b490e0a2d1c2e287a30f920d7c58d873f0cfd1f260ef81e313be0aa42d18333100e1c6c0e987c7917625a43c44785808e1162311c931047d17160ef81db169619941eb87e70fd21c2434e87c08ac31d443f741db83ba077c575838d127e0d940ed8b490666077c0f189df03a619bc1f08705168e0aa427b881483b70d9440281dd03be2bac1c681e313be24fc1a8866b07ba074c33783e10ac2049c382878d0f1e2d1c3a7871b0552076c4c4898f103a22ec3e8832b0bee2c6c2c8c73b168515863e1866b0cba0f741e785610ffe1e2c34e87090f7d15860ee81df15d624fc1a881e10ed61da4590815d027e1fd46a943518cba0f3c3c885910ffe0d443b587690ac20d4c0ee81e10cca0f5c3c887e703c6074c0ef866f07c22e745058c8b165e2aa46428c5d100a17fc1b885970c460c941c98705190e0aa427b88be8ac31e4432e83cf0ffe1d3c33283d70fce07740e981e10b7e172c2e283b9143e2044402878502f628cc5e08b9b0b2e23d448e85608f0b20140ee81e102ba078c0e981df15be276458e8b2d027e0c941c985970ac2353448f891b0f921d5445e88c9020605921dcc1dd03be1e121a8c5910cca0f5c3c887e703ba077c1a883b90f0b061c0c0879715e10ee63c8865d079e1ffc3a781e303be2ccc1dc8785146605ec4ec84f709d62cc436e8b288f0b287c2d183330cca0f5c3c887e7102220142e285bf03c6074c0ef866f07c224bc4b387050f0a1f1c45f8d6b02f627641548b309ad7078c0ee89e505522e7a1dcc66507ae1e443f38811143e19741e787ff0e9e35ac1dc4b3383ba077c5d0817b166520460ee81df102135ae0f181df146605ec1cb89d9161e13dc36f8b309467078c0ee89e509ee13ac5cf86dd172d287e0ee81df03c2287c0bd8a3287730edc1da83b90b8a16fc0ee81d303be19bc1f085a3125e259c4a587050f0a1f1437b8b9f02f62cc21a8c7910cba0f3c2c887ff0e9e19941eb87e703c607740e9866f07c207843828d7306a22e745058c8b15523224643880506e20ccc2d182a909ee35ac3aa88bb035a058a1a8c1e303ba074c1a68351127e05e45e68bcf13da35c45e54d7383c6074c0ef81e1165e2d2c5a489df144e2d1c1a683511ae3201419985a3055213dc45d8d6b92d225343c287c50ded35a65a48179179928fe0bc85ff179d24fe0ee81df03c228fc0bc8a268b2319941eb87910fce078c0ee81df0cde0f840938d5d1aa2282c2c882a91acd16460ef8b2f0cca0f5c3c887e7191617fc1b881dd173a18a41cd880303a619bc1f085911176263c490874f127e359e3828c86927f074c0f08aa903c6282c33583dd09ee22fc2d1878d191116460ee8b9d0c520e6c0f08aa903c6282c401866b07ba074c1928333065631746448c4f1aca321c27b878d1a821d3c3b68c831242) (q (ReplayFast.packedGroup 6 0x38c33583dd163a219c40285ff01ce0f041548c870f1e1b1c4c48c7b0b4613c404b81a1032e21e40d78a4302c5039e58e886703c6282c0ee8b9d01c6039c64386c718f613c404b8b2d105e042406780d104592cb60f18a0b01c62c7443380e7190e1b1c63d819310f606da073c80503c6282c0f08aa903ba2e746b7866b07ba074c073878f13112c7607183d70cca1ae43f286cb138621021b4c7530ded064e6b780e307760ef41b6819306d20dc46118c4f19161b146438b1d03c6282c27b81e1155219ac419859d0b46320c6a08988963b308c62781e31416078455483dd07c2011c02991f117f92ba63ea84f117c92b9e0ef81e313be2cbc6b780e305420aa458486c515352b7632e83cf0e0e1ffa56dc6c31aa123e647c84908f9b35bc56d80e318b21c6c35181dd03be07844d08a09024e234c0ee81df15be0e6c30e88111aa217c456e87cc95b7038c62c871b1ade1a8c0ee81df0302061c4cf8a09024e1e6430d838f15b62bc41b287cf15bb196c4bb4adb83c2077c46942d583ba077c6b780e318b2268c504812715d60e3449f871b03a60d346ae873716360cac5338ba705a92a6e0ee81df168e05e45e54a6d92321c1e3838c02941319741e787ff131b1a5c60449899ade262464448679ade07740ef8866931307740ef8d68924735bc0ee81df18ba2e2c0bd8b1c923f1fd43e0491d88a201aa364c6990d9229b248dc7110aea148a467c4db1621209626d847a902b0aa437b480b855213dc49147d18b462a6a3e4c3ef0cfd1e8e34d808b094a11e23a0cc471aa91cc6337866507da0fa4259472f811a136c510471f904a2e42372cd5b0cd619bc504866d88a6016a311c08d03c6077410c4617862a088a2d0cc6108c514be1408a9e872b2f8c0ce435186a21e5c3ca8bd086a32e945ce41f984f6078c0ee84bf01de07e214fc69d1235086613d80e883f3034c69140e39ade19ac1ee81e303ba074c0ef83d70cca07841a880e303f2061c0c08a1713aa3594576880909ee086414f81270a5e0e3c3f387ed15e2262490685f106ca207446487d10b461c6c3c78aee853f08640ef80e303f2061c0f181dd030227546b28aed09ee20244cf81d307ae199414f858d129624bc2f885ed15e22b9c3f387e90f46167a14fc1df03ba078450b85970b462ba413c8aee8433077c07181f90302061c0ee899f07ae199410c836506be2bc456e87e90e7e1cc210cc1f901c6061c0c081dd03be186c093861915ca1ba456d838b03c2285c30b8ae904f22bbc19981e313aa359457684f70552074c40a41f983c6077433783e103f227943118d6501c6287c10c8b330b46074c0ee81df03f22b7c2f98395053e049c30d85a0853f19bc1f0870503ba07e41ca80e3143e086459985a303be2b7c2f981d3053e1686497894b173e35ac20943b78eaa059a14fc0e303ba07e44d283510c2e170c30c8b9b172e1b8c1978e0b0fea0a7a197c4d51bc90a7e335865d07ae19942c187150f7e0cbc2904219872a07740fc80e303be19b414f82190c2e186c5cd8279024d0e560ee81f90cde0f8440483b6853f07740fc81df15be038c50f866b07ba16742cb85a117322e6c5c98279024e35946b5829f0f1a1e3c6a0876d0e6a2e145c5881106d60cac1ca88ce853f07740f189e503be2b7c33786650122025c14f8b948cdb07740f189e50cde0f84311c4f7076d086607181dd03be07e456f85f303a624bc465865313022254915875504310ede3828b9e8433038c0ee81df03f22b7c0bf85f3143e0d4433583dd04321c6c3c7421983ba078c4f281df15be0f5c332888717461fa439a873717322e14195836912621c7a0fcc1e303be038c0bd89d91aca2cc427b81dd03f2049c40182190c3a287c1a8866b07ba074c1eb86650fda263429787e7102217c449785a316660edc3c7452f87ae199434e8c96876f1c6c4c4881d131a074c0ef85f10fa224bc1b5859d16321cec59541f983be038c0bd866f07c207e43828b3083f3077c071817b143e0d4433583dd03ba07840fc8b330ed609e458e815d027e354c3fa878c83f3078c0ef817b13b213dc15488090c3a287c0e985a303f2077c1eb86650be22cd43f387a303be26841eb86650be217b459a8b2b065f167c3f4421983c6077c071817b13b226840c28a1f06a207741db839b036206b41cb8393024e2c3c58e86df0ed62cc459984f704520124029804d10462be444b86230432085c6db86e50fea24720bec39b072e049c36f8c3681c705f433783e101c6359a116cc810dc230da0edc6290cd9038e0f0817d1552076c64485a3066608b40ef8b2f03c6282c0ee8b9d03a60f5c1f082a909ee0cbc0ca836906da064c6278c231066014c0718bfc865f078455481e3141607745ce81b1035a0e5c1c98229186e31740dac04700a6269c5fe4195836a13dc15488bf078e06542cd8a370a5e06ac0b141b5855206d2073c2a90b460ccc1b880e7036b06d40d783c7146e058a073c3710bfe13dc15485a3066622fc0d680e683b708b40be81e11552077c0f18a0b03ba2e741a8866b0f92076c197832506562ff462e8c4f1aca1dac643812709ee18a45ba81e11552077c59781dd173a074c38d873b0e6e320c40585f90b3a31fa116c17d0cde0f844048d6683b705f444e87c903b6078455481df165e078c50581dd173a0d4433583dd03a6) (ReplayFast.packedGroup 6 0xf740e983e106aa1ea40cf8699036206d63d08be7048d06c607181a18d321c5c3e0419f83c2077c0738a2715fa06544c483330b460f5c33287e50e361e220cac1e103be19ac4698b748283060c0ca81df01ce2cbc0ee8aeb071a078c4ef80e30cd60f740e9810b0b36067c0a089890f1606641b78c59163633441af83c68283077c0f180e713be0654085859b03062cbc0ee8aeb071a078451380e30cd619740e98807066608a41e3813b027e05041b0835f16422d145848b1b0b0e1ae436582bf0f91067e0ef81e301ce277c0ca810b109248342cd8b2f03ba2bac1c681e1144e35bc3a7819f131208a409f8141035e2c845a287ef0ee6049a0cfc18303be039c59781dd15d60e344d180e303a606640cf83c706c20d7c5848b1b0d721b2c0c987650cfd067e0ef80e7165e268c6b780e303ba20244018cd11536049c34c87a10d7a19fa0ccc1e103be039c513832506562c8458d876b0325060e0ca81df01ce2cbc6b781dd15d6060c1c681e313be219c0cc86410bf617dc2478b43033e068409385eb0362070c0858849036a483451541c383c2077c51381e313be0154026804916762aac0dbc3fd1b9106d60cf81df01ce2cbc4338365100a0774575838d03c2289c07186a30cd60f740e9884b0b3620741e387cf06661c6c3c589888363039c0ef81dd15d6078c4ef80d11682033c58b8d6f0342049c0cf8195165e038c35186e103b6262c54d41a183be07740738aeb03c6277c0d08b410362033c3748b168363039c0ef81a11682219c0cc85f7168607746b785fb091e19045978365100a0654575838d03c2289c0f189df03a62a4c590876b13120ccc40983c7105e220c08581c3008e01540a08b3b168a10a40cd41a183be039c43381990bee2d0c0ee8d6f0bf6123c3208b2f06ca20140ca8aeb071a078451381e313be074c0688a9316421dac4c48333102620bc481810b0212011c02a8091167623640cd845d082e13120cfc1df01ce2cbc1a98d6e8333077c0738b2f10ce0d94402819503ba2bac1c681e1144e078c4ef8d6f03a606643ca812702fa2d04068862715261f44590876b131105f63c8865d079e07740ef8d6f10ce039c5978795024e1ffc3a789a301c619ac1ee817d0dc630243c78d728333077c0738b2f06ca20140ca81dd15d60e340f08a271ade038c351866b07ba074c3e989771302260c90688bb064a0ccc1958b2113122c6c3b581270c521fbc497874f0b3a16443c5419583be039c59781dd15d60e340f08a2703c6277c4d18d6f01c61a8c33581d30ca2192427884f709d6123c54d8b410d8e1ad43618867039205f43e9898311760c941998b210ece26220becd6f03ba077c3ca81798dba049a073cd6f01ce06540bc834f02f905e60f181dd1ade039c0bc89ed01c6077c404880515362f3c36186c51776030404b8cc6832b078c0ee8d6f01ce05e44f6829b05522e0454d86df03c607746b780e702f227b41548a9b01c6077c15083d10d8e2eec3628a3f10ce0d8c351835105ae26043af81b682fb07746b780e702f20d8c49f81d303be0f5c332817d0c86191c2cb859d0b462f245e3898904f20ed409388bb07121e446ae87350fc905f60ee8d6f01ce05e449f80e30d46077c0be832506660cac5c7898917121dac093819310ce28fc6ae82d712ee48340ca862117921db448c41958fde1d3c48c419381c619ac1eb866506de1cdc68d87e482fb078c0ee8d6f01ce05e44f68363127e19ac0e981df0cde204c45d8a67078e1d4c4c18895146e1a9c5d7817d0326065445f85fd0bf2123c0b381a1178d06566b780e702f207740f189ed06c6038c35186410dee2a6c0ca88670fa60d4436e86df10022f0a0cac1e303ba35bc073817913da038c0ef86c503320f420c9c1d301ce0d8c533817d10261d4c41781e303ba35bc0bc89ed01c61a8c0ef8109012a025c1e8848f0d8e205454d417d83c607746b780e702f227b41b180e30d46077c27884f7091e2a6c36186c710ce0f4404a819e81cf038c4e180e702c71a0434b874681cf0784554822d1312168c40381d90326078c50581dd173a35bc0e980e7190e0aa427b8195036206b41cb8393045230dc0da892281cf07745ce8d6f03be05f41168989100e07640b1819303c6282c07186a303a6077c1e188bb01ce260c61180951a32030436188670bfe1f521e1c1e1155208b44c485a3100e058c0c981e3141607745ce8d6f01c61a8c0e981df05420a6c6118c37163a1b1c36f886718f6049c2ff87d509e218a45f2422d8cd60f743c780e30d02270c53641d982c6064c0f18a0b03c22aa40ee8b9d1ade038c35181d303be0f0c19283330656248c4c48c4f0ed6049c31481d90e6e1cec4338c830bfe16743ea87711302025404b892f1846123c27b86c7190d07660f08aa90666262419289230cd630520b1c1e1155219ac38d8163064a0ccc4918c151311065e38a867e82c7078c505819718460a840c981e1155235bc0e981630c9e191c2d1819913121d7c44e83c682c7078c50581971846025415081e1155235bc33581dd03be19bc0ec8c7902c619242fe85f91066123c64181a1808e47620b1c1e314160784554819718460254150871b032607745ce8d6f0cd6074c0cc895910f21d7c0298a4317fa058c5ba81ad1312201c1e341978e36064c0f18a0b03c22aa40ee8b9d1ade))) (q (ReplayFast.packedGroup 6 0xf441b6809512b101360ee81e313ca074c5cf84f7032901260ee8b951726078c4f285a30cd619bc023804d00922aac0b3845b12be0ff491585311731014e071810d18b235bc0738a1f03c607740ef89d915be06140b28055009a012459280530bde17b42df8b27155606dc595405381ce35bc0ee81df15be078c4ec8a1f01c604343408c5913422b74093839b0c3a1c6c07d83330b46201c0e9805302ce259c4b4892f117613c427b8b2716621b1c36181c882cf168c081c7510c7d014e0ef81e313b235bc0738a1f02ca014c57c81dd15be038c086868118b2268456e81270736187407d85a3100e074c14d8103161e232444c817882cb07740ef8d6f01c604343408c5913422b7409380e715be18740f189d90e3603ec50f83330b46201c35181d302ca059c598817d077a0a8458086c70d8a2c9c574881082fb077c0e98a1f03c627640ee8adf0c3a059c598839b030613c40d08adb164d059e15484f7030505966b780e3021a316407385bf0b7a04046fd410d83be039c6b7817d02f6287c0c985ef0bda2cac0cf80e31ade039c0be817b03be078c4ec810d166213dc15480fb143e0ccc2d186a302ce06ac0b2836910c9067e0ef819f164d059e0f181df13b213dc15483330b46042c4268a4302cd067e0f181df13b219ac337804700aa4764592419383c6077c0738d6f02fa05ec4ec810d1662187407d8a1f0b46201c0c980e282f3039c6b780fb143e0ccc1ee83e1008e09144d38207124604fc180410d83c6077c0738d6f02fa05ec4ec861d01f6287c19985a3100e038c35181dd03a606c40bc8af9033e194c47e892f0abe1d5447d8981035e2c04150810d164e1b0c0d6881103921e4c45f8127072e1b7c58741af8362077c50f83330b461a8c1ee83e10d8a20444588b1903ea29240b3410d83c6077c4ec866b0cde0a8404c810d0926011c02a83f108b62c920d6c1b10d46077c36386c303921f4c408419f81ce35bc0be817b03be078c4ec80fb143e0ccc40380e303ba13c42758b2716521b1c58086dd0542049c1cd819f034105e60718d6f01ce05ec0d881e303be276430e80fb143e0ccc2d1880703ba074c0d784f109d62c9c59486c3102206b43c98178835b05ec0ef81e313b2074c50f861d036206bc2788b270d86204436381c900a60a9435181a10fa606b44be8a4302c906c60ef85f10bde20443618b26835f014c15281838306194c2af810a8343078c0ef89d90d46074c32484f1164e1b1c36181c9102222ec4c187d282fb07740f189e51ade038c0ef817d1ad60a8414d83d116f61b1c5ca84f10dbe06820bec0e703ba077c56f85f303c6279407d8d6f143e0ccc40380e30d46074c0be8127033e068427884f709d62e545cf8b970d8e1b0c37083d110222dec1b687d30732102a0d0cd6f01ce07740ef8127033e186c56f85f301f6287c2d1880701c61a8c0e983d70cca24bc4c082d7102206843f2419f87ae19943c887e51aa1066602a84f5032b0edc329417d81ce07740ef8adf0be603ec6b78a1f0666168c40380e302fa07740f189e50cd6074c3378193173e1b7451986df172e23243298b7b12021d541db80d3098e24c4023841708b22e4a0c9c6a303a6202a0bec1dd1ade039c50f80fb01c61a8c32285c30c322e5c36e8b9f03ba078c4f283330b4619ac337832f102a252c4a686a7076e1e145c940fb81ce35bc33583dd03ba03ec0bd818117421e3c07d8d6f01ce06040bd81dd1742038c34081dd134a29b207dc0e71ade19ac1ee80fb0f9a1e3a0a0c581085d03ee0ee81df1666061c57740e79ade038c33583dd03c6077c07389a3165e277c0a082a105522c2454d86c101f626243c787070f1903ee07180e7028235bc0ef8b2f03c6277c1548a9b01f62b9c43382a116121b1c59e85fb09e21b0435b83c1078a077457581e1144e268c35181d30b4605f40b2813f035e2c84497898111622c6c15f867e82fb039c0a08ae710ce077c0f189df05422c240718d6f165e0aa454d86c7167a17ec27883bd078a077457586a303a62184521881d11ea1f4c313817d1681060e0d581b3137e059207dc1df03c6277c1528afd05362c5c1508b0907ba0f8402380ff01f6091c122826b052233ca0a0c1dd03be039c57581e1144e078c4ef8b2f1ade0f741f08183028206ac06780d1162e2d04374819507760d841af8b091636064c4c485a303320594023805323e22bf20ccc1df01ce05040ee8aeb03c6277c0678b1701a22d043748b2f1ade049c0d881b3071a196c42f419583ba077c6b780e70306050457581e313be033c58b80d116821ba40938803036206cc0d58b2f071a0784513866b07ba074c0ca819f1312066445e8355241a290c3f781650e9e16743c587351685067e2d18333148906560d881df01ce077457581e313be05046b781b303062cbc1c681e1144e268c07183dd03a60f84023805315fa06544c48807066622f41aa920d0f52067c34c87ed036a049a0d8c1df01ce07745758d6f03062cbc1c681e1144e268c07181d307ae19940d841418306077c0738b2f1ade0774575838d03c2289c4d180e303a60f5c332814103631e441a687e50e361a0456e812710060b544c485a306661f1a0a0c1df01ce2cbc6b7834b03c2077c0738a270306078c4ef814100a62bf40ca89890666201c59781dd15d6011c1c689a301c6) (q (ReplayFast.packedGroup 6 0x89410e45bf883a208a2dec6050fc1168e7b6826d8d1e3e1a132c26d04ca0f9a2cecd3d0d1e34ba199c04d0b220ccc7bd43d18b920f8c28a843319690cce1998f49003a19d429884f307a210cc1fc88d72316166e28985150b361564793459b9ef2172479f4597803a28a41fc847d086610bc216854d0b2e241c2894597910a24540f881f30e56089412987c3043e1b8436b43d1885e10b431a85870b4a0f42199cf49003a0cca2c8c04d1eda19d434785311f0d15863fa87768abf235c8c58ca88a630c5416344f386260b1a278c91111b6144c20d83f889d7112421644e7808210fa262d1711809128e04586771219124e1a48182892318043048478891f10fc4888756809b0134205443f810a209a209c5c91809102e7c386911ead0f462d583c5804e04d21dec08b0996126423b41258cee04921dbc6911e990e6e2ee81c9156a11ea026c675009a0d841c68f49076e0e6c7b68525071e3dea1cdc3b7078a3db47ba801d0cea3dec69a857507360ef41908b870df634ac66084dd078f1804338439b91b60e6a1e2c3b7003a3d4c7a88f550aea0e6c46a88f1010e33fc25f8465078716ec0ec43b786d20edc7ba810d003a0ef448885150783172479d43bd9e4e01041dcc087104d0ede00e8f531ea20edc1cd88d7231619dc33985150b8e10bc7ac81c3036e16cc3b343b7803a1534289890722d60fe421983e31e650ed62e4808523010e6e27383f8872f0d9c6624393826e0b1c628830710ed0e3e2ba851e871b0fc434643618d263d5a1a7c4a30ce101361b08f570d2619d41638c51009a0e3c00e8675021a1fd41c68f391e4a3dac041804109aa292c5d482591ef90136188808b0ce60d6c1ea804d052a128c7b684d5069e11ec37987fb0bc50e3e7a2834f1e8d0e36045838c809b0f541ba8377011619dc3398477009a03021c6c5dd03921e8c2518be8871327842a54371a3aa475c1b7c5ab08550db626a8ba886c33d5c04586931e920d841b4c5271f090d960978def026d0d863398f6d09aa11dc23d847d0b7630fc5144351924a23521a7c4d5163d0cc62dd8330869b135423b834b991e11ea199c4d51a950cc623e8478865f064412980c2865711f42198aaa864b1a4c7b6432386ce145218ec08118bd0c0603f887c85ef01e450a42d7810a31a216ac68917190b4e2218c5a857f009c19842a5805e13ca150c07916150a761b8877084f31c2c55b410985520422121c0191a91090619b8cec845b004c53540b1803e02c2114c5ff110d07d634d8d3883b71a1c017854910ad076638c852283a7090c1ed824083a318b45f941c98d4230820e1c70f1da506de3878c28836b1c6417b40e38d0a038a0d9c5af1a8106c60468a04835f1a1467b41ad875e07420d0c3471519067e2d482d283331a0c5274195874632620c9c719059506163458a7a83071c64164417f8c2610fa0bec5bb0a9a148a084c4f702121c8440a41798bd219542f341678512088a0b2c1690e5a2ae40ab4127863a088a086c713062e0b1a081c70d0e9103ee30287e481cf0aac14a40e3805209ac1004055853a104a029c2ad074a0c8a026c4ff023a049408d404983ba077c07186a31ade039c0248181030e014c093810d009a1904322861915ca015457883650fa625fc3a981df03c607744ea86dd102a2bb202ac1dd03be35bc029812701ce01240c3818101c6043402685c30c8a190407d81e1142e0ccc0f189d5133e201c35181d300aa1a643d086c90cfe2b8c36583d10132124447f834f020501561eb866500a904360ee81df0302061c4cf83d70cca1e441dc805594121f92026cd6f00920d3c0ee81df1ade03ec0738049030207840c38a170b46078c4ea880701c61a8c02a894d021a0f441b082a1009a19242f885ef15e22b8c36186f715d901364c186a303ba074c0ef86530fa60134578410d83be078c0ee89d503a6043432984f109ee2b8c3638aec821b07740ef810c80ab03ec6b780e7009206040ee81e103be061c50b833303c6275440380e303a6040c1e88055021b17c42f78af10d9e2b8a02acd6f03be07740738049030e074c07d88070302078c4ea81e1142e0ccc08183d10b46038c351805515e21b144058aec82070d8415088ba80ab03ec6b780e7009206040ee81e103be061c50b83330b46078c4ea880701c61a8c0e983650fa622ec4c082a9054224bc57683d109e21b1c571405381f635bc0738049030207740f081df030e285c19985a303c6275440380e30d46074c3cc861b071e014c57885f106ca1f4c4c08983125e22ec27884f705422b8c57686c707a1014e024838f01ce186c3cc80fb1ade06040ee81e103be061c50b833303c6275440380e303a6014c2f78ae30d861b3c57683d105520d84391405381c635bc07380490302061c026838f0c361e6407d81dd03c2077c50b85a3100e074c464920d0ac101360ef81e303ba275427884f715c61b0c576404981f6201c0738d6f01c6078c0ee81d303be287c2d18333021a1a0462c805302f617cc4f289a515ba049c30d819901ce07740ef8d6f01c604343408c5900a605ec4d28add024e186c0f189e50be61c6c07d8a1f0b46201c0e9804909e224bc4b381028093039c6b7805302f607740ef80e3021a1a0462c89a515ba049c30d81e313ca05fc2f9871b01f6287c19985a3100e2e54024804d0d8e) (ReplayFast.packedGroup 6 0x2674110820305560e9468383e6942b341c0284a0f89be0a44658883686831d2c3a1834117f5134e35084d2869b1a7c1a641978d42065a1fac3f5049d282e8378689222128262c088b88f2700f43c94a058cea16043bc49bf897e26fa4f6c01b1d991dfe140877e93cb09ec06e49df886614941fc44b18e8e171431b858688771a143398971052210ea254c4a9096126964d287c893b3096412649cf88fa257a4aec95d048526fe60d916d118d26be2ba88b8934f3e0c3408f84934b121435c49a3a21e1a0488849a189aa33fa4cfc43307c5262e30285e08bd315ec2f4438d871a0fea185c5c9061526262e48085104e0c2e48888f70eae153418549838af6260626e8cfe8fb319d433987f50bfa1ee426e84cd0fb219c23e8c7d1044525f6817868120611e4e41187928e7f1cfc3dd4977891a01d4543496980822a1a4b3c1bb07f51ade2428a5689a7134c2ed85d50d6d257e01d8ab08ed722e426f8291106e284c4ac876b16d5256645c84df052220dc5098b6b00ca10b24a6c86f031d134e23d84d308f124fe01a8e2e92630e9414a433186620fea1a5c1b10695248e48888db07810cc61988514923300ec69d491580763102313c5690c4d0d2e65984d70695240e04285c922dd23fe242887891fb02142608765185d23ee1d081cc91eb11f445a48d992de17143808d008f0b1e1434386832289234e2ab8756912b22543428681211d22fe4578284917b41ec344912891774014344904491633fa43408fea913b431c34090c8884310843ab4899810e40da44ad08d0d124512443d1270d0a41ea441d1370d0244e243ed1270d0244a243cc0850b9246f4434c527180d219e00e801b1d952196293880890c3096c127483f907e028242fc01900f2095c8b0484d8d023c4a425c63d039920ce8228681208520562938ca8902712345434811891a01dc543480b80ee209a404c425083a32da401cee90d163b3a39ac7350d0a1a2c87848019fd21a147d547fb8d123b3a3f7c07710451fb603a88228fab010c7d047d184f645723e7c68f22751f36079806c8f93096444688a90f8f25748bc47a19152093a3ccd1ad01b51e4e4548a808f1300fc5f64785a1e61a0487847718d26427a3b5c2b70e751d9601f8d3a8ebf043c05d4755807e31020a5c2f502c2052a3a4c2cd03e11d1e3398c948e77087c1118337048d1cd6832868321190d861b086b08e671514391c44f18951c1e0218557091d157e21c85270abe0fe2381c5270df3172404283228def02142e4843f185d1b7e34990568dbb155c37341bb83762352367c04322c51b2615783e68d8b1a042e2c6730fea324c4b7459b875607322cbc47b08ee16ec23e8c428a23136c5d4438d95a223521b4c5c910d214420d9c315138904a61818222824f31bc2d141178e661eea026c04d024e06cc1b480270252341c16682e1022e0e32094c621059a0fc433a842f19fe147c2918d2b194210cc292853d025218bc33881e31a4e01a411286da871b009c11182210326089415682470c520f9c5298d27186a10cc29286da822f0da42ba838d1a0e009c2e282e1061a0af42cb826507ce15bc3108675135e0afc33884a9022e1c0c36b80c10fca04ac32285208b2f01240e88c34896312c433844a38c5e2aea1b4c369071a128c7a48d07059a17147bd8597120e144c2a6842f08661b6c1128221062a166a2cbd16b0b2e3e12360c88d0d731dec8b889cf17fd0f0658383f886db1a447c341b3809a049c1c683c10cea0db47ab86911f0e15d428f85230bd206cc0db8aba8783049c1b48f490d723dec7ba83c1003a352c25f8515121623c46028f3a8d730db41c646b781160d3c33884c908ed1ad621f88da85770ad415d80be8d4f11ec23b862d0df1134e269834e8cb70dec13840a3804e16ac2d38131014601aa093c04d024e05aa329c3410f1d194612c808322c1193e19f85ab23a9049e09385a30c930b8463783150326088c147835a8c8f077c0f180ba8c3b06440c6412786d2049a1dcc0431045049e7b684a31e923dec1dc8d07024d171633a83130596088411181650c39049e2d181271a6a0a3c14482e107cd0ee600e8f751e4e32a402183b91221087618a821c8ac31f143ce41a5834a04c21b0c92511110cce33a856082d70d847b6404d8cee19d402683330a4a17141c6816b004e0da42f9851f094618842908137001e15bc65f80ab015219c4322c673099a1bf437587a50dad190e0d280c28617283c602416b871a17142928675004e04dc1e281a50346068425183690a3e1484316816b0b561794338830b0b150da61b48f7a8c8310e45554499875a1dda1a7c499069d18fe2698cbc8c530e7430a46218cea1882313c44b085d18862b18cc10a3d05ae0b4816b02a60884111861d855a091a185c6750ce61bf43fa8b3f0dda1ddc144830a8c3711ec67a8c2a8c330c2463582208c2b0e7c11145ff8fea1ee22fec6750ce61bac35e87b88bf718cc90945f78ce61bfc14486ee8bd319dc33a86730cae1fec3be87670ee9164633986ff0dd50cce199804d0b22009c2f4856f0ac617b41c685f30ce219d40c182c7073a0c0c33984cd0dfa17c4375828916b20d5c1f345f3804e14f40d281368be3133437e8cb08bdb07840ef812e8bd319d428f8cff1a56148c29e8cc10c5e185433881e1025d179e13d821c8b87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2402482c90b760b348bd8c0f03d531ae6dc8dbb03c6077441684bf098203ac6964c4393320f841eb827104de12bc6bf86bb0d9a02dc2ef891d19be00546088c42923b19ac0f1866f03c2165448e4c69847e01a2621c99904a611f41eb83e104e209bc2578d431b7600d40438827104623dc4548c42915b0f5c1f088ac98c300dc5934c5f859a17b22ffc70f0bfd3176019803d19b9316e1f6865d0cca2f9c4ce87190bc526662978998953f078c0f0806a93330f841eb8c4704dd224644880488e63020c03f8d228a5f14bc056826b0e622662363cce70872375a297c52f07ae0f8413884a51bc914be1f8825308fa19bc332845d096612d435d86c7016e02b454f852e98b3078c0ee8c4e953f464c0f181dd153e313e14880e8953f19bc22e865d09c61bbc13d8a9f1a6a13046eb4c43a2f6093c61fc5bb06920122320c0390c81177e32e83d70cca0f3c38b87190bbe30f61ad80488a5f199433783f108ba12d425986c70d7609ac129847d079e30f407386ef097e30fc6be852f1a4d30fe129801d153e2f74476888503de08346d44c3d8cca19bc1f8845d096a02b40f181dd01d611f4337866507e2117425a80ad04a612fc61e827b153d30de52e918f1501015e487917100ad2df66178a6f16fa19c2617c5450a8e19c2615c713058d30a6159824487470e8c1ad499b8e1a266a611c66108b129de2d78a769843152434381029837059c11183ab07cd3016243838c9803076430d85a50c6a162a5fec31502cd2fee3f187e90ba6182c30d478d8f1a2fec5f9c5af0a3d2fb6144821f057232c23f3c7e3193e28943f34be98dda13743ff4be58b5616c428f45a98b52194a298c7130a612f8e2d3915697a30adc08f478f8f1e26343824bcf8b4a182c3384bcd811617925e5c3a702b6484a5e1c357183d2bbe5e1902915de43fa5e1cbc3221a17348154bc38b92171c81a46c9874a1b225e0c21f063d2eee3458200971317240c542e78e1a0b9c5c447ed807a1fb25d8c08b020d289629d8b848c870ce4512434f8116191c338834f0c852ebe3eb869918b21eec31886010bc12e9e18382db058d0c661478318974b04bc09a860d034d2e8638682c8944b16ac5124a6b80fa29aa5cfcb9f174217242e590e4974343bc2e690de973f409c81085c7203d2e765ce900b2006171c8004b9d976217342e59078973700c46534a3f947e431480985cd216928fe51f85cb0b8e404251fca3f2035186e38c85208923124430d4b9985b20c1c5c54b978c0617925cac1ab1f712e4e2bc831702bd2e3e0c98d4f0305238e47185e2971b16242c385a70859212e074884b01d92e2e38c82c6931f19d416346138c26069a45bc8b7131d2e2616a82c8970b1c2c2904b81874a0ac41f34a7389ba29ca5bdc6d50da20e0c30587e496eb06dc60a81c28c37169430d45ff8d3a17fa5b5c6010b4a18b43384b45968a215a5b2c07b090e118a3cdc5c70f352d1620a84310a412d062e5894c8a570fb4295808b238214ac045804109aa11ec23b85bb08fa2d142338b248a571a44103852b0036007400b8e1f09aa0fb44d0842d1e2a3b3c224871305ca2f9c33f82c70e8e045c5ac452b80822d040398827122213544d0842d0a9a10cc28b852b15552d061a5804109aa11ec23b85bb08fa2d045a24b4b81163aca198c5270661214e17988529693136c2cb4b0180522c02051c5a50145065e1f68196933b0fb44ce439b8d420e6a14ec80505392d1e38885308173009405c43bd8d3e0ef253fc01f14fd0dbe2da836e968b0e1c555854d086610aa5a1c6911df12d0651a834c967f00743834b3d87d6457a574c10f011222e426f80eb22ce18e42cd498b93161eea507ca0f14262ba459dc2b915ad2cd602e873a96671c2434c86810b292cc63eb87b8965f13542164b2d83622cb208bc673069619d426a87f512de1bcc158829507960e941cf8cbb022e0cca596c08d06991b7626086dc96571a3c82d4b298a9a123a593d16314b92c96045834c96430fac083480f87da203a58fc02304050cc648888db06612c763938b1096370fb4517434b811a0d2a58cc7d724052c5e01e8f22961f1a3c78a4b0b8d1e411a584c69122092c061018205046232e257ec5c7187e231a57cc69f0eb1202e00d880a81ef020c07b4af18e26203a577c5cb220d2bb60d58d1695d7149c440411d856e0472574c4df117220dc1488959085a169c2f8845a95cf09ec4b24adf8a12116a56ec03b15b702044114ad1802e394255bc03b156b02045294a1d8d322872558c44b08552aa63eb874a81bf06ac06f4a9b890e3b7a549d015151b1a4482349898066262253dc0791d2d29b633285e29473005c51c4a6b8356063a533c5c9149922064408d4a9247149c4914a538b8e2936413838711ee2932527c48704ae2f5a1e0c527078129260438464933f267c5214a4590520c2a521c527196a21a251fc5c9217928de2198c009103171c25f888086c30d840f74a3384b2082e0f7820b0499259604189649457135c67f485b80fa00ec0d5885b103d1d6e3ad879e934b021c4d2479380fe1e4a3e1c7c30f39253603e803b0356253440f47ef80361fba42dc85b02991b8e3be86e319fd28a601d8a278ab20e1a155cc490555287e01e8c4092ef149c00d89769023006c4084a178d2244ea4cec6a110810aae6398bb30466) (ReplayFast.packedGroup 6 0xb3426d81f9008227e467c8d2304ae348454049f986a6217c68f49f79b2a0d4c6aa49f583f201040218d9c93e7356c1a98dc893e306c461d49e7807606ac56549dd9ab20d4c6db417b8d8e05ea4edc0490cba29b24ebc13d104524ae0f181df011627e21dcc3b90f41237e343880e905b095c1264821807e208a23dc01f08f6032a005c00d0016191a35dc69907d24742336d15b1721122e11284330db511ee4cc864683f301c41ee83d707c20f3c24541e780f624aa0dfc0711a8a2a546238d808337197433283ed07de17820bdc0910cd619bc015866c8197078c0ef801f017901c603881e703ba002402481e1037e055a038c9dd182201c40cd80ad02f6032c32389da819705ec0658c1100e2276c335866f0056114c52a805a82f7032c0cd81dd13ce304403880ad03c20fac410800f02b215340fc817b004e340a0fcc0271a1505ee00881e303be05ec060847d0d2237e46778d77006e0ed20bdccf91a1a334c2e48037070d032e608807113ba032c1f5800f003e344c68140cb83c207740ac89dd182201c4335865d0b060fbc007801f13b501c6335865d03ba0784038815918222774065817b0d76160c1f7810682f7304406581e1188e0f740f183e1001231a2065c17b19ba2774065417b9b520f8462383dd047a07740f0815703ce01240fc819b00e2311c05681e714421aec34984bf1b02095c113817a83f300240dfc2bd0bd905ee024834903c607740ef8bdb16a62bd44f8809702f620b46b140718336024446f8c4703ce01241a48071037e335c6938c110026095c6948a19049d06fe1f08c4707ba01c4608823d079e0a540fc819b015a078c0df8d7d19b60a0407a89d713e506fe0f181dd03be095c23d8cdd050227dc5b48aff012e06fa23dc1e3176a0a046d4407180e2311c1ee81e307c207840128069182208fa0fcc19b1bc901c60488c47033602b40f380490692078c337866507c20f3c25a8c11052a01c40fc882b097e27ec23d8da119c627d46c1447b890e11ea4fdc1e31b32337c6bf89f585022ed223dc1e308f635f466d828101ea280223dc257105907e61f083dd047a19943378091096a02b466b8d271a5234c46968257044e121c5ec407187c20f3c60882950cca19bc0cd8091096a311c05681e700920d240f181dd03be01c46938d311a5a095c527848713f630741ec81f9105901c60f081dd033605641f083cf18220a54332866f012212d4056865d1056138c21480708813275c6d4419b83ce01240ee81e102ae0af40cd80090bd9066e0f3804903ba07840ac854d13ba0f841e7872f18220a541f6866b0cba0f5c007835b00221a8423c847b097e13542c1861b0a4a1024623810715f6066c52a8ce713ea34a46ce8d99007e29e24fac1e303ba275c34989f517be2d740678d2e93af089c6c541e783c6077459c81e71822275c0ee8b9310422a8a4ebc1dd03c22ab44eb802113ae30445898a39007a00dc66b4a399822275c5898a3913ad2ed607a825713ed28e64ee8a390d2237e251cc01114712c4e00884670b7636946948c5d070d275e4ee8b3907da26541f08b3907ae275c13782750d0a1a6c62d49d787c20f3c608829516720fb44eb8d291a062c4c238800e96270fb4415846d001d275e3488e049057078c0ee81df13ae20ac5da8c1d012a2c4a5dac0cf01a62ed259cc65d0cca17840ee8b93104230445514b03803a07c2297c1e303be191c29780bc80b3078c0ef80c1017a022c02c41e7811a079a506c1e303be2c0c59c8a0d012a3092635c0ad018130e60ef81e10a8230e2151c49d0545317e204852098130054113916480e30f740f183e103c201c258ac68f1bf128e62dd8467070d27f634c8c0893bb07740f08b1493af078c0ee89dd13fa275c04d89e301ae27da4ebc1e303ba077c4eb80d713a927f60ee81df0132034404b8ad893bb277404b8a3893bb078c0ef89fd01362772621c70f03d5303e2ab855d1bf12c5618b815695cb11f45eb4a558d8e36f2516c143028a28b251cc1dd03be2c540678ae49407228c48ec893042d02b662380ac91171c540f544c5816e0fac26246cb8d2e2f9a35dc1e303ba137c07544c58e2e07ae34c8be6815b0f5c1f0827100b20fa434184c480b302b41f083d704de09c40f181df00b207ac05e800d098b02dc34c85df0cfd0efe445824c83d70f841eb802704dd016605683e107ae09bc0f181df13f2094c1f083d704de07ac33a82710d0200240398089077e362c05b86cb0ce619ac0f181df0cca078469a81310a4a152c2628059111a2224035877b22b60fe454086c71b52208435d46cd8a4a04c202cc66b03c619bc0f0843308b6280c02c46bb83c60f840f0806b085a1cec25f827b0dd21eec3dc83490b76092c8ce88a91a8e28e467143bf83d600746c541eb815a0f841eb826f04a6078c0f08d7f1b76021c0f58009011202dc69683bf00920d2412788a1110a131400a85ed19be0b3452a8068898b317c0f943bf9b76021c6bf865d0cca178438a83bf0f26292c6cc803b1822350a1dfc5bb1ab636ec6bf866b03c6077c33781e1002a337c03580690bda04c42288225059a0efc0f68cff111a12fc26241eb83c6077c4fc40b78cba19942f28890815b0f841eb826f04e2094c23e89990d761b3405b80ad095e35fc2ef891d19be00546218d99044e16542ef8dbb18d6)) (q (ReplayFast.packedGroup 6 0x5ec323434f9bae08640058059094a36f41a7801b1a210d3e0fc804300b236f423e8aab1b7a016423e81df03c21b1c54385250e81086600580590cde19940398467043212f451a869b104908660418073001601646de8999012211ec32386e503621cc20e4c027069d002e332866f00b212d46de8999016e177c0e4800b0966086400e801703d6336a10cc1c90cca19bc02c84b51b7a009c2978089043207840ef81310a4a01cc1ecc47d150d086649581f8839319bc0f1866500b212d400f81e11b7a01ac03482250866077c62385ed02620b3429286db1b1506fe1f7800e83371c642a182e90e9503f65bf813f14f9016602c8dbc813707e401d881f10de026a02dc3ef1115016602c801b00b6066a04cc1e303be31aa02dc059003600440f181df01fa224202cc05903920f841eb805b012207e46b781ab013209bc13a8685133a06fa0e4c05b037e01640fc83dd07ae0f841e782191a4602340d88c1900f207246af85bb169e032e2ab80ca8433016c04881bf00b2077c0f08219001202341ec81310cd60f5c33281e10a960ba45d2448b83be078436643d98d4201c42ee847307b2177426a8c6f18010f6626a816a843306fc02c81c904321f94699421980b206fc350847709aa01640fc82190aae1f94697421980b206fc35084790b76016c03b81f903c607740658d2f0a2e0e1c485803513ea456c0748ce1189209ec6c082571721032e021838680b7344402c81bf0d42022c29780cb08ee19ac337845b00b61354363405983c6077c02c821918d633e210cc05907b207e405680990916086409e8827103623dc8ad8d6322f616ec0248349049e311c12b8d54891701642438d6287b301ec6b14099813219b210cc1df03c2288c0f181e114d202544e9409b8356062461f89e68133078c0ee81df01322b8c04a89e88133078c0ee81df013602644ea405980b2066c0df80ad09160864489880b11ee07740ef84c5090e2d942dd85c907b2040412b8d88898b077c0f08de91b06204468a885e891701640cd880b11ee01dc0ef81e1098a04cc1668c4710be360c2458d910a4e362430d8d830b762d92262c059033601dc0df866b0cca14942a5881107de1c54262874984ae292a262ca87090e360c0f58de88917121c54342198d022c620cdc1e303be02b40608d1080b306fc0fc865d07ba078c0ef83d70cca0f841e781e1008200d402c80ad018208642628349009217840cd8d0319a631248fe8183059a008461a806900d61494245419b869207740ef848708061c54024819b03f200d4021825704b61e843a48cdb03d633aa3d0c71503f201046be81eb1b5d1d2662489591b0108660f181df015a03040fc8035008207846858ce31b4231246c182570cda04f410c44c583c6077c05680c103f2010400287491a0627d424387a104ae096c6be84c51b5d1d2602c8c5900b207e401a80430e9231245078ce08e93078c0ef80ad018207e401a80050e92334c66d848704ae1e823a4c00900b2078c0f0806b141e333a02cc1f9007600d402081e303c234a466b8d311892349c4e8800900d201ac112843300b233cc2438bff11b617b4447874880b3002402c49d183f200ec01a8cd700862c84697492b806a00ec66b4891803a2772415c5cd1299185e1eb83cf0c2d1f960468caa88a7008458d41bf83c6077c0df84531a0a030449580ac88a7114c05b421984322742336c1e303ba077c5b78ad9012e278a06bc0d717f1114e0fc81bf0cda1cbc696803b07da20ac03c8bf904f6114c26a87e51b7120ae00c8c471afd1f960fc803b00f2206c8ad824f0d1e095c12d8dc71afe370438986ca837f06fc05b47a183f207740f0824f14d22dbc4eb88a88c4701e41fac25715a6090a10cc1df03c2286c04b8a68837f19b40df821907ea34d403c801b03f200ec5fc43f584f608640df801b0cda0fd42298d348c2f0d6c4ed445380f207e401d89f110550fd613d81bf003619b426a83f50502188c33681bf00f2006c0fc869f09aa0fd401d89f107da0f5c33288231152093c12b825b08a636046ee86850d961b6438687e488a71a3c22986171b25114e335866f1892114c52a8a0c8c4707e401d869f07da01e46ce88231152093c12b825b1afa1a3c6d78c0d1b690fd669a8219837e19b40f181dd011a08640d8808d003601e40f181dd04a222a44118c4f13e906fe33681f913ee27cc0df8cf307ea342402180b70c462fe40418cf887eb06c405b43b9897e09ec8ce41bf93ee07e432e81e303be19940608891179a094c056846708f606fc0d883f519ad06fe32e88910cca2f3423d846703f20ee467081bf0f4127de32e81e303be1994008801d13ba22445e680bc93e707e401d807f0cda078c0ef8d11018227c6129815093bb311c67e4741804204c2336c3490092277432e8665179a17944f9808d08e20d244ed8183059a07e433683531a3e34fc01d8c4710be27da336c2cd19f2348c3a0801b07ae0f840f2825704de07cc415888904f619b24eec34913b6060c166819307de0124233865d07ae19941f085e51256311c13789f713e600744ee8107062a27e467c8d7704ae07cc444915b13e209343478d2304f6357c26a882a93f307e41a989f9006a33c24eec3490cba199402485e513ba1a7c23b49dd8692276c4ee8c4713ee27cc00e81830cca197402485e51256) (q (ReplayFast.packedGroup 6 0x4dc1bc861293af0ab414a83cb0489214e016885293ab1fd434e896f192a1c0458649d3885a33fc222857d028927461a18244939f12747e149cd805e104442b84f9081126d630881308e3f40a40458eb881e303a438f80f0933701bc034850908a1266637788c70dd50976246825d0f4d25761448142871f15041c7495996ce04c24a7c64f0261035e33a80d70a450f3e0b48675079e13ca39fc6750ce60af439f433395ee1ce4199493383b20f7430d492b98ae2e4a490c2b9066e050a326c64d08e50e161c28136923f1fd434e86ec916f248445b828491bb0d643e083a90595233e223842c918f0eb43ff48ad879a1ffa452c5390c35227e20688918cea148223ac47308ea19cc00484149117135454c85390a6618fc0a24835873a07e2390c58d0e42191a005c00b133520c638585430a3d2096013915e8c9b18cc0e745b78c9a3acc12d9006868f0d1c2db91d480bf017c8eb48118c12202e28081448f1716dc1a3878a8c8f13dc32347f18fe241c412d8ec88fe3096412b8ef48fb31c442b885228f430dcc1cf81428c2b081410182c30c2a07e23cfc71318051dfe1d28470879f341c18982e1079e055a398c41503fa1d1a0e8cb050d0607d40e882a28e5f14cc0a2471f89fe2f42374c79f04a21fac13d81b88dcb1f0451f46db8c6e1baa285c50b0dd51b4e28c874a8d9b18d431b86f28d933ecc7dd85551f6918e631c81570b111b1e26681448ce3095c00c871e8cdf2f2c0e742b5856a1bba336c01d118d19ae45488710319199615986d28cbb095c76f464d84ae096475f46478552042a30bc02f0a8211ea2f6c8db111e23548ad807304ae25722efc6330c7207622cec16902b1157e1a988428a5f08d411b814289a71c3c34e891e8947147c2518522898b1c2c29f847a896722941274219805a0862254c3d3067a2e92252c5a50b050c0601e8281060111ee23d851e892313ec283896e89170b2c163862906e6050a173c6750df615dc06b400b80160b9a23dc00b168911c60058a148863002c3644409801630ba202c00b179d0f9e0058b8087c3002c5be43dd801612421ebc00b16d50f3e0058c1a878f002c58043c3801612a21cdc00b0fb10da600584d2869f002c1cd434d80162c9216ac00b06990996005826485a7002c64742a5801632e2134c00b04d1098e0058ce8847b002c218421980160b52104c00b198507e60058c5483c7002c1694051801601420f0c00b0549077e00589b483bb002c49941bd801606f20e8c00b113d072600587f082f7002c41a4145801619c20a1c00b07cd04f65488527071903f65488527237d035e0058cff0c5e34ac28f8621078d02de00b855e815b002c24e81fd00120d3204dc3171aad026604688ce80b3098c15c8bba8093209c47b80d708c9002e0058c390c2e02dc024805911b9025e341885680b30264397805880e3009458d40598092002c69a80710d1e07e402c8919122200bc61c8dd30ab2122c289407183f234d40d5800b03be078c04c864d028602dc33580710cba01242c5805903ba377c68e809b1872303c4f58097012a2ee45b98c471159026605b804901fa026423e80ad0b3a07e46b78049016e016448c88f7027a37b46ef813f8982147209ec05903f200ec0248d6f00fa246447b865d016e19ac038858b0d1e373c1da84630786374a056c00b00560224056864681fb002c61c814301fa149402480b70cd601c432e858b00b207e40ee866503c2178409f8ddf1ba6357c6e7855906d21724564813d1791050e041817a827f02dc0fc8c0f0086016440f918b0a262c5207ec1f9016e19ac038865d0092162c07e813f00b2050c0a28d771bda1c1c6fc41458d1e050e0248dd6827f1c5428d40fd816e19ac038865d0092162c3328c330bc1012600583e90cba199407e868b028619fc09f8049039224d42358144839302dc00580fd027e0124038868b07d2050c33f865d0cca074467f846f028b2b542f2413f81fa002c34583cf07ae04fa0a1c7170e32185a09fcad506b503f632e80710cd602dc0e4858703c2002c0f180b900b207e41ee866f07c20f3c30b8219063e08f434e8ad511721a0c14a87050dde12fc07e813f0812336466b877f19b904fe0fc81dd03c220c207ec3e107ba08f40fc80fd041204fc0a2814323690826104840919b904fe0fc81dd03c2296c09f8b6281fb07e40ee81e101fa07e40ee81e11459086605b865d00e219ac0e4858719fe078400581e301720f8439d86e9085e185c38b83e907ae199434e8595129e1a0c20287e9001e1ee423885e0839330e400540b7801630e405b417b80f233e205bc17b00160fa4038866b0cba19bc0e486a116c21fd44a78683016e1d1a0e4c17b0cba19942f0800b07d20f5c3328b610bfe1a1c34187e88363127434d86d082f70f5c1e78c3d001619743328c390bc502de5ba84d50b09016602c80110016077c0f1864d013207840988407234602da02ccc471b160064688400b9ade002c02c81c9094a05ec0d88dbd1a2234d400d8219069e00842198a9e869f07e46de89cf00b1086610c8dbd03f235bc005817b036234d401d805903921294688801b103646b40d5866b0cde116c67380f5069d119e166885e869f273406d41c99b7a002c332866f00b212f433589990cba07220bdc00b00b236f44cc866f0cca0d3c25e808b08f6) (ReplayFast.packedGroup 6 0x146e29a85650a35313e2228563085d31363e28b789893020c03c8eb8988f12fc5fa44d989b2051261fc2b7109530f62238a06908b23444228bf580fa00ec5fa4c319862010461e4c3198623c7c01b8e22986300f401d8c3e940b30c4909863d19fd24fe49f8f268b8b0d0c65241a189be17120aec6750b02260c5028a090efa06843fe815c987f00cc71a4c3d807600d47134c3b888e0f8a61cc0850b92015a61ac4ad081d30be01d8f3c984b29ac439830a8ee719cc37986cd0ee62e32258c42d19fe169c6128b8d09220e6c2584c258cb218dc31685fd09612916522896491b3281c26f88d89843005471b4c1d948a03da60cc6750ce6306260dc69120cd0e861d080e89833260c3fa898b09a5304606f8816981f0ec4099494f929e04da5abc5d102891d163a2874b0b5e2db2474caff059503960728b568383180c0e085e48f1f0f4c1ea878f11d1303631a8c4c98173a6412b8f46916f0b244fb8c2a8e731ce42d44399873222da338c0790ce1279e03e89e6975f2ebc55448138036204a131c65904c5280e01e8a028cd7020c3354a2d866e28b2320c0170c81157e041855e87c3009c1f043938e260e4a3efc6810fbd29f60168a7c95b3111c56c41d5810a07524ecc08713b1237638b88dc905b01ec41649db8a92276a57cc3ed15f12df61f68b7c809713d402549f5804a27d210cc2f3043106c634181b080b300c402c4bf3810e0932578c3ed15e10fe600e83f894e71a745394be389f62f8a5f5c2e918410aae01182aa906b0cdc41a40cd86f203324fdc60313f520462d68810946700045194509810e45fa032c50900ca047253cc31302b52336466867514f102d61f480b4902701e44094899810622625efc68f21452f6e244807b0b8e46025ecc24703a60cdc1114bc99792393a5c0cb8104ae096474e450b88721c82270c4d10a16138208dc11b00d50bde24682f697a313f43794bcf8b4e14240a24bcd803a0c7236dc6350db52eee1408e2e877f021c1df4585803a1e4a270c0eb09c22eea2b4c5690289098e33381690892161208dc1450b56046c08c82b704c52f2e12c8ecc9793096474246c98d922f24858855721852f262ac855d21512eee2688144839718cc0e54bb98f7e18c43dd4bb5873e0142554c2e915512ec6301862d028928763408a1c97433f547ee84c11e592d1e12d822c88f700bc2a0871908f5291e38c88f7105223b44428259148d19263248b4697231fd41d148e18c5a162c32f85e48dc70fac18b87130dc619fa213c82711c223dc21384f0929f253c28f42dd85ba0b8c0a14b89803e2cf25a6c2e91742150c0808133078a181c5a64b858d4217742394b819d26096c7a542a3893a1a0c15185ad0829037e03e80de96ff1dec48783c08cd703dc1a9866a96fb022c014800e96eb050c152823903fd03f624280fc96e7121c09e4b6f85e6461a3d5c6590d3e1eaa5b5c089021e212a5b4c6690409233601688cc91a301fc4ec459b81d6166c07644c587de1c4460143ff80120e1634384c4839f20e48b580a107f606445f5409783b600bc20780970c1e0ffc1c288d082bb073c0ae4b678bc611ca3d5c4d91929042e78082591d9503363d58c9e8097012c14d80cd02152d1638c8313168a0b1a5b1c6a108e52d7624a814486670ccc5b04aa98e121a045544b5395160b944fb8af6833f0fbc0db898d1806067c0e147df8fbe1d0c67d843c96631c2434c8b3087af11cc1eb8cfe969f2e2c5a2caff03252ce629f8b848ecf132454c419f8cee19d4339819f17e61d9a57fc3730c52059c57f4b2585c22f0a1a7c08d069d2c662918521162b15bc29c8144887710ec3b54b13890a302c2314b01805e1a2c17289f7058d2bfe68381428da71c2c3d586d295f71bf40ee44698cea147c2b785210c4211a42e8844302891de633a87790e720b1a42bc6870a7e1c2c2068c5f10ad2bd60b4815683ab075c0ea8b88879f00bc396816914320f3c31c8ccd10ad2336466831305ca1852363c4dd0d8d2b6656789cd08592b4e00482d495970ba4086460d8c1a152a564cbad029124c617480c885631a744b786f3056224c253ec2e50e26297c00782c70cee27da501c2811406466a52fc2e518a11dfe172810c84c329f4298826084d316044d0426194fa00445648b5b05ca098433a877f040a1854117830d062609a452f8364959329f40088b5b05ca098433a83c7061a1852556c2e5035d2a8e0d18364953f14c4130477f8cea0884101821f0efe0802130cb5b05ca29e416482c706ca0e744fb837710ee1a1451681ff043e09845284a7d803a29f2548c1ab244529f600b8e4e8a630b942984a7985ca13ca455d17b11561582536c62d0bc929a61478a610752088a52dc68f1d1129563b08a3992e2050a4cac3ed132928d638a83ef1e3128b618f822f0285288e7b18f6501f23d72510c6672431286e18282db0585097e046825e88d3002420784690859109e213850f08c928663898ba70a620c545fe82cb0f42088a50ac575141b148c500c51f19fe34ac317860119820512371c6790dc50da6045836893f718bc27c8144931f00b4172898f040527e6045834e93ef0e741028203066e07e24fac68b055527ce1e483d5052927c6246825b0d6527ae1f68bb0939b18d44e649dd8e22148428f85d10aca05124edc70d0d0e1d2c0178ba10c27)))) (q (q (ReplayFast.packedGroup 6 0x14d221dc4d30bfe0d5c5fd43bb85d2276a06ec48b062a3c5406e868f1de5037624583150f2211fc181830d190219cc21d863b07aa0eec06e842d0dd6340408bc6a30695037674d80dd1dd2045c77f827b097e214475e43bb99023ab421d8e9b08a600ec24583150f2211fc3398a610de61a8c34184d507763ba477f801d0b0911fe5ac847e8c7719cc0a18bed0512087c4908be88b0b0314242834a88ff18ec67f445380fa3af21e8cedd06d71a4478a434b800a1c6c1a58ef306d63ab46408edd0d223c540aec31702b90dae0028f110d063ba41b58f070a4e0d2c77983bb003a04ec08b8eff07a23af221cc515120e28dc51d436b86963bcc1dd8f110d063ba400e81e505ce3ab41b58f150d223b74245876b05ea3a6c21c80d686d70d2c2138ef286971a4c347847f1db907b60d58557029904e6004867505ca04d41648b55025d037606e8edd0d063c443458673027209ec111821f025229a45308c5903da0f545ec8acf164a2d620f6cf15043e088c49081431962315426e8eff054e1ffa09cc68b1d9e1a0c788825911a22284442802f01ba3b742458c8106063ab409c84bf085a111c20091d71c3e04d4392874c82731a2c76786831e22211475e40dd8d063c443458ecf04b219d401e82811502228c45091971126221452e8e1f0d263bcc223842d097e03740798139044a085c64981ec83ef0d4c4a641179d5a19cc1a58e9b00fe045c76e8453022e3b74339834b1d3600ec0fb8c411046244446d87c90ff63c4c1e08f0701ae3af42a6885b05ea122a0fbc1171dba19cc1a58e9b003a0984767836b1d7a2ecc17a827b01be228c128896506922a2c78b41178ce60d2c74d867503ee045c008801d1d9e0b9416482c703fe0d2417a82251405045e339834b1d36081c01d88230d223c542c281171e2d1616454867306963a6c14089651d7907de339834b1d36094c0fb83bb1e221a0c2c28ee883ef094c339834b1d360a0403f86a3049a09cc45181f71d7a037c17a898e8e4b005400b880288ff316478a44538ce60d2c74d83bb1e221a0c774801d09aa32042458cff1d5a0bd421cc54d10b63af2213c57501ad067e0cf87f512de159457d85fc877719dc33a86731e222f9c767436b844208cc767432d813a11fc66588cb0f5220741b5878707760cb43e9872a86d71ca4392836b0fa5027640288070e49001604e887d000a269c22989a3007e130404088950f0a007421c88271066220c1f9c42707e613c2419c09d10fa00144d384531346130401f88950f0a007428485bb010224b444e86750a4615344198acd04f6088c17a885b164d2b3640b9197159a2fe2496c45318fd22c652e918f17e51db633a882317f222344264453800a269c643876d08a6227404e887d000a269c04088950f0a00742458c8105ea22c460888328edb20cc229889d190222c413d822305ea027443e8005134e020444a8785003a19d442d81ab103e292c2a6886f0492035c3b6818e88a7027443e8005134e020444a8785003a19d44198827102e0a045fc834905960bd406f88b10616114a426c349125a07c23b6c5c9110510e604e887d000a269c44a8bcd0f09001604e887d112a001444e8439111a22a45ee876d10992f7633b88248f1b03cc0604439813a21f43c286770872121c412884c88731dec3c68c83013a21f404388950f0a007435c83f70872268a3c6c005113a027443e88950f0a007433b8ae1109a121c36089a316a21dec8b8878d07ee10645ee4b51911a22a43b6c24312b620b2360c487010e1b0435c82251152087c13d882c800b027443e8785112a19dc3b68005006e011464189a315c2213424386b916a11db633b876d19062b84426878d16a322a4446809d10fa2254121820d10591e3604e887d0cee2b84426807b112a1e1400e88228edb1a4c4d18895044e027443e87850d82213459e88950f0a027443e822719161b0604384870d82090a04ec09d010620ca229c2e71105027604e8c830eda22743c6884d16a2114c4d34b51912a095c2c287848f1b0274641808b02491db604e8c830eda27ac426476d8f1a1db4593cc8111611db6339803b00861db23c6c89504ae1e1400e8675000e206c42f888522b60b341218225043e09ec5a8824a813b22543c2801d008e1e3464489a7191e0024045884d01ea095c593889d1902122c181800710be20e4166809d03220d92593c257164d323e3c688950f0a00748b18c89134e1e3444a8785003a19d440b8893191e227411382811606085c649c2cd05ea0b1a647c78d112a19a462f8c8b804e2132644c78d112a1e1400e86730696268c349889d1636001c013888518be2132643c03b007a22c4640889c99073a1c3408e84909b21347884c818626122a63fc69313451e36339803300721db64d3834b13450cee38c851f171610f419d876d0f191ce633b8675021a0c5c39c4c7b9036209c47881fb91b607ea63cc02b094e103a474c8e9058d31ce1a1806123a931ae19e87a098d301840ab4c3f879a30fa297c52f043d2b9633a8339067e0b1a05dc0bb017a094c5724c5f8ce2256c1214c5da0de1a148874c5b8a82150c34649798cea19cc4bc4c59862a122e0b386750916341c1634c5589aa2fb24e6c42d139a10ba39cc7f503862d8439c87768f7f2f0c57b8303028514d638b82cb0f7e0b241bf83350285) (q (ReplayFast.packedGroup 6 0x268431685e30c02181c33084d5085a169c1f8845b03ee26841318ad309aa1a7c1f6894508db10b42d38b8d234217545ac846d0dd5175638982cb058e2e44329877688db0c1c1f3877283ef098c16a80f5134218b42f184d5085a169c302846d0d3e2cb40fb86d90cea09bc5ac86f313e63164640858684df0b2c1b982c683ef03d413189a10c5a135421685a70d3e2cb41bd837507aa0f2462882c30b0e0c4c0fb419584c60b5407a89a10c5a178c30286010cc2135421685a708da022c34f83ed032a1a0436886d90dfe09bc3c787de832b03d413189a10c5a178c33084d50d3e32545ac870d01920b2c1718b91032916de00e89ec88d3421c2468ecc837706ec1fb436f9f523d1c4af9002856b285c85f429584c6135434f86ef0dd60ad446341f78ffe0a543794095812a03d60fb84d501ea10b432c826309aa1a7c280850708ee1bbc37587270aea231a07ac0f50c3508f62eb8b5681eb13542eb85d1028a158c67f4095812a098c56984d50d3e03d4239842d1342169c3168b670cc2181c300823d015a116c4a28fc2847b135434f80f508e6098c23b89a10c5a2d9c30086070cc216ec045807315a608f4134836f21d243bc773902104b60d4c12788a710fe158487582e9026d0dbe26a869f08e62684316842d04c62b4c39888c70ffe1bbc1e68d00847b02547f040f5934208f404a84d501ea3f0c0f1842c81eb08f423e826309aa1a7c21682d504d215f41a6850103c601cc87490ef1dce408412d835301e908f604a84d50d4612842ea8cff0ad60dba04ac4d519fe2cb404a823d08d212747af803b09aa2ea477384970d3e16dc16986cd0db615ec13d86bf085a200c22d82ab0ce2418a2dbc5a7165d11a604a823d04c6135434f8b2d08ee11cc03985bb134218b45b38601015a40847af90ef03560d4c0c7886f10e2229c4b986e8847b098c26a869f085a26842d385750ade0b4c23985d1047a0512169c4a1092e05120fbc4d50d3e10b44d0856f0a3220442394095812a07dc4458ad309aa10b416a89a108d2078c20a41f784c6135434f81f708ee11cc04585d70ba210b44d085a70aea11c411ec507133107de0fb89a08233046464a41f789aa10b42b7823d1022186a07ac24f11420bec64a88c7125102561318ad309aa2cb40fb809501ea2c44039808b085a2684280854d03c640847af90ef097a3b9c0d5803b06a61844304825b049e228c5d6814902c204c20f1c1e30c6e1eaa08cc8c70ffe1bbc1e68b0c81eb1354169809583ee098c26a869f165a11dc2398073011616ec04a90211ebe43bc77381ab06a6096c8d7409589aa1a7c239826308ee26843168b670c0a1804303866102762e3459685fb01162b4c46788e30e6224d408c86870ed209cc04a8e831c5a390c70e8e7f0356096c62640959ef609cc04a81ab20823aec81e85b701ea1f144ff40958d52176c4f48bb715c62efc5de80950e3a3c2a354cb7116ee2de44f1871d01ea3c2a2edc6a90d562f144f78bd301a632445c141f784c6135434f8b2d228243a47be8a311e12176c23988cf0b7639f481d801303ed176e26a869f21d21d9c64a842d134218dc0f145d5939e3f8a17fc2ff10b511c60a284bd0c5a11ca1b4c01b107e0fda131c4d50d3e2cb41f6826306d211cc2ed85d5085a26842d381450a0e110c37786eb0ff21e943d6867f08e21b5c1728a3c9017456c1264807900e00640098e4a900f3b1c00a8e1888e311c4073436995a626541b4464f8c9e40fa401d0ed0d224272327c69120250ff603f80831e710dc619f837086d3200c1fe826309aa2b4c4d083690c9e26d44ac480387fa13542168cff0afa15ac28081e308b51b0e3d3825904ae3c221fec26309aa2b4c34f834d085a268416985a70a02111c1b488c507fa0514250861113aa17ae09881690b0d0ff632a8a730d9a18dc4ac84bd0dfe1b0c2f5833f0f41098e5e1826286df10b467f857d10150da621683fd1005098e569836f09aa1a7c21682630ece0ff41eb426395a60dbc26a89e106d226842168ba50d3e200c5c283d704c6190c57b4803885a278428082d3102218242b78637097a2cc42a5436f89aa1a7c09a813706de0da40d3821b0c2211ca15ac4d50d3e1b6c3188b1c84eb2f54450423194a20ad413a422f845e08c40a142f1845e08c434483c705e2050a3e3c07922c6317a1e2c25700f2223c41487c684130c4c10443bb87d20eec2a48beb05d22b841a383c48fe70fec3f988d5059a456c4c381828ff746443f9888d0a4a45c459b861a89e3219441384f08fa7008c10047c98ce61c5c1ac819303060ea439f8a748f53177c47d47878f0e1a4c5a147879dc21a3c76d47858d223c320a7c14f01d105f633a885b02fa25323a6ca2d03fd03763a6848b061a14bc1708bc301b91d36245830d0e9a037414487be8e9b122c181830d05c2257206ec0dd1e2d1d0633a8bb305ca296447382c88e5f00b454f45a98cea0b2c16387b30b521dda395c03b08711ca658383f88e4b05a43a0471b90e6063a224c449085a13fc010806c896b13e425a460d8bae17443978c328873149c2ac8aa087cb1f6c687414b8a4e10e2037c21f0442052c037433b826a04bc660860c855f1c6c00240cd8cea148434082c9019a0cea070c2dd0f7d01be004806f00d2038415783e48b0b00f40228e9488a70f241ea83570d3a) (ReplayFast.packedGroup 6 0xdbe221836f08190dc62218c4b06df13e454c435d8af615a21a6c61d026d0bfe226814485ab166c08f8905079a0d7214ac49b16b909ce1a9896504d324dc53542638c5a18d423941fb91ee07ea0f1c35304e506563888616815b0054630406f8d3e1354131806f085a09a467f857d052a141c0568ad7115a3252056c06f04d22b4c26a8cff0ad615f421682950a0e051434f84a108e6181c1eb80ad128a116a04ace490d223942037c34d012a098c26a869f00de06544d0854d03c643dc12e902284e7172c42741e389aa2684216869f08e612740f141958b7601bc04a850d04c6135434f8b2d13421534353862d05aa01cc2f181610c0e180417f88cf032a3adc139838700323ff41b79186832b065428b8f671f9224240d5803b15910dbe1668eb704e6217c1728ffc85ff098c04a850d134218b42f186010c0e2b4c26a80f485ab0254286826315a618b42f186070c0204c2139cf9700763cd20fbc6911ec903d609b8371026101be03782630d3e135404a850d13421a9c03980f5085a10cc2a68b2d07da09cc557838703ee145c23989110c5a2e3416a8c9d185e3e7216ac2ff1e3a3cc474883c505a90bfe01d803d1d463e4c1e28f9484e7135434f85bb08e607de26a82630d3e025428689a10d4e10b423e806f01ea10cc59681f700e62aac1fb82731f360b5601d80411e6509ce139803b1e6217b474842739f2617b475141f7812a26842a6847d00de198c131869f09aa1434353807301ea10b42198b2d04e607dc5558f1d1f3a00f434482ab1f2909ce26a83f1134210b42808cac83ef198c555803b00823cf47998689055501be07a82630d3e135404a850d13421a9c2a68ad30002007400d801716963a8c70a806f128e145c2898ec10b76149448982f308e60ec409b406f89aa0254131869f0a1a2684353854d12122eb42958eb5046601ba07ac4d504c61a7c04a89a10a9a03d40fb825d8b9606520fbc01b1e2d03d604a84d504c61a7c4d0842d086615345698b2d01ea07dc2dd85cb08e611f4331825d04e62b4c00541f781ea020c26a82630d3e02544d0842d086615345698b2d032a07dc557825d80163e420fbc09507e2143413184d50d3e0fb40fb847308fa10b44d084330a02169c557825d097a19545c68c9d04e7257c7fb425d812a098c342845b05560e1c01d803d1f7907de04a850d04c607dc2f1862d134107de04a850d04c6135434f83ed0caa10b44d08433171a2abc64e8ff710b60bd40ddc2e5185503d604a850d04c6135434f8b2d07da03d423985bb0bf610b44d084330a9a18b45c68aaf0bc606540fb898d1fee3e4442d82f50e2606ea0fbc69f08e616ec2a681950c0e145c13989111a6e07dc1a4825d1f1a3a845c0848d0805097601d803d1f5e3ac41e28fbc83ef244469b890b22b621b4041818f0106457412780d5170106561a98277109e242c3f5915b15ce1bca07ac083012a143413184d5165a11f407a86550cc212843078609085a26842198b8d0a9a0fc434f83ed192a18dc5ac876915f210f416683f71556235c8c58277032a257c020848b1eb106567d78ff304ba3ac207ac4d501ea10b42d389a081eb11f41f8809504c6135434f8b2d07da10b44d084330a02153423881450d9a1b6c13d86bf0cfe03d41fb411986a62d0207ac8d511b6235c8ad918b12ca251c07a89190e1a3e4207ac9650e1a3fda04ac4d50d3e0fb404a83f101ea06545888473011610b44d085010b4e0464304847102c6152a08cc4d5032a2c44045809501ea046400d8f0682330bfc16a84d50d3e06542398b11085a14044d0808b012a03d41f8826307da07dc25e8c950caa2d6408c8c9d0ede06ea0fbc4d50d3e0654239842d012a26842d382d503ee10cc23e80f5165a0b4c2bd864f1fc2257c20542ff85aa07dc26a8195162210b44d085a70a9a1a7c2398501086611f4045809501ea098c5698b2d07da16dc1b784a105a615ec36689f3034e04dc16684691e8e400c7d4905505fe4222234cbff0f4e236c12b846886df16dc23e83f1097a32541b786550c1e1b0c08c82cd0c6e1da421e41f789aa065421689a10b4e1a7c239850104c607dc26a8195162210b44d085a70d3e11cc280843308fa022c04a80f507e2098c596845b08da08cc15582210d0a2d643a3446d8b6e0fdc46a88db22b611a423684bb0bda400a25dc9191f02302c07b446d8bda3ea2234ce991d76246475542d589aa065421689a10b4e1a7c239850104c607de134857d05a604620cac09501ea0fc41318ad309aa10b44d0862d0b4e178c33086070c02116c2f5819503ee1a1457841f7832a135416a808b15a61a7c1f681f7193a1a2414a8b3b08d907de0ca826305aa03d44d0862d0bc6198426a808b15a61a7c0fb8469167611b43a388ad15ad11b610084bb046111a613180f5134218b42f1866109aa1a7c1f682690bb619d43a38b59037507de13180f5134218b426a869f07da1bac14a8b590ede09a40ddc26f08d9065613182d5012a03d44d0862d0bc6180430384d5085a10cc0458ad30d3e06540fb81bb0dea1bac14a8b590ede1ff4165826f06b506ee2db81bb0ca644f412b86a9207603dc4508885026e0b348c841bb8b6e421c766846904b606ea354c48d0375194e7878f0b1e123aec3e2825912a203da31bc68d0bb732543b7867e83ef065404a80f504c6))) (q (ReplayFast.packedGroup 6 0x1e9e14f90390f1f1c6438e44b98cbe199c08f80a309711de61f0857d13011b6614f9037208e1c5c35d86d88eef313c250864b162a077a3bac3c511ee2d9214fc29f0ee728641b7429f96164014816829f20451d6601984538102293214fc36f206e114c14f8759206e021c00e83eb2092058c57590448edf00d421c47698ab200d41c34759853e0dbc81b845316661a6400e85e30e2e16543ac904b1f3e021c2938a57090e3b0c3b5804d122a248a3acc5e31666021c00e90451f361dac21c803b1e750a7e81c829f0c920dba14fc29f2071178e38b83130bc625b214fd04720460f0c81b836f053e114c802429fa0460f0c1b78b4f168a40dc14f9005061a0c0c25085630ade1c641f784931d7a300c31d86ab804e0b840d185f3089e0d9214fc29f208d19162e98a84853f0a7c81b836f07861aac22990228be31b1c5f640cd85d2150c0664453934a410a14fd023053e0f0e347902c853f0dbc81b83ef0e2a1a6433f90050d461a9c14f849306950a7e18191f50e2a28342b7862104ca0f0c22982890f7e050c15e87db053e19140ee44538e2a28342b783c3060647d4132821f0be2077c0ee840508a6248436b46bd987e1cea249c087003a121c12b8ac5049e124c3fd456b849e15865f785608893159435e891e86df40540a5ca93206e052c1b7850d0e62401422481790ad515ee1f486870eb115ae82485c707d21c4c38e856b004a2b3c223854d085a003c25f807318c515ae8219049200a074c7228227015641143e28c170fc61f84305817f05c215aa224c3e90e1e1aec82190370ace3cec04084491c8a009456784470c4e15ec325800f089e102462584ad011d112612c80ac86bb12bc4c240978c4e111c224835d0a8e312c04b89fb0bfd0dbe0a58a930e6240e41b785750dc61da228dc7110cbe195c2f2851a8ed30dbc2ba87111236147c2998abb0e4f18c426c46e38e2616be2d78c328b67116433085e48b1f00dc604439384ae02b20a5d0231526163c0a58393200a41243989037003a05747cd90450082149c17e8907122245ac4138bf7010210cc5038f3a8727163c549814b206e40148248731003a0fac0db8f9b02c601048218afd17b6149475e893105d2156c013831107260f541ad4367810e0d9c17e458fa0722a4c2f687308b030d24393414b8296408a2b3c8d915a9052e398814b1526401400e83eb208609643c98f3b11b22d820dbc581062e1de4371414b9526159c80290370e621a6438783eb0cfe27f400e8d6d208a1fd4043814b1f3616040a084d90b6606da0a5c5270d461e443a7804112d2052c40f84830b761704493839b0b1e0cb23a3c027167913c629384f08acf40e42b387308d7b19cc35e84fd03ba1ee2398c6932059067e387819e8a0315e42804727859a31422b9c2812339159e5498427884e28d2201c7230acd0dc61f48162816702bc2a08ad9159e0dc405986210ade2ec420181448acf1c6401785410c3e30cc47085670ae617943308a410c0e103c4a284588e471c6405785410c3e2904619856f0bc909e629f885704f210343168b968e3b0fa43418c02868314fc13c8b39068229b21b7c36f04f11c06243807b0d7104fe242813e8df709640438485003a1bea249c2cd09251bee52387f308c61bd629285bb0c351b6615390428d87021c63d46ab854e401a353c48b108119be0ab8a1102b50e8e34b8938858b0c5438983e918b208845fe8ad92342091c1e98d07068a0e8c16240e1a3ea0382331c3eb1805194e0e280e883b70bcc48981db00ce1522327c7131602297a31bc2590f2505762c0815d0dc515262a48c0f126902ae01783e90d0e0ba42ad8549026e0ddc47280ab001d18ce011800a8c2300b417285fa8a03076461983171726070c280460f8c6616721d1c7770f620e8a1b7c5750ade158c343853f06820dbc0a246018e3215dc50086fa8bf72e2c4fb81828bdb1c4450a44eb8ba62892227c1450d8e13aa17fc44f05fd17ae1f784270aea246c31391a10f5e13622d7c7f5036e16bc26c45e395fe0b1a2edc08700222932055c6110156069a2dbc7150a3d08d6089823500d115ae01781368ad301e412b801902a114ae27e86ec82b319bc0ac43dd8e2214841ee83268303122412d808712a6006444684b3107a45c4050818108c50ff61fe8bf88a27153425f8c628a0f021c12845018bbe2aea26cc775182a1df220ac71113ba175c29041f5879a0d6a0dec69f08e6132c26c41b1805e14042a081bd081d03d6341869b036207d407a86d487071a0c34d8b7a81eb0e0c07d40af805e1504280840f088e00bc05785410ade15dc2078415088610a433a8b19028a181c07a4501805e150420a86750a3d128638c8a0c8643135c5158321094113e62d685a718650746015808b03a113262e888a488f314cc39144458d3e11dc23c84cb0479047e2228cc1189502be29984450c42103202ec2b70a0a02bc02e811e88eb1404228429588ea15bc2b18295099210a458a823d113d11d654c856f0ac60a5458a823d08e9135626a8f0904ae421a26ac25b179512ee0158994894302342cd8bcf0859126e2a080b286831a1c38583410c0a2ce2236d12d224e1f1489440b3804a111c1b88a9d081e02cc33a8a40880714e44488402830b129c0c24469805614e461a44038a7229ba1ebc705192231921d8c7010ddd) (q (ReplayFast.packedGroup 6 0x188657b82cb059a0d240f8918f22b9061e349818700fa089c01e88171126163c1668620830f074402982b10c8a39ac56a81870f261a4425f8bc9033e3a22322c07d007a208c4468e77044e07c4166803d102e224c310caf705ea2d7a2f5c69d0fea2f4448f459d8a9a28321cdca0d0ac60e6a085c25702150ac634982b100a615ee0a080d685630ac400c801d00a6435c77984b90fbd15ce28087de85630ac40298c570e2a0efc2b985eb0aea20c22b9c07d007a205c38a84ad05022fe41a48a8301bd12b63488fec81af035c56a43bf8aee167206bc62101ae0e6e2b7844e85630744029910100fa00f41f7881b22b6165c0c3910f097e1f7c0cf8b60830f00f403e82810e7a2fe40c3917e82831c54322405380a63dec02981410562005471742b18282014c0e8801d1ec23dd461d832480a71a4c0298141002a07441588e7b03a244242238b210c9610b40478acf09ba028c0a2840909590ac600a801d21aa397c38b8b250d3a2b5434890ed0c4e1fd45d387e30f72260c60c844f028606ac1a48661060212fc2c88c9480a71a4c02941c38636070a0f4c0150032387a04bc7bb0c0a1fa2029c141107e1fd434e87170002081c02985c9012e15ec1408ba718e20bd415884bf08260efc47781e91239025e41f814103a2014c2e487f5002a0074103809707d62b541cd868d06660ac439f84bf183e0d242b9439b8b92081c1408e6116662b543fa87170c4e306426c839b069216a48ce84bf0561025e00e90d680a7050400a801d03a2215c8808e7707d22d8434e857b0c4e111c5678c19085a0d641ab80970baa014c490891e895b12b4625485783a2438241fc1410eda005441f86910fbe30ec744483f803a1f7634890f48edb07442f4c69122550506349814087fb172447e414187fa05047bd43fd82820ff40e89123007a2b6c4548597226d0ff60e8814122120a0438b83eb0d3200f41fe83490d22300c89d87f509a617a44c5414183a21db43ee8f75064a07440428207107e215c7c18865006e010444a80f9028230c40ae8e308283111c79381411f0d2256511815d1e41215e042820710ae219402080f9112a1a1c7c381b715b230c244aca23036e3c82432c71707bd215e7b1868715a920fe0428f831206121447688f7076a22144148a328fbb1db43ee832510ca3d840438207166620fc0208f2702ba102a41fc81f231621a47c247dd913a1db63ee883f03a2215c44a807d007a172441188a90b2e00f441388f70502292456a84bf0eda233c1138e84912b074442b807d007a207c8c588231152165c8788ad510d2001242bc07d007a208c4548894907f01f401e88231152165c88747dd83a21f7442b81d10fba074441f807d007a207c8c5800722d6438459983c122511f7603e803d2202172441388f7040e1c5c1408a4917f212fc3ef83490fb920fe03e883e8f631ec410b489d83a23dd244ac597224d224653a82c89117089c73d48838d224492432c84f06d9215e3418ad4909f1c3c35d48418e122eba41fc03d14cd1b6e36d8006906722a444687ae90071a4c88441d183a21a4c401473d80fe00f4140873c903b01bc80e480380de40b23f6d06700363b520e8c69303a1143e39c8b6083a30744037906e865f11f4197434d8a4a143c1a647e38e2e0c441ac82ca8fbb1fd415882ca84970964125464d8fca136c4ea40e581ca19323dcc1651f85074634981d08db71b6c8b04165862e059404d424b821a026c16683492322463c12547b1859a1ec236dc2cd039d074603781d08d7f007400c8ee88b2f0a0446841d183a2165c00889948d431fd4158459783a2161600c8ef28a23009c4ca41d18b0a14440e883ed15c239ac04180ad04b2443a2c2c5110fe2074462480ad011a0fb43ed451183a214440e886bf18921a8c046899d0b2e0d2a2c0c47d0fc9074635f8581010626740e8910f04b21ee20e8c6a10d46074400286db21ad16063f187f101061c5c2c285810fb91f8e3518083133a0d2c3ef85819eda095c01e87ed05024584454858104951f7e34891128fbb081c3c9840a8db7022c1988827006e1b6a2c2c58514951f6e0838e6a8f731e4c7b645978b2e1ee426d8b048f730fb412b80ad020e39722cbc6a109b6165c2928527155244423d8c2f515ed1b6e01e89eb1c5514e6203853903791afe350806f2212177438a819718ce23142d286bf0d46316a35fd10f150a06f416986bf0db51ebe00c8257049e07cc1a482cd183d1eb62a18aa888eb11d406047a7810e007412b84870fe51dce01283848db3066c080855b0db20de464f46d98336040441887dd14d915f62e282468ae312bc45a421d844a0872289c88d115207bc4ad89d889731c3c2a0851f0c3e15c42b285d303ba0bfc63c429f8ee60a7a1b7c555070d0a7e82383c3206e1b6414f836f097241340438723207e15f42238513159d15f682685c7010e402472380150f5e3e7c01a8a4c8a27144c21644b986de0a7c2be87a70a1a40dc36c9005016a1ec464087ad088e2b3c25c86ae8f5b021c3d647b1810e2b643d787ada09239143d68f9a8f5f0c4c1108167048e0f2c1e9835b14351eb62e380150ed11e9e36c829f0e4640e22bec6d90f4e0a7c3419005206e021c56c836f07d200bc4e6800f088641242e38e450ed6005479d808f00660f8451389810afa3e6a3d5c55917c1) (ReplayFast.packedGroup 6 0xb8c56b818306f21d1421e86730a76189231dc5ed0fce050c31d874317da14ec36343f981ae1c644748303061a0fac1fc906d0eee295434683eb20da1c644748303061a12842b18b250282050c36385f687f31c6406b88e906060c341fc897102860b7c5f88a590e5d14be59086ab011d10ae0a182890a5d035e2f686db01ae1c6421586bb213d10ae36d80d707d641b484f90cb218e1a2c15340d78c021b6c0a080d71862021c1f5871908ba31ec41188270dea22a446d842b0a9a158c2b786c7028a180436d869d0e323d5c7db90c710b61bf417a86ef059609ec1a48506885730cc21585370d8d1bd614f86cb202d10ae61989df08551b6e3008f57219a3edc1c990148db3090418f45af8e3216ba369c42f085a158c36346c583ce12243da80d305411afe42d829e8d531a2c51a4663897e218a289c2590a25189636386ea89372d6c24d45398a6614e2310c0cd0db109e634382788c2b0fac35343998c4a0e62302c01b0d510e0e24e838281eb127407a453591ba14d22fac2ad187d12a638988b686870d0c25445a9800220222a4c5491225161e34287408aef47d43df45758d261f7a0edc1db10a508d600f82348ae713ec606419b819a066a2b6c2ad18d513863898ba680a7079402941cf8036073a267c66709c10f3e18983ce8937122c30a4049810201221fcc4a107f243347ab845d0aee3edc22dc393053d0c1e0438ab3060d0fe622e8b4509422d3c2a682f5053e0fe47d5885b1e910fe622e829f169e0bd425085630a9a2d1438c8087082e116c1fc84bf08521b1c428886304f623b447b8a47043e2214414822501ee095c253846909362c0c16685f287f3117414f8b45094215345a782f508b60d4c2e6830d060615bc2b18719082e10b45f6814307f2111c24d89a5149e1aac253445b9fde216c7c443f9969e0c0c1868bed028610b422e829f0bda1cec13d8403086612842b18b4508ba116c3308cbf0c361494170818306924574454877b07f243dc24dcf6107263f12224ce3d00663cb21c9c35310550c9672680131d99082e0a1828b0dfe247a0eac717112106de2678a9880a71a4c029419f833e1312029c20b00a607440db83ef053e0c940ea8019002a131c1c980890e8e1f6a1c9cef30936387a0eac0830e2e01041ef882303aa20cc2538747221e1a0c86b41d588f60752192c1df01060fbc38b8041003a0f7c1c98325094e02243a387db221e41b4369869104f6444c3fa86e30892067a1c9c14122021b6c3a380d706960e4c73b44b180321d22183ca4708c5082e34981b700a6082c18384b08a1f281c45c84df09cb13e456f856f0b3512c645c857509590c1e300820b9f9e07442b941b780a6082c0e881b70d3a281c45c84df15aa169c258862d0b0e17843fa84910d8a25bc30286f31a1e0c1c2d441b7836e057450b420b836e44220eacad521ad06de0db81d500a61a4c00a801107d2082c0448b3d0fb5082e00a80191de630f470f41b783aa06dc02981d104161a4c020808710461c5c1ef83e900a61394253802b167a443c341879f0fbd1396043883284170104349871711d63bfc03c83df0db61a0c89341d5836e1a4c105805303a2131c0ea829e898f004400e86bf167a435a0eac5c9010a010406384e7103e23dc43781d50a1245ec27286f9070e17d42a685530a9e131c48088c911723762253cef31e220d2c331420b83a2438434981d12202007438b8041053e226469b83df1222236c1e0820a836f1a4c0db84a70022014c59e80191d5a081c0ae83d0894f129c0db801900a623ac77944a7836e006400e801100a6143c253815d167a3a9a253c053003a0054253850f164a3efc18b816902b624c42b685d48a1f014c00887df167a1afa0dbc1b70c42143c37a80528a1f3f3c1f4850e8deb213c2b34621836e1db402988eb0da20daa108c413053d082e43e86da83a7172414f41b783a606dc86b815d1f8906de0e981b700a61f7c3a386d11dd1074e10581b700a6081c36886f5008e089c0e987390e1e014c0e88ef31f9e02244868317053e188410889ac8deb1b4402986f50e731d1c0ae8eac8deb014c7e786d10e1e2e9c59287e302860c5c7358ef3004204440b4872d01122434058806917c63392105c1b70dea074414f848700f6172412b8b65076a082c47b46f580a6081c3ef874707a106de3b681d11fb61ce436d415d836e057236dcad5220116be03d85ae872701e41c9420d80f20832368c07b04ea0836411888d04190f9e12b807b090e1b6a183c30707cd0f6634c8aa90fae14941ec86d08da7089c01b88230b1e225c3d84671854e3a02105c88f1052082a192c7a70dea0c922d7c82711ee121c5638b64894f00444038b3d1cb9120e145884a865b2c9438b832c871f15542ab8fc6865b2e9c3f18b6b0516050a192cb6511da23dc44288290f5d014e0e88053053d0ac63499100841b19c4106824284eb084c1078275105907a60568e2e83c3120c196418793b209646904053830e014c38a81d1040e07841928f7503d23d841c7840a83d3021400a80370e2a31ec34881e906da15d42d741e98f5a20c42ba8f8a83c3061c717818700a6050406b832483bf040441880cd0ab60ba436941878d26061c00a82b100a61fa4735854103c2077c25381e88fd300743dcc0151cc11cf62a081e1094e077a322c6830c2d))))) (q (q (q (ReplayFast.packedGroup 6 0x45c448788230842218a16ecae10112043c00f89c3017618a416e463f80321c1a31cc68f225518863478fec80d3043c00f80688c1b1a3c848405d80ba2c6a14ac079052903b603c874880bb023426d82910fca03b402e821e8c033b2c12d907c8be700dc01a8fa08be3010c21f45ed87de28ba2bec57d0cdd16de498883102a62d32252c61b18ee076216ec37706b5032616e80c8864f15e419343cf862628640b483cf0e5a18e4252457b80f221822b7c68f212d158e02287d48a5f1b7c837412d87da24ac5c3810d011a04b2287d09706a6402223cc4790889139611e84d78a6e105224bd15b12c902f607980bc8927209c22f4477941e3d8222fc30b053d062623e8085103621b48d681ab129a062422f81910f1a036a1f3c0011e0d0efe00c86d0841b00641064321966644ba08dc025088e0004567811b08590b561f58c42823718d4357866702350a5612b824e84bf171c02b40078076245456e800711ee22a441c86c4823716ac32f811a83cf2d448b881e68383006c6464161887a415a073c01b16e5000630080008167007400d8ec4815f2acc54d4001800226bc00080e711d60a5438c847b016602bc30f868308ee0702073c0e702c2000412f84d70c7e0b54190425f84be17a412f843d00021d1c272825f02c2081c1f38009092d097e272825f00021d1c507849282c300041f58161011a041a0b0c25f09ca00045c483bf092600840b085e907cf12b402083e682c31fb40b043e7803a0f9c1e84493a0b63b84249806f2175139612f90f4892f143c00041619f5a420424b8ed481cf00041f586ad01ce058212fc00107d6097c356816100020fac12f86ad01cf00b407344a18b9a0d4c5d54497808216ba12fc69104bd0b56330871900021d1c29e8a8505aa181c004894e84bf097c1df905684bf01bc12f83bf1f6d097e12f8497003a226438c8001077e396401a874907a2022426f8a07141a13940004497877e2afa23fc4870a4a1fec30d82cd0b76060c1a48a4e860f139c0fd425f8d220004183847f011a1a6c12f447f88fe42dc23f8497157e124c82b4497800211fc5c483d088ff1dac0004307860e0efc1cdc06f216d0c1e0008b890e320efc503843307362a142dd830708fe0db600d836c860f4284827874d060d11fe76f86fb1d89097e00084d704bd11de017873d0b6d097e23b825f1752125c2eb823d05aa158c5584443803630121fcc2390fa50efe507800086db121c8ba8b64863f03540c7400180de0002171c68b08f500061b68001077e42dc18f8b4f061a0b8a1dfc00107d60c7c38c86cb15aa1f2485b8b5b14a90db62f680010bd10c7e18f836d052b1d9c14a860d03b10db618f87770e460c7e037800120f60c7c0008f74863f000418f85ed22550c7e18f80010d2242da18fc0010e3223a425082f50a9a1804870801d0d7e3f6a173c5bb0ad506161a98bf881af219c772801920c1000606b80110002117404781be82c31c6430882e70b0e1cba0a3c5870555039e3b087190c220b9434287c9058e0db41208a2d14a22f0204ac44303090006000845d0e7a1c8a000c1610e32035c0088601057e0fe42f680950c220b940da85f10ce60b1c1a48359164a0c7c1b68ae501ce04d4097853703221b1c37987b303b2153420582c705ea0efc2568a8d000600040a343bf800600047db87ad028f06ac0a38188812b0fe406b8161076e025400e83be812b035c0b083f90e8211743008095076e1d0c31284298502109c14f4095812a0eda1fcc1610c020afc38c845d094223a436985630ade0c3418185730d562fb40a143bf8d22167216dc1df0c4105861fc816083ef43dc00e909282c317b438c857b02c20b9c0da82e3073a23a20b0c0d7002211742bd8c57077e17b438c829f0a5e28342b1856f089e2a1429e86070be616ec09882db02c207dc7db8691047f3f1c00e8fac83ef17b406b81f70e3228342b1856f089e19842a685ed000206ac0a48859235a21b4535834905962e3c23f83cd074a00440018001047e1ebc25f84290f9a036a3d7ccb103721c12297cc57077e1c6422e84a111d2158c2b7830d060614bc2154123824603023d6d00d002e38fa2dbc7150282150430f85b7129e25642b1876d84360f4c8ea474da09e006476c4745897e173a3a1cc2114c9025604a80531835025600e801704c20252312d069002a3992275c6251ca6004c76c43b7951213aa0fbc743076e00740fb47439e8200747a747418e82389400e8e288e83005400b8f428e73173437ac28104e51b6e348914e8c4b005c00d82611c2d1676568906689d72b0482744278b9a09ca1fcc447189e10b423486c686db0b94016874d058d035e2f680d706da189421383f88407080c614820487f30fe43128a350d160fac38a86cb09d6035a173c7190c220b940da82e70b3918962f683f90c4a035a31dc68b21e9189630082070be31c6417281b50b3b0b1c1ce831f07a60d6a29dc691228d0fe61fc80d700a6109c21e43f98bda14ec06b83f90c0212b422e8719053e167417a82cb069220ac8a7459d8e320a7c2ce885a8a770db406b44eb810200f4348914718f643d221ec69121210fe634880d685c71c6439782e5036a29641ba835a81af035c25085630e3223a41fc82e301c213ac2f842e387d6058c2f6871911d212842b18b6d06060c3423f863b07aa) (ReplayFast.packedGroup 6 0x20426389970626320413d828904422b641238d070c320d1416181cb0692210c289c75d0ea231b2263cab70b8e01bc14f83e30eb2111c71d4493825201bc870806f057e01bc24984671fb9124e03784c7092600cc7ed8e7719022b62249c06f053e0e1e1a985cb10460e1c4b9875a857f046414f4129821604a487b82bf1fde119e4cb831319020a241108ad90af9117e2e2866e857f01bc040803b092504a6037912c8217119c09490d70bc631bc38b871d00fe1c5c15f810a84230f7c88741298252439c2f18fc5122a117c87041298bc631bc38b871d0c960f5c5398ca3097e01fc10881290076219489b42118bc6179c7ed8fe90a2645c410845e780fe1c5c01d83df0bce449a233c06f18de178c3128717103a43547df90db00fa00ec2ac83df144e216c86c85bb05ea1e8c57b84671dc5189603785e30e2e1c7403f87171f9e0afe887803b07bd06c624f8a31057e06c220fc7f50e2a107c290462380fe13c218ec4c101020c7230bc01d0c171a3c87a43f38df20a7a18ec03f104e0fcc18e45e78dee0a7a2d6c3fd053d142611285e689cb073c476441f8bfe182c4bc43dd810e207c8c585c717c2107c28442d18b9a0d4c2b5429d86a6172c2b5428389ca0f7213ec79d031a15a414e422b807e020c41188a9111a096432888d103de0b3c168827d050608aa07acb0501ea1bfc370873a8aef1c2c46f456f8ce619e430b41ed807e07b214ec2590539012603e881f10de01240c745519222236c394439780fa0e5a29cc08714f5131e03e829e800f01fc009800689671b1c4e9448f854e39b2210c68d14690cc66208330873300bc1cc43f5946a177429c88c487cb068c0a143bb803a005472e43998442059c1a18246871f00ec01a8e2a826702142e68132869b000416ec63922010b06434829e81af1dac06b41098032005470d40d78212442406b8c6f0f9d060600c80151c3904a67f28fe3054e3f62084c10905ba035c0c08a13069a1c5c38e8a192226178c7e7805d052204a48fa84c72202444486b8087087200d4592842b1cd5060606b810914320174509822505221a7416e838f2232441416081810d890e3e02e910f01f24402085cfcb1faa0a9c7e841099432035c2f1805d052247d416e87170216042438e868f0732286400e8019002a0e3a1ccd12b229643d404384f083cf1a7437683e51241042606b82dd021628642f185890d3a284c41b8291018e1a3c0f385e30e2e1a3433f81090aae1882084c9b707320acc15b82b9136226444e5825904ae04221ccc5770cb60af44d882491381079e50c805d11d60fa483682910d3a284c1cc82b90dde12fc895914703ce3c521ccc8eb0bc628642bb873b059a037442f80430c41042e50982250bc6017434e8291143247d4070834d056e0ae437784bf0d1e0e6408585571fd9042e1748c1f11320a7c425834909661b9c044810a8733286400e8019002a0eec1c7ce6316d63baa1b0c2590d650b7683782dd01ad0d3634e80e10d021f5c37f866485bb31bc30642c1803a09644b5848511860d820c0c181053d0a5e00a803904ef123c121c41f0ded07c612b8f10837323d48bd40d78ed6035c02e829f03720a4441b831314260894094830d05ba07c4041824307323bc2121c0d700ba0a7c0dc8a19052220dc1898a13044a04a418682dd03e2020c1cc86d283e3020c8868fe704863c3a0f1c35b06ee0d920dcc0d7210904ce33186e881af1dac06b405f8b960d4c4b287d1031a09ec1818191053a087c2a8879d044a14944b981f1121e0b3413b813300be0d3206bc1e300ba05e450c8291106e284c094829f06260c34112858901ae007416e829715de0b042d68083044a0d4c3118eef1df215640dc42c1803a3bec88380e70da10a5e041801d0582172c06582970d1e108475742c181060b0216ec089004e2dac2fa814305c22a8a160c6cf0b921a3c3ba8f1a81af162414f8179173a15bc06b906b20ea2264531838e81af226406b868f104a1cf47d640d787e2035c3478fad0fda1c1a06bc0d701963e9a14bc3530d1e188c78141e38ed6286402e817905820a7c148883714260c4c2c481e3173e0a5c16e90d321b63efc0428559071f272441281b885bb0c4c50c838f13922094189808305ba10843478eea85bb035c0658fc0852f437487290fd1f920b5c38384bf003218948b38eec83c7284c112883706260a4450c8207016a23ac039863f052e1c8c2e580b500e623ac5098225106e0a441a983f505ba06e42ac86c483730d4c2e58c6303c6321425f87eb106a06e43f88c2c8e473bbc1ccc01904ae0d4c2594297818e1c8c2e5835308421a3c757855718c6078c6228c85073220d414b8c2c8e47172c3478f030e463f7231fc63f22291c8e00c80ca8d9f3c147ef824384860064367463f8e461a3c78d863f1ff11cf62ab89c8858301740bc8a19173a15bc41b83130b120b044a1906685830a7c50c88eb106e0c4c1a9860d20ea41ac7648a631756321483882c10e3910861a98019052a108445447238d1e44d2369c68f1e1916b67e58ea9010e171c12b896316c915be2b79076846f123403c8aaa82e700842e28d07046e2a3c0b985ad13351af638688e885bb284c1488ea901120b7435e46d1a20e448488f8fd70ab21d5c4e4890f02c6144c88d46c59df223ac86d46ab9216456c3e84421810a)) (q (ReplayFast.packedGroup 6 0x7f601280b903fa00fc03f801d047e1f3a0fec06f01724422085ca1922150356768810b15ed02e606a80b903f9032e797836f1f2102e606a80b9004a1a3c00e862301960fb410e827d0626286418c81670192452a13eca191f3d087603f803f003a1d943c4881f12ea22a4437821d0b960d4c13e80f6843b08447fb870d02c60f7c7f942118626286418c816701924552065c07f003a245448888150d1e0844389870d019645542e5904a84230a8c40740d581aa01bc072ca190b45035605c8025043a01fc34f806f003a0354072821100663e6418989c504ae0b12198cb0304a2072e16681ca858b39044f58eb88423117400e83310f8e1c7a072c07f00de0074072803304220c4c18c8167138a032412b8e6f13d63bda108c06f1f9d039603f806f07da0074108911081ab0874037801d14320b1429380d5072e039489040d580fe00cc1bf83530b9633148ef890b01aa125a1bfcfd71ce60c4c11181690cdd0396293807f0d3e01bc1c38331150e2a847eb847d0a9a0c64072885486f73f5488e836f86261af2162c06f22221c344078c811f9d087603f801d0076087411f801d023200ec03f806f07da0844162872b20650b1600e811900de40c2108c70d02c6084210ec03b00fe01bc1f6801d043a1cac50c9120843b119c10e911e8173009463780b904da0fb438b906d05461a3c2f18c6f1fd90a8e03f803f003a24541ef8911102a001205cc5e318de1c5c03783ed05463dcc79b8f23010602e40c7838e817300741ef843901710a8e2f1806f1f9e0074037807f07da41b438b869f00760f7c1518247803a1cac123897c854701bc6379112848f00742ac885b05ea1a9a11fc71302370c5408d422b9f1e01342938e9f078a15420fbc52706a61aac66241ed9da22bfc57b412586a607da08dc11b1855009650c8024805700643478128804b0094305802a804b2864015802503da1f3c09281fd943209b2092ca19082e04941e7829f0c721b7431041ed80560094092801903d903764f580dd101d07b61f4869f13d603748d08b0e824b286400a8a5a804b00ac0128a190f9d03d6166834901e902961898398804b00ac20b80a5004a1c7438b8713024a07b42d14125804a1c74389841713d6168c01f81fc804b286420b85a3024a00940f6c03f0d1e18e41ee914e804b049401283e90e2e41b434e86a70bc619a48fa82f5060610ac1ea835717860dec1bf837d0a6a0b345dc85bb00e600fc20b829f011e17841b7881722ca180c8cb8bad044a03040f6821f01e62e844f24125882e168c0928047040e1a3c8a3914b1c0e380c115904683fb1f1c58740a59432029208dc2cb02170b3408540a5805609b401580a50b5a18e2052c11b014903d612c8d24814b09b4092841703fa03d40fe807f047e1a3c3109147014a3a2211fc68f229e046482341fd8e2e1aec03f803f0d1e0f7c8a340f58d0603d424e800903fa10441518c530705049638688de82170d2409140a586260292015c02b0216049486b41f78ab22bb2092ca1922120054001812503ee39ac16e823f1ee644842e383cf053e02ac7ea8353223a06ac5358a91237221bc43884bf0f8a229c4b986e9221d08fe092801503ee000c73583cf053e44541a98fcf0ab2345c0d585a283ef1c5c35d818f036739c42478e66824b04944f58584824b0054735410b9432042c23b810b21ce00ac085806f0f72000c0c7812521c643f412f85c7053e22a4185835310e61f445358313047d0496015810b00de1ee40c790e1024a265c189866f04420a7c03383e2824b000c7e281f7024a1eaa0c7c71723ea23a41818b25085504a62888eea823f27ac06e410b8056005416280a71c5e0b14053802b002a042c08f8e7a821701bc16280a7002a1c5c35d810b1cfa19c473a40a795b23204053411f80de0b1400a811f1c76265c18982890442091c2e28d070c3229e455c82c2823f0054001811f02523a3c2e3829f06a606ac38d830a825315647458be1024b171c485886d053e06ac1a9818e823f005473b410b8c9601bc16283eb002a1c5c34e81290d76178c35383d7060629cc65180f90c9601bc00a8019002239e47108409053e0f8c8eb81a502f503e638b86bb1d0a03e473b402b821600ac7ad85a30e261c747b7825902363da404381b282370c542458af081733dc40b18f6e8057042c23b8f7b00de2264037802b058a02e4793899706263204144822102362b64123411b9e4e265c189845e817304ec24980a78236111c56c8acf024a1abc08f85ab014e02e2249c13b1f1224fc5298f7480570b1403783eb0e2e1aec094849300e6003c01585388927178c49f88651f0504a632587170d760f5c53988e9060647d434e85e300de111c21586af07aa0d5c32f85e10a69042e094810b2211087638683de82172864085412397f2459413d821c821704a4085812321ad119e88f81632235048e23383130446088403f89c504a6095c12c910f1de600ac0cc84af03fa19bc032812288cf119c1a2caef053e01f41a281191f9d119e25d846681eb0fa40b180f488cf3f3c01d911502321f1c75c4345a24228a47eb4129943204a408590e708ce0d1489e8fe100de116a1a2c06f2245072e1a482c2825304a42498ab7039601bc7e2899704f6291414f41cb80de072c2338ab7053e171c1a983e30092111c22441cb8b8e) (q (ReplayFast.packedGroup 6 0x12fc3cc405f80de0a7c03e8559053e28a442d8b9d05ea07b2015c85d061500960128649004a00ac00085a280570094324802b004a2d14310806680570094033871907de0374015829f013a02e434b805f0cfd02e601f871901be15342ae81d90b7602e400e80c881bf037c00e868f019343f406490e281bf216c17a8b4e813b28d402fc6170002027416e402b80be00ac2a6855d03b216ec06f9047129a0d4c8a740df803a006409440b980fe25341ef835322a500ae02f8b0b00fe00fc05c801d00550376033802501ba0a7c201818f146a1a3c31c8e89002a027206ec02500ce1c6403f803f01be12c406e40df804a1c641fa80df032609bc1ad83cb079a0a3c55e40df804a0fd406f82e106060c3434f8b450e32050c1448541005e30cc264894f16b2069c376808b093e0aea06fc02507ea060c5c5830d06b60ddc8c240c989820d4c54840b98e32216c17a8b8b032609bc166835b22ca0e7c2e14067804a019c5a280011f9d019e0128649004a019c000911280cf009405c845d0192007422d806681973bd41a58c0280cf019c06540c9804a032438c8001221e1c7486b40c9804a02e422e80670e9e032414f40d5971603d40c940c984b2117406485cd01ee0d4c13440c98002100c86e40b9804a019c3a7800101720b7400083c300fe1a7c38c880f003a00ec1ef80cb06a61d24064894c8197000488a40b9804a019c000910100020f0c5a28719101e1a7c05c8019023e00041dd81b1021102e603e869f0e32203c01d800107be02e41a9894d0ad203262dd834b011624ca05cd0dd0e3a446a033c74f00be0a7c0338a350e32000404e874f031e00541dd871d0365027603e803b0e320f7c4118749149622a41a5809d05ea2e2c0c982cd069245942848506813b094c03e803b103646b448c88f70356216c0be854d0492076406c85bb01e6279c23181910f05019e3a7805f0002440202fc69d146a2d1400085dd118a27e463383f5094a30042d286550cb21fdc2fe847080931e9c12b847e804b01240128f7a809b00741ef40258092009450c913a804b1a3c024805f02160134024805f0172009404e80810192286400e83f11fca0c4c6408997044223a413d82250cf226944e281cb227e094c35c847d0daa1bf4370842d19fe32bc508806702ad032650c809d003a116c8a1409d9432449202fc0492212009405c804900be448c1f5809d0e1a058c064831311d103264d28fe2813b02e4024804d00be448c89e809d132e09ec18980b90e9e0a7c0bc866f0b9a1e2c289855e813b01247f0405f80be013402480b9004a0a7c00e83932279017e02480b922450136024804d0bc63f82026c0b90092448c884869d0e2e02e401289a50d82165430a834b05ea0a7c040803b003a292c40b80c504a6037c124818880932864026804904d9013602480e5004a02e4024805f009a3dd44d2808707d6007404e8aeb04be038479481631e55027600e80cb1e5e2dfc070405f809228642d18025017201247ba83eb134a017c0b18f8280bf009405c8049009a3dd409d829f134a1b04043801d07c60c2c2198873111e20a4521805f1f210136024802518de02740268f73134a2b547c586810455013604e8049004a0a9c7b686c115aa0d2c157804c813b012405c8f748093009400e8049063a0124012809d0e260c54165834918560b3403f803f003a048a04ec0b9019244aa024ca19004a02e4064809d00920354040811b1faa44841bd831303ed046e4d283eb003a046c575825f02ce03861898997044209ec07041679fe2058c7fa411b803a3fe418989970422088413d8b7f01c308940e540d58102007401d823f003a035415f912081ab007448a88db12220fac4d28ab70782454c0b191548093286401280b90192027402480810bc63f544d28ff116663fd401285270bc63f54123818f0891012638b8081003a00ec48a83df1222035402491190236038434086ff07b1046e160911c8093007401d871701021a74525861505ea0a7c01d8081102e172406f82490091035600e831501a9027606480250172027408d8a19226a3f7418988e90e1a059c0fbc1f7053d046e04e81fd0e2600ec04e807f003a046c0fec01d057e44d204ec09d0bc628647ee409d8e2e01fc00e803b122a0f7c48888db12ae02740fe8166813b00741ef852717ee251c04e83fb0a2a091c2a9854f09da17bc6e688cb0e9223e20feca19064244120b3ca19226103263478025017207f410e874f05ba007414f827d06260c640b3822104460324112827b0396243c434911084fb1d3c1a2421d804a007405c81fd043a0a8c4d2827c839722344548b030396141a13ec3eb00fe0a7c2e4827d06160f8c3ac8873105210cc52182c502c645245228353063d0b167f58313132e1f44337835302d23a32151c07f004a02e40fe821d003a0a8c8948b7f111a22a47ed8313132e088413d822506610a8e38688e906263f6a13ec5c908a5091e00e88270aa108762ac803b003a01fc21c8a27053e046442d85c905ea24c489941fd8bc607f47e781fd01720a7c56a80b9004a007410e82a707c610cc5218004843b178c7ed41fd8bc61d3c01280b903fa16242ac803b23ea1a7438b801d053e22648ee81ab07be26a4123906c83fb156434e801d0c2a0bd435f40b9817207f410e8a191efd0876037868f1ed5) (ReplayFast.packedGroup 6 0x12bc13580e318fa47fc02c824480cb04ac03280c0801f003c09d868b032a060209dc3e90292209409d800f08f61a0c000829f0d2604b4158910f09423bca0a4c13b001e1504619861b0c5a00040a4814d09f216cc00785410c3630cc09d8149029a18b4000820705fe181c349812d056205ac39887250e723f3a0a6c62d08d217920a4c14d027712ec00780010992150430d8719005e25645f2823d027605220c0c0010ae9053604780b4829315d42648541005e1c445c384150c3e253c33389950eda256209dc44d092a103a091c6cd0b150366037880280e701140208b16801f053400740678d262c22007c00f00ce1a0c22e83e90f3e04a2033c00f00ce052434183e90f3e081c1e8812904ea081c10683d080cf003c01783e903320d742a28371095e1a0c34b8b7b0dfa01cc3cf820700ce0ad2039cb3d15c21162033c37106ba12bc341869716f61bf41f4879f0a8a066402f8067088e15d2033c68307d21e7c22c84b3053e081c09484ad08161b6c2e486f4801f019c0f2800f0275019e0338693221e01cc033814904b21a4c10380ab0aea04b4888869f0f8a03644448a5d1cd601c40b58165007a0a047e7820d1de628c425f88450e610366103915b124a165c1b0858102f501ce0338693221e44043499109025a171c043814904b202ac888856b06a61cc2033c06f03020524055807309aa019c2239137140e0362033c88b024607bc446888922e2249489b9123227a3c1c043848900cd01ce0c08073088e2c84056c42d09be023a039c181029200bc8c98073053e02b412c81f0815b02b47458c1d1ced06060c09137030200bc59e80d98156105c10382b5224603647bd41818302028e5908447005e192c2168acf09ba028c2048c35089d06060178b3d029206240c58181040e30c48a491271d0a0054529418b82920964103818b0d22102c61b8e88831705240c582591eea30dc73b418b8292096404381490156105c06c81e8831302d40ae80730a76096414f80ad1cee307436d413b82761a4c887416785ca059a0c0c08700fe3dda0bec5c722f5052601581490296003c849908d210a0a7c015869709be22e42a6825c801f0534007417b80de05aa0b3cb01059103e60ed80f8829b04ec32785748277081c09d400f801e052e349906e829300bc58d400f80560fa40178b1b173a0a7c0078073167a02ac849835302921a8c300856b20fd05265d58ece82771a2c56c813a81f3244c42980f90566274209dc68b005e0b945cd8203066e0f2c1e9835b058504b63499114825317a4037857481bf037c2e58730815f0fc4057412580f6110a091c1810649047e00084a4816702cc3a6411b80023002085c07f0a710426096850081f30bcc2a440f3a0aa035e06b800681cb00743f940e18cc2133a06cc7130056020400382590b2e02b445488a1114e20a48b8890f05f621fc06c806708fa038488891091cd61f145f087330f3615343f584d881c30a0422e815d01ca03847f040e5850211745f0854d159e38ec070c4270295036622e8007227a4454185814a80cf0d8423187c50b8e44e2015cf4900ce4214015800720ad02e61a9802480bf1a0c06c402b805641bc037907b01c2017c38483eb0d3a19fc0038281087a1fd4199873f0d42307c25f834901724672070c02b20de0384079908f01c22b5407281d1000e2c9414f80f906160f8c3468847089610f435185d502ba20043508281188d03e601e80f90d22419c2ce870281f32c9456a87f50fc613840ae81430d1a164437f84bf123e1bdc209827b14ca23bc8cb8bf481cb038407280f383a241ea072c43d01c2074414f8081000e1fd4427870f0b921a7401784e103aa32ec1a482bd0d4212fc26684dd08261024479813710de1872070c02b00be41ba06fc5612335037601e8a4c80bf017c06e845d212610a47d540dd82ba10f206cc4ab0a8e2392064c35107f5017e83d806f00bd02e622e81d2814f0fbc34f87110cfe029c20a8667092a1112053c533080e1112052c3ef0e161a9204ec0010a5d024e29b895880cf000402fc02b20dd013e1f78b610d3a1774462841f0b3e17fa015c0070dbd00960d591b91299001e0158025000e4212015c02b004a0004837402b804a286430640079432001c0128f48800f0094848868f004a1434052802b000e0a7c02783131f55013e111827b20de424c522907a800f0094052829f00fa00ac0bc8b9d000e04ec01d8559035628a428b89091216465c5d6886d029a0524535818b05ea0be41b1809d140a088c13d8bf501b212fc049804f1946110432a8bc712620e22015c0a5000e00940c7829f0bc600ac7d38fa51c6629944c4402b853e1a7401d85590356019c30a805f05ea09840a6802b20c1019e2ac807d00ce417a052c02500de2a9a033c2610e56216c83982f51261001e0128f4900ce0094003860d20e902767ff812520ed019e0038025154d001e012908500ce029c01280071f5a02740524007804a01bc0339081053e1724003850f1849001e09d802500de019c84085c9014e3944019864b0e2e2b5435d88e9212a0f5c181800714e60f8c2ed91d71daa328c0bd84010349019e053806f004a02d404780671f5602763258c810ef1019e037829f00fa06ac02f81252126156401d813b0c9601bc38b86bb11d20f5c17a8a73029a03e46518859009e)))) (q (q (ReplayFast.packedGroup 6 0x40c3898ef9077e019a081c10300a6081c0c280370082083c109822b0f0e386c7548317013605a413781108457095c55240cb8f0e3aa412580ca830b05ac00e8053041a08dc77b8efb1dde149c1b3416b82d6440c37d911707de15d4002879e82d705ac280857482d70fbc115816b03a22b84039416b856200740298061040e06140b58fcf08b644520c2c01d010e1c64525825510361bec115809107de014c0308ae1053e0614099812c830b021c40d886d104625cc029911b1cda0d4c2e681850b1e1e740c6827f059e2302115c71907de0074081822b00821d241ef80ca8193149c04680c8847f068c1ad423782061d24778422b9f96012475442239262088c5a688310042190a112c8a9111a095c14a87bd23210876112821c8447156c174819b0a86184a10ec01d14fe0cac45a420b964a13843f1820a8203022c080421b893e022c23c421184ea1d220dcc061053d02ee05d8191031a19ac437825311e606e2100c26f0596057c0e2835a83fb09c432d91f6832f0b2c137835b05260e82088c45706b5041e59284e1028604442414103810e065a066c3ef0a860ba40668b4d0b6e041c1a3810283ef0fbc41241018d3e04020a5c061029507c63f085bd150907b604380791dfd07ae1d2849881cf171c073405984d615c402c41e98cee1ab20f1c0890ebd076e16c8241058d025e38b8096832700a40c9409786b21a7404b41d987da1a6c5f341d1808a16620e7c0451031072e10382b5227a40e40ae8ae906a63f844158f7a834b1e7c786413386a6456c47884c30265065e03c8eee83031c641f786ca81b303643ec411d8a0217b44954059805201641d140c1823a03020bec39f02f7050c15283f882a70c443fe8c7081ef00c41c2408f8bba0c9a030c2e500c218440008575021a2e64007869321ae079462e81b517160e7417a834907de023c016820702723bcc15280f703fe2b841128a0302d504e62bd807904b612340a9412993d604a2049c1750cbe024a094c327170e15e43078aba82030ef414140fd922604044188139070218b410d860716fa179206fc0450301036632b862d0e4d018603080df01b103de172802d18a206ec270831103c5037e030806f0d261a44172845d011e00b40f2820701ee2c6c0bd8129025a12a46288c5d0692037a07bc02d0016079450581b32239032634f8b4880c300b4005808f005a003c10380c901ee19d417282c705920e741ad83d507a6099c0d18ac303fe1edc2d882450a96018430480c081ef0324047802d01ee0b940d98205035e094c07e88830d22450c89f8485039e40fa07ec08f05ca06bc016820504a606cc0d280fd0d221a4c8aa911d22a22cf42428f8f02fa45cc54040fd85ca06bc0d981d10b8e03f429d418b890a22aa09ec02d05de487207bc0c9155a062c3488197010e00b400782e50366081487690f921f6094c2e3856b06a64092064c08f01ee072c06481b1027a0d2c7838f170b8e03f4789413d8d0a023c09e913d226e128481c413d803607642e3817d06da04f434988f7086645148888829140e096c5408f8483b3023c8a688792091032677f912300361a1404781e5117a221c2368527091a03244f841cb801e03dc0cb90e7001e3ba404781e5001e43dc879873509121f140be8c131135065e00790e081ef06cc0cb81cb034a1e14043802d05ca081412981b3090e03dc0e841cf86a617345eb40f7839e228407b8691207d072e0e581b306d5072e0d28087032e00b4172820504a6121c0e581b303a3023c36d41cb89ca05f20d2c1b30251065e0d981a08317003c04790f68313006c11b4153839e2282047c08f02a6177408085dd0e2a00041f7819703d6107c2ba4153811e054c0da835905ca2e2c3088685164a00b400580010aea138421d86e316ea190c28c813482a7054c04786930d12079400781890e2a00042ba873118ba435c77986e30af2021400d83071f9d062604780010561054e51a808e8273150c5b740978ff2025a047ca8b06920b9438b82c7011e081c34982b5207244243bf81a51fc207447bd408f805a081c0e5818b07d61c5c1728a8b036e07ac1638359011e464c59e81390ace22e40a986d8811f01bc016800b07d61c5c0f582e5036e2a2c1ac8349058e2c940f281d903122a3472284e116422dd4047418983ca00b400581b707d61c5c0f582e5058e2a2c1a481d906b22c94348818903b6451c47f914a83b7172410387f50d4212fc373919d0a9a2eec31384d8831300b400582e50d223dd473b912b007a13845ba818883b3081c00b81d9151a22ec82190370d42149c4df41d9802e00dc8cf8d37050224447c288691ee9062e0e581e5040e1a4c38b82e5151606dc16383490d0a15d4398818b0efe44047e7864d1eda074635081ab097e0c020e5c00f040e072c0a683eb0d221c5c1728a8b036e07ac16383490c76408c3bf85c90ace3f147b086a1129a06ac3a241cb801e053403790e0836f00b45a941b3805a0b9425441b1890a121c1a541a585aa159a0d0c00f0fb9064e15282008317282c62e88ff2059062689391291dfe25dc7ba4181807a3daa0a6c693001e435a0a4c7f50e1e17ac3798a2109c618d426c4097812e1f0209dc2930ca504ae2b281dd09a212444ea840e801f003c02983e9025600ac0a5843d036e213c0d08b608257469400740598d16) (q (ReplayFast.packedGroup 6 0x1cdc85f8b6904a6145c405890a81770ea405d815f02e213ba05dc3af0752055a058c16902b101f61f583ed003e15fc2b984e309fe05a4035406987de0fac2c486c9132226ec14d8105072222fc424405187de0fac00680eb02be18d42c1403b806e0fb414f83ef03320fa41f5801f007601440158f5700fa01a408c80b10176426c853801d09e242e43478acb217502ee1f6829f0076014401583ef03323d5c00f8069023202c41a483e907d6172405d9099098223f434785cf214606a418b8af4817702c403e834907de06641f5801d07fa02f423e8485215a19f4006801f02d2115c05d40bd8b92118c1c688f30a4a21bc0c681910e4902c61f7819907d20fac33b800d07da007c84e90a9003a02c205dc265017e030c08983e4816342d4260803f00fa23f44138a3f11ee0d5c1ac851d027e050c23e90c1057609948ff40699eae01f41a483ef07d20fac00683ed1f6e032c0d58069213a42a485a801d098217c40bb881711ee06448cb851d01b611f405e406987da0fac1f483491f6e42dc2e486dd129a007484c4051807601441e68069057a02ec1ed83cd021e003400f85f5055a07e4672816901d222d431e80b1102204d2034c03b00a20f341f4867d001a0b1c03481c90bea3394083872d17c602c2034c3db07d20fac0348a7f020e16d45da916709f61142083c01f0242078a05dc0690516043c006814f16d5014633e8051058e02ec19c833700d102ee1ce801f10ee050c1ba81e280a3043c006837300a21e841d0814280a30cfc19e8068807700ec028408586fa078a028c3ef033242fa01dc67d05920b3416583ed053e0fbc0cc83e907d6003400f814d010a17240b58fb7020e02ec84c801d00a23d5c01d89e7076a0cbc8b04051866a043c0c3805116d5061e00681a48177041c1f7819902d63edc1f6829f029a02141f486dd1eae2cfc05d90a5065a2f7a083c3ef033205ac1f6829f029a021433e82cb07d6003401590510d1e02ec82d905d0622041a0b5c3ed053e05341f7819907d6026c0b58b2b20a105ae1f7819907d60684855405187d20fbc0cc83eb2132007404282cd07da09ec02888b50176061c23e90b3215a21040b541a18cfa0b2c187809b05920cd41f7819907d2068485182d7097e13047ab916700a2155447a8960834319f404d808505920fbc0cc801d09e21a3c17490d0829b0fb414f867d05920b2c1f7819907d6414c0d0809b029906861f7819907d20fb484d801d07d6429c19a82f5001a3edc2ab885b1eae043c0d081a5874a0e9c07441a187d60fb41f78199214e3edc02183e9213600741668b6b00a2226410e9164833319dc15580d680830e2c14c8354807700ec0208f56832f08cc5ad8197044229642c3830d054901960d780e3033212bc135806506b9049e0d08001024d06867ab806100a600aa0cbc233163d064e02e8006830b1a140db416f968a035a0adc9710632050c184815a82d742a464d90ae82c710142ff415b863208bc110414da1761a3c853412d805a1d8a094c0290d120bb4178819282330f2c182816f02b631d40ab410b80c241bc029911481bf2a547db40dd82d204a42bc83270bb20562065c03f00763eca062c41509ae14f40a2823d0fb1019e5ef9098806f04b406f80670216032c0628015006e01bc34883eb00c2081c06e840b22560a0445882590a76058c8a5852707e5042e03380df025a03140378001040e0ad48918f7b0e260a040438015044e00dc2c78adb17f20b3444b83491646085a062c0c501960074037869100a6081c085840b22561b6c01e8ab48217031406ec0cb003a01bc029806102ba0a7c06e8f751fb6046489640dd8616139c50f8f26818b032c00e80c500de014c0009123039639ea065c1a102ba01bc065828100a600040078fc521ee2e7c13981b88197003c7b040c582d60074037810b0d22014c06580c5029a3c0c74f8f1b0b8e03720a6c4170e263a6c31b84a6818b042c00083eb00c23a6477e803d0f2603140d881a509a904b6033806f00ce037c0c28747082e281c219812d0196014c10381ed0299061606f80670e8e05ae065800f1dd105361e88eff1e2e1c4c2e38b13094d04b606583e682231c0411240bb821e007c04485cd06a602ea06fc06700de018401583eb104a01840158a070866037c000811120f63b3c14f85c906d90446030908481bf0184007906480cf052c34980df00cd040e0028af081bf144477980cb80f2032a033c0670561032e106820f042608aa033c14d0d26052c06f80cb010e019c386801d00a6018449882e90ab60e7408185250222083c1098185180e0a7a088c05306ce04b2081c027047e04da065c067010e1c3400e8207019608443c340cb810e1c34103810300820854107821304ea3aa4065810d01360c5c4d6856d1365040e1068ef281bf0534349814b00ce200c37d83ef02c6443a033c2b10d22019c0b58053020600f401b8041042a037c088911f223a3dc47378fd30b8e05e4570831713790446109820f007a021c348801d0222065c0c2867d0e262b847b9419780c20b020c2c90b120e456c442884d04a1044601b8e6a81bf01043488053039e037c8858fcd0112043c3898317032d040e043869100a6040c888801d104e236c488882312aa251c5fb85270b260bf41918a870cda37842e081e0820705ac40140678d22) (ReplayFast.packedGroup 6 0x2ec085805300b61c5409385dd18ce1f642b2814105a606f2093c019053e42dc24381270b76148429283fb02fe1ad2093d0b700322d9409388f6824b02ec029810b00b6057c5c38327011e14942dd8125216d057e02d817c8177016c02980ba8217057c029805b021602ea0afd0650217042c0af810b027f016c82b410b80b6042c0be412782fe10fa085c05b00a6049c08583ef1319049e14f89f91d69042e38a8127011e17743ec813f05a6042a093c05b00a6140400e869900023edc0cf820b097e0524240812682ff000401e80450219016e003818f23ea284c148883703ce28d402d87f70fea05f40b78193000e047c0b18a130522174c3d280890e7617dc15982b9096a1b5a0bec001026f15d409b417b850e0a340a1417983ca064a085c8c518ce16942ee869b00022d8c131810b0b1505de0a9801d005503f685b834f219901ce3448a3501f900f601e80731ead004601b90a100223ec20b8c037209d05ae01b80490df63b7a08dc00111c2046a0b4c5df03990436000850d021a07dc84c80491db5011602285630196010c0068fb100923a920b1c83714260a440df830d0bea2cd4425415f8002052a0adc30d05950566186849a8233046419d41458a7a2a14303894e81b303640a2853717ca159453b85b882af065c3974153876e0034059415191aa0fdc0a7c41d103505362e4814d0dce108c435414d884a090a057c485015e003472d413f8a6e148209dd0190d1e01bc80740258f8a00947db41378f02432a09ac05b218d03260648f5680f7121c03d801b0ef645c441181c108321182014c02916e9046608c91d4812f0f2404b40e980360bda049c021012503461e580d081b71a4c06d40cb882e03a201ec03d019504b60ad816e8257156c498821901ae0fbc1118825000d047600d85ae8233475c2d5842e822b011c85b40bb800202fa033c00100cd004605d909d0e32000484c808304b21a8c0f280431496004405983b7001a3d5c62b81ab022a108486487190d4642940f883530f8a2de45d181fd06ea07d208ac1df0a86066c174817f026d02ee05d80be8227020c14e40bb80de42dc12c81e5183a4294089810e808f1dc403790988083010400a81e500020fac043845d02ba42fc8638fb70e261e7c01a871d000a209c84f89110581010600090bf02ba09643a78015008e105c0438dab1b4e3edc05d8035111a22a40a8916103de27641af83290d2a0102089c45d03ca021c08981d300ad044e12c81e50e1e1a8c04388a9049e0d2456a87f5183e0b2c39f868c821f428c15390a480cb0d2452f405980b2019207dc3b301f6186a086c0f300024142085c5dd118a132c0b140b1862e02c2083c0791d690416587868f0f9e01e4278914a81ff010c7db40f7890a16845798b1281eb14640954081814a3d5c260808108ba1c5400085410ade187c35485bb053e1a3c23288ef232e432c0a48b8704f62fd47db40e983a2010c54b40a58aee14fc30d8c330c5a1dcc052879100020d0413c85e50a36308a071c037216d0296385853f000213a407180e9014a2ce428f864911c1029605284c901d2038c1ff870b0d0e14fc59c851f01ee11ac2eb846f000e10345e7859a81d3038c10480a481c7038c27490cc81c70004349810a81b71a3c86540d18e26054a061ca890d260eea05fc771213102f63a583490f85009e1e983c9004e0a941778b688177243c01b8087152a02ec72a88d31c7d02ee0f2845d18720a7a058c7130032095c61582cb059a0d240f9918f0529026e00090aa810b0474008801e80fb00543ac406b883a209a034c2590cb9014634281b28077096c00b896707f6235441d915b054208b4126857b01fe16341c588b2803f043407a809a801b2b8433b803b001a08ec096400d87d619ec1f68051003e01a400681ad0756021431e806a801b0fbc0cc803b00c201447db80691eae0fac00685890d9226a40d5901480d3007c149810f003e061c06383eb00a20fbc0cc803b00c2003436485890122011c03489b6801b003453e803a80d714ac271401f8cee00ec00f80be80a319dc01d801f017e01f4028806b038e0eac1d780b10cf63354379406b80fa0fbc1f580bb017a01ac03e80510cf6034406d80c30de5036e33e82ca81a30f2433d84310de502f603e805119aa0c3c0af406b807601841f7819900fa01447ab867d07d619ec1f6806b02be0e941d4839d010a1bb427e84e30c5e1b944dc89ab019e264a042c67b0de501ae03e801f010a05c42d3806a810b335401d806107de06647ab867d07d619ec1f684ef0b0618b404286e501861b32042c9c7135603444c94051821e07140c3815f00a216ac0ab407d801a01f4087813b007619dc00f82a502f60214102407d817a00ec33b801f00fa02fe1528a7102f501f633e867b06361ff43be807d0de502f605e803b00c20fbc0cc8f570cee19ec33e83ed13e605ec1e683ad07560c6c3be80bf00fa28fc37589c7135603444c9811518d2038c38240bf87de0fb40bc40bd8cfa19ec3fa80bf018602f43e040bf8fea00ec1f586770cf60fb405f85eb0de6134c2ff84e306f21b340e1817a818719dc01d83ef033227cc0be40bd817a02fe1f5867b07da1fd42f586f30c5e138a05ec5bb07de066433b867b007601847ab807f0cfa003400f827b13e61fd40bd87bb03d60c6c3be854d18e2))) (q (ReplayFast.packedGroup 6 0x42dc02985bb087643342e68007202900461a4800700123d5c0298101009e031402490cd06b6132c1ea89f3004a1bbc2dd8b0d08e5002601b800700a6431c003802320ae001c00880a5219207dc0298069001242dc07e8099011a16ec053805b0ad60d4c09d400980a6001c0fb806900220294864802308ba021c14f800905a24332004c02308ba014c0038011014a1a7404b82a700761764865850100aa01743fa81cd001203840ee403b800e014c21d90ca802307dc011800702a6010c03c803b02e2291c025845d1566118c14f800702e2014c00885cd010a043a025c007022a00ee0fb804304b601e401180070076043407180fd013202342dd804906a615ac06690c8808707dc38c80070046054c02980011db23b6c762816b00d242dc04c87e5011a136c2e8847d097a016c28280d501ca010c2928ea50a3e05540754049800e000475a900d0076403a022c0070139008e17280070096008c58d82db219242dc0fb80530002019c25b804500921c640ed80970ec21a740a1823900c607fc27c823109a21142022c00700a600048568edf2142011480b4049800e43343e28ab303062e2c1ce835b06f20dd4613825b0002001c024813680cf1a2c2fd404b80960196003817c8097012c34581948097001c02590b70fca014c0fb80990ba212f428185bb09b61a7c07e86eb0dde1fac13d80070abe4052025c1f7000e014c000804b215a396c76f90a100720472025c1f70096019c22e82db0a021c645cc8093000206d41728611005a06ec0978673028a115406c887709a20a2c1d8404b800e117404384eb0e3207ec414804b0a0201940658c7a80cb001c0008edb00ca15ea025c0070002012c8554067800e019a02ec5650a6630ca02ac0a500a610ec07a86e2809700ec5874007969e0c345a286490e32014c0b480550326001c509829100ba01ac07782b700961c143788b590ffe18c4291406b8e32026a02ec055000e0a445098b4f061a2d140b483030e32014c1f7906d031e20940a08b25012603c40d3800918b604c202ac71902ae2d3c186830305be28e2025c6610cb2179408f404380860f7a024c0370c923b7201dc049008a00ec29480550f6a012c2bd405584b601e4246801b1152228441e82fb054202844f886b10b1a1f2c1ca404b80f2123400d805d0716012401d85290d26096c03c848d008a006c15080a105360d8c0ce887510f622bc4178753050a16345a3804b0c090126246801b00f2096c0248369014220ec0a74049807601e4246801b009227c449d877b0b7e0fda024c25b00f2123400d8049045225fc320882f00aa0fdc302818911aa00fc41d864705410156114897f0ea620bc03c848d0c82096c00d8435009603a4150883d12760154358404b84b601e402588a91142208417d86470d61012e12d80790f6a012c411893b0b1a1ac2024c25b00f2123400d80770542012430286b100d624f203bc079091a006c02ec83b02a1012603c848d003601241fb805d00ee15ea02ec01b091a01241fb807900ba01de2df88a880bb1e543cb801b091a01241fb84370f6a142c27b88050bf2075c06980cf0b1a252c4978755083618aa024c2a90036235446d915b0f6a15ec1c580370b1a25044578755050900ee12d8079091a006c1fd896711aa236c41d82a1006e00ec3aa8720808b1a3c0228b45008a01740248649229d012602286491fda014c02191470e2a006c40986c30a4a231489540458092017401b90cd07e2000403b808f007a03f4022807b115215ec1a48a8a811f01dc02e8037219a1c5400d88130d86149446290b680ef017401b90cd0e2a014c7dc80430fde089409a90588093017403b801b00a61c6401b90cd011e42dc2808049219e416c12d81fb1052261c545408f80ba00dc866808f219501763c8805d016600dc048809e81671c6449583170af2080204fc0530d1e2d14867409186a601dc00d850d04b612342bd88a9114220f43bd82fb013e02841fb83fb13e21ac427a85f9086e1f14154852d12f6245a02ec05d06a600dc04880b30af6228417d89f10f8a088c86440b3806e027602990c680bb014c324805d00861fbc45483530af61a3c8a3405d8c92188202dc083020d014e02e8649006e014c85b81010139014e05981e508ba0a7c02e845d0a0202cc0f280370c921314341817f010e014c866805b02661dc400e881a81670174324805b0e320fbc36586de813b0174324805b03021b7c02e84c50d0602cc3248037013a42dc02d80490ee102ce02e81170989027602e8649006e02ec04e878f0166042402d87191dba03fc07640bb8e32076202ec05d0f1e182c02d409b8236128a049cbe523a90226475800680bb0224000805d026d022602d868f0e3200041f786cb026e2c3c848819300920d3202dc0370136016c02ec71907de1b2c0b780070112058a02dc09b0c921c64029800100b6117402e8183171613cc3d4830d06b60f541bb8181000e1a5c509829102c61cec0048093025e048c63984a301dd0176170809b00b6117416d80bb23f2060402e40bb80b6117438c83ef0d96001c02980fb0e322d144748d0700ba0c340bd8921028605a432286d7056e03bc52084b480bb001c10f8d0702f5016e02d86490699016e0bc805d030200aa029c7150d761a6438a83ef17ce014c000814b027e014e02d817d024a) (q (ReplayFast.packedGroup 6 0x4f40d18267025205b40f4918703fe152c330860901810036096800480170004004800501ae002c01683d305de2a8a005c001000a035c0058009001a0f1c33a872e801b000400280d705d628e2005c001000a035c1728001000a035c0d7800b0ce629a2005c001000a035c01683cb00120d94005820501524652005c0050cfa18a40ad40098002001c00280d7005a000c1198bb3101a05cc1d28009054a29641778143086208d40368175024211d2004c001000a051c06b4007800a001c00080d705ca065a003c0050006000406b802d16b604ac46682e50231001601b80050016003c003802b0e8e3b12003c00d216e021c0048003000e002c0bb800500221c5c38690cd15d64322008c005000e002c004800d002642dc043800302ee03dc02b8973218e0044866888115d6149486482e90ab61a0405e401383a642da008d0b707d6287414f899f2191003e00690b70012001c0058005001e0044088802a8023001c004800d216e003c243800b000a044445c854d12c23fea007c7170e1a433407390c8801b01bc002400b800242fc0088a5f069206cc342800502ba0034016800b2192001c293800f0106004c3a38f5716fa42dc2e488ff172a477a009c34b11fe0e6a007c02d001643240038527001a0b9475a8007000a1d1c0078f5700de01fc35b90b680230004006802d001643241728007000a0f4415a81af00de42dc86388ff2029003e75a81af202d0036002839b000200b400590c905ca001c0068685030a12a486680e7056900360008007003600b400590c905ca00140068a8b069204e4860899f202d0036000802d001643241728007219a039c86081390692297c15a4007800600dc84f4005806e42ac0018037000e156c4988219000a04dc85b8acb017e003400e9015029a0022006c001216e03cc0158fa102a61c1c80a4007800600dc8558771000a00dc85581370012432485b90150a4e16a4001827710f221a400b890b11e2104c2608f5702a601440574005826e00dc8558007006e0014007800d03ca1dfc0088e591f6e02dc864400d800a00dc006800f0e261b7c72c80790162037c112400f8006011a006c0370006011c01b8005001a0044864800f002e3962008c9310ab6086436f400f800e00dc278807f019100360038037000a000c061800d0206405404184f0801b00342888e16801b1c4c01c901501060f7a003c0370011001601b80211636001c006802b1eae01fc0018047001204dc00e8af10e26003c01f84f1009a0012007c9eb1db5003631982e5026e13840688edd0116009c014400780422c6c001800700560b94023813718a22bc41a486850272431a003c021163604dc00c80b10e2600f407640038026000c0068007001e007c3c090b11db600440389015216e000400790a90b9202ac389871d215a12845d590cd06921fd434e81d48023000c006800f0026007c0038edb00f21e048588015016200f4008401f8006001c2238b2100de02b200ac01300060034007801520a230f40154015800600343458ad9003d004e001800d000e003c1f48013002a1a2c07c90c901b6002476e90c716c2096c866811320290056001800d000e003c36f8edd00f2036c05880ff0021004e001800d0d060fa43cf80da801b00044fa80d68007000c006806f00450036011800f216e00540068007004a3b140158e4902c2282445c8013202a17cc5944025800e00bc34582e517360d0c1014023802a007e09b800f0c9e415a00ac015026e003c00383d1001a3964865800f00de42dc0118fb70c96007c0198f571172137c80a854d13a6258402f8489218d007e03c80190e92007c526402380f2006401a87690e92007e2e3871721990056003800f1dba0034003800f0e261c7403480b1002a01e40088f57019602d40469015216e42ac389871d0ace307486640158162031c03a8c3100231c4c258400d801e0022003c001001e001c0449015097642dc00680110e8e00ac00a82b50082395a00ac007001e02240068e59001e001c0449015097642dc2e4800d00221d1c015807d1ead0046044800900221b7c14b8e5880230224855400d800e022400680a3026e059400780070112028c004800d1eae12ec85b901500221b747db4011801e42aa004c001217d001e327800300b21a2c09b874715b202541f084dd05ca059c5cd86791292275c37740038002035c345803113ea2d6c46682e5173608141b2838102b208ba000c037008a00040118053000e00240328003219a013c85b80810ee1000e0008023000e1dc403287110022096400f8003000e0294864901506a60b9c30f40018022007c00a8019004607940038053000242b484c8edb1caa086c85b802521620a9c20140258a8200040038053215a0294864900f0c3616ec0048f5701ba12e47d990cd0f8a02e200fc065008a0044000800700123d5c03f8711003e00f41ef4023800e00247ab8023007e00440298001026e431c388807f0099008e0038001026e001c0048f57000201fc02990ad00220074388801f007a0132008c00900560b8c0008011000e04da008c00700c2014c8638061000e01cc8648009000224ac0da861103760d241ce8673002242dc0118025219a05241dc86a0804b01840038073219200040c580be8047018400380732192002449581b503760e7430886730022) (ReplayFast.packedGroup 2 0x8009000a000c13080070016003406b4007801e001a001c0070002001406b80030a62182a003c0070006435a007c001000e001406b88cd1f9e4424000800501ae14c4095800722220024130800b1de639ac88980790edd003609585310209002e0008009000a035c0168003001600341e48ac305de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40053 : (runProg 6 (evenMask 217) (s40053,get4 s40053 0) p40053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3264,(R Z7403 u77 77),(R u1 Z3 1)⟩,⟨(R Z932 u81 81),Z4817,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1752,Z5374,Z1752,Z1752⟩,⟨(R u112 Z2375 112),(R (R Z6664 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3462,Z7544,(R u1 Z207 1)⟩,⟨(R u21 Z1160 21),Z4976,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1927,Z5727,Z1927,Z1927⟩,⟨(R u113 Z2553 113),Z6867,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z366,Z3680,(R (R Z7770 u52 52) u116 116),Z366⟩,⟨(R Z1381 u25 25),Z5091,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2067 112),Z6048,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2876 119),Z7011,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z628,Z3878,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5230,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2235,Z6366,Z2235,Z2235⟩,⟨Z3056,Z7157,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3324,(R Z7446 u77 77),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4911,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1783,Z5455,Z1783,Z1783⟩,⟨(R u48 Z2407 48),Z6729,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z272,Z3517,Z7592,Z272⟩,⟨(R u32 Z1215 32),Z5001,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1958,Z5810,Z1958,Z1958⟩,⟨(R u113 Z2724 113),Z6900,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3733,Z7796,(R u74 Z497 74)⟩,⟨Z1413,Z5133,Z1413,Z1413⟩,⟨(R Z2134 u73 73),Z6108,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2962,Z7058,Z2962,Z2962⟩⟩,⟨⟨(R Z697 u10 10),Z4148,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1601 96),Z5265,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2260 48),Z6418,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,Z7307,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3384,(R Z7473 u77 77),(R u1 Z102 1)⟩,⟨(R Z1038 u116 116),Z4933,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1844 u52 52),Z5546,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2456 48),(R Z6784 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z297,Z3613,Z7613,Z297⟩,⟨(R u89 Z1293 89),Z5033,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z1990,Z5870,Z1990,Z1990⟩,⟨Z2773,(R Z6943 u77 77),Z2773,Z2773⟩⟩,⟨⟨Z519,Z3826,Z7826,Z519⟩,⟨(R u96 Z1452 96),Z5167,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2171 74),Z6168,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2991,Z7082,Z2991,Z2991⟩⟩,⟨⟨Z748,Z4532,Z748,Z748⟩,⟨(R u32 Z1636 32),Z5284,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2306,Z6550,Z2306,Z2306⟩,⟨Z3157,Z7354,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z184,Z3433,Z7523,Z184⟩,⟨Z1133,Z4950,Z1133,Z1133⟩,⟨(R (R Z1894 u33 33) u53 53),Z5669,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2478 112),(R (R Z6842 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z329,Z3651,(R (R Z7742 u52 52) u116 116),Z329⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5063,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u119 Z2023 119),Z5994,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2823 119),Z6969,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨(R u32 Z1521 32),Z5201,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2212,(R Z6316 u77 77),Z2212,Z2212⟩,⟨(R u51 Z3019 51),(R (R Z7131 u52 52) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4767,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5337,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2343 u77 77),Z6597,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3205,(R (R Z7377 u52 52) u116 116),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u48 (R u32 Z3284 32) 48),(R Z7409 u77 77),(R u65 Z20 65)⟩,⟨Z941,Z4849,Z941,Z941⟩,⟨Z1756,Z5379,Z1756,Z1756⟩,⟨(R u112 Z2385 112),(R (R Z6668 u52 52) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3491,Z7550,(R u65 Z221 65)⟩,⟨(R u119 Z1181 119),Z4981,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1934,Z5744,Z1934,Z1934⟩,⟨(R u113 Z2557 113),(R (R Z6872 u52 52) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z377,Z3699,(R (R Z7776 u52 52) u116 116),Z377⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨(R u112 Z2074 112),Z6066,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2924 113),Z7017,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z639 u9 9),Z3882,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1573 32),Z5242,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2239,Z6374,Z2239,Z2239⟩,⟨(R Z3078 u52 52),(R (R Z7162 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R Z7453 u77 77),(R u65 Z67 65)⟩,⟨Z1010,Z4921,Z1010,Z1010⟩,⟨Z1796,Z5480,Z1796,Z1796⟩,⟨(R u48 Z2411 48),Z6738,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z281,Z3524,Z7598,Z281⟩,⟨(R u32 Z1221 32),Z5007,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1966,Z5815,Z1966,Z1966⟩,⟨Z2750,Z6923,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z501 74),Z3759,(R (R Z7805 u52 52) u116 116),(R u74 Z501 74)⟩,⟨(R u32 Z1424 32),Z5140,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2153,Z6118,Z2153,Z2153⟩,⟨(R (R Z2970 u50 50) u57 57),Z7063,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z724,Z4232,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5269,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2274 112),(R (R Z6426 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3138,Z7313,Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z146,Z3392,(R (R (R Z7478 u52 52) u77 77) u116 116),Z146⟩,⟨(R u21 Z1044 21),Z4937,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1851,Z5586,Z1851,Z1851⟩,⟨(R u48 Z2462 48),Z6793,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z302,Z3617,(R (R Z7620 u52 52) u116 116),Z302⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5042,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2004,Z5883,Z2004,Z2004⟩,⟨Z2777,Z6950,Z2777,Z2777⟩⟩,⟨⟨(R Z534 u9 9),Z3830,(R (R Z7836 u52 52) u116 116),(R Z534 u9 9)⟩,⟨Z1466,Z5184,Z1466,Z1466⟩,⟨(R u74 Z2182 74),(R (R Z6270 u52 52) u116 116),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2996,(R (R Z7089 u52 52) u116 116),Z2996,Z2996⟩⟩,⟨⟨(R Z771 u77 77),Z4676,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1643 96),Z5298,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2313,Z6566,Z2313,Z2313⟩,⟨Z3167,Z7361,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3439,Z7530,(R Z188 u67 67)⟩,⟨Z1139,Z4957,Z1139,Z1139⟩,⟨Z1901,Z5692,Z1901,Z1901⟩,⟨(R u112 Z2482 112),Z6849,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3658,Z7749,(R Z347 u67 67)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5067,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2038 48),(R (R Z6008 u52 52) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2833 119),(R (R Z6995 u52 52) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z593 74),Z3864,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1531 32),Z5208,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2223,(R Z6323 u77 77),Z2223,Z2223⟩,⟨Z3031,Z7137,Z3031,Z3031⟩⟩,⟨⟨Z895,Z4775,Z895,Z895⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5346,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2347 u77 77),Z6610,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3210,(R (R Z7383 u52 52) u116 116),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u112 (R u96 Z3310 96) 112),(R Z7415 u77 77),Z35⟩,⟨(R u51 Z954 51),Z4875,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1761,Z5397,Z1761,Z1761⟩,⟨(R u112 Z2389 112),Z6688,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z247,Z3498,(R (R Z7555 u52 52) u116 116),Z247⟩,⟨(R u119 Z1193 119),Z4992,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1948,Z5752,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6886 u77 77),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z385,Z3706,(R (R Z7784 u52 52) u116 116),Z385⟩,⟨(R u89 Z1399 89),Z5105,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6078 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2933 113),(R (R Z7022 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,⟨(R u32 Z1577 32),Z5257,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2243 48),Z6390,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,Z7171,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,(R Z7458 u77 77),(R u65 Z71 65)⟩,⟨Z1017,Z4925,Z1017,Z1017⟩,⟨(R (R Z1817 u67 67) u115 115),Z5507,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),Z6746,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z287,Z3531,Z7603,Z287⟩,⟨(R u96 Z1236 96),Z5018,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1970,Z5837,Z1970,Z1970⟩,⟨(R (R Z2757 u50 50) u53 53),Z6931,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3763,Z7815,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5144,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),Z6138,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2979,(R Z7068 u77 77),Z2979,Z2979⟩⟩,⟨⟨Z738,Z4348,Z738,Z738⟩,⟨Z1624,Z5274,Z1624,Z1624⟩,⟨(R u112 Z2281 112),Z6432,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3146,Z7322,Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z154,Z3397,Z7492,Z154⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4941,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1865 u116 116),Z5610,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2468 48),Z6804,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z309,Z3632,Z7630,Z309⟩,⟨Z1325,Z5053,Z1325,Z1325⟩,⟨(R u119 Z2013 119),Z5951,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2781,Z6954,Z2781,Z2781⟩⟩,⟨⟨Z545,Z3845,Z7846,Z545⟩,⟨Z1482,Z5192,Z1482,Z1482⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨(R u51 Z3004 51),Z7098,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z775,Z4736,Z775,Z775⟩,⟨(R u96 Z1647 96),Z5306,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2326,Z6572,Z2326,Z2326⟩,⟨Z3181,Z7365,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3447,Z7534,(R Z192 u67 67)⟩,⟨(R Z1143 u85 85),Z4967,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1912,Z5704,Z1912,Z1912⟩,⟨(R u112 Z2487 112),Z6854,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3665,(R (R Z7754 u52 52) u116 116),(R Z352 u67 67)⟩,⟨Z1351,Z5071,Z1351,Z1351⟩,⟨(R u48 Z2045 48),Z6026,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7002,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z600,Z3870,Z600,Z600⟩,⟨(R u32 Z1535 32),Z5215,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2227,(R (R (R Z6328 u52 52) u77 77) u116 116),Z2227,Z2227⟩,⟨Z3041,Z7142,Z3041,Z3041⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4784,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1712,Z5357,Z1712,Z1712⟩,⟨(R u48 Z2351 48),Z6628,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3235 u55 55),Z7390,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3320,(R Z7421 u77 77),(R u1 Z41 1)⟩,⟨Z967,Z4905,Z967,Z967⟩,⟨Z1772,Z5414,Z1772,Z1772⟩,⟨(R u48 Z2403 48),Z6721,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z263,Z3509,Z7588,Z263⟩,⟨(R u32 Z1206 32),Z4996,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1954,Z5785,Z1954,Z1954⟩,⟨(R u113 Z2712 113),Z6894,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z401,Z3715,Z7789,Z401⟩,⟨Z1403,Z5116,Z1403,Z1403⟩,⟨Z2110,Z6090,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7034,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z692 u10 10),Z4068,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1581 32),Z5261,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2253 48),Z6410,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,(R Z7298 u77 77),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3372,(R (R (R Z7468 u52 52) u77 77) u116 116),(R u1 Z92 1)⟩,⟨Z1027,Z4929,Z1027,Z1027⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨(R u112 Z2434 112),Z6770,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z293,Z3564,Z7609,Z293⟩,⟨(R u96 Z1245 96),Z5028,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1974,Z5860,Z1974,Z1974⟩,⟨Z2769,(R Z6937 u77 77),Z2769,Z2769⟩⟩,⟨⟨(R u74 Z511 74),Z3813,(R (R Z7820 u52 52) u116 116),(R u74 Z511 74)⟩,⟨(R u96 Z1445 96),Z5148,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6152,Z2167,Z2167⟩,⟨Z2987,(R Z7075 u77 77),Z2987,Z2987⟩⟩,⟨⟨Z742,Z4404,Z742,Z742⟩,⟨(R u32 Z1631 32),Z5279,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2292,Z6534,Z2292,Z2292⟩,⟨Z3152,Z7327,Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z161,Z3425,Z7496,Z161⟩,⟨(R u21 Z1102 21),Z4945,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1869 u116 116),Z5652,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2474 112),(R (R Z6812 u52 52) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z321,Z3639,Z7736,Z321⟩,⟨(R u89 Z1335 89),Z5058,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u119 Z2017 119),(R Z5970 u77 77),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2785,Z6961,Z2785,Z2785⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3852,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u89 Z1505 89),Z5196,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2205,(R Z6298 u77 77),Z2205,Z2205⟩,⟨Z3009,Z7106,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4757,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5318,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2333,(R (R Z6579 u52 52) u116 116),Z2333,Z2333⟩,⟨Z3192,Z7370,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3454,Z7539,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1147,Z4971,Z1147,Z1147⟩,⟨Z1922,Z5712,Z1922,Z1922⟩,⟨(R u113 Z2515 113),Z6861,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z3672,Z7761,Z357⟩,⟨Z1370,Z5077,Z1370,Z1370⟩,⟨(R u112 Z2058 112),(R Z6042 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7007,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z621,Z3874,Z621,Z621⟩,⟨(R u96 Z1549 96),Z5220,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2231,(R Z6344 u77 77),Z2231,Z2231⟩,⟨(R Z3049 u115 115),Z7150,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z924,Z4803,Z924,Z924⟩,⟨(R (R Z1736 u33 33) u50 50),Z5363,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6646,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3252 119),Z7397,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u48 (R u32 Z3274 32) 48),(R Z7404 u77 77),(R u1 Z4 1)⟩,⟨(R Z933 u81 81),Z4828,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1753,Z5375,Z1753,Z1753⟩,⟨(R u112 Z2376 112),(R (R Z6665 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z3465,Z7545,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1162 21),Z4977,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1929,Z5733,Z1929,Z1929⟩,⟨(R u113 Z2554 113),Z6868,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z372,Z3684,Z7773,Z372⟩,⟨(R u89 Z1388 89),Z5092,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2070 112),Z6050,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2882,Z7014,Z2882,Z2882⟩⟩,⟨⟨Z632,Z3879,Z632,Z632⟩,⟨(R u96 Z1560 96),Z5233,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2236,Z6370,Z2236,Z2236⟩,⟨Z3068,(R (R Z7158 u52 52) u116 116),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R (R (R Z7447 u52 52) u77 77) u116 116),(R u65 Z64 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4912,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u51 Z1784 51),Z5459,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2408 48),Z6732,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z275,Z3519,Z7595,Z275⟩,⟨(R u32 Z1216 32),Z5002,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1959,Z5811,Z1959,Z1959⟩,⟨Z2734,(R Z6917 u77 77),Z2734,Z2734⟩⟩,⟨⟨(R u74 Z498 74),Z3756,(R (R Z7797 u52 52) u116 116),(R u74 Z498 74)⟩,⟨(R u32 Z1414 32),Z5137,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2135 u73 73),(R Z6110 u77 77),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2965,Z7059,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z714 74),Z4172,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1602 96),Z5266,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2261 48),Z6421,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3133,Z7310,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3385,(R (R (R Z7474 u52 52) u77 77) u116 116),(R u1 Z103 1)⟩,⟨(R Z1039 u116 116),Z4934,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1845,Z5548,Z1845,Z1845⟩,⟨(R u48 Z2457 48),(R Z6786 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z298,Z3614,Z7616,Z298⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5034,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z1998 u55 55),Z5871,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2774,(R Z6944 u77 77),Z2774,Z2774⟩⟩,⟨⟨Z522,Z3827,Z7832,Z522⟩,⟨(R u96 Z1456 96),Z5173,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2172 74),Z6254,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2993,Z7085,Z2993,Z2993⟩⟩,⟨⟨Z749,Z4536,Z749,Z749⟩,⟨(R u32 Z1638 32),Z5287,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2310,Z6552,Z2310,Z2310⟩,⟨Z3158,Z7355,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z185,Z3434,Z7524,Z185⟩,⟨Z1134,Z4951,Z1134,Z1134⟩,⟨(R (R Z1896 u33 33) u53 53),Z5671,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6846,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z336,Z3653,Z7746,Z336⟩,⟨(R u89 Z1340 89),Z5064,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2025,Z5998,Z2025,Z2025⟩,⟨(R u119 Z2827 119),Z6992,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R Z588 u10 10),Z3861,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1522 32),Z5202,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,(R Z6318 u77 77),Z2217,Z2217⟩,⟨(R Z3022 u57 57),Z7132,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4769,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5340,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2344 u77 77),Z6604,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3206,Z7378,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 (R u96 Z3300 96) 112),(R Z7410 u77 77),(R u65 Z23 65)⟩,⟨Z942,Z4854,Z942,Z942⟩,⟨Z1758,Z5380,Z1758,Z1758⟩,⟨(R u112 Z2386 112),(R (R Z6670 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,Z7551,(R u65 Z227 65)⟩,⟨(R u119 Z1184 119),Z4983,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1937,Z5745,Z1937,Z1937⟩,⟨(R u113 Z2558 113),(R (R Z6873 u52 52) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z378,Z3701,Z7780,Z378⟩,⟨Z1395,Z5100,Z1395,Z1395⟩,⟨(R u112 Z2076 112),Z6070,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2927 113),Z7019,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z640 u9 9),Z3884,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1574 32),Z5247,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2240,(R (R Z6378 u52 52) u116 116),Z2240,Z2240⟩,⟨Z3101,Z7165,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3331,(R Z7454 u77 77),(R u65 Z68 65)⟩,⟨(R Z1014 u52 52),Z4922,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1812 u115 115),Z5493,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2427,Z6739,Z2427,Z2427⟩⟩,⟨⟨Z282,Z3525,(R (R Z7599 u52 52) u116 116),Z282⟩,⟨(R u96 Z1229 96),Z5013,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1967,Z5816,Z1967,Z1967⟩,⟨Z2754,Z6925,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z504 74),Z3760,(R (R Z7806 u52 52) u116 116),(R u74 Z504 74)⟩,⟨(R u32 Z1425 32),Z5141,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2158 u10 10),Z6120,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7065,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z735,Z4236,Z735,Z735⟩,⟨(R u96 Z1606 96),Z5270,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2275 112),(R (R Z6427 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R (R Z7314 u52 52) u116 116),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z148,Z3393,(R Z7486 u77 77),Z148⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4938,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1853,Z5588,Z1853,Z1853⟩,⟨(R u48 Z2463 48),Z6796,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z303,Z3618,(R (R Z7621 u52 52) u116 116),Z303⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5044,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u119 Z2006 119),(R Z5895 u77 77),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2778,Z6951,Z2778,Z2778⟩⟩,⟨⟨(R Z536 u9 9),Z3831,(R (R Z7840 u52 52) u116 116),(R Z536 u9 9)⟩,⟨(R u21 Z1474 21),Z5185,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2183,(R (R Z6272 u52 52) u116 116),Z2183,Z2183⟩,⟨Z2997,Z7090,Z2997,Z2997⟩⟩,⟨⟨(R Z772 u77 77),Z4680,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1644 96),Z5303,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2314,Z6568,Z2314,Z2314⟩,⟨Z3176,Z7362,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3443,Z7531,(R Z189 u67 67)⟩,⟨Z1140,Z4958,Z1140,Z1140⟩,⟨Z1905,Z5697,Z1905,Z1905⟩,⟨(R u112 Z2483 112),(R (R Z6850 u52 52) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3660,Z7751,(R Z348 u67 67)⟩,⟨(R u74 Z1347 74),Z5068,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2039 48),Z6010,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6999,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R u74 Z594 74),Z3866,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1532 32),Z5211,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2224,(R Z6324 u77 77),Z2224,Z2224⟩,⟨Z3032,Z7138,Z3032,Z3032⟩⟩,⟨⟨(R Z904 u17 17),Z4778,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5353,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2348,Z6620,Z2348,Z2348⟩,⟨Z3211,(R (R Z7385 u52 52) u116 116),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3317,(R Z7416 u77 77),(R u1 Z36 1)⟩,⟨(R u51 Z955 51),Z4900,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1762,Z5403,Z1762,Z1762⟩,⟨(R u112 Z2390 112),Z6703,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z258,Z3500,(R (R Z7556 u52 52) u116 116),Z258⟩,⟨(R u119 Z1194 119),Z4993,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1950,Z5760,Z1950,Z1950⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6887,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z391,Z3708,(R (R Z7785 u52 52) u116 116),Z391⟩,⟨(R u89 Z1400 89),Z5106,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6079 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7024 u52 52) u116 116),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z679,Z4032,Z679,Z679⟩,⟨(R u32 Z1578 32),Z5258,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2247 48),Z6394,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,(R Z7293 u77 77),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,(R Z7459 u77 77),(R u1 Z89 1)⟩,⟨Z1018,Z4926,Z1018,Z1018⟩,⟨Z1818,Z5508,Z1818,Z1818⟩,⟨(R u112 Z2431 112),Z6765,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z288,Z3533,Z7604,Z288⟩,⟨(R u96 Z1238 96),Z5019,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1971,Z5849,Z1971,Z1971⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6932 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3764,Z7816,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5145,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z6142,Z2164,Z2164⟩,⟨Z2983,(R Z7069 u77 77),Z2983,Z2983⟩⟩,⟨⟨Z739,Z4376,Z739,Z739⟩,⟨(R u32 Z1627 32),Z5275,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2285 112),Z6440,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,Z7323,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z158,Z3399,Z7493,Z158⟩,⟨Z1095,Z4942,Z1095,Z1095⟩,⟨Z1866,Z5611,Z1866,Z1866⟩,⟨(R u48 Z2471 48),Z6808,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z310,Z3633,Z7733,Z310⟩,⟨(R (R Z1328 u10 10) u25 25),Z5055,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2014,Z5954,Z2014,Z2014⟩,⟨Z2782,Z6956,Z2782,Z2782⟩⟩,⟨⟨Z548,Z3847,Z7848,Z548⟩,⟨(R u21 Z1486 21),Z5193,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2202,Z6290,Z2202,Z2202⟩,⟨Z3005,Z7099,Z3005,Z3005⟩⟩,⟨⟨Z777,Z4742,Z777,Z777⟩,⟨(R u96 Z1648 96),Z5308,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2327,Z6574,Z2327,Z2327⟩,⟨Z3182,Z7367,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z194,Z3449,Z7536,Z194⟩,⟨(R Z1144 u85 85),Z4968,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1918,Z5706,Z1918,Z1918⟩,⟨(R u113 Z2507 113),Z6855,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3666,(R (R Z7756 u52 52) u116 116),Z353⟩,⟨(R u74 Z1353 74),Z5072,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2047 48),Z6030,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7003 u52 52) u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R u74 Z605 74),Z3871,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1546 96),Z5216,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2228,(R Z6332 u77 77),Z2228,Z2228⟩,⟨Z3044,Z7143,Z3044,Z3044⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4785,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1723,Z5358,Z1723,Z1723⟩,⟨(R u48 Z2352 48),(R (R Z6629 u52 52) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3236 u55 55),Z7391,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3321,(R Z7422 u77 77),(R u1 Z42 1)⟩,⟨(R (R Z983 u67 67) u81 81),Z4906,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u51 Z1773 51),Z5417,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2404 48),Z6722,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z267,Z3510,Z7589,Z267⟩,⟨(R u32 Z1209 32),Z4997,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,Z5788,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R (R Z6895 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z403,Z3716,Z7790,Z403⟩,⟨Z1405,Z5122,Z1405,Z1405⟩,⟨Z2130,Z6092,Z2130,Z2130⟩,⟨Z2946,Z7036,Z2946,Z2946⟩⟩,⟨⟨(R Z693 u10 10),Z4092,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1582 32),Z5262,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2254 48),Z6413,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7301 u52 52) u77 77) u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3375,(R Z7469 u77 77),(R u1 Z99 1)⟩,⟨Z1029,Z4930,Z1029,Z1029⟩,⟨Z1831,Z5543,Z1831,Z1831⟩,⟨(R u112 Z2435 112),(R (R Z6773 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z294,Z3566,Z7610,Z294⟩,⟨(R u96 Z1247 96),Z5029,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1975,Z5862,Z1975,Z1975⟩,⟨Z2770,(R Z6939 u77 77),Z2770,Z2770⟩⟩,⟨⟨Z512,Z3816,(R (R Z7821 u52 52) u116 116),Z512⟩,⟨(R u96 Z1446 96),Z5152,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6160,Z2168,Z2168⟩,⟨Z2988,(R (R (R Z7076 u52 52) u77 77) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z743,Z4492,Z743,Z743⟩,⟨(R u32 Z1632 32),Z5280,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2295,Z6538,Z2295,Z2295⟩,⟨Z3153,Z7330,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z164,Z3427,Z7499,Z164⟩,⟨(R u21 Z1105 21),Z4946,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1870 u116 116),Z5653,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2475 112),Z6813,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z322,Z3641,Z7739,Z322⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5059,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u119 Z2019 119),Z5974,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2786,Z6962,Z2786,Z2786⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3854,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5197,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2208,(R Z6310 u77 77),Z2208,Z2208⟩,⟨(R u51 Z3016 51),Z7128,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4758,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5322,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2335,(R (R Z6580 u52 52) u116 116),Z2335,Z2335⟩,⟨Z3193,(R (R Z7371 u52 52) u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3455,(R (R Z7540 u52 52) u116 116),(R u1 Z201 1)⟩,⟨Z1148,Z4972,Z1148,Z1148⟩,⟨Z1923,Z5720,Z1923,Z1923⟩,⟨(R u113 Z2516 113),(R (R Z6863 u52 52) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z359,Z3675,Z7766,Z359⟩,⟨Z1377,Z5078,Z1377,Z1377⟩,⟨(R u112 Z2061 112),(R Z6044 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2866 u52 52),Z7008,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,⟨(R u96 Z1556 96),Z5224,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2232,(R Z6348 u77 77),Z2232,Z2232⟩,⟨(R Z3050 u115 115),(R (R Z7152 u52 52) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z925,Z4804,Z925,Z925⟩,⟨(R (R Z1737 u33 33) u50 50),Z5365,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6650,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3254 119),(R Z7398 u77 77),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u48 (R u32 Z3280 32) 48),(R (R (R Z7405 u52 52) u77 77) u116 116),(R u1 Z8 1)⟩,⟨(R Z934 u81 81),Z4839,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1754,Z5376,Z1754,Z1754⟩,⟨(R u112 Z2377 112),(R (R Z6666 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3488,(R (R Z7546 u52 52) u116 116),(R u1 Z212 1)⟩,⟨(R Z1173 u55 55),Z4978,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1930,Z5738,Z1930,Z1930⟩,⟨(R u113 Z2555 113),(R (R Z6869 u52 52) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z374,Z3688,Z7774,Z374⟩,⟨(R u89 Z1389 89),Z5093,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2071 112),Z6062,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2892 u116 116),Z7015,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z633,Z3880,Z633,Z633⟩,⟨(R u96 Z1561 96),Z5236,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2237,Z6371,Z2237,Z2237⟩,⟨Z3075,(R (R Z7160 u52 52) u116 116),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R Z7451 u77 77),(R u65 Z65 65)⟩,⟨Z989,Z4913,Z989,Z989⟩,⟨(R u51 Z1785 51),Z5464,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2409 48),Z6734,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z276,Z3521,Z7596,Z276⟩,⟨(R u32 Z1218 32),Z5004,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1960,Z5813,Z1960,Z1960⟩,⟨Z2748,Z6919,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z499 74),Z3757,Z7801,(R u74 Z499 74)⟩,⟨(R u32 Z1419 32),Z5138,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,(R Z6112 u77 77),Z2136,Z2136⟩,⟨(R (R Z2967 u50 50) u57 57),Z7061,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4212,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1603 96),Z5267,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2269 112),Z6422,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3134,Z7311,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3388,(R (R (R Z7476 u52 52) u77 77) u116 116),(R u1 Z104 1)⟩,⟨(R Z1040 u116 116),Z4935,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1846,Z5572,Z1846,Z1846⟩,⟨(R u48 Z2458 48),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z299,Z3615,Z7617,Z299⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5035,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z1999,Z5872,Z1999,Z1999⟩,⟨Z2775,Z6946,Z2775,Z2775⟩⟩,⟨⟨Z531,Z3828,(R (R Z7834 u52 52) u116 116),Z531⟩,⟨(R u96 Z1457 96),Z5178,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2177 74),Z6258,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2994,Z7086,Z2994,Z2994⟩⟩,⟨⟨Z767,Z4620,Z767,Z767⟩,⟨(R u32 Z1640 32),Z5290,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2311,Z6560,Z2311,Z2311⟩,⟨Z3163,(R (R Z7356 u52 52) u116 116),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z186,Z3436,(R (R Z7525 u52 52) u116 116),Z186⟩,⟨Z1137,Z4952,Z1137,Z1137⟩,⟨(R (R Z1897 u33 33) u53 53),Z5679,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6847,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z341,Z3654,Z7747,Z341⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5065,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2032 48),Z6004,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2828 119),Z6993,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z590,Z3862,Z590,Z590⟩,⟨(R u32 Z1523 32),Z5203,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2218,(R Z6320 u77 77),Z2218,Z2218⟩,⟨Z3026,Z7135,Z3026,Z3026⟩⟩,⟨⟨Z883,Z4773,Z883,Z883⟩,⟨(R u96 Z1657 96),Z5342,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2345 u77 77),(R (R Z6606 u52 52) u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3207,Z7381,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u112 (R u96 Z3306 96) 112),(R Z7413 u77 77),(R u65 Z30 65)⟩,⟨(R u51 Z943 51),Z4859,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1759,Z5389,Z1759,Z1759⟩,⟨(R u112 Z2387 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3495,(R (R Z7552 u52 52) u116 116),(R u65 Z233 65)⟩,⟨Z1191,Z4985,Z1191,Z1191⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨(R Z2574 u116 116),Z6882,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z379,Z3703,Z7781,Z379⟩,⟨(R u89 Z1397 89),Z5101,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7020,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z643 u9 9),Z3885,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1575 32),Z5248,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2241,(R (R Z6380 u52 52) u116 116),Z2241,Z2241⟩,⟨(R Z3103 u116 116),Z7166,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3333,(R (R (R Z7455 u52 52) u77 77) u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1015 u52 52),Z4923,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5494,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),Z6741,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z283,Z3528,Z7600,Z283⟩,⟨(R u96 Z1232 96),Z5015,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1968,Z5834,Z1968,Z1968⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6926 u52 52) u116 116),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z505 74),Z3761,(R (R Z7807 u52 52) u116 116),(R u74 Z505 74)⟩,⟨(R u32 Z1426 32),Z5142,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u10 10),Z6130,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2976,Z7066,Z2976,Z2976⟩⟩,⟨⟨Z736,Z4268,Z736,Z736⟩,⟨(R u96 Z1607 96),Z5271,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2279 112),(R (R Z6428 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3143,Z7318,Z3143,Z3143⟩⟩⟩,⟨⟨⟨Z152,Z3394,(R Z7488 u77 77),Z152⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4939,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1857,Z5597,Z1857,Z1857⟩,⟨(R u48 Z2465 48),Z6799,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z306,Z3619,(R (R Z7622 u52 52) u116 116),Z306⟩,⟨Z1307,Z5045,Z1307,Z1307⟩,⟨(R u119 Z2009 119),Z5902,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2779,Z6952,Z2779,Z2779⟩⟩,⟨⟨(R Z538 u9 9),Z3832,(R (R Z7841 u52 52) u116 116),(R Z538 u9 9)⟩,⟨Z1476,Z5186,Z1476,Z1476⟩,⟨Z2189,Z6274,Z2189,Z2189⟩,⟨Z2998,Z7093,Z2998,Z2998⟩⟩,⟨⟨(R Z773 u77 77),Z4720,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1645 96),Z5304,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2315,Z6569,Z2315,Z2315⟩,⟨Z3179,Z7363,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3445,Z7532,(R Z190 u67 67)⟩,⟨Z1141,Z4960,Z1141,Z1141⟩,⟨Z1906,Z5699,Z1906,Z1906⟩,⟨(R u112 Z2484 112),Z6851,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3661,Z7752,(R Z349 u67 67)⟩,⟨Z1348,Z5069,Z1348,Z1348⟩,⟨(R u48 Z2041 48),Z6020,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7000,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R u74 Z595 74),Z3868,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1533 32),Z5212,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2225,(R (R (R Z6325 u52 52) u77 77) u116 116),Z2225,Z2225⟩,⟨Z3035,(R (R Z7139 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4779,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5355,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2349 48),Z6622,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3233 u55 55),(R (R Z7386 u52 52) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3318,(R (R (R Z7417 u52 52) u77 77) u116 116),(R u1 Z38 1)⟩,⟨(R u51 Z956 51),Z4903,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1763,Z5405,Z1763,Z1763⟩,⟨Z2401,(R Z6716 u77 77),Z2401,Z2401⟩⟩,⟨⟨Z261,Z3503,Z7559,Z261⟩,⟨(R Z1195 u85 85),Z4994,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1951,Z5771,Z1951,Z1951⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z6892,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z392,Z3710,(R (R Z7786 u52 52) u116 116),Z392⟩,⟨(R u89 Z1401 89),Z5107,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6080 u52 52) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R (R Z7025 u52 52) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z680,Z4056,Z680,Z680⟩,⟨(R u32 Z1579 32),Z5259,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2248 48),Z6398,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,(R Z7294 u77 77),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3341,(R Z7460 u77 77),(R u1 Z90 1)⟩,⟨Z1021,Z4927,Z1021,Z1021⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨(R u112 Z2432 112),Z6766,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z289,Z3536,Z7605,Z289⟩,⟨(R u96 Z1242 96),Z5020,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1972,Z5852,Z1972,Z1972⟩,⟨Z2763,(R Z6933 u77 77),Z2763,Z2763⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3787,Z7817,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5146,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2165,(R (R Z6146 u52 52) u116 116),Z2165,Z2165⟩,⟨Z2984,(R Z7072 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z740,Z4384,Z740,Z740⟩,⟨(R u32 Z1628 32),Z5277,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2286 112),Z6442,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3150,Z7325,Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z159,Z3422,Z7494,Z159⟩,⟨(R u21 Z1096 21),Z4943,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1867 u116 116),Z5624,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2472 112),Z6809,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z317,Z3635,Z7734,Z317⟩,⟨(R (R Z1330 u10 10) u25 25),Z5056,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u119 Z2015 119),Z5956,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2783,Z6957,Z2783,Z2783⟩⟩,⟨⟨Z557,Z3848,Z7852,Z557⟩,⟨(R Z1489 u25 25),Z5194,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2203,(R Z6294 u77 77),Z2203,Z2203⟩,⟨Z3006,Z7100,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4751,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5309,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2329,(R (R Z6577 u52 52) u116 116),Z2329,Z2329⟩,⟨Z3184,Z7368,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3451,Z7537,(R u1 Z195 1)⟩,⟨(R Z1145 u85 85),Z4969,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1919,Z5707,Z1919,Z1919⟩,⟨(R u113 Z2508 113),Z6856,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z354,Z3668,(R (R Z7757 u52 52) u116 116),Z354⟩,⟨Z1360,Z5073,Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z6038,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z7004,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z606 74),Z3872,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1547 96),Z5217,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2229,(R Z6340 u77 77),Z2229,Z2229⟩,⟨(R Z3046 u115 115),(R (R Z7146 u52 52) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z920,Z4789,Z920,Z920⟩,⟨(R (R Z1733 u33 33) u50 50),Z5360,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2359 48),(R (R Z6630 u52 52) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u119 Z3248 119),Z7395,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3322,(R Z7444 u77 77),(R u1 Z45 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z4907,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u51 Z1775 51),Z5422,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2405 48),Z6724,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z268,Z3512,Z7590,Z268⟩,⟨(R u32 Z1210 32),Z4999,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1956,Z5801,Z1956,Z1956⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6896,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z404,Z3719,Z7794,Z404⟩,⟨Z1406,Z5127,Z1406,Z1406⟩,⟨(R Z2131 u73 73),Z6094,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2958,(R Z7053 u77 77),Z2958,Z2958⟩⟩,⟨⟨(R Z694 u10 10),Z4100,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1599 96),Z5263,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7304 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R Z7471 u77 77),(R u1 Z100 1)⟩,⟨Z1036,Z4931,Z1036,Z1036⟩,⟨(R Z1839 u52 52),Z5544,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2436 112),Z6777,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z295,Z3572,Z7611,Z295⟩,⟨(R u89 Z1281 89),Z5030,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z1976,Z5865,Z1976,Z1976⟩,⟨Z2771,(R (R (R Z6940 u52 52) u77 77) u116 116),Z2771,Z2771⟩⟩,⟨⟨Z517,Z3817,(R (R Z7822 u52 52) u116 116),Z517⟩,⟨(R u96 Z1450 96),Z5160,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2169 74),Z6162,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2989,(R Z7079 u77 77),Z2989,Z2989⟩⟩,⟨⟨Z744,Z4496,Z744,Z744⟩,⟨(R u32 Z1633 32),Z5282,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2302,(R (R Z6546 u52 52) u116 116),Z2302,Z2302⟩,⟨Z3155,Z7331,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z179,Z3430,Z7500,Z179⟩,⟨Z1114,Z4947,Z1114,Z1114⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z6839,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z323,Z3642,Z7740,Z323⟩,⟨(R u89 Z1337 89),Z5060,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u119 Z2020 119),Z5978,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2821 119),(R (R Z6965 u52 52) u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z563 u67 67),Z3855,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1519,Z5198,Z1519,Z1519⟩,⟨Z2209,(R Z6312 u77 77),Z2209,Z2209⟩,⟨(R u51 Z3017 51),Z7129,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4760,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5327,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2338,Z6582,Z2338,Z2338⟩,⟨Z3201,Z7375,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3456,Z7541,(R u1 Z205 1)⟩,⟨(R u21 Z1151 21),Z4973,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R u113 Z2518 113),Z6864,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z360,Z3677,Z7768,Z360⟩,⟨Z1379,Z5083,Z1379,Z1379⟩,⟨(R u112 Z2064 112),Z6046,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2869 119),Z7009,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z626,Z3876,Z626,Z626⟩,⟨(R u96 Z1557 96),Z5225,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2233,Z6350,Z2233,Z2233⟩,⟨(R Z3051 u115 115),Z7153,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z927,Z4805,Z927,Z927⟩,⟨Z1749,Z5368,Z1749,Z1749⟩,⟨(R u48 Z2363 48),Z6652,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3255 119),(R Z7401 u77 77),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u48 (R u32 Z3283 32) 48),(R Z7406 u77 77),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z936,Z4848,Z936,Z936⟩,⟨Z1755,Z5377,Z1755,Z1755⟩,⟨(R u112 Z2378 112),(R (R Z6667 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3489,Z7547,(R u21 (R u1 Z213 1) 21)⟩,⟨Z1180,Z4979,Z1180,Z1180⟩,⟨Z1931,Z5743,Z1931,Z1931⟩,⟨(R u113 Z2556 113),(R (R Z6871 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z375,Z3697,Z7775,Z375⟩,⟨(R u89 Z1390 89),Z5096,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2073 112),Z6063,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2921 113),(R (R Z7016 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z634,Z3881,Z634,Z634⟩,⟨Z1572,Z5237,Z1572,Z1572⟩,⟨Z2238,Z6372,Z2238,Z2238⟩,⟨(R Z3077 u52 52),(R (R Z7161 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3327,(R Z7452 u77 77),(R u74 (R u65 Z66 65) 74)⟩,⟨Z992,Z4916,Z992,Z992⟩,⟨(R Z1787 u33 33),Z5479,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2410 48),Z6735,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z277,Z3522,Z7597,Z277⟩,⟨(R u32 Z1219 32),Z5006,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1963,Z5814,Z1963,Z1963⟩,⟨Z2749,Z6922,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z500 74),Z3758,(R (R Z7803 u52 52) u116 116),(R u74 Z500 74)⟩,⟨(R u32 Z1420 32),Z5139,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z6114,Z2144,Z2144⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7062 u52 52) u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z721 u77 77),Z4216,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1604 96),Z5268,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2273 112),(R (R Z6425 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3135,Z7312,Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z141,Z3390,(R (R (R Z7477 u52 52) u77 77) u116 116),Z141⟩,⟨(R Z1041 u116 116),Z4936,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1848,Z5583,Z1848,Z1848⟩,⟨(R u48 Z2461 48),(R Z6791 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z300,Z3616,(R (R Z7618 u52 52) u116 116),Z300⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5036,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R Z2002 u55 55),Z5879,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2776,Z6949,Z2776,Z2776⟩⟩,⟨⟨(R Z533 u9 9),Z3829,(R (R Z7835 u52 52) u116 116),(R Z533 u9 9)⟩,⟨(R u96 Z1458 96),Z5183,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2180 74),Z6262,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2995,Z7088,Z2995,Z2995⟩⟩,⟨⟨Z769,Z4632,Z769,Z769⟩,⟨(R u32 Z1642 32),Z5293,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2312,Z6562,Z2312,Z2312⟩,⟨Z3165,Z7360,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z187,Z3437,Z7529,Z187⟩,⟨Z1138,Z4956,Z1138,Z1138⟩,⟨Z1899,Z5686,Z1899,Z1899⟩,⟨(R u112 Z2481 112),Z6848,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z342,Z3656,(R (R Z7748 u52 52) u116 116),Z342⟩,⟨(R u89 Z1342 89),Z5066,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2035 48),(R (R Z6006 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2829 119),Z6994,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3863,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1530 32),Z5205,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2219,(R Z6322 u77 77),Z2219,Z2219⟩,⟨Z3029,Z7136,Z3029,Z3029⟩⟩,⟨⟨Z894,Z4774,Z894,Z894⟩,⟨(R u96 Z1658 96),Z5344,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2346 u77 77),(R (R Z6608 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3208,Z7382,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R u112 (R u96 Z3309 96) 112),(R Z7414 u77 77),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u51 Z946 51),Z4868,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1760,Z5394,Z1760,Z1760⟩,⟨(R u112 Z2388 112),Z6680,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3496,(R (R Z7554 u52 52) u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨(R u119 Z1192 119),Z4991,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1946,Z5749,Z1946,Z1946⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6883,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z380,Z3704,(R (R Z7782 u52 52) u116 116),Z380⟩,⟨(R u89 Z1398 89),Z5104,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2084,Z6076,Z2084,Z2084⟩,⟨(R u113 Z2930 113),Z7021,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z644 u9 9),Z3886,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1576 32),Z5253,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2242,Z6384,Z2242,Z2242⟩,⟨(R Z3104 u116 116),Z7170,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3335,(R Z7456 u77 77),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1016,Z4924,Z1016,Z1016⟩,⟨(R (R Z1815 u67 67) u115 115),Z5505,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z286,Z3530,Z7602,Z286⟩,⟨(R u96 Z1235 96),Z5016,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1969,Z5835,Z1969,Z1969⟩,⟨(R (R Z2756 u50 50) u53 53),Z6930,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3762,Z7810,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5143,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2161 u10 10),Z6134,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2978,Z7067,Z2978,Z2978⟩⟩,⟨⟨Z737,Z4276,Z737,Z737⟩,⟨(R u96 Z1608 96),Z5272,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2280 112),Z6430,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,Z7319,Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z153,Z3395,Z7491,Z153⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4940,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1859,Z5603,Z1859,Z1859⟩,⟨(R u48 Z2466 48),(R (R Z6800 u52 52) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z308,Z3620,Z7625,Z308⟩,⟨Z1322,Z5046,Z1322,Z1322⟩,⟨Z2010,(R (R Z5930 u52 52) u116 116),Z2010,Z2010⟩,⟨Z2780,(R (R Z6953 u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨Z544,Z3842,(R (R Z7842 u52 52) u116 116),Z544⟩,⟨(R u21 Z1480 21),Z5189,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2193,Z6276,Z2193,Z2193⟩,⟨Z2999,Z7097,Z2999,Z2999⟩⟩,⟨⟨(R Z774 u77 77),Z4732,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1646 96),Z5305,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2316,Z6570,Z2316,Z2316⟩,⟨Z3180,(R (R Z7364 u52 52) u116 116),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3446,(R (R Z7533 u52 52) u116 116),(R Z191 u67 67)⟩,⟨(R Z1142 u85 85),Z4966,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1911,Z5701,Z1911,Z1911⟩,⟨(R u112 Z2485 112),Z6853,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3663,Z7753,(R Z351 u67 67)⟩,⟨(R u74 Z1350 74),Z5070,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2044 48),Z6022,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7001,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z599,Z3869,Z599,Z599⟩,⟨(R u32 Z1534 32),Z5213,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2226,(R (R (R Z6326 u52 52) u77 77) u116 116),Z2226,Z2226⟩,⟨Z3037,Z7140,Z3037,Z3037⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4782,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5356,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2350 48),Z6626,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3234,(R (R Z7387 u52 52) u116 116),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3319,(R Z7418 u77 77),(R u1 Z39 1)⟩,⟨(R Z957 u17 17),Z4904,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1765,Z5410,Z1765,Z1765⟩,⟨(R u48 Z2402 48),Z6718,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z262,Z3505,Z7566,Z262⟩,⟨(R u32 Z1203 32),Z4995,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1953,Z5776,Z1953,Z1953⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6893,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z395,Z3712,Z7788,Z395⟩,⟨(R u89 Z1402 89),Z5110,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6084,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7026 u52 52) u116 116),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z681,Z4060,Z681,Z681⟩,⟨(R u32 Z1580 32),Z5260,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2249 48),Z6400,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R Z7297 u77 77),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R (R (R Z7462 u52 52) u77 77) u116 116),(R u1 Z91 1)⟩,⟨Z1023,Z4928,Z1023,Z1023⟩,⟨Z1820,Z5537,Z1820,Z1820⟩,⟨(R u112 Z2433 112),Z6769,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z292,Z3543,(R (R Z7606 u52 52) u116 116),Z292⟩,⟨(R u96 Z1244 96),Z5021,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1973,Z5859,Z1973,Z1973⟩,⟨Z2764,(R Z6936 u77 77),Z2764,Z2764⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3810,(R (R Z7818 u52 52) u116 116),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5147,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2166 74),(R (R Z6148 u52 52) u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2985,(R Z7073 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z741,Z4400,Z741,Z741⟩,⟨(R u32 Z1629 32),Z5278,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2287 112),Z6446,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3151,(R (R Z7326 u52 52) u116 116),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z160,Z3424,(R (R Z7495 u52 52) u116 116),Z160⟩,⟨(R u21 Z1101 21),Z4944,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1868 u116 116),Z5649,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2473 112),Z6811,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z320,Z3637,(R (R Z7735 u52 52) u116 116),Z320⟩,⟨(R Z1333 u10 10),Z5057,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨Z2784,Z6958,Z2784,Z2784⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3849,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u89 Z1499 89),Z5195,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2204,(R Z6296 u77 77),Z2204,Z2204⟩,⟨(R u51 Z3007 51),(R (R Z7101 u52 52) u116 116),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4754,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5312,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2332,(R (R Z6578 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3189,Z7369,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3452,Z7538,(R u1 Z199 1)⟩,⟨(R Z1146 u85 85),Z4970,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1920,Z5711,Z1920,Z1920⟩,⟨(R u113 Z2509 113),(R (R Z6857 u52 52) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z356,Z3670,(R (R Z7758 u52 52) u116 116),Z356⟩,⟨Z1368,Z5074,Z1368,Z1368⟩,⟨(R u48 Z2050 48),Z6040,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2864 u55 55),Z7006,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z616,Z3873,Z616,Z616⟩,⟨(R u96 Z1548 96),Z5219,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2230,(R Z6342 u77 77),Z2230,Z2230⟩,⟨(R Z3047 u115 115),Z7147,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z922,Z4799,Z922,Z922⟩,⟨(R (R Z1735 u33 33) u50 50),Z5362,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u119 Z3251 119),Z7396,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3323,(R Z7445 u77 77),(R u65 Z62 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4910,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u51 Z1782 51),Z5453,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2406 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z270,Z3515,(R (R Z7591 u52 52) u116 116),Z270⟩,⟨(R u32 Z1212 32),Z5000,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6899,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z405,Z3724,Z7795,Z405⟩,⟨Z1411,Z5128,Z1411,Z1411⟩,⟨(R Z2133 u73 73),Z6098,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2959,Z7055,Z2959,Z2959⟩⟩,⟨⟨Z695,Z4124,Z695,Z695⟩,⟨(R u96 Z1600 96),Z5264,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2259 48),Z6415,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7305 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3380,(R Z7472 u77 77),(R u1 Z101 1)⟩,⟨(R Z1037 u116 116),Z4932,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1843 u52 52),Z5545,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2437 112),(R Z6780 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z296,Z3589,(R (R Z7612 u52 52) u116 116),Z296⟩,⟨(R u89 Z1284 89),Z5031,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z1977,Z5868,Z1977,Z1977⟩,⟨Z2772,(R Z6941 u77 77),Z2772,Z2772⟩⟩,⟨⟨Z518,Z3823,Z7825,Z518⟩,⟨(R u96 Z1451 96),Z5164,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z6166,Z2170,Z2170⟩,⟨Z2990,(R Z7080 u77 77),Z2990,Z2990⟩⟩,⟨⟨Z747,Z4512,Z747,Z747⟩,⟨(R u32 Z1635 32),Z5283,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2305,(R (R Z6548 u52 52) u116 116),Z2305,Z2305⟩,⟨Z3156,Z7353,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z182,Z3432,Z7522,Z182⟩,⟨Z1121,Z4949,Z1121,Z1121⟩,⟨Z1873,Z5665,Z1873,Z1873⟩,⟨(R u112 Z2477 112),Z6841,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z326,Z3644,Z7741,Z326⟩,⟨(R u89 Z1338 89),Z5062,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u119 Z2022 119),Z5990,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2822 119),Z6966,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3859,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1520 32),Z5199,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2210,(R Z6314 u77 77),Z2210,Z2210⟩,⟨Z3018,Z7130,Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4763,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5330,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2342,Z6594,Z2342,Z2342⟩,⟨Z3202,Z7376,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3460,Z7543,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1159 21),Z4974,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1925,Z5724,Z1925,Z1925⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6866,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z365,Z3679,Z7769,Z365⟩,⟨Z1380,Z5088,Z1380,Z1380⟩,⟨(R u112 Z2065 112),Z6047,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2870 119),(R (R Z7010 u52 52) u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z627,Z3877,Z627,Z627⟩,⟨(R u96 Z1558 96),Z5229,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2234,Z6362,Z2234,Z2234⟩,⟨Z3055,Z7156,Z3055,Z3055⟩⟩,⟨⟨(R Z930 u81 81),Z4811,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1750,Z5373,Z1750,Z1750⟩,⟨(R u48 Z2364 48),(R (R Z6656 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3260,(R Z7402 u77 77),Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40053 ok40053)
