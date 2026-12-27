import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s40713 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490121) (lf 8707773007988211138574) (lf 90117)) (node (lf 7315365933) (lf 7527055300772736909352) (lf 9076870056433054236754) (lf 7315365933)) (node (lf 1044953874296258696) (lf 9150548947436481200212) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1810641) (lf 1157560358258262098) (lf 1810641) (lf 1810641))) (node (node (lf 207182076607324170) (lf 6346382602065745772560) (lf 9076689879462610255894) (lf 207182076607324170)) (node (lf 1482805) (lf 9297996777246626889772) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 1157533965281181708) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 130851011411976) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47832447000599) (lf 9372080975723843518480) (lf 135254024044626) (lf 47832447000599)) (node (lf 16711622839) (lf 9298059832039456702516) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 1157555956185153558) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440295481) (lf 9224047653772882788364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319057) (lf 6862963500321660567580) (lf 9002956955159259398182) (lf 1319057)) (node (lf 516145) (lf 8855401027962940342330) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 801731996492808225) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105599) (lf 6051207674188580175886) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92919001391241) (lf 3408225) (lf 8781713106670514438158) (lf 92919001391241)) (node (lf 4228243495) (lf 7896107275837910876200) (lf 4228243495) (lf 4228243495)) (node (lf 981897982156300426) (lf 9298239996915272777818) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1908841) (lf 1157560360539963508) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354318991) (lf 7379409277394614468624) (lf 97867541135396) (lf 927837191354318991)) (node (lf 12685058213) (lf 9298113870836938735660) (lf 12685058213) (lf 12685058213)) (node (lf 5436448841) (lf 10805690382) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107241) (lf 8781397851398063046664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 819742003801809042) (lf 6346391613663047041048) (lf 7305658340891777351716) (lf 819742003801809042)) (node (lf 104466222637234) (lf 9372080995515052818484) (lf 104466222637234) (lf 104466222637234)) (node (lf 122609976631495) (lf 17248600134) (lf 122609976631495) (lf 122609976631495)) (node (lf 68177976049722) (lf 7748371178268217606156) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3087335463) (lf 9372080982320913285148) (lf 7748542335944778924082) (lf 3087335463)) (node (lf 1515697) (lf 8855365006862502707272) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 1157560355305472038) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 111060204470286) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 129752439291926) (lf 9597722763)) (node (lf 3288719405) (lf 9150548923247225389096) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1157502079175065608) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 78074452492296) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 9297933711458680799248) (lf 130853024677926) (lf 97316511015049)) (node (lf 101717107957927) (lf 8043618181331607306286) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855378520966094717072) (lf 1157536164438687758) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 65978550091828) (lf 9002920909869565952008) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 1286173) (lf 6862972505321892069400) (lf 8707773020082839044132) (lf 1286173)) (node (lf 8389107741) (lf 9371900852629469298742) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 16375513121) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 8781451896792614846476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89462576903014139050622984) (lf 7822230222052832739358) (lf 9003083062545895768114) (lf 89462576903014139050622984)) (node (lf 47834058006599) (lf 9298239987019668127816) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 909835981346619425) (lf 8523604059) (lf 8523604059)) (node (lf 3457321) (lf 9002749776382260445198) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95118293049483) (lf 3506559) (lf 7748380190965030502422) (lf 95118293049483)) (node (lf 16174686381) (lf 9371729710346070769708) (lf 16174686381) (lf 16174686381)) (node (lf 43435743043599) (lf 1157560353292206088) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 7453160220494521352200) (lf 16980484269) (lf 16980484269))) (node (node (lf 14295441555) (lf 8043618164838932889616) (lf 129755660517446) (lf 14295441555)) (node (lf 9076653869361651925142) (lf 9298113871936450363438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385299) (lf 1125988427059118094) (lf 5973385299) (lf 5973385299)) (node (lf 65978684325942) (lf 7305550241306580729868) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 10551960982613844549654) (lf 9372026936926361485336) (lf 7305712385186817523750) (lf 10551960982613844549654)) (node (lf 4228309039) (lf 9298059835337991585850) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 945846087204503585) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 8560235083095773691916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8560118009301034123428) (lf 8043681222930297585694) (lf 9224444002425929318470) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 9298239989218691383372) (lf 57729259986953) (lf 57729259986953)) (node (lf 14966972575) (lf 1157555959674814538) (lf 14966972575) (lf 14966972575)) (node (lf 3506487) (lf 8560090969007209201678) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 872488965) (lf 3440975) (lf 9224281842053018107918) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 9297942731852075089960) (lf 9224435013918372233320) (lf 90673421238059478307602444)) (node (lf 50033081294923) (lf 9298239993616737894484) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 1157559260223012968) (lf 2105561) (lf 2105561))) (node (node (lf 96216999387275) (lf 7526974222785304559632) (lf 9076707893861119770646) (lf 96216999387275)) (node (lf 64325255864357) (lf 8855337969871575646252) (lf 64325255864357) (lf 64325255864357)) (node (lf 131405532684431) (lf 1157540562351046668) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788145326) (lf 6125057697579801018376) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 387339256781275159) (lf 6420169582758764707864) (lf 134155988795496) (lf 387339256781275159)) (node (lf 12416524441) (lf 9298077846437966217268) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 11006148641) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 108861046964236) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 28590255439909) (lf 6862972507520915324956) (lf 9003056034351061729318) (lf 28590255439909)) (node (lf 466977) (lf 9150566947541339553850) (lf 466977) (lf 466977)) (node (lf 999920078253867210) (lf 1157533967026012198) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3416479) (lf 7453160223793056235534) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92369178460297) (lf 3514795) (lf 9003083042754686468110) (lf 92369178460297)) (node (lf 61026049777679) (lf 9371846801737359360040) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 5534653800828964536328) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898509) (lf 8043492064049366286352) (lf 127554355527716) (lf 44531361898509)) (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 738668412871671822) (lf 5436416017) (lf 5436416017)) (node (lf 132507057660081) (lf 7453286321284087955464) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870386419851410) (lf 7526983234382605828120) (lf 7305712384087305895972) (lf 963870386419851410)) (node (lf 137451571470514) (lf 9297996782744185028662) (lf 137451571470514) (lf 137451571470514)) (node (lf 118211661586583) (lf 14093533217) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 7305658327697637818380) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11678318759) (lf 7379472335485979164702) (lf 9002920932959310135346) (lf 11678318759)) (node (lf 2105521) (lf 7896161336625625464904) (lf 2105521) (lf 2105521)) (node (lf 14832853197) (lf 1157540564901183538) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 130851414065166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155085) (lf 3375485) (lf 137449020801046) (lf 1155085)) (node (lf 3288703017) (lf 9150666016837537234984) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323533) (lf 738678858701897736) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 7305550239107557474312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6493974569610265067656) (lf 6862999522521609830416) (lf 108863597101106) (lf 6493974569610265067656)) (node (lf 135802102669479) (lf 9371783754641110941742) (lf 135802102669479) (lf 135802102669479)) (node (lf 5772050515) (lf 1044913187533422606) (lf 5772050515) (lf 5772050515)) (node (lf 16980549845) (lf 8781596009781667708936) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164998020239958028) (lf 8043564126041450856472) (lf 8707809048879858073636) (lf 10478164998020239958028)) (node (lf 16980091067) (lf 9371927874227233570870) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 17248993398) (lf 5973385289) (lf 5973385289)) (node (lf 139105067180253) (lf 7453376395475658784780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101716168335525) (lf 7527091324072197799966) (lf 8707773038774536716358) (lf 101716168335525)) (node (lf 5771952199) (lf 9372081006510169096264) (lf 5771952199) (lf 5771952199)) (node (lf 6376054815) (lf 1157552660871446598) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 7305658328797149446158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112710479126669) (lf 6198790635077291409424) (lf 9076545764274534137878) (lf 112710479126669)) (node (lf 1466419) (lf 7822230229749414133804) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 1157507577001721868) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8781325793804024987656) (lf 1957999) (lf 1957999))) (node (node (lf 12147990681) (lf 9371783738148436525072) (lf 137452242026566) (lf 12147990681)) (node (lf 3825655861) (lf 9150666020136072118318) (lf 3825655861) (lf 3825655861)) (node (lf 7852499029) (lf 738672804677034006) (lf 7852499029) (lf 7852499029)) (node (lf 136905775308983) (lf 9002650696090946486284) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 999887088878010510) (lf 6420178592157042720796) (lf 7748524314949199642662) (lf 999887088878010510)) (node (lf 8523341855) (lf 9298077849736501100602) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 1044925284308811812) (lf 1794139) (lf 1794139)) (node (lf 140204578889951) (lf 9076743917160580661260) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3154485259) (lf 7896161313535881281566) (lf 9076743951245441122378) (lf 3154485259)) (node (lf 7047028745) (lf 9372081008709192351820) (lf 7047028745) (lf 7047028745)) (node (lf 761937) (lf 1107996567665557578) (lf 761937) (lf 761937)) (node (lf 3506491) (lf 9076599803072016171022) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 106501) (lf 3391829) (lf 9002956941965119864846) (lf 106501)) (node (lf 130303739076749) (lf 9371756729744811786280) (lf 9224480053213180903534) (lf 130303739076749)) (node (lf 42886054371338) (lf 9372081013107238862932) (lf 42886054371338) (lf 42886054371338)) (node (lf 9445732885817342951584) (lf 1157559260491448428) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198713999) (lf 8043483056850111528976) (lf 9076743922658138800150) (lf 113811198713999)) (node (lf 12416622771) (lf 8855355984270085161004) (lf 12416622771) (lf 12416622771)) (node (lf 8781650092566125297806) (lf 1157555955514064908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 8560027915313891016712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118207768879251) (lf 7526974227183351070744) (lf 135255768875116) (lf 118207768879251)) (node (lf 4094124083) (lf 9150512901047276126260) (lf 4094124083) (lf 4094124083)) (node (lf 65427317907479) (lf 11140382753) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302006923448) (lf 129751768203276) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517413531813) (lf 9297996768450533867548) (lf 7453376416366379712562) (lf 99517413531813)) (node (lf 1564857) (lf 9298239979323086733370) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 1044926379994693665) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 8781325797102559870990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 3441009) (lf 9224470993237368012814) (lf 900812294652559497)) (node (lf 105015105872015) (lf 9371864816135868874792) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315497035) (lf 9372081032898448162936) (lf 7315497035) (lf 7315497035)) (node (lf 65977744687144) (lf 7305541231908302716936) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 44533509398537) (lf 6641602564839673528336) (lf 135250937036836) (lf 44533509398537)) (node (lf 30239992635415) (lf 9298239971626505338924) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948559) (lf 801718802353233934) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 8781451894593591590920) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330573028833030774792) (lf 9150296712871999160344) (lf 8707664933691781955620) (lf 10330573028833030774792)) (node (lf 4094124077) (lf 9150503894947532996662) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 15570108449) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555311210682) (lf 8707610877302113878028) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 31338833174565) (lf 9150359766565317345310) (lf 8781596032871411892274) (lf 31338833174565)) (node (lf 5167980549) (lf 8855401035659521736776) (lf 5167980549) (lf 5167980549)) (node (lf 16980353237) (lf 1062947375842476065) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 6125057700878335901710) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 7748371183765775745046) (lf 42333143965709)) (node (lf 7583703081) (lf 9372062974519473537064) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 891801246032773128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68177238007852) (lf 8707502788712033533960) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 1237139) (lf 9297969740255699828752) (lf 129754318340146) (lf 1237139)) (node (lf 100617327796375) (lf 9371846805035894243374) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211795902611) (lf 1062927586042937358) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982617780) (lf 8781713103371979554824) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14832607389) (lf 8043618169236979400728) (lf 8707908128071660404772) (lf 14832607389)) (node (lf 12684992669) (lf 9298276005921082507318) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 801730896981164065) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513899808129212) (lf 8781541968785162420236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104984289447) (lf 9371765731446508404766) (lf 8707809067571555745862) (lf 128104984289447)) (node (lf 13826064583) (lf 9150539935839179931724) (lf 13826064583) (lf 13826064583)) (node (lf 14967070935) (lf 1157559257941311558) (lf 14967070935) (lf 14967070935)) (node (lf 3522863) (lf 8707610878401625505806) (lf 3522863) (lf 3522863)))) (node (node (node (lf 918820095555379338) (lf 6862873421732043227152) (lf 8707664925995200561174) (lf 918820095555379338)) (node (lf 3892756531) (lf 7600878308063751618604) (lf 3892756531) (lf 3892756531)) (node (lf 114912858300615) (lf 738667307118895116) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438094895) (lf 90169080578056) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 98966516727954) (lf 9150539902853831098384) (lf 130855440597066) (lf 98966516727954)) (node (lf 3825639465) (lf 9372062977818008420398) (lf 3825639465) (lf 3825639465)) (node (lf 14832804051) (lf 1157533965952270358) (lf 14832804051) (lf 14832804051)) (node (lf 136356019486902) (lf 6567716507153875517452) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1318945) (lf 7895918118056491204636) (lf 9002902911963730853926) (lf 1318945)) (node (lf 17114325179) (lf 9150512904345811009594) (lf 17114325179) (lf 17114325179)) (node (lf 67626341195859) (lf 1071946878649925665) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445881521099733975230) (lf 9224416948942327840780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3087368202) (lf 9298239963929923944478) (lf 8781713139655863271498) (lf 3087368202)) (node (lf 128107668906183) (lf 9298140911126400680014) (lf 128107668906183) (lf 128107668906183)) (node (lf 663585) (lf 1044950573076250706) (lf 663585) (lf 663585)) (node (lf 3440961) (lf 8560181040999756775438) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 40133852274697) (lf 3359067) (lf 8781695092272004923406) (lf 40133852274697)) (node (lf 1062952877965025420) (lf 9297996775047603634216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 113813212455051) (lf 9298239994716249522262) (lf 113813212455051) (lf 113813212455051)) (node (lf 2007277) (lf 1157559260625666158) (lf 2007277) (lf 2007277))) (node (node (lf 113811198828687) (lf 6420178585559972954128) (lf 9076843001849941131286) (lf 113811198828687)) (node (lf 134702859460787) (lf 8855364991469339918380) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465229) (lf 675618011645919246) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991999184944) (lf 9076536749378697986056) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 100615985488019) (lf 8855139800492854706200) (lf 137454926381166) (lf 100615985488019)) (node (lf 8254873651) (lf 9150666023434607001652) (lf 8254873651) (lf 8254873651)) (node (lf 135804250415315) (lf 17248436274) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979451) (lf 137448349712396) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 98967590600869) (lf 9371864809538799108124) (lf 8781541989675883348018) (lf 98967590600869)) (node (lf 1548473) (lf 9372080998813587701818) (lf 1548473) (lf 1548473)) (node (lf 6241869853) (lf 1157554857747251238) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 90169483231246) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3539313) (lf 108861718052886) (lf 5033271307)) (node (lf 1071961176731410598) (lf 8855392010868080934952) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7315628109) (lf 141302814277665) (lf 7315628109) (lf 7315628109)) (node (lf 16712016041) (lf 9002641686692668473352) (lf 16712016041) (lf 16712016041))) (node (node (lf 82209907429036952849055752) (lf 7822194185559232315408) (lf 111061815083046) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 9372080991117006307372) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432081) (lf 891801246435426318) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 7748524298456525225992) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119307280507017) (lf 7822194189957278826520) (lf 7453376408669798318116) (lf 119307280507017)) (node (lf 4094074909) (lf 9298086854736732602422) (lf 4094074909) (lf 4094074909)) (node (lf 9076770979996205891734) (lf 17248911468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084829) (lf 7453286323483111211020) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727112241161) (lf 9297942726354516951070) (lf 9076843017243103920178) (lf 57727112241161)) (node (lf 5100863492) (lf 9150566955237920948296) (lf 5100863492) (lf 5100863492)) (node (lf 16980353181) (lf 1098976176418750514) (lf 16980353181) (lf 16980353181)) (node (lf 3522847) (lf 7748371179367729233934) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2804103266384421666820) (lf 3383707) (lf 9002749780780306956310) (lf 2804103266384421666820)) (node (lf 11879702673) (lf 7600842279266732589100) (lf 11879702673) (lf 11879702673)) (node (lf 61028331806795) (lf 1044923633363648520) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177901) (lf 82472499068936) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 7379535378184181071888) (lf 137450899849266) (lf 14161207443)) (node (lf 135802505322663) (lf 9298086850338686091310) (lf 135802505322663) (lf 135802505322663)) (node (lf 117661972979858) (lf 1098966829294845966) (lf 117661972979858) (lf 117661972979858)) (node (lf 66528440148023) (lf 5534662810227242549260) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882882575) (lf 9371864807339775852568) (lf 9003074047650059616292) (lf 52228882882575)) (node (lf 4228341815) (lf 7600959380553625829434) (lf 4228341815) (lf 4228341815)) (node (lf 16711885015) (lf 891802890870751265) (lf 16711885015) (lf 16711885015)) (node (lf 69827243728959) (lf 7748542315054057996300) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 97318121808009) (lf 8855274911780210950174) (lf 8781713137456840015942) (lf 97318121808009)) (node (lf 5436416071) (lf 9298122895628379537484) (lf 5436416071) (lf 5436416071)) (node (lf 14967038159) (lf 1157540566511796298) (lf 14967038159) (lf 14967038159)) (node (lf 3473717) (lf 9224119712466432475150) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1171471) (lf 8043465042451602014224) (lf 9224173760060007530518) (lf 1171471)) (node (lf 102266796671155) (lf 7600896322462261133356) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609439695047) (lf 747686058225090572) (lf 122609439695047) (lf 122609439695047)) (node (lf 69276682272814) (lf 111059801817096) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 116560313417880) (lf 9150666003643397701648) (lf 127557442535506) (lf 116560313417880)) (node (lf 8120639513) (lf 8855274923874838855732) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587207) (lf 1157540563022135318) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393833) (lf 8559964867118130970636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270353) (lf 9297870667660967264284) (lf 9224281855247157641254) (lf 270353)) (node (lf 12819226783) (lf 8855392020763685584954) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439179) (lf 1107975679092113444) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 9076870017950147264524) (lf 1056895) (lf 1056895))) (node (node (lf 3288703013) (lf 8043555127638289121320) (lf 8781695129655400267858) (lf 3288703013)) (node (lf 128107668906121) (lf 9372026966613175435342) (lf 128107668906121) (lf 128107668906121)) (node (lf 1827025) (lf 1071972168693039186) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 9076689875064563744782) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 81924) (lf 3539273) (lf 8781559984283183562766) (lf 81924)) (node (lf 7315234829) (lf 8043564134837543878696) (lf 8781713156148537688168) (lf 7315234829)) (node (lf 8560262142083443769480) (lf 9298122900026426048596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2105565) (lf 1126015363751493665) (lf 2105565) (lf 2105565))) (node (node (lf 351297264683180042) (lf 6420169578360718196752) (lf 9224263832052555104278) (lf 351297264683180042)) (node (lf 64325255864371) (lf 9371783753541599313964) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405532717199) (lf 909815644810723340) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654084813006) (lf 134149546344456) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 47832447049751) (lf 5829873772398985314328) (lf 137453047332946) (lf 47832447049751)) (node (lf 12416622761) (lf 7822338320538517733428) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254295) (lf 1157559254720086038) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306077785) (lf 90169349013516) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 9076743931454231822374) (lf 1351717)) (node (lf 516129) (lf 9298122885732774887482) (lf 516129) (lf 516129)) (node (lf 138003676356811) (lf 1157522971909570598) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 6124994650483552600078) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110511187435657) (lf 3440993) (lf 9003074035555431710734) (lf 110511187435657)) (node (lf 3154436111) (lf 8855337967672552390696) (lf 3154436111) (lf 3154436111)) (node (lf 113263389532298) (lf 9372026973210245202010) (lf 113263389532298) (lf 113263389532298)) (node (lf 66528037642313) (lf 1157562559563251828) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354310794) (lf 7526983229984559317008) (lf 108862657576996) (lf 927837191354310794)) (node (lf 16443220149) (lf 8855401020266358947884) (lf 16443220149) (lf 16443220149)) (node (lf 7583965261) (lf 17248141326) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107217) (lf 9076545756577952743432) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 963857191877664914) (lf 6420178589958019465240) (lf 7453232293481722200100) (lf 963857191877664914)) (node (lf 1126004373065261234) (lf 7527109351664846848054) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804653068499) (lf 13556596769) (lf 135804653068499) (lf 135804653068499)) (node (lf 69277487677498) (lf 8781388846397831544844) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 3624206375) (lf 7379454321087469649950) (lf 8560199075189475590194) (lf 3624206375)) (node (lf 1515681) (lf 9150512912042392404040) (lf 1515681) (lf 1515681)) (node (lf 6241755165) (lf 1157562554328760358) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 115458251046926) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624254603) (lf 3473785) (lf 130851950936086) (lf 13624254603)) (node (lf 3288719401) (lf 8855419032465845207080) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629963) (lf 725157614459142152) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117024664621220008) (lf 6051171642093026263048) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059465) (lf 9371720687753653223440) (lf 134151559610406) (lf 114908697059465)) (node (lf 101717107957911) (lf 8855274920576303972398) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 945833992576573454) (lf 1728595) (lf 1728595)) (node (lf 68177573347380) (lf 9076707886164538376200) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 1279055281669775372) (lf 7379481339386699038744) (lf 8781559996377811468324) (lf 1279055281669775372)) (node (lf 12685107381) (lf 8855401025763917086774) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 16375881844) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 9002812825677532119052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 89464347826477860678582280) (lf 8855247890182446678046) (lf 9076870038840868192306) (lf 89464347826477860678582280)) (node (lf 47284235075655) (lf 9372026963314640552008) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376087583) (lf 1157536168196784198) (lf 6376087583) (lf 6376087583)) (node (lf 3506473) (lf 9076536752677232869390) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112710479093899) (lf 3539327) (lf 8560036930209727168534) (lf 112710479093899)) (node (lf 11879653521) (lf 6862999537914772619308) (lf 11879653521) (lf 11879653521)) (node (lf 61029271330891) (lf 639588115115261964) (lf 61029271330891) (lf 61029271330891)) (node (lf 15906480301) (lf 7748308125674411048968) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147990675) (lf 8855274904083629555728) (lf 130855172161606) (lf 12147990675)) (node (lf 9076626847213796245654) (lf 8855419035764380090414) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820755) (lf 1157562552718147598) (lf 6241820755) (lf 6241820755)) (node (lf 69277219209270) (lf 7748272099076415275020) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 10551960982613844549646) (lf 9372080980121890029592) (lf 8560090982201348735014) (lf 10551960982613844549646)) (node (lf 4228309023) (lf 9371846811632964010042) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 945846090358997028) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 8707809035685718540300) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8560118009301034123400) (lf 9298077834343338311710) (lf 8560235117180634153034) (lf 8560118009301034123400)) (node (lf 7047094345) (lf 9372026965513663807564) (lf 7047094345) (lf 7047094345)) (node (lf 17114587295) (lf 1098989367538040865) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 8707664921597154050062) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 2483101701) (lf 3457359) (lf 8560235084195285319694) (lf 2483101701)) (node (lf 97318390243469) (lf 9371729708147047514152) (lf 9076897090125446414440) (lf 97318390243469)) (node (lf 50032947060747) (lf 9372026969911710318676) (lf 50032947060747) (lf 50032947060747)) (node (lf 1777825) (lf 1157560359734657128) (lf 1777825) (lf 1777825))) (node (node (lf 113809185431691) (lf 7600761199080276983824) (lf 9224281846451064619030) (lf 113809185431691)) (node (lf 11363464596172608782372) (lf 7600977387255553949740) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8781650092566125297862) (lf 1157552656979132428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017433774) (lf 6567779555349635563528) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 47282624118807) (lf 6641530511643681980440) (lf 135255500439656) (lf 47282624118807)) (node (lf 16711622825) (lf 9371864822732938641460) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 11007172644) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955257345633878072) (lf 111060070252556) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 24191940468740) (lf 9371765730346996776988) (lf 8781713119864653971494) (lf 24191940468740)) (node (lf 401441) (lf 9298140900131284402234) (lf 401441) (lf 401441)) (node (lf 1126021967399051474) (lf 909818389160312865) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3449251) (lf 7748308128972945932302) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109961364504713) (lf 3539297) (lf 9076870019049658892302) (lf 109961364504713)) (node (lf 91277957943850287122137102) (lf 8855355982071061905448) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448843) (lf 9298276037806919712880) (lf 5436448843) (lf 5436448843)) (node (lf 65978214719560) (lf 76974940848136) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 26939175854089) (lf 9150296708473952649232) (lf 129753378816036) (lf 26939175854089)) (node (lf 65424767508531) (lf 9298140892434703007788) (lf 65424767508531) (lf 65424767508531)) (node (lf 7583965201) (lf 1157515273717448718) (lf 7583965201) (lf 7583965201)) (node (lf 132506789224625) (lf 7748434226463977652232) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253401) (lf 7600770210677578252312) (lf 7453286336677250744356) (lf 1253401)) (node (lf 137451705688242) (lf 9371783759039157452854) (lf 137451705688242) (lf 137451705688242)) (node (lf 135804116164759) (lf 14094180434) (lf 135804116164759) (lf 135804116164759)) (node (lf 139654890217690) (lf 7453232280287582666764) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 12215189671) (lf 7527046288075924013086) (lf 9076707909254282559538) (lf 12215189671)) (node (lf 2105505) (lf 8855392028460266979400) (lf 2105505) (lf 2105505)) (node (lf 16980353243) (lf 1044932977064558625) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 134149948997646) (lf 3391773) (lf 3391773)))) (node (node (node (lf 24740152582155) (lf 3391869) (lf 6567779563046216957974) (lf 24740152582155)) (node (lf 3288702993) (lf 9298239969427482083368) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 1157515273314795528) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 7453124191697502322696) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850316) (lf 7822230214356251344912) (lf 111062620389426) (lf 7674638256168252850316)) (node (lf 135802102669463) (lf 7600959373956556062766) (lf 135802102669463) (lf 135802102669463)) (node (lf 6040485971) (lf 1157552657113350158) (lf 6040485971) (lf 6040485971)) (node (lf 16980549813) (lf 9002956938666584981512) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020239958028) (lf 9297942723055982067736) (lf 8781596025174830497828) (lf 10478164998020239958028)) (node (lf 12685058221) (lf 9150666024534118629430) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 16778535034) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345131228) (lf 7748524300655548481548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 92919941079177) (lf 7822239229252087496734) (lf 9002920943954426413126) (lf 92919941079177)) (node (lf 5772001351) (lf 8855365009061525962828) (lf 5772001351) (lf 5772001351)) (node (lf 8523604047) (lf 1157554859894734918) (lf 8523604047) (lf 8523604047)) (node (lf 3359023) (lf 7453232281387094294542) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 7453286328980669349910) (lf 112711552868493)) (node (lf 32439284441139) (lf 9150395803058917769260) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465414) (lf 9395511308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 9002686722688942260232) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295474329) (lf 9298077826646756917264) (lf 115462277578826) (lf 14295474329)) (node (lf 3825655849) (lf 9298239972726016966702) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230546) (lf 1157515274254319638) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310192311) (lf 9076437672385918910476) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609750) (lf 6862900449926877265948) (lf 8560181054193896308774) (lf 999903581619609750)) (node (lf 12819325111) (lf 9371864826031473524794) (lf 12819325111) (lf 12819325111)) (node (lf 51133398278219) (lf 1157552658589745188) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578824415) (lf 8707908114877520871436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3959808011) (lf 8855419026968287068190) (lf 8707908148962381332554) (lf 3959808011)) (node (lf 99135754527527676485877768) (lf 9150539936938691559502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761889) (lf 1157560357721391178) (lf 761889) (lf 761889)) (node (lf 3522875) (lf 9224173755661961019406) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 303109) (lf 3424597) (lf 9076743918260092289038) (lf 303109)) (node (lf 130304812884109) (lf 9371765736944066543656) (lf 130304812884109) (lf 130304812884109)) (node (lf 49483124137994) (lf 9298140915524447191126) (lf 49483124137994) (lf 49483124137994)) (node (lf 1941737) (lf 1157560360003092588) (lf 1941737) (lf 1941737))) (node (node (lf 96217938911371) (lf 9371648630159615164432) (lf 9224317875248083648534) (lf 96217938911371)) (node (lf 134702591025331) (lf 9150503889449974857772) (lf 134702591025331) (lf 134702591025331)) (node (lf 8781650092566125265038) (lf 1157559254048997388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 8707601867903835865096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985504407) (lf 7600761203478323494936) (lf 137454792163436) (lf 100615985504407)) (node (lf 8254890043) (lf 9298086853637220974644) (lf 8254890043) (lf 8254890043)) (node (lf 65426780905495) (lf 11141390374) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854496202495295672) (lf 130851279847436) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11611218085) (lf 9371783744745506291740) (lf 7748524321546269409330) (lf 11611218085)) (node (lf 1564849) (lf 9372026955618059157562) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 1044926381672955942) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 9002686725987477143566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3457393) (lf 90170020102166) (lf 1138699)) (node (lf 131404458746023) (lf 8855364989270316662824) (lf 131404458746023) (lf 131404458746023)) (node (lf 5167996941) (lf 141296773898254) (lf 5167996941) (lf 5167996941)) (node (lf 16175145161) (lf 7453115184498247565320) (lf 16175145161) (lf 16175145161))) (node (node (lf 82209907356971112272592904) (lf 6715389541134645952528) (lf 137449960325156) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 9372026947921477763116) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448465) (lf 801729253887852558) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 9002812823478508863496) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 9297870665461944008728) (lf 8781451909986754379812) (lf 10268893321)) (node (lf 4094124061) (lf 9371864823832450269238) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 15570575464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139654822838458) (lf 8781397853597086302220) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 22542605918217) (lf 6862972508620426952734) (lf 8707908135768241799218) (lf 22542605918217)) (node (lf 5704851461) (lf 9150548940839411433544) (lf 5704851461) (lf 5704851461)) (node (lf 14832803997) (lf 1062947377252237362) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 6567779558648170446862) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 8560027923010472411158) (lf 42334217707533)) (node (lf 7583703057) (lf 9372080988917983051816) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472298815628) (lf 1157533965012746248) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 61579966644268) (lf 9002650693891923230728) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 1466515) (lf 7600878292670588829712) (lf 130853829984306) (lf 1466515)) (node (lf 135801968418983) (lf 8855355985369596788782) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410953375891) (lf 1157554856136638478) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 9003074032256896827400) (lf 2023543) (lf 2023543))) (node (node (lf 990895282853224588) (lf 8855274908481676066840) (lf 8781695104366632828964) (lf 990895282853224588)) (node (lf 16980091053) (lf 9372062982216054931510) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 801730904430362660) (lf 8120901657) (lf 8120901657)) (node (lf 9445872510601273245884) (lf 9002902897670079692812) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101716168335497) (lf 7527109338470707314718) (lf 8781596043866528170054) (lf 101716168335497)) (node (lf 14362935495) (lf 9298113888429124780108) (lf 14362935495) (lf 14362935495)) (node (lf 14967070927) (lf 1157560357452955718) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 8781397854696597929998) (lf 3375413) (lf 3375413)))) (node (node (node (lf 918828891648401546) (lf 7526956208386795044880) (lf 8781451902290172985366) (lf 918828891648401546)) (node (lf 102816619602099) (lf 9150404810258172526636) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967755) (lf 738678858970333196) (lf 131405666967755) (lf 131405666967755)) (node (lf 69276749652046) (lf 91268592222216) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 116558702772370) (lf 9298113855443775946768) (lf 134153975529546) (lf 116558702772370)) (node (lf 3825639449) (lf 9372080992216517935150) (lf 3825639449) (lf 3825639449)) (node (lf 16443416787) (lf 909809593067249686) (lf 16443416787) (lf 16443416787)) (node (lf 1144050661371592886) (lf 7305586270103599759372) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270367) (lf 8043492070646436053020) (lf 8707773021182350671910) (lf 270367)) (node (lf 12819292335) (lf 9298086856935755857978) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 1157555957124677668) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099197104318) (lf 8781713105571002810380) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3892674570) (lf 9372026940224896368670) (lf 9224434997425697816650) (lf 3892674570)) (node (lf 119310502125705) (lf 9371927887421373104206) (lf 119310502125705) (lf 119310502125705)) (node (lf 106390194915959185433296928) (lf 1157552661676752978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473729) (lf 8707754993589701623822) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 40134926016521) (lf 3391835) (lf 9003056021156922195982) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 9371783751342576058408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410282221707) (lf 9372026971011221946454) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941669) (lf 1157560360137310318) (lf 1941669) (lf 1941669))) (node (node (lf 783713206245908618) (lf 6641539514444890226704) (lf 9003083047152732979222) (lf 783713206245908618)) (node (lf 12148170917) (lf 9298086849239174463532) (lf 12148170917) (lf 12148170917)) (node (lf 5436465225) (lf 725162012908371982) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991998988336) (lf 6567788562548890320904) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118208171532435) (lf 9297861658262689251352) (lf 135256305746036) (lf 118208171532435)) (node (lf 11585104751533025091634) (lf 9298239976024551850036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 119311441748119) (lf 13288128545) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727731871803) (lf 6125057699778824273932) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1368103) (lf 7896161312436369653788) (lf 9002902918560800620594) (lf 1368103)) (node (lf 1548465) (lf 8855355999663247949896) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 1071947978161569825) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 91268994875406) (lf 3490065) (lf 3490065)))) (node (node (node (lf 122891) (lf 3375481) (lf 111060741341206) (lf 122891)) (node (lf 1071961176731410574) (lf 9150539916047970631720) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7315496973) (lf 141303082745889) (lf 7315496973) (lf 7315496973)) (node (lf 15638012073) (lf 9076428662987640897544) (lf 15638012073) (lf 15638012073))) (node (node (lf 79724190736521) (lf 7895981161854204739600) (lf 115459861659686) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 7822230230848925761582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948553) (lf 1157533965415399438) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 8781541966586139164680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416393353) (lf 7895981166252251250712) (lf 7748524313849688014884) (lf 12416393353)) (node (lf 8389107765) (lf 9371873831031705026614) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 15972810785) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084797) (lf 7748434228663000907788) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727649128485) (lf 6862999530218191224862) (lf 8781713126461723738162) (lf 57727649128485)) (node (lf 5637734404) (lf 9298140907827865796680) (lf 5637734404) (lf 5637734404)) (node (lf 1826911) (lf 1157559256599134258) (lf 1826911) (lf 1826911)) (node (lf 3375401) (lf 8560027918612425900046) (lf 3375401) (lf 3375401)))) (node (node (node (lf 86321394720907) (lf 3408255) (lf 9076536757075279380502) (lf 86321394720907)) (node (lf 16174686383) (lf 8855220876281263800364) (lf 16174686383) (lf 16174686383)) (node (lf 44535523139599) (lf 1157552656710696968) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104396091597) (lf 6051207670890045292552) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161436819) (lf 7527109330774125920272) (lf 111063962566726) (lf 14161436819)) (node (lf 135801968320663) (lf 9371873826633658515502) (lf 135801968320663) (lf 135801968320663)) (node (lf 119860996235410) (lf 1157559254183215118) (lf 119860996235410) (lf 119860996235410)) (node (lf 69826975031351) (lf 78074720927756) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431767) (lf 7896161310237346398232) (lf 9224434976534976888868) (lf 52231030431767)) (node (lf 4228341807) (lf 8043681238323460374586) (lf 4228341807) (lf 4228341807)) (node (lf 14564384921) (lf 1157533966891794468) (lf 14564384921) (lf 14564384921)) (node (lf 69827243663455) (lf 8560199054298754662412) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 101716168319113) (lf 9150422816960100646942) (lf 9003074066341757288518) (lf 101716168319113)) (node (lf 5973286983) (lf 8855419052257054507084) (lf 5973286983) (lf 5973286983)) (node (lf 17114587351) (lf 1157552661139882058) (lf 17114587351) (lf 17114587351)) (node (lf 3506485) (lf 7305712371992677990414) (lf 3506485) (lf 3506485)))) (node (node (node (lf 25840603766799) (lf 8855121781696298680336) (lf 7453376400973216923670) (lf 25840603766799)) (node (lf 100067639189650) (lf 8043618180232095678508) (lf 100067639189650) (lf 100067639189650)) (node (lf 131405532717255) (lf 1157516373094875148) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 115457848393736) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 9372026932528314974224) (lf 129756465823826) (lf 1237015)) (node (lf 12416639157) (lf 9297996781644673400884) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254355) (lf 1044917583901630486) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393817) (lf 8781325796003048243212) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319071) (lf 9371657643955939688476) (lf 8560235097389424853030) (lf 1319071)) (node (lf 17114325167) (lf 9150539925943575281722) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139091) (lf 1157560355171254308) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 9076897039547911536652) (lf 1056893) (lf 1056893))) (node (node (lf 7315267629) (lf 8855211866882985787432) (lf 9003074072938827055186) (lf 7315267629)) (node (lf 1044953874766045382) (lf 9298276019115222040654) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2105567) (lf 1157555960211685458) (lf 2105567) (lf 2105567)) (node (lf 3408201) (lf 9224263827654508593166) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 1204363) (lf 3391821) (lf 9002920913168100835342) (lf 1204363)) (node (lf 59927477723173) (lf 8855220874082240544808) (lf 9003074085033454960744) (lf 59927477723173)) (node (lf 1044953874766045320) (lf 9298140914424935563348) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1810593) (lf 1157554862176436328) (lf 1810593) (lf 1810593))) (node (node (lf 351306061715726346) (lf 6862891436130552741904) (lf 8781559988681230073878) (lf 351306061715726346)) (node (lf 64325524299827) (lf 7527172396562072010796) (lf 64325524299827) (lf 64325524299827)) (node (lf 131406606491847) (lf 1157536164304470028) (lf 131406606491847) (lf 131406606491847)) (node (lf 139654084812974) (lf 135249057988616) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 29688827412503) (lf 6198808653873847435288) (lf 129757942218856) (lf 29688827412503)) (node (lf 12416622745) (lf 8855355988668131672116) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907539) (lf 1157560354231730198) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528306077753) (lf 91268860657676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29140078370853) (lf 9297933718055750565916) (lf 8707908129171172032550) (lf 29140078370853)) (node (lf 499745) (lf 9371909862027747311674) (lf 499745) (lf 499745)) (node (lf 138003407855819) (lf 891803990382395425) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105593) (lf 6567716508253387145230) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261177481) (lf 3473761) (lf 9076861011850404134926) (lf 110512261177481)) (node (lf 7449468967) (lf 9150485872852442087464) (lf 7449468967) (lf 7449468967)) (node (lf 119860459298954) (lf 9298276025712291807322) (lf 119860459298954) (lf 119860459298954)) (node (lf 66528037642281) (lf 1157562559697469558) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 7600770206279531741200) (lf 111061680865316) (lf 9346855575561)) (node (lf 16443154597) (lf 9150548925446248644652) (lf 16443154597) (lf 16443154597)) (node (lf 5436448785) (lf 738668406630522894) (lf 5436448785) (lf 5436448785)) (node (lf 132507192107185) (lf 9224119709167897591816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386017198226) (lf 6641539518842936737816) (lf 7748380198661611896868) (lf 963870386017198226)) (node (lf 1126004373065261234) (lf 8043618185729653817398) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976631447) (lf 13557309514) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140443) (lf 9076536751577721241612) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 3624255527) (lf 6641602572536254922782) (lf 8707773027779420438578) (lf 3624255527)) (node (lf 2105529) (lf 9298086864632337252424) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 1157536166854606898) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 127552879132686) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 134150485868566) (lf 13624270987)) (node (lf 3288719377) (lf 9298140890235679752232) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849485) (lf 1157507576733286408) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 6124958618387998687240) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 6862972500923845558288) (lf 135251071254566) (lf 97316510998665)) (node (lf 135802102669491) (lf 9150422825756193669166) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033618231379) (lf 1157540562485264398) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114389) (lf 9224281838754483224584) (lf 16712114389) (lf 16712114389))) (node (node (lf 1279072873855819788) (lf 7600842268271616311320) (lf 9076707901557701165092) (lf 1279072873855819788)) (node (lf 12685107373) (lf 9371909859828724056118) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 17248977012) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 9076599801972504543244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 89464347826477860678565896) (lf 9150395795362336374814) (lf 7748542346939895201862) (lf 89464347826477860678565896)) (node (lf 47284235075655) (lf 9298276015816687157320) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376054863) (lf 1157540566243360838) (lf 6376054863) (lf 6376054863)) (node (lf 3522857) (lf 9224110705267177717774) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112711552835723) (lf 5756068777307456864272) (lf 8781397859094644441110) (lf 112711552835723)) (node (lf 16174686377) (lf 7527082324569524437036) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534031) (lf 1157503178955145228) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127393965) (lf 8559964864919107715080) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295474323) (lf 9150422809263519252496) (lf 134153707094086) (lf 14295474323)) (node (lf 9076653869361651826838) (lf 9298140893534214635566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852433491) (lf 10805755926) (lf 7852433491) (lf 7852433491)) (node (lf 140204444672215) (lf 8559928838321111941132) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550765582) (lf 6198817663272125448220) (lf 8707664934791293583398) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 8855355991966666555450) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 1157540563961659428) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 8781596011980690964492) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8560118009301034107016) (lf 9371864810638310735902) (lf 8707809069770579001418) (lf 8560118009301034107016)) (node (lf 5436416009) (lf 9298276018015710412876) (lf 5436416009) (lf 5436416009)) (node (lf 778329) (lf 1157559258209747018) (lf 778329) (lf 778329)) (node (lf 3391803) (lf 8781451897892126474254) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 73733) (lf 3490127) (lf 8707809036785230168078) (lf 73733)) (node (lf 130304007577741) (lf 6862999535715749363752) (lf 9003083094431732973676) (lf 130304007577741)) (node (lf 50033081278475) (lf 9298276022413756923988) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105553) (lf 1157562558757945448) (lf 2105553) (lf 2105553))) (node (node (lf 96217938927759) (lf 7822122127965194256400) (lf 8707809041183276679190) (lf 96217938927759)) (node (lf 11363716799950966136882) (lf 7896125292435443646508) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8191291231262545068174) (lf 1062926485121409036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 7305649318299359805448) (lf 1974385) (lf 1974385))) (node (node (lf 87421443301523) (lf 6862891440528599253016) (lf 130857722298476) (lf 87421443301523)) (node (lf 16711622809) (lf 7822347327737772490804) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 11006910500) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456473) (lf 115458116829196) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 28589986979844) (lf 7527109337371195686940) (lf 9003074048749571244070) (lf 28589986979844)) (node (lf 96718788214909369626001440) (lf 9371927876426256826426) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126021967399051466) (lf 1157536166049300518) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3482023) (lf 8559964868217642598414) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109962438246537) (lf 3375473) (lf 9224443971639603740686) (lf 109962438246537)) (node (lf 97318524477583) (lf 9150503887250951602216) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162635) (lf 9372063014101892137072) (lf 59928820162635) (lf 59928820162635)) (node (lf 65978214719528) (lf 6051162634893771505672) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 44531361898505) (lf 9297870661063897497616) (lf 130852890460196) (lf 44531361898505)) (node (lf 65424767508519) (lf 9371927868729675431980) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448525) (lf 747686058359308302) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107209818288) (lf 8560090965708674318344) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10330573028833030774806) (lf 7822131139562495524888) (lf 7748434241857140441124) (lf 10330573028833030774806)) (node (lf 1548349) (lf 9298059833138968330294) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 14093918290) (lf 135804653068487) (lf 135804653068487)) (node (lf 139654890217658) (lf 7748380185467472363532) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12215238823) (lf 7822194193255813709854) (lf 8560235103986494619698) (lf 12215238823)) (node (lf 9445588753034933305504) (lf 9150539933640156676168) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853149) (lf 1044932978742722610) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 135249460641806) (lf 3440925) (lf 3440925)))) (node (node (node (lf 24740152582149) (lf 3416479) (lf 7305649325995941199894) (lf 24740152582149)) (node (lf 7583703085) (lf 9372026945722454507560) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472298815690) (lf 747686057956655112) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68726792233005) (lf 7748272096877392019464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252850312) (lf 8855247882485865283600) (lf 115460666966066) (lf 7674638256168252850312)) (node (lf 105015642841255) (lf 8855337970971087274030) (lf 105015642841255) (lf 105015642841255)) (node (lf 6040502355) (lf 1062927584633036814) (lf 6040502355) (lf 6040502355)) (node (lf 139104664330421) (lf 9076743914961557405704) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861581) (lf 9371765728147973521432) (lf 9002956954059747770404) (lf 12684861581)) (node (lf 12685058205) (lf 9298239977124063477814) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 17249026170) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131196) (lf 8560181039900245147660) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 128104447402149) (lf 9150404802561591132190) (lf 9224281872839343685702) (lf 128104447402149)) (node (lf 118211393167559) (lf 9298086866831360507980) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 1157555959406379078) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 7748380186566983991310) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112711552966797) (lf 6420151563962208682000) (lf 7748434234160559046678) (lf 112711552966797)) (node (lf 3624304691) (lf 9297969755648862617644) (lf 3624304691) (lf 3624304691)) (node (lf 100949364644900102929465358) (lf 10805673996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574767) (lf 9076473698983914684424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295670937) (lf 9371864802941729341456) (lf 127556905664586) (lf 14295670937)) (node (lf 3825655833) (lf 9372026949020989390894) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 1157516373765963798) (lf 14564368595) (lf 14564368595)) (node (lf 139654621749462) (lf 82472767504396) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 999903581619609742) (lf 7379409283991684235292) (lf 8707755006783841157158) (lf 999903581619609742)) (node (lf 12819325103) (lf 8043708259921224646714) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978123) (lf 1062939679260966945) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578824383) (lf 8781695091172493295628) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 31888924573706) (lf 9298140884738121613342) (lf 8781695125257353756746) (lf 31888924573706)) (node (lf 128107132035271) (lf 9298113889528636407886) (lf 128107132035271) (lf 128107132035271)) (node (lf 729169) (lf 1157562556744679498) (lf 729169) (lf 729169)) (node (lf 3375425) (lf 7453376396575170412558) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1122313) (lf 3490133) (lf 9224317870850037137422) (lf 1122313)) (node (lf 846773498580074636) (lf 8043618178033072422952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 49483258355722) (lf 9371927891819419615318) (lf 49483258355722) (lf 49483258355722)) (node (lf 2007273) (lf 1126029657402867745) (lf 2007273) (lf 2007273))) (node (node (lf 113810124955787) (lf 6198817656675055681552) (lf 8707908120375079010326) (lf 113810124955787)) (node (lf 103915996995749) (lf 9298077842039919706156) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092016033906830) (lf 1157560353560641548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 8781388844198808289288) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 7895909108658213191704) (lf 134156391448686) (lf 118208171548823)) (node (lf 4228341811) (lf 8855392017465150701620) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038939215052822) (lf 17248337958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 134149814779916) (lf 2056315) (lf 2056315))) (node (node (lf 12148088997) (lf 7822338307344378200092) (lf 8560181060790966075442) (lf 12148088997)) (node (lf 1564833) (lf 9298276008120105762874) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 1157552658723962918) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 9076473702282449567758) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 91269531746326) (lf 1006739467)) (node (lf 131403384938639) (lf 9150512894450206359592) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710733) (lf 1319041) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145129) (lf 7748263089678137262088) (lf 16175145129) (lf 16175145129))) (node (node (lf 82209907429036952849072140) (lf 6862963493724590800912) (lf 97867675353126) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 9298276000423524368428) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432137) (lf 1157522970298957838) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 9076599799773481287688) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393367) (lf 6862963498122637312024) (lf 9002812838871671652388) (lf 12416393367)) (node (lf 8389107771) (lf 8855364996966898057270) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 17248878696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 9224119711366920847372) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241189) (lf 7527055295275178770462) (lf 8781695112063214223410) (lf 57727112241189)) (node (lf 5704884229) (lf 9371909869724328706120) (lf 5704884229) (lf 5704884229)) (node (lf 16980353229) (lf 1157554858552557618) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 7305649321597894688782) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 8707601875600417259542) (lf 42334217805837)) (node (lf 11879702701) (lf 6862972516317008347180) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 1157536164036034568) (lf 1695823) (lf 1695823)) (node (lf 68177036410924) (lf 9076437670186895654920) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 1728659) (lf 9150404794865009737744) (lf 134152364916786) (lf 1728659)) (node (lf 135801968418967) (lf 9298077843139431333934) (lf 135801968418967) (lf 135801968418967)) (node (lf 119861130461395) (lf 1071945231530573838) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827109511255) (lf 9076861008551869251592) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302559) (lf 9297996766251510611992) (lf 9003056033251550101540) (lf 1302559)) (node (lf 16980091037) (lf 9372080996614564446262) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 801730902282879012) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 9076689873965052117004) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160359) (lf 7822257243650597011486) (lf 9002956972751445442630) (lf 128105521160359)) (node (lf 14362984647) (lf 9371900864724097204300) (lf 14362984647) (lf 14362984647)) (node (lf 17114587355) (lf 1126008766681628705) (lf 17114587355) (lf 17114587355)) (node (lf 3391797) (lf 9002758783581515202574) (lf 3391797) (lf 3391797)))) (node (node (node (lf 918828892453707914) (lf 7600743184681767469072) (lf 9002812831175090257942) (lf 918828892453707914)) (node (lf 102816619585683) (lf 9371765739143089799212) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967751) (lf 1157515273583230988) (lf 131405666967751) (lf 131405666967751)) (node (lf 69276749652014) (lf 97865662087176) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 116560313385106) (lf 9298140877041540218896) (lf 135253487173706) (lf 116560313385106)) (node (lf 8120639541) (lf 9297978767246163886132) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269854716114) (lf 1157536164975558678) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139654554370230) (lf 7453160222693544607756) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 270365) (lf 8855148809891132719132) (lf 9002920926362240368678) (lf 270365)) (node (lf 12819292319) (lf 9371873833230728282170) (lf 12819292319) (lf 12819292319)) (node (lf 12765696389844770185298) (lf 1098968479837356068) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445881518900173848766) (lf 9224434963340837355532) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3892690954) (lf 9298275992726942973982) (lf 9076897073632771997770) (lf 3892690954)) (node (lf 128106595147913) (lf 9150666037728258162766) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827037) (lf 1157554860700041298) (lf 1827037) (lf 1827037)) (node (lf 3506497) (lf 8781541969884674048014) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 40134926082057) (lf 3539291) (lf 9076842997451894620174) (lf 40134926082057)) (node (lf 1433647) (lf 7600959370658021179432) (lf 1433647) (lf 1433647)) (node (lf 120410416439435) (lf 9372081014206750490710) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007205) (lf 1126030756914511905) (lf 2007205) (lf 2007205))) (node (node (lf 927828394321764490) (lf 6715326490739862650896) (lf 9076897045045469675542) (lf 927828394321764490)) (node (lf 16443154611) (lf 9371873825534146887724) (lf 16443154611) (lf 16443154611)) (node (lf 7583965263) (lf 1157507577135939598) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 7305658325498614562824) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118209782145171) (lf 9371648634557661675544) (lf 137455329034356) (lf 118209782145171)) (node (lf 138001394393267) (lf 9372026952319524274228) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804250415303) (lf 13288874054) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 7305649320498383061004) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30239724216359) (lf 9298113862040845713436) (lf 9076689894855773044786) (lf 30239724216359)) (node (lf 1548449) (lf 9298077857433082495048) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 1157555957258895398) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 97866064740366) (lf 3375385) (lf 3375385)))) (node (node (node (lf 5033287691) (lf 3408249) (lf 115458787917846) (lf 5033287691)) (node (lf 8781505959783715618958) (lf 9298113868637915480104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 141303619682337) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 9224002615577585745928) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015053) (lf 8043555114444149587984) (lf 127554489745446) (lf 97316511015053)) (node (lf 93696104730989123407855654) (lf 6863008546213539004462) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 909805195020738574) (lf 14027399313) (lf 14027399313)) (node (lf 68177774944340) (lf 7748542312855034740744) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 14563877001) (lf 8043555118842196099096) (lf 9002902910864219226148) (lf 14563877001)) (node (lf 4094009373) (lf 9150539923744552026166) (lf 4094009373) (lf 4094009373)) (node (lf 9076798001593970114710) (lf 15973228654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 8560090967907697573900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 57728185999397) (lf 7379508364282998194206) (lf 9003074055346641010738) (lf 57728185999397)) (node (lf 5637767172) (lf 9371927884122838220872) (lf 5637767172) (lf 5637767172)) (node (lf 6376087639) (lf 1157560356110778418) (lf 6376087639) (lf 6376087639)) (node (lf 3408169) (lf 8707601871202370748430) (lf 3408169) (lf 3408169)))) (node (node (node (lf 95117487743115) (lf 3441023) (lf 9224110709665224228886) (lf 95117487743115)) (node (lf 11879686313) (lf 9150368781461153497132) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534087) (lf 1157554855733985288) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104396091565) (lf 6124994647185017716744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537345171) (lf 7600896307069098344464) (lf 115462009143366) (lf 10537345171)) (node (lf 7010591510958326464662) (lf 8855392014166615818286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119861130453138) (lf 1107974028549603342) (lf 119861130453138) (lf 119861130453138)) (node (lf 69277286588502) (lf 6051171644292049518604) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 52231030431759) (lf 9298140881439586730008) (lf 9003083054849314373668) (lf 52231030431759)) (node (lf 4228341791) (lf 8855337977568157040698) (lf 4228341791) (lf 4228341791)) (node (lf 14564368585) (lf 909817295487451172) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 8781559983183671934988) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 128104447385737) (lf 9297996769550045495326) (lf 9224434995226674561094) (lf 128104447385737)) (node (lf 7047028807) (lf 9371927886321861476428) (lf 7047028807) (lf 7047028807)) (node (lf 14967038111) (lf 1157554860163170378) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 7453286324582622838798) (lf 3359031) (lf 3359031)))) (node (node (node (lf 43432789811215) (lf 9297843639466133225488) (lf 8707754997987748134934) (lf 43432789811215)) (node (lf 102266662445202) (lf 8855274919476792344620) (lf 102266662445202) (lf 102266662445202)) (node (lf 113813078204559) (lf 801729253753634828) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 127552476479496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238650343447) (lf 9298275985030361579536) (lf 130855977467986) (lf 30238650343447)) (node (lf 12416639145) (lf 9371783757939645825076) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587159) (lf 1157552657650221078) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393785) (lf 9002686724887965515788) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319069) (lf 6346436651858344083484) (lf 8707809049979369701414) (lf 1319069)) (node (lf 17114325151) (lf 9298113878533520130106) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 1125990077601628196) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056889) (lf 9224470992137856385036) (lf 1056889) (lf 1056889))) (node (node (lf 3020201997) (lf 9371720700947792756776) (lf 9076861049233799479378) (lf 3020201997)) (node (lf 972891882211819656) (lf 9372062995410194464846) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1826977) (lf 1098993765584617505) (lf 1826977) (lf 1826977)) (node (lf 3424585) (lf 7748542316153569624078) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1196170) (lf 3359055) (lf 9076707889463073259534) (lf 1196170)) (node (lf 59927477723149) (lf 9150368779262130241576) (lf 9076861061328427384936) (lf 59927477723149)) (node (lf 1663051) (lf 9150666041026793046100) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 1157555961688080488) (lf 1777873) (lf 1777873))) (node (node (lf 87420906365067) (lf 7379400270195359711248) (lf 9002920917566147346454) (lf 87420906365067)) (node (lf 64324987412517) (lf 7896107278036934131756) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609439662223) (lf 945844441829752844) (lf 122609439662223) (lf 122609439662223)) (node (lf 131957436039342) (lf 137448081276936) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 47282624069655) (lf 6346382606463792283672) (lf 130857453863016) (lf 47282624069655)) (node (lf 16711622837) (lf 9150503893848021368884) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 1125982378402258966) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445950812216) (lf 97865930522636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139809902597) (lf 9371720694350722990108) (lf 8781695105466144456742) (lf 29139809902597)) (node (lf 466993) (lf 8855419042361449857082) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 891803996489564198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 7305586271203111387150) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 9224434964440348983310) (lf 110512261243017)) (node (lf 7449468943) (lf 9298059825442386935848) (lf 7449468943) (lf 7449468943)) (node (lf 119860593516682) (lf 9372063002007264231514) (lf 119860593516682) (lf 119860593516682)) (node (lf 62129453998121) (lf 5239505895649074839560) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854093) (lf 7822131135164449013776) (lf 115459727441956) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 9298122878036193493036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 738678859104550926) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 7305712368694143107080) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870386419859607) (lf 6862900447727854010392) (lf 8560036937906308562980) (lf 963870386419859607)) (node (lf 137451705696443) (lf 8855274924974350483510) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164807) (lf 17248632906) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067032763) (lf 6567788564747913576460) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100617059377319) (lf 6862963501421172195358) (lf 8781560004074392862770) (lf 100617059377319)) (node (lf 1450145) (lf 9371873840927309676616) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 945853783786012705) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 129751902421006) (lf 3522841) (lf 3522841)))) (node (node (node (lf 111060205011083) (lf 3539321) (lf 135249997512726) (lf 111060205011083)) (node (lf 7583703087) (lf 9371927866530652176424) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871693) (lf 10805641224) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 6567680476157833232392) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697043081) (lf 9297942718657935556624) (lf 137450094542886) (lf 114908697043081)) (node (lf 101717107859607) (lf 9297996778346138517550) (lf 101717107859607) (lf 101717107859607)) (node (lf 49483795300435) (lf 1044913185855119374) (lf 49483795300435) (lf 49483795300435)) (node (lf 16712114357) (lf 8560235080896750436360) (lf 16712114357) (lf 16712114357))) (node (node (lf 1279072875734892573) (lf 7895990173451506008088) (lf 8560235096289913225252) (lf 1279072875734892573)) (node (lf 12685107357) (lf 9298140897932261146678) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 16510099574) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245805) (lf 9224173754562449391628) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97318121824421) (lf 9297969747952281223198) (lf 8560199086184591867974) (lf 97318121824421)) (node (lf 5235081287) (lf 9372062992111659581512) (lf 5235081287) (lf 5235081287)) (node (lf 8523604055) (lf 1044943976006484038) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 6567788565847425204238) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95118293082253) (lf 5829855753602429288464) (lf 9002758787979561713686) (lf 95118293082253)) (node (lf 16174686353) (lf 7600869300864496861228) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556239) (lf 675616912134291468) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399170220) (lf 8707538817509052563464) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14295670931) (lf 9297996761853464100880) (lf 135253218738246) (lf 14295670931)) (node (lf 9076653868811560468630) (lf 9371927869829187059758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852466261) (lf 17248206870) (lf 7852466261) (lf 7852466261)) (node (lf 140204444672183) (lf 8781289767206029213708) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 855771900802154638) (lf 6346391615862070296604) (lf 8781451911086266007590) (lf 855771900802154638)) (node (lf 8523341871) (lf 9150503897146556252218) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 1044925280483049505) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889967) (lf 9002956940865608237068) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3959808045) (lf 9298086841542593069086) (lf 8781596046065551425610) (lf 3959808045)) (node (lf 5973286921) (lf 9372062994310682837068) (lf 5973286921) (lf 5973286921)) (node (lf 778273) (lf 1107996566926999585) (lf 778273) (lf 778273)) (node (lf 3440955) (lf 9002812826777043746830) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 2483134469) (lf 3539279) (lf 8781596013080202592270) (lf 2483134469)) (node (lf 103915460010125) (lf 7379508369780556333096) (lf 9076897092324469669996) (lf 103915460010125)) (node (lf 49483258363979) (lf 9372062998708729348180) (lf 49483258363979) (lf 49483258363979)) (node (lf 1712289) (lf 1157555961956515948) (lf 1712289) (lf 1712289))) (node (node (lf 113810124972175) (lf 7895909104260166680592) (lf 8781596017478249103382) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 8043699245025388494892) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781587041621250719886) (lf 1157554856002420748) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856946281) (lf 7748371176069194350600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834835) (lf 7379400274593406222360) (lf 134156257230956) (lf 100615582834835)) (node (lf 1531963) (lf 8855364995867386429492) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 17248321572) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 127552744914956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 28590255415300) (lf 8043618171436002656284) (lf 9224443984833743274022) (lf 28590255415300)) (node (lf 1564861) (lf 9150666026733141884986) (lf 1564861) (lf 1564861)) (node (lf 1126020867820241098) (lf 1157540564095877158) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3514795) (lf 8707538820807587446798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109962438312073) (lf 3408241) (lf 9076897040647423164430) (lf 109962438312073)) (node (lf 131403519221927) (lf 9298077839840896450600) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241755211) (lf 9372081028500401651824) (lf 6241755211) (lf 6241755211)) (node (lf 61579698176040) (lf 6567671468958578475016) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 44531361882121) (lf 7379454313390888255504) (lf 134151425392676) (lf 44531361882121)) (node (lf 65425170161715) (lf 9150666019036560490540) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027448521) (lf 1157516373229092878) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464106941382832) (lf 8707664918298619166728) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210760) (lf 8043492068447412797464) (lf 8560090981101837107236) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 17248698450) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144052860663316666) (lf 8560036924712169029644) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1384489) (lf 8043555122140730982430) (lf 8707809056576439468082) (lf 1384489)) (node (lf 5704884297) (lf 9298113886230101524552) (lf 5704884297) (lf 5704884297)) (node (lf 14832804045) (lf 1157552659529269298) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 137448483930126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 7453223278585886048278) (lf 24740957921293)) (node (lf 3288670225) (lf 9298275998224501112872) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989769868) (lf 1157516372826439688) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68177238007884) (lf 8559928836122088685576) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 7674638256168252833928) (lf 9150395787665754980368) (lf 127555295051826) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 9150485876150976970798) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 1062938032275816462) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443416757) (lf 9224317867551502254088) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345229) (lf 7600896311467144855576) (lf 9076743930354720194596) (lf 14832345229)) (node (lf 16980091061) (lf 9372026953419035902006) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 1157516374705487908) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 8707754992490189996044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 97318121824393) (lf 9297978755151535980574) (lf 8560235114981610897478) (lf 97318121824393)) (node (lf 117661570236615) (lf 8855392030659290234956) (lf 117661570236615) (lf 117661570236615)) (node (lf 8523603999) (lf 1098987168514752545) (lf 8523603999) (lf 8523603999)) (node (lf 3506479) (lf 8560036925811680657422) (lf 3506479) (lf 3506479)))) (node (node (node (lf 774704907479523466) (lf 6641512492847125954576) (lf 8560090973405255712790) (lf 774704907479523466)) (node (lf 3892740147) (lf 7527091331768779194412) (lf 3892740147) (lf 3892740147)) (node (lf 100949364644900102929432590) (lf 17248124940) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 9224047651573859532808) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295670941) (lf 7896161305839299887120) (lf 129755928952906) (lf 14295670941)) (node (lf 8120639543) (lf 9298276001523035996206) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206611) (lf 1157522970835828758) (lf 134705007206611) (lf 134705007206611)) (node (lf 139654621749430) (lf 6051207673089068548108) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 8191210140627843072142) (lf 7600770212876601507868) (lf 8781541983078813581350) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 8855364999165921312826) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905995) (lf 1157554857613033508) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310388959) (lf 9076842996352382992396) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3892690988) (lf 9371927861033094037534) (lf 9076843030437243453514) (lf 3892690988)) (node (lf 114912455614601) (lf 8855419053356566134862) (lf 114912455614601) (lf 114912455614601)) (node (lf 729121) (lf 1044950569250865185) (lf 729121) (lf 729121)) (node (lf 3408193) (lf 7748524301755060109326) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 22541666230281) (lf 3359063) (lf 8707908115977032499214) (lf 22541666230281)) (node (lf 1062952877965025444) (lf 8855274917277769089064) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120410416455883) (lf 9150666042126304673878) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908901) (lf 1157562559026380908) (lf 1908901) (lf 1908901))) (node (node (lf 113811198697611) (lf 6346391609265000529936) (lf 9003056025554968707094) (lf 113811198697611)) (node (lf 12685058227) (lf 9371864818334892130348) (lf 12685058227) (lf 12685058227)) (node (lf 1712209) (lf 1157562552583929868) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 9002749773083725561864) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782161559) (lf 8043483061248158040088) (lf 135255903092846) (lf 118209782161559)) (node (lf 8254906427) (lf 9298113875234985246772) (lf 8254906427) (lf 8254906427)) (node (lf 119311441748167) (lf 11946696754) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 135249326424076) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12148121765) (lf 9298077833243826683932) (lf 8707755013380910923826) (lf 12148121765)) (node (lf 2105535) (lf 9372062984415078187066) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 1062940778772611105) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 9224047654872394416142) (lf 3440913) (lf 3440913)))) (node (node (node (lf 106507) (lf 3506545) (lf 97866601611286) (lf 106507)) (node (lf 855780697969049742) (lf 8043735271623384268840) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7315529805) (lf 141300800765985) (lf 7315529805) (lf 7315529805)) (node (lf 16712016073) (lf 8781280757807751200776) (lf 16712016073) (lf 16712016073))) (node (node (lf 82209907429036952849072136) (lf 7527046280379342618640) (lf 108862791794726) (lf 82209907429036952849072136)) (node (lf 65425170161703) (lf 9372062976718496792620) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948557) (lf 891790796242821134) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 9224173752363426136072) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563877015) (lf 7527046284777389129752) (lf 9224173767756588924964) (lf 14563877015)) (node (lf 4094074925) (lf 9150512902146787754038) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571222) (lf 15839010924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084845) (lf 7305712370893166362636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727649128487) (lf 7822203200455068467230) (lf 9003056040948131495986) (lf 57727649128487)) (node (lf 5637767240) (lf 8855419050058031251528) (lf 5637767240) (lf 5637767240)) (node (lf 14832738461) (lf 1157555958064201778) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 7453223274187839537166) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2804031208790383738884) (lf 3359103) (lf 8781388851895389683734) (lf 2804031208790383738884)) (node (lf 11879702697) (lf 7527055302971760164908) (lf 11879702697) (lf 11879702697)) (node (lf 44535523139655) (lf 1157540562082611208) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980517101) (lf 9224011622776840503304) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013723795) (lf 9371765723749927010320) (lf 135251876560946) (lf 12013723795)) (node (lf 105015642742935) (lf 9150512897748741242926) (lf 105015642742935) (lf 105015642742935)) (node (lf 981902380739747986) (lf 1157555955648282638) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827109511223) (lf 9224470989938833129480) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696838159) (lf 9371783742546483036184) (lf 8781713118765142343716) (lf 34636696838159)) (node (lf 9298010295745849426076) (lf 7527172404258653405242) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384969) (lf 1157522971775352868) (lf 14564384969) (lf 14564384969)) (node (lf 69827243729007) (lf 9224263826554996965388) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 128104447402121) (lf 8043618172535514284062) (lf 8781695123058330501190) (lf 128104447402121)) (node (lf 1646665) (lf 8855401037858544992332) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 1157562556476244038) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 9076545759876487626766) (lf 3424565) (lf 3424565)))) (node (node (node (lf 918828892453732493) (lf 7895891089861657165840) (lf 9076599807470062682134) (lf 918828892453732493)) (node (lf 837769598330101906) (lf 7527109346167288709164) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912858267791) (lf 747674506507853836) (lf 114912858267791) (lf 114912858267791)) (node (lf 61580100878382) (lf 108860778528776) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 116560313417874) (lf 9371927853336512643088) (lf 137452510462026) (lf 116560313417874)) (node (lf 8120639529) (lf 9371765743541136310324) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 945838390623084566) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7748308127873434304524) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 9150296715071022415900) (lf 9076707902657212792870) (lf 270361)) (node (lf 17114325175) (lf 7896161328929044070458) (lf 17114325175) (lf 17114325175)) (node (lf 12765696389844770185290) (lf 1157559255659610148) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2105473) (lf 9003083041655174840332) (lf 2105473) (lf 2105473))) (node (node (lf 1417261) (lf 9372080983420424912926) (lf 8707908153360427843666) (lf 1417261)) (node (lf 128107132035209) (lf 9298239990318203011150) (lf 128107132035209) (lf 128107132035209)) (node (lf 1827033) (lf 1071972167417741345) (lf 1827033) (lf 1827033)) (node (lf 3522881) (lf 9002902898769591320590) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 324281165013917700) (lf 3375457) (lf 9224416950041839468558) (lf 324281165013917700)) (node (lf 3288719399) (lf 7822320299542938452008) (lf 3288719399) (lf 3288719399)) (node (lf 119860593524939) (lf 9150666044325327929434) (lf 119860593524939) (lf 119860593524939)) (node (lf 134156258181284) (lf 1157562559160598638) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 927837190414786698) (lf 6862900443329807499280) (lf 91270471270436) (lf 927837190414786698)) (node (lf 12416622757) (lf 9150539918246993887276) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 9529729038) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279994892218925104) (lf 7748380183268449107976) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782210711) (lf 6198817661073102192664) (lf 137455463252086) (lf 118209782210711)) (node (lf 138001528610995) (lf 9298276004821570879540) (lf 138001528610995) (lf 138001528610995)) (node (lf 119311441649815) (lf 13288611910) (lf 119311441649815) (lf 119311441649815)) (node (lf 69277555056730) (lf 7453223273088327909388) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 29689901285415) (lf 9372026939125384740892) (lf 9224263847445717893170) (lf 29689901285415)) (node (lf 2105533) (lf 9371864833728054919240) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 1157559255793827878) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 108861181181966) (lf 3408153) (lf 3408153)))) (node (node (node (lf 614411) (lf 3424633) (lf 127553416003606) (lf 614411)) (node (lf 1450033) (lf 8855401018067335692328) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 725156514947497992) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789159081) (lf 5534662808028219293704) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 9150359758868735950864) (lf 129753513033766) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 7600896323561772761134) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948497) (lf 909805198712061966) (lf 16174948497) (lf 16174948497)) (node (lf 68177774944308) (lf 8781559980984648679432) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 7969822190145161576584) (lf 9371720692151699734552) (lf 7748542328248197529636) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 9298113876334496874550) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 17248927854) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 8707664920497642422284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57727112224777) (lf 7527082316872943042590) (lf 9076861031641613434930) (lf 57727112224777)) (node (lf 1630279) (lf 9150666034429723279432) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 1157562555134066738) (lf 6376087631) (lf 6376087631)) (node (lf 3424553) (lf 8781388847497343172622) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112709673787531) (lf 3473791) (lf 7305658333195195957270) (lf 112709673787531)) (node (lf 11879686289) (lf 9297942734051098345516) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556295) (lf 1157559253780561928) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484301) (lf 6567716504954852261896) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147957907) (lf 7822257235954015617040) (lf 127556637229126) (lf 12147957907)) (node (lf 9076653869361651925158) (lf 9150539919346505515054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1157560353694859278) (lf 1744981) (lf 1744981)) (node (lf 69277286588470) (lf 6567680478356856487948) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 10551960966121102950414) (lf 9371927857734559154200) (lf 9076870031144286797860) (lf 10551960966121102950414)) (node (lf 8523341883) (lf 9150485882748046737466) (lf 8523341883) (lf 8523341883)) (node (lf 16711885013) (lf 1157536165915082788) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227967) (lf 9076707888363561631756) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6789194545579406164104) (lf 9371783745845017919518) (lf 9003083073541012045894) (lf 6789194545579406164104)) (node (lf 4899528713) (lf 9150666036628746534988) (lf 4899528713) (lf 4899528713)) (node (lf 17114587343) (lf 1071967769371164705) (lf 17114587343) (lf 17114587343)) (node (lf 3424567) (lf 7748434229762512535566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 8781541974282720559126) (lf 43433863553039)) (node (lf 102266796662930) (lf 9150422824656682041388) (lf 102266796662930) (lf 102266796662930)) (node (lf 131406606491851) (lf 891789696731193356) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 129751499767816) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47830836387863) (lf 9372062961325334003728) (lf 134154512400466) (lf 47830836387863)) (node (lf 12416639129) (lf 8855337974269622157364) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254343) (lf 1157554856673509398) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295513) (lf 9076473701182937939980) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319065) (lf 6715389547731715719196) (lf 8781596026274342125606) (lf 1319065)) (node (lf 516153) (lf 8043744288718243676218) (lf 516153) (lf 516153)) (node (lf 122610245066955) (lf 1157562554194542628) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 82472901722126) (lf 1056881) (lf 1056881))) (node (node (lf 7315234853) (lf 7379481348182792060968) (lf 9003083080138081812562) (lf 7315234853)) (node (lf 1044949476249747592) (lf 9372081009808703979598) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1810649) (lf 1157559258746617938) (lf 1810649) (lf 1810649)) (node (lf 3457353) (lf 8560199055398266290190) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p40713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e043c38b4f0f062d5430686030d3219243238a751666114c024806b00da235c4c5817904a616941a093170f2a4cce3c487ab02954cc63c08787169e1e0c5aa86471666192453a92cd0f0a2d4c30483a9074a0e7c17b82f905ea4cb4509894d15ee0644944821b01a24c860328006a62f012403588d702f24c5a34cd2cd0f021e145a98787169e1e0c5aa877718ba38141fa932f0d3220c43c5883f265a4c845a086b50a961c2a990c7810f0a2d4c9668c5d265a38141fa8dcb07ae4c842a283c8a65b0bdc17c8a13004e2532990d2cd18ba38141fa87810f0e2d3c997869910621e2c41f87a118761e145a9878316aa1ddc38587090d6e4cb457b812f26411a6696687810f0e2d3c3bb860d0c0617ec34f869909461274255866916662cec46b84530176124a997c25104a6284c01288d6a65b03ec36992cd0f0218242fd8e0507ea372c29d851316894c5e25580b8a59b1e043c28b530f062d543bb83a5073e0e5c32292cd0c36184c30c86ef1872382c70486fd0d6a1adc37d8b4115ee039c07782a701da262c13f894d0b4a0d0498b81310f3e1e2442587430e2a0c9a98bc7810f062d543c28b530c264b3430c8e090d6a2d0435b8af70c1203b44a6861b0c1a0ea41d28015262d4cae12984ab0d3d4ca619d8744a64f0d042d2870b0e8a4c9641e9323909a212a990c0ed12994c7e30683ab075201ac06752cd8f021e1c5a7878516a6188c59786251426188432287770c1a18241d483a5072e186c20281e1002a009401381ad11ae25340bc825309560be42a981310f421e2c3cb8831016e1a6c03c92cca63b1f5c420884e8f4f1e443d3531b8322078298cc71b1a994c5e20281e5165e007450953158b4a052a989c01307714c4664781fd1add4c3e30183ab073e054a986c0d102d54c2e01e8410a613383c1128d98a60f0ac40d253058a520f52981c7810bbe1842980c5ad02a54bfe1b7816c8c7b18f438952fd871a1c2496587f0a5374a6c0a552d38bf61e0496952fb872e17ec0b652f98086001a97bc5f30ec2215c40f52e382fa16b497152f58f124bce3ea828ea5df0dcc97752f18f021e1c34252ef84ae069c11b52ed8c3a0792975c17d068e0dac1d652e986e609f496752e781a609ea972c25504314b8e2e98610a5c30ad413846b18f0e12ec35852df8f0e1ac296ec7ef07194b6e10e81f0a5b314841ea52d78d1e19da95ed2bd07194b560c881e482d305ec0b452d38d0a124a968c79110554b3e0d382dca59b19a411d52cb8f1620fa94dc5f30f5621344104143a536050a964c84d0f8d0a2e1ac828aa58f039400352c582fa16dc03681529023213440848278f1e209c2f952c38bee123295ec7ed10af216442b428b865e0ba4135838d257a0a2a960c84d0fa94afe147838d257b1f5442687eea5770dac95cc36d03594ade30d8218a56b050407852b3863e0b3413f52b18c821c4a498c9330d6e24c2957cc7518e60eb2956c25d0696064410a4d7d9afa35fc1d652ab82fe4a2430483aca553052c14787ad254f21043eb52a583220d2c15352a38c2a0792950c613042d4a7e30d844c82cf05ec0b3529d896a101294dc7af071a1e3c3fa5299839206aa94bc2ff01e14a561b58320a51f03c494780f6a52707dc0f85291853609f2947c56125114a3614d80f0a51705fc2b2813ea51305fc09f528782f60dbc0b35285853609ea941c7670de94a0606a80068fc721643f147658ef21d9293fc84d0f5549f63bf869d24f70e3441988350fe549e63bd877f0ca149de426882ea4eb17cc40c8859103d205e42c8816900f216440352738f0e1e0c3c08bff0cda2fda915c78324562b524fdc19b0f0e1e0c3c086030bf60ea41cb89fb24b21cac3418685046e025c241858901b6001a938c1f324df00cc003526d8076088c0fa526b826614ea932c7870f0a4992934c0d3000d499e2308414a4cb189c3148c16a4c70364003523d8f0e1e0434149fb8f061e044fd872aa447004c0c749fb8f061e0491e872d13f634fa56ed25f1c3127ee697819b072e0ea411c830f0c0617ec2c487870c1227ec27a92230c2e186c1128d451a7234d4272868f15b9488e9118d0f044a1e1c3c181ef03ee07f4333844718dd488e69c92231a1e49860ff81ee93f7185430c861d073e0ea410b83a5033607843c38d391a1e34d40da81ff0d1e27ea92fc4e50995497611281f0a4b7034400352598f061e041cf839706421cb292bc0d10251495611481a4a4a71394710523d8f061e042c2923d0e5949460da81a2a49f386c22f8dd2a49b10a4209524b85623412924c2b304e1491e0718006a48b0a1c13752418082027a916c03f082548ae3c38783245a48aa91ec30f248248f2921cd77036a3822920c22503ea00fc6934a498f0e1e143c08a51149219b4503523d8ad21e1c3c18de1007e48f430d86131ae6381c00981b50316104c91fc1f70852199a91ecde10ad2383c91dc03f247310c420952378552069291ac7850f02149c3765233808202ec04f523181b609fa917c60d0bf6036429483d50252124404a8006a45b1e1c3c1864b0c9a2baa915ca5f0c8e296a914c0d7000d489e0ff8d72a44b01040035223844a34fa910c6ed05aa14d290fc52909b948761128d00a43708940fa5219844a381a90bc4a704a2189c34e521587520e940d381e0a427183430483cd07f5) (ReplayFast.packedGroup 6 0x60c3c0878517ce1e0c5f4878717c61ddc3ea8b9f0a9e129c31187d7152e064458586b706760bd438592f510791f5e1268649067e082434f92770f8d1f565a7804903061e043c18be90f0e2f8c3eb8015004a23b40bc8253095602e43ca87890f8e1f545858191152e192419f82088fab1e043eb802712b20094476878517ce1e0c5f486b70fa91f5e5a787810f0a2f9c3c18be90fae1adc35a8b0b17aa064407789998c1a0eac1d4807700ea010406647d7969e01240c187850f022f9c3c18be90c1a0eac1d487d711da03340208b53133201d42d2834103222c2c17a92a982ea4aa25a9cb4f01ce1e043c18be90f0e2f8c0338b528faf039c3c0878317d21e1c5f187d703222a5c32482a51c211f5e3c08179169e01240c1878517ce1e0c5f48b0b06760bd43ea8959051e1f5c3c587ad263e4c544cc531f8f0a1e0c07586d11a891f563c2878117ce154c17a878317d20cec3c38be30956094c0bc8b4f0092060c3bb85fb07560e5c14787d50f121e543cf87ef016a04b41c6807901f6055c0b789e4969f039c1d4839f04322d3a979c55302612d3e5a787810f0e2f8c073878317d22d4e54b86490c3a38425a7c7810f0a2f9c3c38be316a6188c5cf862514624b3447680e70f062fa435b86b516162f540c88a9702822d3a966c60d07560ea401280ce96a7185c5a94c539b320b7c5eec2b302b52dae35b8b0a96a70e7c07383a90f021e1c5f1878317d238143248219152d039e0738a758c361e0c3c38a750ccd039e30c80e6969f03bc4cc40e78092039c00a8d45168b1e143c08be70f062fa435b86b516162f5407780ed133225640ba85a50682052c2a982f902622d063d5884d0f3d039e3c2878117ce1e0c5f48b410d6e039c5854b418f061e1c33382110f0a1e045f38be307520e9430981e51462189430c8e08965f1e3441940e78f061e1c33380490f021e145f38be90d6a2f5407380ef01da26644ac81750b4a0d040a5855305f21eac3c4879f02622cbc518801711da2cee02e8006965f1e0c1d287870cce08441d4861303c92bde38a87810f062fa430185fb073e0e5c193858d16d61c6c5ee4a7587520e7c10a4a1387520e7c003898b032200b402e821893170ea44a6c39f042d05060a081f70c92013c03b8c8e91af314c1ee8c5a8d3320d43ff415b8f021e1c5a78699165e129c3c28b530c461e0c5aa88d714ea19243bb824d0d3e20cc3c688250fe620c43c587a1168a4b3470886b715ee2cec4a682f902ee284c2a780ef025a056c4c548d78f021e145a992cd0f062d541d4839f11ae1adc57b8197042d2cce3c887c491af1e0459d894d168a1e1c5a792cd0f062d5430686031c22191c59988d7264e114a46bc7811676253434c8b2f002a006498f88d69677284c3c08787169e1e145a98699165e188c2a792cd0f062d543bb83a9073e4cc45a080ed01d62bdc4c5833b05ea1c2c59d883d04361e240c192f29683284c3c0878516a61e0c5a08b54a6632d1450987810f0e2d3c3c28b53259a1e0c5aa8a750c9238445a0c6b716812d1630a8b44a64f01243c08787169e1e145a98699165e188c2a784a70eee0be4385883f0f162cec0bb87971316019c46b825301712cee02487810f0e2d3c3c28b530d322cbc311854f0f062d543bb93271676191c46b806b16652d163598a130f021e1c5a7878516a61a6459786230a9e4b343c18b550c1a180c70286490c8e29d45998453009201ac03688d713162cec17c82f5129a2d060768af694271e0c3c08b550f0a2d4c5a086b50f0e2d3c34c8b2f0c464b343068603074a0ebc599844d08a6010c02493310c2a38443248a7500d601b446b898b168a0bdc17a8a1315ee49a495253318c06183496687810f062d543c38b4f0d322cbc1d78b3308a6012422680430f0a2d4c3118e050c9229d4035806d11ae262c5a282f905ea253457b931781be001a34cc7810f0e2d3c3c18b550d322ccc32392cd1a711a6634c8015259a18343048603262e113422984050086185494084f4a62f1e043c38b4f262e284c34c8015259a1e0c5aa860d0c12180c1d293310c9229d498f88d7002e253494480d1089a4be422953318f061e045aa878516a62d0435a8787169e4c5c5098625259a3814997c6151c214c5e34c80150c1a182498b862108094c5e98b92cd0c76381298bc699002a4b343c0878516a61e1c5a7878316aa183430486030c924cc453a931f11ae1134229840500860124036862113162d145a0931716761adc57b932d81ce001a98bc7810f0a2d4c2a9894d01c2001a59dc7830f022d541a085a502f21e145a9877716752d163c1878116aa0d042d281790f0a2d4c3bb86b50a962cee385933310791a6630686090d32188420287810f0e2d3c3c28b530d3218945098621259a1e0c5aa8777265e4cb40138025129a235c0bb855309564c5c59985a10c8e4cd402480b90f2a1e5c3cc879b0f121e2c3c6878f100a1e844128837087a04bc2f9869b08c62cec9098b450de6144470953358f021e1c5a7878316aa191c96683a9073e323c029821914e94c5e3c08787169e1e145a986990c4a284c01288d7004e2534996932f259a183430184530f021e1c5a784ab0f0a2d4c2a981770092274605c87970f161e84098415b81f61e0c3c08b550eee17ec1d583970b4a0d042f9838d02b605ac4e84699a59a)) (q (ReplayFast.packedGroup 6 0x1e043c38c2f0f0a30b407080df18161b445a7c6b51a8902ce1d587830f021e1c6178785185a17ec1cb804102de27cc059899f0ff703ac5a7806300c2302c073866715661ad40aec64d1c2102ce0b98041002a01243c187810f0e30bc3c28c2d0eee0ea41cf83970b4a0d0499a87ab0f121ef43f780b31566057452682f704920e341b2836306ba2bb40ad8b93046e4a540cd82730382061458e415d8f021e143c38c2d004e00845e188fb04960572059c7830f021e1c61785a502e6012499a87af0f1e214c3d587890ff61e541a08043008200543c28c2d0eee18342fd83a9073e0e5c02e806511f6039c25280b901660914127807d15da29345fc8237004e12340e581a717860efc10b854f07d619143a286f9264e35220aec7870f021e0c61785a509521ddc2a78175104217cc2e48c1b0fde1e541a08609074a02e405a8015003205744b0838d25120bbc08b815a90971e0c3c08787185e1ddc30686030bf60eac1d483a51946012403280630082017c0218ab3133e4bec47d844d067e092c0ba85a513e612a4322934d1846163438a87431096186c3c4934f83ca1e5400a80b8a69b05d42e1929a99471e1c3c0860d0c060eac1d4844f008a106406592fb17f223ec4f9807d19454d2e3bb860d0c061eac42593350e8a01249a4c64508a54d1e17c8707268b04c49a1c845268320a43d2533fa67e0f7490cd2191b294cfe6c482251b994cf60228006968b189c5a2533b8f0e1e0411a8684a67337246ed845f1c0d4cde08b9288a66b0d040a5532981aa13625f3c6b726512d4e3c3878116a6188c5f34b538f0e1e045a98bc2a5ab0ea41d292d4a66717cc05a879910494c562f9816324d71ec440f481d80824bea3ccc78d0f311e463c8881c8f6321643d84c538c1217ec06a80d10a6930ee06880f293fb15cc69348d78f061e043c28c311822152c2518e1118761ddc30686090bf60ebc2728bc91bea0fec1fe80d50c42005431d84d914a6094417b869f10621e2c3d0883f02621c244b186d324d50cde4fe8619066e1e0c3c288d697ab04c45a0814a93fb186419b87830f0a1b4414e828117aa1e046da89fd263e1bba4fecdb518a627f409980d1000e4c5498fc2a904d94c561d581ad0242024c97d524b85521b8a518c3ab07aa048c04a92fa91af1b441528a3101cd0cde30c833711ae2f54073924b09e637d426f87850f0218743678d6f00264c7c0689314a63f37d4003931f026603c4997933187ae0eea997c60d07560ea41e8802b00b6022c06552ed8f0a1e04976531f8f0a1e0498ac9fd0dda284627b84c893fb33fc6da83a5072e0b8470982b502b50cde19b84f301ce187414e80d304f60b4430c898b05520b4c39e8e131bea33fc28686e2866f1acc07387850f061e043bb83a9074a4c54134861d053a18644c586150e7a07847028d991ade06d45288a53142227f42d0833705ea1d1498ed31d05194c5646b93150c3a4c7c993c7850f021bba98fc0e70c3228c462953158f0a1e041d2839705ba0b7c976c5310dd9235e306860911ae18541fd4bb58266034409248d78c3a039c30c84f30f0e1e143c086090bf60ea41d2861511ae1cf46e58e0507ba2f0c5e38bb50c4a1bb43778a290a6a0b6c0f048d78c32262a3ebc8d707d21f5a5dac5fb0c1214cc3c092ed176a4bd66e58df50a12384a976c7870f061e045e4864717852f5630a8bd49463262c39ec7870f061e0439e8a31185d314e6da8e13074a0e5c6294be3819e23ea5eac0e70c322f8c5ea924b8f061e0430e924b0c8e192c93bc98b1571492e3c387830f0230bc4c5873c97ab183430484050f0e1e143c08bd51c0a30b45e18be78c5229325f1c3a9074a4bb25eac60d0c1210143c287811c0a31741f48b53178d2e7e7098b6b886237aa5a9c62514512d3e3c2878301d603a43684b458036316a585c5350dd92a5e3c287830f0230c436c8c1c9463192c55c49e58f061e043c38c2f0c1a0eac1d4839f019e086c4808ab900a6192c647473d8f0e1e0439e47d787be372200ec7870f0a190c3c08c2d12c229345e18629003a316a3eacdbd2496368239ec6470c9a2aca0abc7850f06039407186d081cf1e043c18be90faa039c3c38be302ae19244c58a9682af1f5407387850f022f9c3c18be9074a0e7c0ab873d054e2dac708473d8c2a1f5a0abc0e715ee01243eb8b0b15ee1f5407383ab0e7a055c06b82d1000e262c020899925f60484074827a82af2bdc0ab8959808249a239ec0e718ba1f546b7878107520e9451841578fae18843c3878117c618341d483ab019a23b4129877709561a7c419878d104a1fcc418878b107e039c6698c3b0f0a2f9c3c18be90bf60e941cf839719fe4aac0b7895913ca154c17c815902ae1c2c2f9873d07192c2e00a8b45265d28c60ef8d99036628c257bc3a90faa1e04073878317d21e1c5f1839f04362a5c32493108faf1f543eb80e713151f5e3ea80e70f021e145f3878317d21e1c5f183a9074a2a5c3248e050c4618945cf8a3103ca005401293110f0e1e045f188ed0956039c3c18be9152e192461d833f049a1ddc0248073168a02e4021879515ee1e24425873e8fab039c3c0878517ce1e0c5f4878717c61f5451886250fae2a5c32486171c091f5e0cb87850f022f9c3c38be30faa28c4312878317d22c2c35b861d0c2e38223eacb4f0092) (q (ReplayFast.packedGroup 6 0x4cc07680cf181623ec2a5824f04961c2c5268ab30157188496a40a78fde1ecc3cf87830f021e1c617834102ea00743c28c2d0eee18341d583a90d6e0bd4059896102ba17942a2854b0a9e306c6058bc301c2205408a811713e6056c1b1838d02ca01e406588fb014e02aa40ac01d1a06205419b40a78f0e1e0430483a50702093c0538a4d02ca009c4f98115251102ae3c087870f0a30b40ae854f1786151460d85e50f3e02cc4b082f50fde1ecc3c18c2f068205d400e877718d2045408b89f302b60d8c1c68165049e02ac526802718812076010802316a505763c087850f0e30b417a8783185e1adc3bb883d0e161e7c059896102ba1e0c3c08787185e1e1461686b70502007440e8d030da20cdc0708814903b1e043c3801d0c1a0eac1d4813301a2033c47d805115ee2056651800682bb18843c087850f0e30b417a8783185e1adc1a085a5003a0ea41d28c69255204cc0c18c4103ca06fc52640b385ea05d42a9812c803b1e0c3c08787185e1e146168049016625840bb855305f200740ae921c803b1e0c3c08787185e1e14616801d163a1adc40e89f30166258417c855300921ddc1d2839701f603f40ad881505c21b4c383883d0f121eac4cc815d133d26660bb85a5266905763c087850f0e30b43c18c2f003a2c7435b815d000e055c6a2415d8f061e043c38c2f0f0a30b400e8b1d0d6e01840318ab30cce039c19b815c902b1e1c3c080b312c220744f980ff183603ec3c18c2f0f0a30b400e8b1d0d6e205430485fb0f8e14dc06d800700864ad44cf806100c62acc33387fb02ba039a3e3c7850f020b4c377401d8f8e00743c087850f0e30b4059896105f2154c0bb80490f0630bc069829b15da001c020899902621e7c3d087890f161eac3cb9335133e018402d8063156623ec073824b094a02e24ccc7870f0218341d583a9074a00540f280cd149a005c47d47c78f021e143c38c2d0166258417c855300921e0c617860d0c06185c3e3935d15da001c0218b4f181603bc4cf86130682262c2268bd5002a26625a7c7830f021e1c6178785169e30b23e3c29d003b0e941cf801d0c2e185415347c190464d423c6c7a3023b20d43e0401d823a00743c08787149a20543068609080a00540d5878d0d661f1a5eac17717a91f1e3c087850f0e30b405989610aa605dc3bb83a5072e1f1c9a386d305c11e363c08787023a293440a819b0f0a30b4059896105f2154c0bb83a5073e0a9c0c181310f46065c3c68ab30f8209240e0401d816600bc00e4aed8f061e043c38c2f0b4a16744cf80ef18151f1e3c08787103a27cc3c28c2d0166258417c855302ee1e0c6178777073e0e5c07d80d1025a001c3d0878b06421fc45c9833506ba0e34127824911f60174559411d8f021e1c40e89f3102a1e1461680b312c20be42a981770f0630bc3bb83a50f8e4a94559833f023a03ec068812d02421e840d3878b15da1fc41b28241071904761d287c7254a20541cf82a70396185c0c187810f0e2acc3c18c2f0f0a30b430686090c060e941cb8405023a2f0c35a87d718160f4c1e884f5193a149c17047c7835e0a043c08787103a27cc3c28c2d016625842a981770eee0ea41d283970d660a943e38ceb01fa056c17086d3268e00549514ceb99d620fe009818c8f8f0cdc35987810f0a1e1c61680b312c20be42a981770f0630bc07d80d1025a001c3cf80630f12267c2d28341269504763c187810f0e30bc559833f103a27cc40a8785185a02cc4b082f90aa605dc02487770c1a18241d28397080a2f0c3eb83d107a632740d38aed06ca09041c687ef0fe21e243c587c7107e0824383873d0da6039c170884b023a001a64ec7830f021e1c617833f103a27cc40a8785185a02cc4b082f90aa605dc3bb815b035a03f41b18c9d11f6092c00c838d025e1fc4986c8410f41327630683ab07520244066481d903a3274003521d933e169499a8b41025936663f8838c903b0eac40e4c9d8bf60eac1cb930c902b205492d87870f061e041d583a9072e010490e823725f62bb44f9807b11f6017c02e80e70cce1cf49ab8d98902b1e043c380b312c2205464e921d000e1e1c3c085fb07560e941cb80d302d60b744f980fd02b54d761d2839f01a60a9a90ec7830f021e1c61786030bf60e7c1cb8041008632bc4fd83270b1a338c5c9871b184532769ab8d14902b205467687870f024d5c64e935d15da48742448688a6bb33b49ab8c9d0f021e1c1d4839704724d6e2448682a6af1e1c3c083a9072e01e49ab481599da1e1c3c083a9072e205464e9357846e4d5a40acced01664d6c10e8815016602ec0149359835e068240ac8150c2e4d629adcced0f021e1c576868524394d666228ced0f0e1e041d483a503be33ac0d98a4ca6af088c57653558f8e21343ca53538f0e1e0430692d30d114d462d085f293a305dc4e848158c1a18241d483a503c6100c00e47fb8c1a180c19b8619089904463c788148167012405981110f0e1e043c18c2f0eee1834301800700861fec4cf81750b4a0d0499a87af0f1e214c9a68d450e8a0cdc322844ca69b1e0c3c08787185e1e1461686b50d6e302c0768b1c82231e1c3c08785185a04440878c1b02b61bcc36c8d4897f3089c6ce47dd90b21f72059c3a9074a0e7c1cb80b325551fee3c187810f0e30bc3c287fb185902ce05980070f06) (ReplayFast.packedGroup 6 0x184c229821b17d2014c55c4af78f021e0c035890102062d042f48251002a1e14618801d0eee1f0c41b869d0cd22bdc0cd81d714a6235e17b81c280d7040c128801500da1e0c3c0878518620eac30683a901960094011804914a6258c17b81770aa601ac5e18c1111ae2ae4033805d1342001c5ea813106721e94590882926ba1f0c0c181c491af1e043c18be900da00743c381f70c96199c46b4bc38f021e0c0358be90f0a30c42a9804900da182430184f501aa001c02d805d13422ae42d18bc280d71e0c3c087851862154c024806d0c12180c02f806b00d2001c55c89a1067a2f5460880d509e92f562cf8bd48bd300543c187810f0a30c400e83ab0c1a0ea42f685e90956128c4808be901960094011806b00d2012452989631572268417b8bc3867a2f525a0c1030807183430483fa84a300743c1878104a2094c52980251201040e3c1878102062d042014af78c1a17ec1d4839715ed2d0608187850f0e04ac69a864303ae00ac5e1925a963b05b44fb41038f061e045e48015075617ec1cb816f13ee2d044b18103163a33f2081cb410f0e1e1432181d7020600ac5e1800682071e0c3c085fb072e0eac0b7810313ed2f0e30683a90756032c3c387830f0217ec1cb805f00ba010c5f48613091a08dc39e8af30d124c225a0c7830f0217ec1cb83ab02de27dc0b9801d1792129c00a87870f0a1ddc69a864303ae0774010890104a62d0405b879b105220dc5a7864526552d3e65587830f02262c55c81ff19a52d063c1878107520e5c03d823715e5040e3c28781074a0e5c06a80d318a60b743798102963b05cc3c187810f0a30c42a7801d0c461ddc30485fb05f203fc60e853b0da64d143844af7892608f44094987847a2bca409c7830f022ffc00e8af30cde1e0c3c08bff0f0e2bcc344807f19ad1fee41b87af90521e6a3d6c253095602d23d5c7850f021bb23c7c43b08a62fa20a5c2f705f2294c013896280db01b40a544038266258a19bcb550de60402036c06d0f5905560aa810301a2048a036c33707520e7c03684470423187410b406d8f021e0c19b806b120201b44d080650092084430a84028423183430182110899100e00e84ab04a605e43c187810f0a30c430185fb07520e9400380d50b1230a42cc81451a6a1eac312884d269e294a192c01d0f061e04306860907520e940f2840314a62d145e4414b9332052c02187fa82af07fc6b5414b8d66266402487830f021ddc30185fb073e0e5c003815701aa034c30c8af71572261c1a081750b4a052c3d7878f10a61d0438a83250b16204a57bcaf71a71040e3c187810f0a30c430485fb074a0e5c29b82e1183a056c36c81031a092bde30e8a9695db07fc6b24ab383fe355a54bc1ff1a1d293629481228f171e1c3c1878b01cd04063c18781152e040460e49f382ee0be42a9812d26861c2a4cfc8290f5d04060808d0493330cdc306860302b925863c187810e5923ee23e84269187036490f484b8f061e0430185fb103b1cb42c648159a9a0c6468c48138f061e0455c8aad26322a0a053c7870f06039c333873d014d1fbe00e87850f022e5c3128a1a8f5b0ea41cf861904311e4e3c1878115e62b9c98c8ac8814f1e041d4839f191e0864053889300aa230a053c05100a6261a00ec7870f02180c1d5839f003a029c0a9899e8f17199c39e8c8e8f13349c21a8c6e828f05d40a3437f909e1e2c1bf414782622d040a345e580fa334a057c175015d093e0ba8715015f15dc40c87930f52051a053c0a701f600743c387810bf60eac1cb816b13e6093c61185c318de17944b087810f0a1e1c61682f90aa61e0c61783410b4a05d400e87770c1a0eac1d481470f561e243cf8821026217cc00a80af17c517963c087870f0630bc1a085a502ea00743bb860d0c061792127c7830f021e1c61783410b4a05d400e87770c1a180c12789610bcb4d340a38d450f5e0cdc3c7885326921d12127c0a70f021e1c1cb85fb01f60eac0b589f301fe1e1461685530ad21e0c61783410b4a05d41278c0b0d6a051c3d6878b099a0dfe40984ea849f1e043c383970bf6029c07d83ab02d627cc3c18c2f0f0a30b43bb86090c06154c17c80ff1836133c29b858b0da61c5412786b309e9093e1a085a50e824c94383415d8c32114a053c7870f021e0c6178341014e1e242d287ab016705d40a340ad8e7a039a055c6b705ea0a3a054c6090c2e1012053c7810f0e05d43c28c2d0f3e029c4b0855305f204b2053c7810f0e029c58e883d0f0a30b41d483a5073e0e5c05492ab01be4d340768d0318160a9419b854b01560bdc526802717861854425800681570e949a68d03066e007463483a9072e0e7c95587810f0a1e1c61687770e16207447d804f1566198c10d40a9803a1e043c3860d07560ea405488fb0266033a054c7810f0a1e1c61680b31836151441087b30f0630bc2d28175003a1ddc055837f05de056c089813313e617242f98165015a02a462040ab907a1e043c380a7163a1e1461680b31836151405587ef0f0630bc1a081750eee0e7c1cb838d269a1c1c36c815b022627cc1ae8b9304e60c82055c7870f020e1c127824b149a2acc3c087850f0e30b43bb934d026602ac38540b38f021e1c0538b1d107a1fbc3c18c2f068205d400e8785185a1ddc30683ab0752045408b89f302b60bbc1b1838d269a)))) (q (q (ReplayFast.packedGroup 6 0x1e7210dc5f324d60592103c1610aea1e443dc4155873a0e6c25c8069019d04fe3bd859d0d761d12080c0d509e6136a035c0430841015602a806b0082040202ac6030c1a0154227806b008a04063c18781073e0e5c00380d306422e64396881480ab1e0c3c083ab0c060ea41cf8be914ea086455c878b00aa054c4d040a98c360852036c60d0c060ea41cf821908a2029a035c10100d601b43c187810f0a30c41d5860d0752081c91a832501522404066801507ea0552054c101015230cc00e87770c4204fc5a780490c8a1eb43fd932a840f04040368cdb0f061e0430486030436331209fc10118ca1e3c3098cd282070854227866682030eac2fd839702da01ac081820707ea0eac3c087830c1a0ea40668901072e27dc03d8af3046e1e0c3c089f7020601ac30683a90756081c1fa80cd120201f45ff83cd183a17243c28c310a8a02a41d28609020204fc068812900f62bcc00e84ab02f201b43bb8603073e0b440d382a714a62c84309823d01d613d4003898b1342137455c8339083a013c94d844d0b462fa211ec0a90f021e0c03687851862304435c8d77030a49da080c7810f0618341d483ab00d6040c10383f5019a2404054806d0c12180c2fd83a5073e0e5c4b18337047a13d400b825114a60a9c0ef87c70bd205bc29b89f7020201ec5aa81a715e517a605483a5075201ac081820707ea1e043c189630c1a0eac0668901066e08f400b8a5303be01b41cf86030c1213d412882a726ba17ec1cb82d102da048219bc7830f02258c03583ab0bf60e5c06a83370a5205b409143378f021e0c30683a9075601ac081820707ea033448085fb074a0e5c0b789f700f601f45798bff079a30743d580ff020231145aa801705ca069c52942518f021e0c590806d0f0a30c460886b91a89081e08180a900d61e0c3c08785186200741d585fb07520e941cb8d350c4a294c0f28025004e24044b1820702de27dc03d807d15e62ffc90a83cd066d081e00e80a907520e940f2806b0f021e0c012890104a217a400a87851862009c4b1855305f227443c7877702f204c43d28829106e1a6c33481e1072e03440038207242a204c1e68a30840f08ec0d64103820600743c187810f0a30c45e486231a6a05563c2878700d6184c3c1878107a20f4c321801d1792129c618854f077e188c1f587ff106a1e8c4008829106e1fd4422806d075618242fd83a5072e05540b789f702e61c0c06a8527040e317c09f8c6112c61bf409842078f061e042fd8397075605bc4fb817301521e14618801d0eee0e940eb800713160b9455c8b55049a0bbc1b1869f071a1cf4103833d040a2fa44d0806318e91c0e05487830f021e14618801d0eee183430485fb074a0e5c29b823d0da64c9c0eb870905ba0e1c069869f0d3a001c4c5873d0cd22fa420c849082ab01ac1e9806d0c12180c0688529047a13d409980f3265e001a081c7830f022f24054806b00da1e14618801d07561834304860307520e9400a80cd120205e412980a50032006c4b18a53027e07941e983d10a52045408b861313ee2d5427a82ef06c630440818c9309ca3222081c0d1003a1e0c3c087851862188c25380a90c1a180c2fd839f072e001c4c58043157212442c486690e5649f41938331173102a63c187810f0a30c400e80a91792185c08140a98c1a0554054432599b6332c37c8cde847b01b462f87830f0218243018c57043713d42728c1082ab060c3c187810f0a30c400e801502aa094410d80250046294c4b1862505ee17940bb85530f1a04c210dc1550bd2094400a806d0f061e043c28c31003a1ddc1d48397120205e410d862514a6009c0e58963047a367c17c85530262274466d87a50f1e20a441b83250d3508f63c0878302aa1e14618801d04361894529802712c6072c48081790bd2094400a877707520e5c3828703026227443d287a11052210441b8797016e1e3c34d8669047a089c579478f80921e0c3c0860d0c0619149878453134201445f4421b8f021e0c480817902aa17a4128801503061e14618801d0eee086c334869d106620e441a87f90f461f142f28a53004e258c17c92f28bcb0bdc0e2421b80d605541fa83a9072e086c0e5823b0351086e7038ccb0f061e041d4839704363652192c669043708a44c341558c2e00743c187810f0a30c45e481038c4634d2035c1030f021e0c30683a9075601ac06689010c120ff40aa8bc90c2e1f5a0aac60d0f061e0430183250c26114c4f28be882071e0c3c083ab0bf60e5c58e81030c1a0eac035806d0f061e043048603074a0554021800707fa034406a8bc9027e13d43eb80f90c2e4d720aac7830f0218341d483ab00d6033448087870bf612345ff807d198232ec22f868319ad052e021807082071e0c3c0814b02aa27dc081800682ab0eac97d414b8f061e041d585fb072e2c7406e8c5301aa034c3d5815482071e043c1860d07520eac03580cd120200743c385fb00860184031848d1572199c5f48bff0c961792035c7810f0600743c28c3100d6188c5e4860d0c1218841fd406b8f061e043c28c310206052c0818251168217a43c0878300d624040bc801515ee20a43cd80b90f1e20e43fc87c50f4a1e14618821b14a6009c97989628f1f012400e87830f021ddc30686030d3e19143c7421b80921e0c3c0860d0c060ea41cf81c50306) (q (ReplayFast.packedGroup 6 0x1d0e3bd87428d371dfc34d47eb8ff21faa3e8c7f90fa12036414880c900320a440047b790521eda405c83510151f3641a87cc8f9320d43e447fd90821ff23efc8410fbd206e426881a900b213440247e5909a1f9240cc859103117ce41585f2904720942f94821904617ca40fc8210be51fd640f85f2871b1fd41c647f38fe60e320afc17302bd05860b9816082c705cc0b140b782f202da0b2c17302c91c0e3c08702864b1e0c192470583021c1219bc181066d33e61a292e4827f0cec09f47ad82f21eb2678c17d260133be0bd92fe99db1e6c93940cf8302033a064c181019103360c080cc81970604065415382fa054a0b7c17b02dd05ae0bd816a8d5f1e1c35746ad8f0e1ab2675c77f242d1d4e3c187528e271e1438947758f021dd2388c7850e211c3e3c2870e82db05ec0b647738f021dca3b8c7810ee11d463c187508e9f1e0c3a7474d8f061d323a5c7830e9533061a892c4994741945da8ea0993b1a1c1e7868d07ae18aa3f8cd911b26070c1c687f10f7f21043df4c41988209c2637c3d518d31154632c4310821310618781ff247615a46204c618862194c2088c578d1a115434347f7871a17cc96887f698831cc439a84310ca92ae631784958d1a1a1a0c3c495030e46848d1912b234a06d40ff92510316062415482b900160a048358ea901a204cc09280f509ee137c264418795723104159924903d6061a620c223043a0acc8a1913f22823edc924830f03ce3104629c6e3099a1d542b48c16988313dc2848c132271125624a8c40988b07fc0f84c41807e30b48504c33833a30be009818a985b004c00147ed871a0c6c3f187ec8ca31fb41c644958ca242ac159849498530e343fc87f698230acc928465198220acc9248651183f079c0d24c1d808202ec0394651a4920c3c1598495215a00fc0f8821d247615a460b87550dbe068c312865118371cd43984c178e5e1cd43288c158d1a1a12609c48907a9304615990a9092b00fc0c3c1a304da061c001448f892a17e42474c0b807a499a3e5c8590f952ffe27b84cc96171bbc16d8b0a97eb1e143c086ef05522fd25e4c7850f0218242fd8bc897f303641704bf584e2296c2664a598eae1c8a4fcc9f914b629625f4c01d0f0e1e0c5f44bf38e6e382252cc7830f0229625f4cb6f0e322fda5f1c7850f022f7691b86ee83bf1e1c3c2860d0c120ea41d281df07fa190a5eac29b053a187a5e4d2210ddd2ee66f58a331c492e8e3c28783178a1c5c5dc49cd939a01f446a4ba18df21b8250ec787143a2e8c314862517412e8e3c3878517ea189c5d14bc38f061e042c2872a9483290470d4a058f0a281250ec7870f0a2872505cdc91c1614246f94a07861e49b2502ca051416281c31189fe947f088c5fc4a218f0a28fc5104a419b9a14246fd4a3f8f0a28fc9328a4097671e1c073866d17352dce2fd86090a761e146e68e0707ba2dcc510ca3f1766189451049fd93fa34ba5dbc7850f0200746138625148d2e9e30185fb0b192d3e5a78ce295172a2c52d878302b62a2c38c8b46970b1e1c3c1801d18421c645c34b838e6e1c8239ec7870f021cf2565c7830f022b2c52d8b850e2e2e0a5bfc64701cd02b66f58ddd0eae02b25bac3d7035e190a565c7830f022b2c5bf4a438f0e1e145db8c1f0c52290a502c7870f0a28125b9ce1b0a263402567cacf16ea374a567cb73159d2b5e5fe8ad70cda2fd25a1c7870f0a305c36b8b4296eb37142868cf096e714242898cf8947f1e1c51f4b6d85a204a25a9c03f08292b6e28583ca8fab2b6c67687d5056a360a555c7870f0a1e0c5554acf9c02142c6824a3f947e49945d84a518f0a1e0400e8b5314a2189c5e34a0b8c4a189c5674a098f061e045058a090e2e280a502cae9140a18a45664b558a260f2a5a7c397074a0b7c66b8caf19be32d43ab8bdc96831b5c1384b218f361e1c3c08b6f0cda2dd258ec2a904e12af63c387850f022afc5648ac515862af436b866b1c352b6e3ea82b3057233ba51acac30e322baa519c03f0f061e0456d8ad90e2e105250eca33146a188c50e4a518f0a1e045a98a5095ef0ac41384ae38eae19e2520c62314812b2e609871918292ae615981a4955730ac525862917812a2e3c1815b14eb2c9438b8b2894b71c7438d805494b327e45f9871917e128c6707845f1b9527e63c1878116da2dd438b8b7293cb00fc20849a1836a27e24c3c78100aa2b9c38d8ac89067296c3358a58902729dc4c0805111691ffe3358ae28f730ea403c839704760e7c19387b90ffe2afc1138d3e8fff119c69f47b98f061e0469f822708ce2b6c3e28ad88f131c5c54043ab840607ca0a0c4070c060e7c1d5815300da183422887870f060e5c19387890ffe1ee446d898d16ca05045b447ff8f121834203860308a21e0c0f387b915aa1f1638c8d4c8f13101c3c484070c0617ec2c6860d08a21e946a647b9880e1e223d5cc910406383a3d2ca770e3a2a3a3c4c7891a711e8e53d871915551e8664b84351c2d1e5e3cb879b8ce219bc00e47978f0e1e4c3358ac30e3a35323c8c29b01ed1e3e07387870f061e365e5878b8cd62a2c3248bcc8e7b2b2c5d3866d17411c1612f80ca8e0717543ba46cd8cea189436f4401827603d21ffc3ff0c0e100234ec4b50b5218422f4c77f0d390cde25e80ca864b1b342d8874e84a3036c26e423d8f62) (ReplayFast.packedGroup 6 0x7fc632845520be10242664c17a6de062401f8c1726d631a41e84c17807e07fc0f981f124f20c3c10e8c170eaa1b8c36e82ef00260d6c38a818f03160cbc1358243063634449b953758ad213329b5c3d707ea4daa9b9c7e525b920be6758741264620ba9b7c189007e14249b7926522414dbe27b83d307ae0fd401f926526d74a9474441898cd21914146936b007e19a432284070986061c9b681890c3e3c0c069829d000e09f4020936ea6e31b8431481a2a6df281c7cc4279861e0aa413f4189836a07fc928818903e60aa4140830f04f14dae3348645080e130c0c3936d007e4daa9b6c03f040610d49a8856908254dae8548f0f03fe07c411180d326d348947d2536783fe063a9b2c22303e1477e9ab91dea6c702ec016507f8a12143483f8431082613141db83d707d23aec0e59361826600ba9afc3e107914d460f98655061e306a962c03f0862104422a83d107ae0edc272861d2229350693983e3007e4b1497d821d03e235049a886f90c3a43949abc3dd07914d46370842d269f0aa4987c1af0355350601f92fb043a07d418781f1040207ec11a92ff09861b4c30e92e90efa1be437f87011a823eac2188413082215bc2b5845508b64c3c3fb8e9d062a4352962c03f0a1231bc30e843108261044262845521ca0edc82f86f907d207dc36092c51ced4d361f48e76a697072c0cc53498df21b02637c4f718dd49ce9399106a68f00340015343863a09f2939c3e32686437c28492fb046a49ca9a2c2fd05c14d0e01f93358c3a319422a83d509ee4c62997c56701e94cae255927ca633364c884530f87aa0f442ab86b10a6e4c063b58682a5ff08bc0e381a8a58b072c955c28103314aa60a880f6a54b10c46acc00d07710f8e1f18d58a53707fc9544d59a53642b2431d12910c63eca629c3df07911a560068e5a87c74a9494d803f258a4aac62981fb04024bec10e823503ea355c1548359035606bc21686ff0e023e648518c0b0efa15bc2b586950c5e0f741f18d590fed1a563be8694885b1b7431687550d1a192c2168682a5f706b40d482a90dc61d543458685259f12c49674c53a58a00fc62952f388aa1b8c968c7550d154aae95292c5253600fc95581fb04024b4410e823503ea0c3c7cc8d091a1a4ba437f870108621044209846508b615a42b587330fee1d541ac86e2a5d31b8415481ab035e18c431683d70c964b5621683d08d2b1a543fb817302f2020465252d1835a06a415486e30eaa1a2c3428475259f099496f52ab807e07cc0f8830f043a4aaa962d29b256b1424958d2b12145318601f81f1043a3182958c4f7007e31ba955cc17035a492e3aa924a982b1b7c316875518294aa60df800b03154a9694d90a898a707cc0f8830f043a314c951c2a903594a6e01f81ff24ef07c410e926aa4e70f2c2308fa4a4d706a4933c1af185d49962188013077a1314209523b89ee340a5f3c1f3031e0c3c5f352378ad21cc2910c2350351487e1eb83b898af07c42088653043a315a90ec3530ea5485e96d81aca30f0aa48b3c1f5043a06b28b1c3d720cb11541e8505f83e2194c24ac21d09290026052800900b13a86143826c9d3b035c168827e9c0306bc10e81a89883003c0c5428da17e42f4620828c9ba7034c9424d9389ca1322620cc411b22132234bc69703f6194a6c8c61d1b0f13948614c41807e142485b84f70c3a0f4c1ea83d708aa105420884c51882430a6c1c13301e536061eb83d09aaf0c3c1884d3584e21b8c18787550e5e1a0c39a868d0c9d346615486e09a0b1b7431587550d1a1a0a681c45507a93406262922c9947080c21a865498831be435e86470c550a36146909e8a0b0f54216c45508210abe35d826e851b42fc157803f03fe10b40f881f3043a0d8428290bd21820c3c10e8715182e0a345a1c7550db90a3637c8701051a328c0c4428d865e0c6c3f392a70519141618782a90a12143436c8c410a0a2d0c8b3906519fb035c13f4c4199fa458a216c1ff055e00fc0f881f3043a0c3c680842d18a6430260bcc170d161fae2b48455082910b60ff803f03e60c3c284850d0a0a10b48328c4122cd14166c48d8720be458406b827f04fa0b3c1618281031e0624007800b035e3ca474e829702660eb40628028885b141428684fb09ee07fc01f81f103e60d6c10e9279085a06246518b42885b0c3c38a8281065e10b413e80d7206910b66c083d508aa1054208856b085a0c6c3f585f29a03461c8b18c5319fb14348318c4181ae488c5f3c28104f90abe15790be90c711841e547f18d362cbc41143118dc613343aa85690e650abe01f81ff03e2310415582af056a07fc01f821d03e60c3c13583110312063c121800b0fe22f9c26685690ade218c65186dc90c749e438a87550ec6305c4318d9b1851328e31284310ca52f9e15484f70a121b646518b431d3a2ed482f4b4389ee31a464e49f38ad2306a42cc5a90b151e5e2b48796840f05cc103484d82ea4a6a0a1c1750285210617e92e8906b2d0c00e482b8efa27ca055c33b015520a63be8be68c7b1e1431e482585fa4b3a3fcc78525611c2e3be870a8e131df4384414982ea05220a2c17502891d863bc87608ec71de43b147078efa1c1a39fc77b0e7d02e60bc80b8816b05e405a469f8efe1a7a098c177026104b60bb812c825f05dc09747418ef61d023a2c77b0e89))) (q (ReplayFast.packedGroup 6 0x13dc1e94463963a06b20c4c4f70795061e0c38463105e00fc0c481f12702359e208864b0ced06260c38463105e00fc9c1818901aa10d40c3822708c60624417803f1ace489469a8f1c9acf34d47da4463a78e449c0c4882f030e00fc0f881f503f60804187843126fe1044916845508c611642b4930507a20f549bd83d709ee1dfc33586e30dba0aa41ac82ef0356359c0eb938d056a48c49c74d679ace0edc61485930a9617ca9e3d127043a06b41548187007e4f062188411277b115433893b987aa4dae27b86e2a24f06244178187007e10c4208922d08aa15a49de81f526fe0c3c9bd866b224e4ee426e84f70a521b8c15482b9056609fc8255127a24e4dac1e853bd844a427a744c00d1d114ee606c8c692065062641781889d1b117c6324d3588be10542b484dd09ee49e2417c03f030e07fc6cd4187830e20bc8564d03855209ea431c529260a0f4c25793c689ff0ef426f84da830f13fc06a8d03030e13fc4178645007e1b4c6b193c10c2a48e42b484db09ba137c27b93bd1d1a302c9dc81d7035206ac2188c65046a0aa416884551a6a218a9dcc431076e0f7c71692251c853a3621883b727960f5c00693b91d194f06322861f09e64f22681c18709fe20bc3698d030c2a4ed406a803f2792137c9e0800d279710c41de4d0389fe0354322818709fe187c01f93c90d92340c39884dd061e13dc0fa821d25f54f2626d856924714f1e1e984dd07e24e2a9e0d3b11892312c27884ed27814f169cd83b8a787136c26c851727154f069c586110a4213729dfc7310e5a0ddc38153bd899e155429d85f50ed64eee399872b06921d4a9dcc1d726c14ede1a787529a0715a42678d0308294ed61fa81d707a20f4c0d481ab0a2e19fc32193b386021c3a9d8c475275f0fb41e853ad89e64ca29d5c45508ea0f3420a84050ad2157426a535181b609f26b0c3df254934161ea83d308aa0f5c208864b0c5532960a680f0982b1be40d481ad035e0aa460a42e785521b7a171c2e707220b8a0c3c82f215a00fc6828c65030e118422b84ff0862104c2b485bf08aa20bc6b1935103f608046b082b3194a036c8504ca5855a0adc1ed85690862137427b83c907ba3294654c00700823c0a652cca9194a1fdc93e85970c9d35866b093a70a2603648194187830e20bc85153a789ba13dc9d344ff905e06260c490a687b70f6c27f83c89ac335840d2512580e209541a882169ac7080c21a8c569ac308749794d05905e427a22dc4f70791061e4178189007e44942188c6508aa104c2b48187229636049d141878862315c101803f18ca104c2df856908aa062432283d107ae0edc95284df0b264ac422a83d509ee0f441eb84071ac635847908e8f07ea451c0c38d0501a61be437f800709d601044088fb908b6207a9d4c6f905721b829d3c1a50dc6087496853a58372068a08dc11b02d544964178189007e44942188c6508aa0f4420983d70ad24e8e1db93a189be4ac29cfc0d509e2136a9cec6f91a0920be01f871503fe20ba9cdc3d725a920be00984310826195432983b9077a063c0c5859306761aec4174c0b88c2302c1e593998ad213dc26e53978d9e187a9c5c57b0b021842958c0d509b549ae3988753071e1dd21f1c0d509b90626218926b031200fc1f18c6508aa117c85183d107ae4e2c95290a907ea39c21f1d2b124d6062432283e3099213949cac615215d4e4e0ea82c703554e4601f8002a563142493592b0a71f4a94745538da54a396a9c5c68f26fe380431752e98df24ba2925c03f082607c40f986550ad208741878735035a492c397538981a248929c3c68f0c5d49ae0ff8189007e07c410e81ff24d54e1611781d1035144863878642986718ec0d5435b856a3a820c4c43106b630cc38a8189215a0894890803f082610440f881f50ad207ec100830f26f61dfc33586e305660adc156831b0fc63424328512189ee00fc282938498670d6c01f81ff03e207cc1878431082619542b487350e5e1d548908c330dc50d6e84f8189007e07fc1ad8d9b83e210c4932435b83fe191401f828d1b361884218938706b607c29c3c1ff094f00fc0f9435b86b6004c0c7818b0772194c19782f10486129c93e5385807e4e0e208938188be428a9bfc03f0d1e19d420981f50c9e1d542b4830f0e6a1cba9bec2f90fed4dee327867526f31cd43aa872ea6ef089c0f852b58ade118c20a527988be0f2a1e2c45f07894996208866f0ca53546005800288cb00fc111846524d9307e93c81a4982f088c63447ed8566307a0c4c189182e35443f68c69857206923f6d2b51aa2318410081fb24ca00fc38a81f5061e31a485187ed034a0aa413f80d7206531a663483d107ae0fd49528e7088cb4dcc0d2846505660adc156831b0fd21f943db885b02c21d8c04086dd02f21df496e52b5a4ca4ad26aac7b7071935469328c6104064ad4111821d1aa20f241e584551f323c0c1ef9241017639c26a8d265043a00fc8518c6907a218cc34347ed807e0f2c22a9377043a06940fa82b3056e0ab46aa8d510fd9307e60f8270a6ef1a2c3aa86e305664282979d2f307954dce04281a5082a0d8c15982b90ade0c6c0b087b70fd14dbe11181a4a4f30adc15687f6a4cb07fc6305121807e499262bc03f18ad34464058822982f00fc9b78c171a22448482fc4c900060ecc1e44d11807e) (q (ReplayFast.packedGroup 6 0x72c0d44bf99ea6305479446bf8c8a00fc2188c65082611542b4923d0d161a1c1ea83d10ed6145c35884bb074e1afa05ec0bf017a00fc10e81871ac6191463081f70862319420984550ad21a2c343876d0d1a193c39a87310fd2065413292df096e12fc5fc80db04f60aa49d34bf986420d1c03b8f0e8fd31cd4398821d0d161db40cc834305360c8205ec0bf007e061c10e861d0fd2358c32286d3017a06a40d692fb0392065427b8bf901b64d4426e85690e52105422a868a97f310c4632841308aa15a434584dd0eda2fe205ec64522d63cbc632846108aa02f47e747e98c8a1fa48c4843118ca1154345868707aa0f443aa868d09ee0f5c32786dd15731ad41db47e983524bec0e5842d09ee4eac1e946bfa73e1842216c68727060f42146c16b014502fe0c3828d085a02fc30b91f88b230d2c12a83ac817f10b414680bf030e00fc0f881f503ee0c3c35f917f086248b42b493590b211afe0c3842d051a02fc01f81f103ea0c3c0fb8431278e48b47648569039616460cc861d05021cc48ff873527bd10b66fb842d017e4d640c3828d085a02fc01f81f5061e07c410081fb03ee19140cc86bf0c3a0a042188c65245a15a42df87310e6a0d3c3a9864f0b221dfc24e87e927be37f48ea83db183d1fa63bf8def0bd2473c41b83db104d1afe0c3861d040207ec0fb8645007e1b4c0cc8c6f0eaa1dac2188c65245a11542b485bf07aa0f4439884f70aae0f5c39a834f0ea61b743718537076e193c2c8877d05de0aa415b82b319fa152c24e8da70fed10b60c38617051a02fc0c3803f0d7e06bc0f8842d03961fa46438c65278e3ae455c8461046a4f8a643cd61239d1fa630e89f30fd24f1c76549f39d8e1fb66329163254910b68bd8c6508aa10b48b483dd0c621be430e9180885b18741ea918109ee10b235fc28d017e061c01f81f103ea07dc18786450332187414086bf25fe06a40d5823504660aa417d87ed18de1d544f986df0df240449f491d498df1ccc39685ab276d27ce3aa868127711fb66f88df308620eb4209834f246d1afe8bd91810df210c435f89f308251fa697486f909ee3412232cc89190e0eb222ecd2f1a560eb2146c0bf030e1fb430b803f051a07c422e81f521c608040fd871518de10c491684110ad215bc3f48c6908c90a360c386170c8a00fc1469273258a07d4871803f030e41fc30e8d57055206ac0d783dd23be216e37c86308fdb061c30b9373193a02fc22ec509007e1c540d081f103ea492c1e581a503f608043f6830f08ba0aa415b82b9055a0c6c3f187e510b61d8c36e877d0c52194467d8cfd1b554f6e159819ea6e7327405f8187007e4f6c9b981f103ea07dc1878431245a15a49ac819905021cc439a90e527cb13943615373817e327401f871503e207d40fd820126e6080401f8431082248b422a85690ade0f5427b87e9861e1c5439987310eaa1cd4371864f056e0acc24e831b08de20343f453e1856609b29b9c03f03ea4dcc0d2845505720f5427b8464a7bf1be435f53db8c3a061a216c6f90859490625b92de993b061c30b8c9c9a831814307817d030211340384d0182fe18140be860b09ea03ca14ac295268532763228d41051902fe0c38617017d04562ad8532817f045410e8187007e340464e8d6327be4f949f0822318ca3e8c1ee845507924f9c21892a5076e137c05f92331e1902fe9ed8e351d560104069829b01ea028c089827a817b490405f80bd25be1a1a9f5c13301e94f869f28ab927d24f8255cc64525f606a40d78ab918c94fa62308c64a7cb4f94632846120154f7e10e803f239e3d2c632845527be06a434381af03961a3475c83e90c5d32768fc91d318ca0f7422a8461193a403a9f3c4550a260f0477b92a52466398a9f2cf611ac2319422a9232a4eb49d42ba4ab988aa0f0455c4d619ac23b1a9f1d00b1c9a0f7495253e1a2f63cb47e68c6507ba115495293d4a7bf45a41118fef24664f1c75c53dd8552068a9edc2b3034606e473d53d983ee07ca9ebd2331d714f569198e9e9a033404871850926ae441a9e6c1330055340610e803f1ac64f3468093d107920f2c22a83dd1e1e48cc9e9c3df1cf94f4686f8f0918ca115491993c71ced340628490df007e3c246328d0107d211549198e76a79f0f748374d01886234041db53cd8c8a350414682231f3e14249e4c3c9271f0f747d2524b8a120f2208acdf7022937e625883d09bef185c0c34697839a06a208ac21d007e4e3c08a869722fe088c8078c6508aa360464ec43107724a940088ec924663d9234bd38f022a37e48fc8df7086208740d682a9035206bc01f8715245a104434b85bf08aa0f441ea83d709ee18c492586e30e0208041b38b43a57a1d8a08ac21d030e191401f86d30c3a4f2411181152016404463286f908aa327434584f716854f260c3861d0c8a00fc2188c6508aa0f441ea86870d160f5c27b868d0eaa0edc36e92fb0c9e1ad48c0538fa71e4b129e3c3e925494b169628186a71f19146a0828d0446087401f938f0862319422a83d107ae0ee49528fa900223a049198f12a71f061c322803f0da6187408a843118ca11541e883d7076e4e362728faa822b12241e883d50d0e1a2c2ab86b109761dac202826504ce14dc014811501414e0e13286b0a70315a4265512789120f44358868680b3080c02c482f87ae) (ReplayFast.packedGroup 6 0xc3c39648af8c1218341fd92f10bf610f42458c7b0e7a089c45783dd1995320663d860d25e217ec21e848b0c36313a519cdd707ba3832502c6090c1a0fec97885fb087a122c63d873d0fae1e1c3018a05115e28cc2338cbb2466113c073866b15a522be304860d07f64bc42fd843d091631ec6e488af0e7a1f5c113933f1976072c6404a058c1218341fd92f10bf610f42458c7b0e7a1f5c22f83dd1466486450282270396332c640d233020531ee9788e0718f6186c6b94c7ba5e237341ee80130c3238641dd84df09ca37ec22dc45b26512b363968e1e82071e1c3c1860d0c060ea41cf8102887b4bc43c3878307520e7c309843d0c36288c10a86670852313c5664c5b836a06bc0d48d9c989f0e7c1d482150c1218341fd87870f021cf45f18c4103fa20ce568883314c131066b583dd1ab52f8e64583dd19012b463cd87870f022a643368a9c959b37347038d731453004c5d94a238086111c2114a0583524cfa457ca050f36287239ec7870f021cf43cd8acd0cd62b4221ec5fb0c1a4bc424984550c120fec21e81af0c3622bc5118c81141e356a511ca25191635ac507c1fd188122be0228447115d280608c816a93ff00dc0f8443d887a4bc422a81a913fe2f8c5078a23243228a45004a238c1218341fd8787140a294499f866d14452f8e6e68e07144b0f741e349ff8c1218341fd843d0bf64bc424989ff088e28946488dcd1c0e00445d9c3dd077128962fd860d25e2124c30483fb13fe06a45078a25243228a24ffd2f10f0e1e0c1d4839f0cce186c4ff8214945311543c18781082e1cac5f18e0d15c6382a512c6090c1a0fec5124a0f8352182430683fb087a36546c48a0507ba2ecc2238c7b00220ee221ec5fb0c1a4bc424980450f0e1e0c30483a9073e10a4333861b042a0fec21e88af13ff283c0d48a29005a27fa514cd4f1ad635cc512c2251409283e05d81a913fe312c6a781b91ad527fe4ff8c5b036a313a4ffc1b3037e365221ec6090c1a0fec3c387830852199c32287850f020ea41cf8407008a120c30d8619042a22bc21e80bb000e1f5c9ae89ff145228945138a23141e19b48fcc6b71c3110f602486090c1a0fec03c843d005a1f5a457c3a9074a079405d802b00e2201606e8006887b1e1c3c18a23144e22bc25185a10f5a10f44028794a3bf01c406e80288d031a043ba51cf86021c428c4c153069a03d28c0c5b3068e054a8bfc5a70b1945ee0b5816d22e3034499e507f81a64a42765c35104313b2619083ad058207540d54dfd84b61ab26fbc37902d9366e2ae8555079d361e34786529acf1d54339462d8df218b2644c03f191127ce12c80ce8557061c30b80bd0556361c2188d9b007e319422f8455086233ec10e9265040627cc9e38d671fde4f5c7a549f3a39e402c7b0923313e5361e05e82ab19f600fc2188c6508aa361c6cdd37f21f1361e218803f043a08949328fcd22f6080c9e393d51e59359e9de8d31843a4a8a2c9c0d704f90aae6c380bd19f600fc6cd8203055610c4208845f1f3e437c9e8821d26fd0aae1558d9b040602f467d859308624dfc7878fa512b2433a2c9c03f043a06b415493c0855702f401f82ab1b3637c46b3845f1bed0aae01f80bd256a366c0fd82011be207d46b3830f062a115422c83d509ee132426685930ad210249bd937f0efe19ac69886e309c20aac3fb4d9b9b3602f26f8c21d03ce118a6c3c0bd030e361c05e803f044a07c46b3845f030e37c46fbc43126fe437a6f8c03f044a07c46b384550c3a0f5427b9319099a10249bf4d87807e319422a845f216e18741ea84f71b0e13226f7c45f0821373e0d781989b3700fc6cd4da786e60b826b1c3d707a5358628492789aaf08940d04335866a34163a0932325b933f628684c899f700fc64ec467044e32266b381f0990f10c41de841318c3137c2b484da98af0aa40d540bd830e185c05e4c1f839a10b658e81aa817f0acc0d140bd885a00fc6328431082615a422a80bd017e4e8c1eb83dd07a2438a5fcc2b903451fa627b86ff89be1362216c0bd220d0ab614d9350817b061c30b80bd017e00fc15681f5061e00fc21884130ad21ccc39887550e6a193c06a84dd09b613dc26f86dd0c460eda15bc6bd09ee137c26a42ad885a02f405f803f03e207d40fd8201061e10c463284130ad21cc439a864f093a06941549231056e0acc1568dab24f910b605e80bf030e00fc2188c6503ea104c6b1856908aa10c418787310e6a193c3468687085a118485e82351f4910b6218830f0e621cd432a81f71e1e42f486f80d5046a4bfc18784310c3a1914203842d18de1ccc39681990af61cd40e587530c9e0d54346868308ea033435fc44d00ed10b621887810d020f441eb92a5076e137c6998e7d07de4f0a10fc5e102d902f605f821f0179088622a83ca843f1afc10f8221043a061c322803f0c3a10c46328c57082611540fb82010ad216fc343868d0c9e1dec2cb87e908aa1a1c34681af085a18b431787010dfe1be41ee849b1b9e1fda35fc1870c3a0874322803f0d7e036c2188c65082611542b4868b09ba136c3aa84f709be4bec36e83b70df20f5c1ee83d122e11afe0c3861d1ac60874322803f0d7e10c46328c57082611540fb85690d161a1c3b6868d0c9e1cd4398832107360d0c1a392df033212dc25f81af00ee18bc1ee8bf8982b))))) (q (q (q (ReplayFast.packedGroup 6 0x28563c18b85192a18945228719142932563c28783178f309438c8b88977b1e143c08c2714b62e5a5ddc3a9072e06ac11c4ba3992a0f4422a92a31745040e55d861b02052e8e64b871515761e143c086030bf637ac37c8bc70b1a2e8a5adc7830f022d6c5de87191775325664a8c969977004c1dd4c97957628d430c8de4946b056c10e8a34992b2aec3c38781192a37ac95184550d06493a64ac15b043a1e1c3c287830f021be45e28bc70e3207bc0fa81f7000228243334c939c0e0f746e64c418f0e1e041d48397047208dc241868297c738345e18df324e613243c2878109ee1bb45054abb8c362aec309815b043a1e1c3c18c950cce10a422388af07722f8c6498c40992b2aec309815b07520e7c10a8a2308aa07dc10e81f1007632546658a251975325622a8091192a0f1c6904c9583ee182430683fb0fae310461781af0059324e0fe89fe95fb072c3eb4ad78df21b7255dc61b02b61ffc1d483970476011423e8a2307a2108c4578a3987ae282621483b8915f0ea41d2839f072e004c00892ae8fff1e1c3c0847b0d051e5e0fb8c2e887b11541e3415b8f061e04978843d02b6186c30988af0c3238643ff8e21147211f4504879719b6325c7114a39915e18640ad861b1aee4bc470c83a9073e288c10a91ff1925282622a847d0f2e2b8a3ffd2351bfe1e043c286ed09ee1e0c1d483a5099a15a43958e2317ea36ec3e38d9f03c208943ff48af887a4bc43c28781115e282470d92350dda339c6fd4a09941210f445786130d661e143c08e0b246a1bb46f9927314212826697843d115e004c55d818f03160a0414381af036a28240d48da094131acc3048603246a13d456b84e514120eec1eb8a3895af36a43e38d8e957734bc21e815b115e004c3c3878307520e941cf839703ee07f43338429088e0ef464a84e5246a1192457cd2f02b64bc43c38783115e2bf461781f703fa199c2238c90915f056c21e88af15761be456b847d195e06b40d482a9035e1b7c336862c9577184c0ad843d25e2089c90c8ccb035211f45118aba915f34bc309843d02b6186c1d4839f115e36f45118215191647fe0fe88329b7b1e0c3c0845508fa2b8c6658e0d192f00ec6a748af9a5e056c21e87870f061be44578ad715c611f46de8ce3007607c40fb81fd0cce111c64b4dbd8f061e145778d2f00261acc0ad87870f021824301872b0b0a105c27a866715be07dc35d818e9a5f184c21e815b0c364bc43c1878107520e941cf83971ae634bc6bd8d6b0df222bc56b847d195600ec11381f515c60c3c3968d7c9a5f10f430d87850f0248d43768d6519cf13dc6c94c5b8c12180c26784f494131e143c18a0897731394263415b99ce1e043c1815b0e5615a45dc89fb18b63632673c7810f06056c395872d0c36040c21e92f10c1a180c2fd83a9074a0e7c0d681a90c2607942c4929501b609cc003804109220f441ea8027099e03d20adc15b0c3635fc00993911bd9316e01f87870f061054916879b15952fa601f81f50f3610525dcc15b25e21e0c3c08de11c3e1cb4395830f0ad200fc9ec87870f0649343334afda5e2316c8ff47b98f72335a0adc15b25e234fa570c03f0e3207d251aca35007e1e1c3c1922d159748fc0f84a35807e27f652d81f493f31d5c38a86030bf627f451a866b13f22ee491a8586946b1e1c3c18a3493fb1e6c3368be882b7056c38a87870f060e7c1cb8327109627f452d8717172219b456349fd8f062e1433689fd1581056e38a8397073e0c9c0ad4987a646207a0adc15b0f0a1e044c386ef04fe48c406b8aca930f056c5708afd05a2261c565c6030e2a17ec2c386090a6e2b2c6a48d2f0a1a339a4c3c15b15fa06a4978860d0bf6036c9a88dbd1096261c3cd89f9245f48942484dbd8f0e1e0c3068603089e4ab43334afd8e2a180c2fd8d15044a16344c34ae182b61c5421e86030bf648d41698587130e1e6c11292e894a3034c13e49fd8cda29420adc715073e0e5c191815b15c24c9c15489fc95c336f46f5831926322b824fed359246e36923eac2a7050e2bf20adc43d25e21b4c3ab9373035a056c3ea922f13f94dce38a86030bf60e941cb82e113fa0364294858d09b927f638a839f072e0c8c3c086030bf6161c40a89fd17192b8657092a2a6b310f499387810f0a1bb427b82a9246a4b1491b8da8a6331e6c95152fb905e18c2974d2a31b192b5e45787870f0a1e0456b52cd844a0692962c57309994ad63358aeaa54700fc3c38783082210542148a5b27b2199a948cac114a31c645724a398f0e1e14528866d180e28e43148baaa4e737cc2728e08a4872afc570c7870f0249cc5644abb808a11f404f92cd07a1002601a800894132b7c57086b715751ffe711924314111e5e1138cda8f271e1c3cd87970ffe1e4a939c66b1585499670687571c1548de18c8270a3ff184c7034dd789ca0ef26c4c5fb072e028408f816a887b184c21e4caf844e089465748338f0e1e044194c81a61a04c263dc39f072e0c9a457c79b0f0e1e143c08ae90cd62bc221ec60d25e217ec21e848b0c120fec63d873d115e28166ed83dd1b8522be63d86090c1a0fec97885fb087a122c39e87d70f0e1e0c01f8a050852199c0fb843317c648cc45781f0940b182430683fb25e217ec21e848b18f61cf401f87d70f061e045028a33190248cc4578d4f83ea) (q (ReplayFast.packedGroup 6 0x4d449188a83246a11f4172823b14c606a41138195042e262c53087c514bd2a0e5e18815142619a406d82070c1a17ec99e849294c7040c6698ce319be1d5c00e80550d1e1cdc665861519b5284e1038a13083a4a02509ca13040e029c5e186090bf61094002804509ba34fc23d93530a7608745908b411505284e1038bc30f0e18345098a6316422a5c03c92d316b308745a0c03b03e92c863c38781102a1f1c62086851a7d2a5e5318a131a7e2a0e3c287810dde0aa4103848326a631043e382711969298e50980a70bf6081c20b86090a760f8a509c7ff1a7d0ff638b89de840f2f0c1cf8397064e081c0538397247a2f0c08183a9074a0e7c69f881501b64d4491883fd246a0b941e88a63267a08ec60a8a1294c748f4306860907520e5c202863b03524cf411d43fd9786205406d923d1a7e029c1fe4a13842e20cc4c5c103152e34e21fed23d0206183430483a9073e0e5c1fe83fb0c2e085c0038045008608ec522883287fb040c1fe8a1325f248f4081860d0c060ea41cb84530846011411d80cb106600b40ca8a4487fb0e5c91e81030c1a182430183a9074a0e7c94492f908a608642118045047620cc63d8a44840f029c2fd839702d648f45e181030f0e1e143c0860d0c12180c1d48b2114f608ec022809d084e108c22980bb000e134c06d86ed07aa0ff4531923d0fae2d5c30a8617040e07fc55d898b1af5298e5318b5c9317040c3c08757003a0154324898b15052c8691e8d3e883307fc0f941df8e6e2d82053cbc302060ea41cf839701b2029c91e83270832077c40a933d047629ec97c87aa94f72c849214a6396b219ac5b141df814e036499e81de8833036497c841894ab269c4198a55116a01ec66b441997860e5c053839f064e48f408187870f06183430183a908a6086421180450476077c41988151c1e29f4540864714ed081e1cf83a90206085c1cb83270f0e1e143c18781074a20541538a79150629f453f8a8114c619ac8fc40a781b203ec5e184c302061e1c3c1860d0c0617ec1d4839f072e31d4294852b189e0c8c00380450086106420e881525a605b406592e502a6029c1038103148a185c40a839f072e0c8c3c3878316be2e445c3921316821c5c519420794ee2a0453d89a70b42170438b8369040d2d7e40a839f072e0c8c0818783148a2d7c30b8e051b96484c1ee8b4096bf192c3248b6896af040c6e583df18b92d0640a839f072e0c8c08187870f0a1e0c3c08b5d16c22d8c5af8b570c8e384c5a08db498eb036463a84dc93a300644e84c4f8a52313a63ac41d000d313e5e1839f072e313c16883272461313e3c3860d18824b4c022922883bf03645e1860d0bf60ea41cf8397247a4c1411d816d064e4d449188c7505a2045c63d8c4f03be48a402180cb191700a431d802a989f0ea41cb923d047631ec91e80070086313c69f4c7ba47a18343048617032a0fec01787d70e7a34fa63ac0d909b203b40914bdd842e01ba5dec461078d2ede230930a975b00fc4fe8412974f1e1c3c1864b0c9a2f025c2c7870f062e6c3248b9c87871b541e14b5b8f8e0b446f58b5519e92c760d48d8c95d30ad43704acb82061e1c3c283a9072e08e49848ae89577040c1d483a5073e0e5c70b81ff1af9291698881ff040631d251ac1cb005d287e1d4839704721e1c6cf8e19086208945694a15886237b24b0c4311a4d212e22a83d114611b763ab86dc82072aec0818d2685cf004c1de415b836a068208dc3d70f0a1e0c55586270c46293a081c1030236115450a411b9b02046a081c61302360f5c0ad85fb07520e5c30d87d702060b9c91e823b008202ec003802b013a0436086816a85cf184c08d83d71576056c30685fb07520e94246809105ce078401642e7957618342fd848b2676123208dc2e702b6183430483a9072e184c425896108aa48f41e8823b080a287c020811a943f2aec0ad821d0f0e1e0c30686031916113c33381f713fd046e00383d50bf60e5c05d811b013925861738613157628546ed484b85ce184c55d8ddb142a2aec22a923d26711fbe3c38785175a287c3128baa8de7069c37742e785ce1bcc3f78b1d264d1fbe37982690fde258440a47ef84d20e7c1cb83208de70b9c1cf83970de60c9c55d815b0f061e041d483970e5615a43f787c7047227ec91e8d8d08aa2d4a3f7cabb174e3692379c2e71576056c1d4839712c2212c37982390f8e28d46d246f385ce258442587ef1576056c3c287810c0617ec91e8acb148a48d40d387c70b0e36a43798da50ae60f345ad4acba47a0b9c4b0884b0fde188455d815b0c1a17ec1d483a5091a08d430d81e09097056c10e87850f0236fc3e38bdd1b451fbe55d884b0fdd28560ad821d0f0e1e0c01f8acb08210b9e50a8bb705ce186471142e7942a2edc7128b8502b608743c387830df200fc0f886310c5607dc0d786670852104422a923d1c3e2eec33582e6976f2e145d3c15b043a2e8e3c18781007e353a5c2cabb1a4d2a2e154828104f528565d187150c422aec0ad860d0c120fec5228ba718f61fbc0d38a8b142a2aec5db8b8519292ede55d87850f06296c38b8b95170b1b5c51a8dea942b2aec38a8ba718f62ef451a8c970df237aa3f7ca150fdd29160ad87870f020ea41cb823926b608da3f7c7ef14b62eda50ac7870f0a1e0c50a8a5b0e2e2e445ca86251431) (ReplayFast.packedGroup 6 0x11f466b803b0206383c3c181fb0daa2da407384170e562ab40f98a5b1c3d07ee0ab87ff07520e5c27b82010f0a0f5423e823b19ae0f4c1eb8a5d147e06a40d7863b0c62381a0abcd210f12080405387870f0a1e040fd868502ae1bb45e4925909ee36dc5fa8e1e82af040c10087870f0207ec3428e0f014e055c3c486090bf614cc52083c31546191c3d18d73080618545908e1888071e1455287871546381c2018623150d1e8e30686090c2e0fec6498a868787040c70787870c1a18240ff86491ae6185c1fd8c93176107ee0ab8789014e040c3c3860d0c12180c62089fd03f60f0c97a850903fe19246bd861d0c2e0fec27a925314160f745d543c38402040c3c387810f460f0c70747a383f617ec30480a7188227f429987890c1a180c0ff87a31af6187430b83fb09ea494c70583dd17511e8e0ab81fb0c921e1c2fd8609014e31044fe853303fe1e0441a81a707860804081860d0c121eac6b980430c2e001c1fd80d116e507ee2fd8609014e31044fe8533043a055c10087830f0207ec5208aa903de0c3c38c8acc83f7029c62089fd043a1e243c387810d06120c3d1850903f51e8e3c087870787088434141578402029c3c3878102ae1e8c1e186848f471e0c1cf83970f462f2492c8db70646387c18c8a808f471e0c30485fb0a66290455343c38f061e1c0ab8785156a015410080a70f0218242fd821d188227f42998aa714821b54341848303f7119466f41578402029c08187870f0a1e0c3c0860d0c12180c1e181570c3a185c1fd84f51c0e38149398baf0d0a07ec6068c0907b20f7c3eb8c410bd2072c0cd8839147a2ccc46b41578402040c3c3878102ae18543d18685244e383a3d1c6030c12029c27a878902061e0c2fd8c410f46384427289fd0a664bd460149fd8f0a1e0430485fb16151e8e10e86030c12029c27a878904021e1c3c1878103fe35cc6bb8683090613946558c090076192c5e984170e5630144fe8aba82af040c0ab8e0487871e1c3c086210f462a5c341868508aa31041e186210c1a18241fd83dd00aa040c3c287830f022f143128a27034e1bbc5308b2c878731043108789014e183430486030c3a13d41fd83c30de7188457e811a878701543c287830f022f145d783c30c4a494c3798a26952f1e2410080a702061e0c30686090c06383c0ff8d730c3a13d41fd8e19192613945d747a38c42080408187870f061e043068609152e1a145758e0f03fe35cc3d1864f07f64cfc5d34a978c4218343048c410f462a5c0d383fb15552a5e3c187850f0e30ac02a81030f021bbc5a68a618dae2d7c70947a38c421e1c3c1860d0c120fec5e08afd15551e2605382011bf61ffc6e287810f0e1a0c2418cc5020637d4342821d08aa11940ff8d650c2e28946f94465807607c2100c0a7040e29843c4820108ca1cdc3d18dfe88cb08043c48207014e11943478df30c2e2bb2232ca610402029c38a8789040e180c2fd83a9074a0e7c1cb864f0852080c23280430b1610923d1c61d15d908063c48a61040e040c54b868f0f46193c21482010c3a2914021842516c2108a100c20714c21e243d18a970d1e193c00e875d0eb6029c1004b6188aa15a433b81e70e4108063c187850f0e30ac304860309ea30240fd82010b36152c3bb84e5086e0ebc61e87f705ee18ba3d1ca61040e2a5c347801d0eae1e2439b87a31c4218745afc1ff1af52ace22a92d68f471a3c00e87170f452a5e5308789040e2a5c30a861715661cdc0ff8d769567298402a87570c062a5c30a8609014e13d430b8789040e1e1c3c18ab31c4235ec27280131812192c1de4ab3952e185c5308789040e029c3c287810dda13dc5fa8b5f17922aca5afca610f021e1437684f717ea1bbc1548a970c2a2d846dd87c716ea2d7c0d24b618f021e1467386ec95b301543c38783256a2b625afcced08fa32ba54bca61040e029c3c2878116be1acc39b8a970eae382c37686ef09ee0aa45fa8daf0f8e2f246ca9255034a332c23e8cec96bf1e241038e090c3a055a3c4ca61040e1e245b48b5f14c2029c1038789003a1a3c02a873716da2da407387810f0a2d8437684f702061834301861508a6010c5fa92691b752db66f986151bfd1e26053820714c22db438a86030bf62f0c6f9868f0f12194a5e1c0a7040e29845b687150c0617ec30a8dff0e6e19543c4c4290b161e225b6cb6114c2081c5b687a30e2e19525bacd950c2a367a3d1c7810f0a1e8a5b6ca6108521e242b487810f0a2d843d1cbff0dd91e2638a81030f060ea41cf8397084a010c19382190f46296c3c44b6194c2081c5b08b690eae35225b4c01d0c8e01525b0c7870f0a2a0c3ab80550e6e2d7c30a86171aee004c6178b7507712d7e00e868f0f0a1e0c54b861d1ad6004c0c783bd0502137c3684b218026375a54bc01d00aa1a3c5f94a839b0e382c32a86150e6e3882530c7830f0229843958d4c94c315a410380a70f061e0430185fb07520e941cf83970b161cb44fd8a6108b9298e13a800694c30c3c530861d1a2a343c00981ff031638040f74a61899613946a24a5f93f649643e38d1494270114051498b81ae2db2103c1031a71029e5098669040e18342fd80a70926011494040a7814e2f0c5098207246a11f453187c5844e2d02053cbc3072e0e7c1938a130cd2081c05381030f061e041d483a5102a))) (q (ReplayFast.packedGroup 6 0x40c10b80a70c1a17ec24582070f0e1e0c30187ff15362fdc325844d17991ffe0ab839f0752040c10b80a70c1a17ec24582070236180c4158157073e0ea40818217014e18342fd848b040e046c3c386031532191c3ff47ef82ae0e7c1d48103042e029c30685fb0916081c08d87830f020e5c3f78d5f1b8637b40ff8833177608e441a8a9b153a2d6c38c832314f120d610380a70fde055c6af81ff1bda0e7c1d48103042e046c3c3860d0c1220d439b8de50c2a0fec99c8a050d1e2a2241ac7870f0620d23f7c157040e046c3f7879b08be356c01f8c44906b01543358ab08fdf055c1cf83a90206085c053860d0bf6122c103811b0c061fbc5688ced105719343ffc44d0f1d1fbe1038c8902351e8e00993308de713941dd43c38f061e04395872d0ad20c3c5f441578206029c30e861702ae384470286f30f460f0c26f84e51bea48d499480d51c2613dc2948cff15d236d45d0829b1a050f0e08d861d02ae040c30b8e05014e1bcc3d186090c061fbc27a80d50786040c30e8e110d820a043ff81988787180c304861d09ea035408d81570206185c70280a70de60f0c3d1860d0bf60f5c31383d11492124404b80068fff07dc08180a71bba0edc1dd84330002323c00381f10082089c66947ef823618740ab81030c2e381405386f307861e8c6ee860d0c064a7c3c287810c1217ec5e88c0f147610cc335866d0c4e323c5f58adf0fde124404b8091080a477c00347d781ba01c23d1c1031c221e143c087a28787055c081861d1c22029c30b86f31c0a1e143c083c30f471be470986ed246a13dc3c4cd931be90f0e0ab8103014e37743068603253e187470886171c0a0f0c2198c8f0de617ec31583d707d20f4462e936309211bce0818e051bba183430485fb09160fec5188a1c82af029c30b861d0236055c6ed868f0de6376c6f287870f0a1e0c30686090c0630ac55586f907f637ac91a8dd909ea139460446f3814e1834301929f0c3a379430b8ddb0d1e0f0c3c187810c9a1cdc6f6872d061e07bc36bc21d044a2c721e1c7870f0a0f0c5ef8a2b0d6a18a41db41578c1a029c301929f0c2e187408d87870f0a1e0c3c081571c1210c40738459067e382c3ab8e0d0e5618945f08bdf08061b5462d8bd68c4b19b45d14459814e185c99c89e4867f1e043c286ed09ee185c30e92351be649cc264415788621a3c00e860d014e180c94f86170c3a1e1c3c287810eee0f0c5ef8a2b05ee18a45cd8157187a08045e7854b0b3a0cfc71087070dda21149098bcb0b961164413433f85ee1d5c3af8d87067e0924682420189be0eda0abc7870f0a2ae45ef411b814e040c3c287830f0218343018de11c1e055c70382011c361bb408d861d253e386421883c30e6e387c395872d18b60c3c2018649094d100e3c3878517be1ad45e743c38f0e1e143c18be1145e18945f2420182ae381c0818e0f014e37843c387850f061834301844d0862046c30e8e190df22f945168bdf0c92189c54983b7032e1aec583411b814e37840818e0f08621834301844d02ae381c3c387850f0635cc30f801327960ee426f811b0da20a040c7818d0c9218a45ef41fb970a2a120abc7870f0a190c1eb86171ae6004c0538de10206383c21883b8814f055c3c48201014e040c3c187810c12180c1d4839f072e085c30e8617032613d40fd83c30e561cb452f856906422b743c387810c1a18242fd83970ffe1a0c342848307f614cc620816d17c628844c58ace83f708043c48157073e0ea408182170c3a185c0c986030c12029c27a84030bf61c542c581fa8807040c30686091c1e384470287ff09ca0fec6e583dd0fdd0f0e30686091c3e388c70687ff09ca0fec51987ee83f7180c0ab839f0752040c10b8609014e187427a81930c2e1e2410087870f0218340fd83c30ffe1a141fd8dd11b92310427287370de61fba1e1c7870f0a1e0c70c8e0709ca1cdc6048c0d0c4a28f20fdc60302ae0e7c1d48103042e1824053861d09ea064c30b878904021e1c3c0860d077e0fec0fd86851c32381c64984e50fdd07ee304860d02ae0e7c1d48103042e185c1df83fb0f12086402184250852064c30e80a70bf631044fe853303f61cdc7108e090a1228820fdc15703ee19520abc78902ae1ffc10081fb0786040c707878708061b5c5488aa3087632440218423084a0f342b48a89075e131a36bc40302ae1ffc10087d70f121e8c70d81fb0786040c70780a70f0618242fd88350a6e03ec46b8c910876004407386d714de045c1de83b9126e1394311882a91af029c2fd86090f461e0c081820102ae1ffc70781fb0786100c41a87ab0a6d20d655386471519100e0ab87ff04021f5c3c487a31c3607ec1e18103014e1e0430686090c0617ec229804324b614dc55486d708051f5e0ab87ff04021e8c0fd83c30206383c05387870f0a1e0c30686090c0617ec55a8aaf154a191c29b8a9308a61eae021925a8f47055c3ff878903f61e143c086ef0552100e264878904021e143c184df09ca38643688281053a09b46db43c3820608043ff8e0f0f1207fc6b9861d1b2638620fdc1030402055c3ff8e0f0f12029c3c287810c1a182430183a9072e13dc3768e1b07aa0f4c23e8cd7047607ec0ff8d730c3a185c27a8e191c0e101427286f9182a28fc56f41fb82ae1ffc10084f70f021e143768e1b07aa) (q (ReplayFast.packedGroup 6 0x1e143c083a9072e2bc45fe823b00f202443d688fe878b040c3368ae10789134600d81af014e18343018103003a113470786171ade1854708845900261e1c3c286090bf615b45df8acb075e075c6038b5709ea0f441e984d1245d15b635b818c88b31e1c3c2878301ce11645f082f717bd1166081866d175a0f165d18e1685ef004c35a83bc83f7039c3c38a910cd610420ddc1031ade2914617401d814e006c08187870c1a180c1d483a5003a187422681e503c20cfc0dd8e0f007e07ec5228c8f242e10cc90a80e714ae19b454841fb82063814707860d0bf60ea41cb8c1d05ee124411d873c8377007430e81fb037635ca0fdc3c50d1e07ea1e2c01d0c3a35ac0ddc013037507ee00e861d0c1a029c3018103089a0cfc21881fa837700743c2878303761b44140801b035e06320ddc01d0c3a137c0dd811b1ae506ee00e861d067e137c218860d014e180c081844d037607ea19fc3a9020625320fdc01b07520e940f280a702061e1c30685fb072e2a445228c1d092208ec3c7879b15a506ee00e861d0d1e35ac08dc0132795007600d80a702061834301801d253e065408d8e071c0a3824218845901ce055c19f88d68237006c00e81950c1a029c301929f0326040c08d81bb1c1e10c40ab83c50c4607ea1e2c7850f062f943248a928377046c00d801d0c1a029c301929f032606bc08181bb078a0f7417b8dcb191e41942a2c039086610421e2c1030f0a1e0431886f91c261bb427b83c51b9648d43c442f7820618342fd83dd07d2372c62e820587a2307424841bb8236006c00e81950c1a029c301929f0d1e10c40abc7870f0a1e0c5f08bdf0d6e2c1208dc60d014e180c00e929f0036040c7088e1902361a3c0e58a1e8237040c3c38e1118be1a3c21883e91735026608181ff1c210076081861e8037029c3c387850236081c0dd801d00aa1b5c347866d0036190c6448dda8037081c36b811b003a015433681bb19120f5c10386d70036192c08d801d0d1e06ec3f78157014e1e143c18d5f1bb618546f2801313160eec0c784e50d7237645fd83cd2651006e08d86d7040e1a3c0ab80a70f0e1e1400d8d5f1bb6190c1eb93128037046c00e80550dae19b4103868f0d2606ec3f78157014e1e143c187810eee18342fd801b10662f3456a8a2f17ca12441e6809905ee1bb45ec89e30daa15142e3817306d235ec384883b108e215c6148761040a2a0a00dc01d00aa046c36b866d0376029c3c387850f0618342fd864300362fec5278aef178a1244048802d168a23f200dc7870f0a190c00e80a702061e0c3068603003611345ce401b8236081c36b868f1872007402a866d0d2206ec3f783bf014e1ddc2a7801b0d321894706840f0eb615b4411401b82061e0c30686030bf60fac2268bcd15aa28bc2488091003623aa36bc01d03761fbc10380a702061e1c3c287830f0218343018bf70dae1bb41e686431556376c218844d17c11b5e30680a70f061e1c00e81bb17ee1fbc10381570206180c41a844d17c210c436b48358f0e1e0c4198be10f061e143c38c2b00aa029c081861f16d6190c36a83cd183120ce05381030c1a180c226401d83761fbc10381570236029c08187870f0a1834301844d106a20cc30f8643115e00744fe843117be2f2c1e68bd70daa388439b83c31c4927f63c387850f021bb41e684311795235e31292649067081c41981bb106a22be32389e4906720cc3c087830e5615a441a81bb040e10c42074833803a185441a860d014e180c081844d03761fbc103815702361e1c3c288af24ca20cc05387570e2e2dac20748af803a185430680a70c06040c22687870bf648d42c388af1c1a10c438b8bda915f180c05385fb246a161c3c087850dda00743068103089a1e1c4578717106728546bf8013106522be3c38bef079a290a41ac8350daf185408d8207014e376c0dd86d725ad20d605381571abe004c10381030f0e1e1441a44d3814e180c2fd84d30b1106ee08d80a702061e1c3c1860d0c0611340dd80e7115e19ac5f041bb837610c410348af8236081c30680a70c06040c22688d702ae27f40dd846708aa1fbc30483d107ae101450e8cab077217ec1cb88af008202ec92d816b0139287630680a70c06040c226878707520e7c10b8a0b83fe2a424fec1bb0fde081c0ab87870f0a190c1fa83d7103a4a94625481d88624c4a3ffd2cb104106ee08d84550fde081c0ab80a70f0e1e143c187810c0617ec1d2839f186e357c3ff80550cd6172c6158a4b07a20f5c0dd8ddb0c2a0fd46f28c55036636340d5898b18121ae42728b1b1bb20a9c9ae8273103a136a4c5c0a702ae357c3afc013126d06ee3c387830c1a029c3018103089a2f8421b843900261e1461582f70c4206ec30f875f126f137c1dd475f8d661e0c3c28787185601543bb8c090da2152c14088270be62114383875f031e081461447ff840e046c05381030c1a180c22687ff11af19ac5bf47ff814e055c6af80130206081c3c387850ffe20d66f2861f0c860f5c1dc864d0026063c35d83ba8fff029c0ab8d5f002618343018103089a115410387870f0a18546ed87ff0c9a20ce5158bdf0c520ee23ffc0a702ae357c3f780130f0a1e0c0c782810da2137c6c083ba8fdf081c0ab80a702361e0c3c087ef0e5a0c3c3ff879b24c220ae6af845f1ab51ffe0ab839f0752) (ReplayFast.packedGroup 6 0x142c2644a8789be03ca542ca8115070bfc0d54a8180520cdc51a4a7b8e9a1d4c2fa85ab0eea1cca53cc40507a5293e5278a7908ce11a48c84a79a34e11848cc4a6f86fa178c0b64a6189be03d252fc5ab0ea129761bb877294b74d2c17d839694af0a7c0cc4a55a30203c2527cfe51fb6117c7ee409184b202440654a4b87821332524c5d50e521dc24fdc37b13f529163418a438d16096c96f4a4187a20f54231c5d108c528fe21983b8946717746fb4a3187d20ee2517c5550a7528b625d86ae9457158c3894a27846a06b2510c3df2329287e1508ca4943b14c4092428b849a0a2a50ac4ad0921282e37786f50ab21c4a502c7df1b3127f61ef83b893f7177c34049f9861204824f1c5730829266629183e293170f741dd49618b0a13724a6c1d70351118e2ab846291ff0c0430c8712823f0dd408f85dd02dd23ae233841491af17842f1868a915f0f342464863830205fc431405582f605fc02a4863839600a2425c17d02fe034c946483b8c3a13d241ac03b000520ce0be817f01a603ca415c3dd0c5d20762aa88158bb20eb23fcc7670dd91fbe394827e8fcb1a1434592cf03511f1e2c284248f7310c44f247af86de175c0b546d987921b640d147ad8562068a3d2c04508491e8630987128f371ba49d947878c921e1a3cbc5590e211e4e2aa84cf0a6d1e3e1a5834507320e3c17093510a6d1e3606c852b09b11e2e18587f88f130bd435b87068f0f093434d47818bb61e023c2c0a10f07177408f837502d51e061bb86eb0ee11dde0dc86308e7b196431992de8daf18543a9469d86ba1dec0b985c30b2e1c6c0b187b30f624c8c3f286510e820a0c18d46938a620f52348c5dd19dd18962b387128c231a84343460d8b5216bc26d46098bfe053c27880f701e60c1494446038086111421141d583aa17ee16481aa8037006c7644591803616422c3c01b10c5134e00d93c289a3006c9c5446380361a7222cc01b25c5100e00d92ea875b006c308432b80360eb2194c329071e0caa1e2c13903f10f0e214845508450ea694480f0874b00d4001439f958e2b2438b8ac0872f072c0d5433f840627fa17bc5cf06d24bda13ac2752529081e2e783690fed0816267858883f701f44f241f9817600aa0ddc40b0005055e429899f01650506323864914c9007600e8b148207087423140e78df218c49a786e0815b06e40d040a7881e11545ff83d4813300cc001401b814e349c00d8207014e258200dc7810f0e006c341806d88aa279200ec64914d1006e073801b0c12007431d860d080a072c053806d13f636341e18d9c80db029c00e88330036039c0c987810f0a1824306863b07f601b41e686ed080a00940e583a9072e08e40ab81031a7e050404c406d81ce006c304801d0c76183420281cb07520e5c11c802507f606543c18781073e0f54036809f1b12001413d83210e5a34fc40a8a7a80db1824306801d003618ec07383fb07aa055c20281cb07520e5c11c8025032620cc05381030f061e04301839f02a6011c036800709a61cac1938d3f0f2627e40568dec82af039c00d8609003a18ec306840503960ea41cb8239004e00941fd81950326187441980a70f061e0430185fb074a0e7c60e8073092200141ea80f509ea316c91a93050e560b94193827b169e205451f8abc81cf007400d863b0c1a18241fd8103014e006c0d7801d07ae18ec0ab80e71bba4e1c6ed40e7803a029c3c0878301ce1cac396830f0ad20f5c5f4815782063784707881d1ae5039e1cf83a90206085c00e801b074a18ec0f2802503c2029c3c287810bf60e5c19380e70dda1bbc91a92ed0f8e13dc1e6921502d620546c48a5514f62aec6f092c51bf5039e30185fb014e16341cb839f064e006c00e863b02060e941d481e50c3e085c0f0883307ae183430480e7183a124411d83d5035a040429b82d1102a29ec3dc8de081cf180c2fd858d072e0e7c19383a90206085c1d28a45133234fc04c80e70f424c4c6be40e782061d5c5cf87a4815b040c3c387830f421e3470b4099820602b46f6405585a2048200ec01b003a064c19f401d814e040c00e8ddd1bc2006c0d7860d0c0617ec02a861d0c2e4a7c0ca8de51bb61a3c0ab843b190a18bc1f48a05040a315202ac103014e00746ee8d5f03fe499c00d401d814e040c3068603003a185430b844d00aa02641cf83a90206085c3c287831c3235cc21881ff152a0bdc5494099803a185c1cf83a90206085c02a860d014e180c2268615003606bc21881f907a2039c6bb8099185d039e2188617073e0ea408182170c1a029c301844d01ce00fc0fd40e78c1a029c2fd84910c06040c22680e70c2e0e7c1d48217148a01040dd866d0c9248ac048807283f3039c3c387830c1a17ec245878f0f16282c41541bb8c1a029c3018103089a1e1c3c1815717c24cb42014055803a185c00d81af020635bc3cb801b003a07e40818e0f0c2a029c3c1860d0bf60ea41cb81bb00aa122c5d28ced16ae2b640eb823880ab01540818e11014e1e0c30486030bf60f0c70b87571c2648d427a8df50b0e13942b98c0483f3040c42541bb814e040c707801b035e007430b860d0c06113430a8e11037613441e28d6f08b2012400986210f0a1e041cf839703f215b455b81e7172e0f0c19341f98206383c1e2842b0026006c0d78c2f03f21a7c41b87af0ada)))) (q (q (ReplayFast.packedGroup 6 0x237c2e186650cba16642a6807f11c6128c152881f042a49fc024814483bb0e743028d4b030205240b0829d0e9d05266a58181073a181447088f706321c6468b88f50e9e0a7452840af83ee05f46a5806d074606041ce8605074e0e540b0874f015e342c0fe8c6d00ee111c692857302021172057c39d0c0a352c0c081610c3a1d3a03fc8db0e3a23b2036cd3700fe07fc685806d029205f403f81f7015e060403780330086349403b8429082105260be80af00fe07dc0c08d3700de010465080431a4a119c0a48d3c80ff0e741d3807f042e0774036416182c21c6c38b88e882c3239c38e890080db352c302839d0ea201b469b81810c3a350c39b88e7063205820eec07f073a0e9c10b839d0c0a18745cf41619096345a0a4c9f50e6501fe057804900da05f403f860b0bfa06040bf807710d622d445e888108520d742e181dd0b320ccc0a487150f521ec440c816302c215dc2ba89eb01f603fc2618d3d11761ccc3b38536815f01b469b8181073a183c30283a718da086410180af08a210d445b40af82fa01b41d3839d043234dc6368203030222d445e81dd0e2a2204199859900fe170c20380ae83bb06041ce86050ea2352c38d88c080db01fc69b806d03ba34940fd8043087631b20fdc42908490776214818102fa101c01f843500ee07dc03880410c923282036c17d1a6e01fc0c0806d03ee080c636821100dd01b603f860f0c0a093c0ee8d2508a207ec0368ca083bb077462383a7073a267c10c824f00ca01fc2328ca115be27f468e41dd874e0e744cf8219049e019410b88631a2607745ad8ca083bb0604305860f02fe2b7c0fc802903ba0fea4cfc07f133e31b44d7898313fd26be650807b13fd267e0c0817d1361119603d8464930701140c0817b17551ece2cb871b0aed192603d81f0849f05f403f839d074e192410c8983151e29dc2cc85c306ba0ccc3d9824f073a18143a88d4b0e362a523d9c1fb0daf058c5d787b28c932c14108c041008632840fd8d2480ff2ea403f82110c92267c57089f10c0a0e743a98d37030205f436b89af03ee080c63689b1808601ba4d7c60b0ece0e8c388861d1a6606040bd839d074e342c10b88971362188c4d489af18da01449894ae1933e1924108807f1a6e34944f8866913eb1d9c05e8d4693e318141ce87531a6e34f434786151a6501b6020806d15c127ae23389e493cf0be42a992fc935f182c3078043084e11ec1fd499f8e620842324c73304210ff61fe871b0e3227ba1fec3fd13ad08460bd8d4b1a6e267c39b8d4300fe19241ce83a713ce1c6c10889ae93cf05ec6a58d37133e1cdc6a1807f0c920e741d38211134d267e0bd8d371a9618141ce875100fe2ea461a89ed13ba166438e833313ee279c18b817b030222b41298171071a267c0a4804f00a219524f3c17f02f624cc17682f9139e2e144fa49b9843a06040bd8455175901fe0bd8181073a183c30283a700fe1d446a589eb0d5a27c44f689dd115a1c744fb8b7f0cf6279c5d689b893e30e9c307817b0c0a0e7403f87511a9627ac96f8d370e6e18546a149eb93b227ac38d89f080ff1ccc03f817b02fa0e74302817f174a306c4f38ba313e1279e0bd860f074e4b7c33d86d713cd2e96399807f1ace34f203fcc1b0e6611540c0817b0c1e0e9c5d292df16fe028465086d7115a01fc4dc4bad81422eb25d2c605073a05ec5d289f0975f49fc0594bab843a026a5d4c17d02f62ea45d58978975b01fc6504bab8c0a0e745d2cba50ea52ea60bd817d12e625ac39a871b0e62352a5d3d3230e852e96365817d02fe1b2407c4ba38ea61b2436580f8973f1d4c3984b9da68204b25cdc6150e1d179608e85e4970b182c1d186e70e2218549d94b7f8c1e0e9c33e86ac959705f40bf8aca8daf18141ce86d696eb036c13f86eb04a12dce07e82ed1aaa059221acd2518da10d469b4b6d85a64b9c16987670dde0c1c0d586c705a61d9c37792830ab218e43894b6b800a16143e384d50b5e2da655483ac96c315a42134b5f874e0e740be818117b929e65a78a7896b700ec9b2496d82ea05e40b9887f004625b25abc2270ced2d3e1e984af07a92d3621284ad084d2d163a38730875700dc1d549fd801a27f2596c4e526912076256860d09ba207426d4b1d8a4e0f5258ac13b00512c2e2da874a960b06040be807095fb1d9c3414af1830205fc0154aef8002375a576c50b09992bae1ef83c695c306040bd809c95bf06040bd847d01392b7656c818102f605f4019803b194200dc6368071082e0272526c17b02fe03645264ad9807e349256ac03f006e320a569c7370ca92b4605981610f621ea2567c17b02fe048c6724acd86821d02565c4df01f12b261f483dd18a10c7618e872c812312cc0484ac79d8e0f7475c4abd86060bec0d54abb87d20eea102c5a70ba2081255cc3f507a12ade014802f097a1c12558c3a107320bec95b8198955f00bc0148557097a0eb2556c469144914f612984ab0bd114e629e85f70a712aae17c870686df036c556827f250e0dbc0b6852515552ab606d8375023e05b4555c5d709b92aa62ae855507a5163e2c7858d0ba64b62553c20b041e0caa552c3770bb61bac3ba4aa381c601d254ec04508fa108a54dca2d1bf21aba54cc6b11bf24b7a54bc3d107aa155c2024a938906108a548c2a106552a3616b81ac9513) (q (ReplayFast.packedGroup 6 0xe74302874f00f6352c027806d0cd230d430583a3074e02bc0b1807f0d0a09143508d330e26093c18c81e71a2e119430d8d1303c2342c32c89a0849f05ec0b8817f13ae25445c58b8d17120da42e7873b0eca0be495e41638eaa058c68b83190e45058e6a1806d0c160e8c1ce8605074e0e542328b750c36184c689845d1a1634cc0f081b509ea139451b40af80da0e8c1d38ac10632345c232861b0c26344c6858d3303c206d4501407b873a18140ee874f1a9601b404d804f0bfa06041ca807b00fe1dc405781631a2e0c6430d8d171a860e8c0c0839d1a160a9c14388c882c7119412781631a2502be462871b118d01ee04d804f1a9601b42fe8395015e1dc403d82ed049e3282176c61b1a1630d4322860b0746184c699871305da0c6468b846502b6344a176c66902f605c40be817f136625044c485c300fa166455f867b067101ee0bd8d4300da0e8c1ce861b1a16093c650822300f6344c2328d17054e0c6414389ba849f05ec03683a303020e741d383950142120c692857308ba2dd468b83190945058e1118ca0815f19a40578d4300da30d430583a3049e058c38982118d421a120b1c24502f605c40bf82ed062e0c4c38d896313ee30c42e1807b0422058a176c24502f605c40bf89df12ae2e645cb85c300f60d940b1873b04230be46aa40af82f6350c30583a30eaa1c742e08717073e27741b3807b02c61edc43087650da61c3c192409b809e352c2fe839d0c0a0e543b9807f03ba1d3c057821101360e7c38e824e813734f42fe83a3030205ec1ce860f074e0e541138ca10142260c692848b013615cc002845d057b149c26e42119a7a351c3ab8211049f0e7c38d8af2842305ec69e8d470eae0e8c0c0839d074e0e5411382251942344c4c18d25035a026c2b982a9000a11749b584dc815f34f40578d470eae2b9c5c689b903d6089c20a8ca113063492057cd431a7a30d430583a302e2183c1d3817f0da602bc68b8319073e25445c58b8d06ce091433682250e762e1c68986af0c4206a44f3863d171102be0bd8d3d015e2b9c4f7822504220b4c68940af9a7a02bc1139290815f05ec69e875b0eba30d40b8817f015e0e7c4eb895117160914112873b16e6344c1698b24815f34f438c8ae5044a1194689404f9a960e7430283a7072a0bb403f81dd0e9e02bc027824f0e3a0ff469e823b0eae01e415e43fd873a181417681dd0e9e013c6a5807f015e093c38e871900da182c1d183fd0f4230921fec669073a181417681dd0e9e013c6a5807f015e093c38e817f0e3225741898317186a01b4322817105f20ff46108253095649ec21a43fd82f60e7430282ed03ba1d3c0278d4b00fe02bc127871d0e3227b46a1806d0cfe1a845f88d3300fa1be415ec2bd1a8d093e189831702f6350c036860b074605c40bf824f1a8e1c3c228871b0e720ff44af8c270df2154c17c8d330ada19a43508c2304a64caa2b6c21d186a05c41d383951a7a08ec57180790b9a127c98a44519a8e01b461886f90c2634ca127c06d08a211941d183a71a26184c30d8d3303c2093c685445180da05ec1d183a70e360ff410882d31a26184c30d8d3303c2342c0da8a46842305fc4af827f1692035c07e8ce4809f05f4176807f043a01b40278d4b043a08446a387571a7a2d6465081f500662b642418426864b05f469e8c3500da19140b8817f171626444aa8b950b321be42a98d33064a1a845c842119a9602bc0ee839d0c0a1d3c03682110e2e0e8c1d386130c36119469981e11a16344c0da8a18842302bc1d38395057a01e42328236815f0e7430282ed03ba1d3c03f8d4b015e05f468b8319043a01b4108804f809e264a108cd471a2e0c641d183950eae34f45ac8ca1046a344c16f82b314e902be0be8d4b1a2e0c6417681dd073a18143a7807f043a01b41d3839508a208ec11c80790ada02bc38b804f132102be6a18c350c1605ec0b8817d074e05fc4ef899312ae2e642e185990e7602bc4318c47002e006450d8b63034e0734516878b16562e4c5cb8363042102be68b8d4307460e743ea8d0a809f07bc0fa80af009e2b642238c6c8adb0bb415e8b8c88a301b4228821d046a2d0465042ed843a352c2fe83a7072a1dc41768ca1046e00ec2328d170a9b0c640fa44a39a86345c30d92451a15119616980d304fd0bb62fe83950ee20e7430281dd08ca1d3c17644658bfa0e543b982351a2e352c18c806d03ba11466a18d171a260e8c1ce83a70c26186c6998d0b054e078414381b514190bb62fe83950ee608d4689806d0c160e8c1ce8605074e07745ba8d4308ba184c30d8d330e26342c0f084f5036a13940098a3d0ada28ea15ec6d302f6352c1ce8605074e0e540bf81dd0e9e114418b83190e32345c4ae89ed0b9e058c3da87b70fbe21843b286690472066c1698b4705da0af2228c17b02fa350c4eb898f17160da42e785a50e761b5a21ac2530d350ce65618ac50aa60c9612984ab0fe1093e0da8a528423094c255855326f9077630c806c82931d5c37141458086111c21240af83ee06040be807718da014c027898c80ff352c0a4807f015e294468b40af830205ec0be817f0632227c438888511d223242e1859906d20ce456880fd04e101fe1ce860502f605f46a58181029205843a780af186a01b40b883a702fe0c940ee8d170632227c45a8871110a) (ReplayFast.packedGroup 6 0x3f3406a932901ea136c27b855b0ba214ec0998c531c890f6e00988ef07b6184c26389011316406a480c6131f4a06d41ee885a898f1d3c80e43db80260f6c81790230236401447090110086192428992631f250f6e477866907b6131c47b8fa700260eec1ef83d702361edc7fe8e4b050e3f7406d827b055206940d1821d035e4bcc28993611f11131e263890092b703544b044c78086004c1738649085213dc289842308e602bc02184230ba6496c7c58c9b265215e42634901a0263374021801305ce192421484f7015e108c99485790afe11cc263c4ed07590f6e3ae88f70a120b9c26383db24960f2c2ca83d9081216fc2368cbf197a344247bd00702364092477c0131fae3f5447788f59fa2184c32e48ef82363f2c02182e70f6e10a414384231f8e11545aa92291f0523b69e58001001a31947218455157123a61ee924a903b16143e3881d084d1ce615c86e30eaa0f2c39c8c6891cf1394470c5090991237e7f78ff71fe206d40c682871fb603549ee827a8377004c17381bb099507a60da801302b6000c0f4818a91b70a1c7ee48c980263f24463ca1110492316802811b204522ee08d8fa6910b1324440c4f710c3358c65d484d87ea0f4a412cd630775102e20584ca8fe3402c7ef81b5050e06323efc6fd0cf51f5627b935683df07bc7cc801327223e823dbc01305ce1b0c326818e8f6b3f4408d8fca8f373edc7dd83dd078e0edc20484ca8f273edc34e8fbc8dfb00fc61646fb8a164d5a34ec431077a0edc0008c650782417a207c40f0d23292c989467b8e9e3ffa32ec98b1f9d116e7ee84311fc511162b984ca83df1a4422281ef0df6116c33d86fd0cba1a747f7847b0d263e2c39ec2b11d41197637d86fd050e1cf432e873b20291cf639d8ffa8dfb3fdc32e90108cf73f7c32e8fda88b73f2432e8fcc83df1114348873d03de1a747d141ef88b63f9c7e0903103de07fc811861314461dcc80d41ef863230bc0f7819d246d116e3c9801308b6111c3098a2308aa1bf4143867b09be0a1c0c683cb036a13dc994900a8cf7004c33d474f87ba32ea33dc4550d861b040c783cb0e6a1bdc0fb84f70dda19ec33346fd944a3f8222dc7930026010c30f845b050e063c3a784df0f421bf499484f70a4614641e584550846180c22083ac8e9f004c02186d70f36108a22dcfdf1fd63f8c3a781ff09be2b4c1d7845a8f27010c7d98fb91f8a0c643c58fbd0e6e1c843c987a98ad24e823c9c7210f262d8239ecfb11faa3f1c7e6869d0e791e860bf817d01f11e6e22a86c1031a0f2c1e386f7035e13dc1eb86ed0cf6190a3a7cfe719663f7c7f58fe30e6e0b9c21486bd0e9e108a3c9cca70d7a1d3e37b80d508aa11cc1e584f709ba1364376857909da4c0a34ec7670d39111622287670d3615a4332d38d0995111622286910e9e19943ae84e51fce3fdc818847b0d260c6457b8f928ebb010c32c4445888a4e343b380430cb21d7234dc1450d351d763ae878b8c26288c7dd877388aa28923aed3810d351116348938d008619640218fb3194e3f1491b84c909960aa427b85690dea1bc42128427028a2d34222861f0e1a4c0a3a7cfb11faa3f1c39ecfd9050e1cee18c826e8d37010c34d84248e73115410e868a8e3311141d646fd83fe403237dcfb50cba3ee236cc463084d1b5e21482e68d3b010c2c287c7028a1a6e22293ba8d23010c93446818ab60f3a332c0430cc919b62858d928ccb3ed47e0847b09ca4e04213465d88f62c7232cc4cb05ce07ee2b481fa8c930ef41e183ca840f1de4103463d83962a0217bc17305ed18960e58a8485db0cec34e4059806e0162123c25305d902c612380b08b9f0bf455845c38b4a2b322ccc553155515b62e8879280ab035c02a456b89761cf2251c37b0d01122e1b9882483bb035c0ee407f86e201fa232c04515bd11462b1878a886b0c3431243fd8ab21e6a1cfc0db09b10ce61b88a4886671b6431843258eae036c9a8827b061e0aa452c93990dc50c5e0068aba862712cc06542f981ae09ea176c4ab016a1fec21a424f800a04cc5da86910241091628983c884230b6c0d641dd85aa09ea0b1c54f0c461c220a3c255046d050e0bb82f325b902c633785e881373fc480c845f1ffd01fe39485d50ee50136026800280f714c41e9406d8022000a027c06d00f631b4027807f0e62026c39a87330ece34f40a28d25168a02c41ce83a31a86186c68581431a2e0a9c1438acb0d85050e305860509ea20ca058c4dd09ee149c93c8d1c80ff01fc027806d02fa01ec63687310136136c26f8735168a350c0bf80f105021b0a04dc18102fa0014037866500e101fe1ca839d02f605f41d183a708ba026c0b18ce51a8e1434305806d009e2d14387807b18da05146928d43186a0604302817f099a13d42b5856f00fe300447789e916ee266c4ad86fd0df60d741998147109a02c40a1416382fa01ec636806d009e060407d816300de01c4332873082c70014567409b8c1617f404d8536815f010c212409b8c1605f4036804f168a18140bf84f5187501ee036804f168a350c03d8d33002201fc1dd818102fe0f5c1f4802b188d01fe1d1839d074e0e5426f84e52562117203dc61300d9013e0ee804f00f6026c6a5806d0c1617f41d1839d0c0a0e543a78d4300fe351c3b8870f042234cc37c8bc7184d01fe04d86d31a86))) (q (ReplayFast.packedGroup 6 0x46c7c748ed831a0eec31486c08e7310a439c48df8ece1bba412c8250319218637886ef0ab6176c29a4825835e315c13647f1a61e06323efc0d30d370b4c13d467b909a0fd455c81d708e206a40d58dfd07fa190a17cc07b05b630ca0fdc1d7005d07be16882f883d307ec1de41078ece1a6a018c1ef006207a43518f9b0cf60efc26f8fa92652149c29481071efe1d6e1128c688e1b0fbc1e8467b89be3ea47cf932909ee49e47d0454f9f864ea47c044399f8213947dc41e98d46067e0219280827708940ad4031833e00c47cc84390cf6004c1dd83d7027640141e985270a5240bc4d78f928277067c0188f99087219ec0f4819f00623e6421c867b0a9e184c00983bb07ae0f4c2938529203a04ec7c6467b80263f543da86131f9e209429385291fae264c7c14439833e00c47cc84390986153c31686130026237a316c6130fbd153e7d3811b1f4111267f6811b1fe510e67e588611f910c9606d827a8513187c4768fbc8063067c0f784490062004c02182e708520eec057842307ae15e42bf8471051233643f842898cf600c431682890c2607a47d2428980860b9c214842308e202bc2bf85790ad21f1c30f86210512333c81383ad0e1a26448128f8f064a0d6c7f1428985ce004c1dd84a10f6e10e41438289131e2e0c39b830f0e3e1af49a887790eae1d6c2a7870919621ffa4c7cce11fd60eb406d88f589da263a316c0130086335431640318026010c1738429077602bc21183d70afe115424984b3137623d47fb83df079600c472949bb9f3e184c9c748f580860b9c214842308aa004c1dd83d711ea3fcc1ef83cb1ca200c627b807300e207dc0c581af265203ac01848f580860b9c214842308aa02bc2b4801307760f5c3e387b7050e26ec1ef83cb09ee035426c807300e207dc075818b035e00c447a8e4693773fec7ed8b8313670c3c9a848f581b64be233dc013008632b47ea867b1f9218b631682e68fe30eb428b83d28e1b149c02180af08461f1c2bc857f08e20eb438686ed14ba1bc233dc01300860b9c21483bb015e1f1c1ee85691fb23f3c3098fd10f6e2e0c143830f26a23f1a224c19f03de11247d8462d885202bc21185790afe11c41d6851710491126021844924c63e02224cfbf01aa266c7d9827b05524b320cfc1ef089223d47cc80130c5a403c8088ffd0236403430987f12016034c0da827b055208940cf462d910a26c400989b30c2606ec3168f871fe207740da8fdb031a0a1c7fb41bb8c2606ec33d49b39372046c4d99004937306ec80049b382361edc7f68f89050e3f740ee88e111ed26c60dd84c90a163fb24cdc2b1259926461f8851f07a523d647a80430eba404400983bb12021edc360818d201a18a4309900a92030a1c9348fde91eb3ee44408fb51193010c26584c90ad213dc21281450852187c1de884d001a390a440ca890f563e02224cfb11f9a11247e588c910c3004c08d88f488931d747e643db8b4e16bc21241ef920207bc1ed8f9f0d462b2c26f84488d473eac2728fa28893035499480f709b6148428b814f075a163423a93b10c3e112435186870d060dec39281470ccd041e26f902f1fae3fe4272901301aa4ca407a84f70a5204ac7ca810705520ac413d8fe883df24041ed8f9903de18b44408fad1336218466c9005135e26447c949af8236408c30989a185722682430c1ef1f3224041ed862d11023eb44cd813b135e046c4d8861310c213dc2948f8d26922e8414382a901aa09ec7c249b18c3e3e3c667930501b214a44618475090a0f4c26c85a707e20eb24d7cf890a52218209dc2b9027622ec30989a18346267e0da8fa482770ae409d86131ffe06d45fc413ba00203ec00987b7050e0eec0d18fdd01aa0f5c0d781b326a209ec725836b05ca04ec017499b995a266c4c88f8293373f2c7ea811b1fa2184c7e789938df2004c1ad88251f8e13dc06d8d1904f5264698280d90a52230c23a848512bb13642d38b68910322044c8899312ba1324808495d8026257400284c91ffa046c806861320162e8468187f092bb13247fe811b201a184c80581b517f225724c9c4c91f99264626490128c5b004c7e48fed1fee3fe408d8ff30c263fc40da86f905ce10a435e818b0c5a1cd40fb898d8d1a199a480c3db008624044c6847b084e108c5658a40931f145c26c498d80863fdc27292811fdd24061ed89011f31260e23d83d492bf0a1c9f0463387e218cc1d685d50d05240602182e70852108c23d8f9e8f43036428d84ed09b11ce62b480ae898f11ec207c4271482108a1edcf9903de0f6c263840f0f42240426f873909ee144c99480131f16034407a812b026639341ef81b3003d1ce626f898309be0efc39c83c907be0ebc4af80d909b615a4931803308264fac725495f92be03544c4d32909b6174429d49838e723e2c1e480d107be03d40998e4c9203137c80390131202001401984d909b613dc2b48413075e0f223d0c40f0086240426f87a092c7010c239844108451e8602187a109ee144c994895c8f431e84021873907960f2422a83df0c06109c211844112ba15fc1d6895f01b2146c26c495f9c7e035409e80f492bb496c7c54901a502404a207c4e5205e14244809005081e408c30993572035103e0098431081e000c20683ca9203010c28488ef879611549ba8426898f137c1df8fd509ca) (q (ReplayFast.packedGroup 6 0x4c3da87b711923944476c1b30319232630f884d09ee0a043c987b7099240320eac8c90026010c1408007151e0752464cfb90872232246dc4311ca11d3e21893c48cbb109c21185d110b118b67ea84e51f99112623c8718849f0d2c10b41b180620a040d8824f01aa18b426f84d909b613dc2b484490c261d3c32e803311da004c4c78ff71fe23fb420983af01ce06347fc81af11b606ac98f8fda935f0a9c1a680f2931f093c31680d509be136427b84490e9e23b43098a030791236e28c82d311b61e6c918807f0ddd23b630989f68f370c1c3894449850211247cc4635860a156c944462d85021e6c30986350cba1e6c7cc80430c59236e14b8b6d05a648c40d68233064d23161f48cba80df05f40c0806e8fff0f744c7479b8e9e0a043c983d91f311e4e4628fc08f170d0c9184649869a0d2c52886488e9f010c32ed281049d19261cd834d06960334037424f8d46093a31acfb51fee3fc4287c01311d9093e31a8f990c262862110c0d105a209fc0d581ad049e286a0ddc0d3157a0a9a0d8c031037606c47cf822101aa143c30984df09b615a426c84f726ae3ffc1e483af2459143e26f80d51f32004c26d856909b213dc140850e840f05cc103450f831e0f241d781ff245a4002280c133029e03ca110c2811f32004c1108fc90a1e4d9c7f9422181aa137c26c84f71f3214041108a228a030a04224c013031e07fc7d341b1806206ec06a828103623ed47e48ff70026140428784491f6914060098cb91f920a04021881d0a02143e30989ae8a033fec3c98ff2836300c40d88f990c5a0a044dd43d98f6e3e9a0d8c03103760a04021878b07b2184c3cd865d0e9e3324663926303623e321ecc03105021e2c00988db07b24d9c81143d980620a0430f862100861edc6688ccd24c63e3c0d8c01305ce19240c683bb0d821b0c28985010a1e06c41ec87090b421ffa3c5c9b90f163ef24dccca71f82010c06a881d1f8a1e4e39b86c2837700c414081bb0872004c3c986130f3613947e688f720151e6e0098fd511ee406a3c9c43905021aa60098a8e837700c414086a90c2606ec7da8fc91fe21d7600988f683771d74309879303761d3c805465d802619723c9c6130f363ee23aec6130eba1e4c805874f1fdd1e4e00982810f263f244d7cff111ef06d40c6479380862a241dd83dd24b63e323aec78b1f691aa601886358eba18d435488c505021edc4dc475d80620a043c9875d201a1edc80848db9faa1edc7e8488188520ef23c9cfb911023ed2354d00d02363ff231acfb90f263ed20eac01300860a040c782e703ee10a45514031806223dc26f8acb03aa184c31a86a301aa26c4994819f11ea136c07b80f5000e13dc09a85270a4215a4019806300c20eb44d780130d52236c0c681af035606a417f8da68d5303549a8827b05821aa24d7c6131f823eec7db89af1f8501ce063807293df053c03a49af88260ebc073463583aa184c26f86350d464ca427b89f71f3e004c9ab89f88c6b075430980431446496c22a819f14ee18d42728adb1f2518d6512900a8753142c55541d59596137c30f8a5d01aa26c499484db01ee03d42ad85d1029a0eb43a981d5033e0ea42938529135e0fdc2c6928913de0e44381872c83ab26c40a6855b0ba20eb406a861f25f2001c1fb805b00c607549c98117035606b40e886350c760cac2608233091d07562ad853b03aa4a2252ec43914ba4be45588a5309be03dc540800700c2018c5428fab09ca0a1c7fe843114c92ac613e830f150a49c2555d375015d29760698a530872004c52e8a8f831e2a160ff8a81a01a13948114a779fee13947f74a7585b208cc0d64a5d850e3eaa529cfdf09ca3f9a1fbc1d7018e0fdc0164a5180ea12e40374a4986d60caa38cc4410e31291e23c92d8947b06b49a281a89327075c0d548db932628f40d5830925120fbc1e88455082a236c8024a3d8c260aa417f928907de0f4422a8415200a2e847ff428985123eda51dcd511c9e394c5d08e548d53035407b84db0806163439386a90ccd28de7e08fbb17423f0a1d4c3a90c3d28b637c8ae891ef27d447b4135826604d408b81ab035a286e12b81e49433004c1dd8fa507ba3e7a506d18704e1280e0098f9f07ba27e69c88ffe93ef3ed49ab8fba93eb03540038033185a3e624ddc9bb1f4d20562138b4d102927c616389f9035527be94a92b9064127b63b3872a93d7074c0d546578d06195c39549e9a46e3fea4f3c6130bee1dbc4efc6f511fe1bb24ebc45f200126ee08d87b7200926c606a84f1029e03da4d7c0d513611ab60bf86ac932740bc1438fe8875326bc28b85210a5203549a8827b05820ff41d481a9079a0f4455c83ed0c124a2c1d686ad82fa03c21e6c3cd13261ab21d4c1d103ae100c1d449b1a7624ed430483ac935f035499483d5169e13742788aa90ba611641d6817f01e11ab61e68643096219fc35643f18a2e0fc41e9444d8c1a113430384b5096e44824c9c25b0c85084e2d5874a841b084c106832a931f0f7c727469b81b61a6a47bc8f7131e3e8a4c8c2870f6d263e4428f9892030a1c41248f79f32004c47b8fef12023ff408d898f201924067f790110026010c4c7900d12021eda4c7c6131316402a47bc0311f323e7c3ae801311ee4e3c1dd48f78c2626c44c784c909ee142447b82db035618e4378498f9f12) (ReplayFast.packedGroup 6 0x10f628583bf021a10f43c989bb9b2642ba4d0c98f01a241044c69036931f03448224793802620d221ec43d07ba18542404691800a1e4a21eca090002264421e4311856a4b841878311216510f6348898f0882111c21e8615098600142138a450baa216438a924b01a241742b6905a9193034482046918c2a0efc086869111920f748a9846915b6267e0689052919318541df810d0d2210a41dc800111922646285905e9193232423483c68d2310a498983dd0903120422a8adb0789120600284270ad22bb41e2c0d1207d043641583a9000a0f1434886150902109c2b4898f07ae04345258990821b0014086437981a242520fcc0d120dd043605d923303f202741bc85d70219120630a845509020f1c4c8c3df07ba2b6c4d0448188aa0f1c24083d703f22bc409e8718931f10a498948ef81a241c2348c3c51056111c21480d3000a06c44c784270ad21a44477498f888e10a422a88ef95d60014477898f1da6139432c498f931a2b6c442498d89ca2642477cb211d6522ee2728220878b20ac21483a911760f1430a88ef0772003474880d10df6396a477c3df07ba3a421e2c00501760f142139233013a0de42eb917a878b185421e848108aa0f5c1ee8af10e320f1456d9052917720ac21481b113fa3a5c27284c90a16263a415c3a9117623bc30a882b0026267c06a898c937306a40d682fd03c92636002842308aa2bac002842308aa26324cfc0050176307403881f701ba00a40d7818a9057185430c8005084611544158aeb144a3a42415c0050846120c05d807101ba0354014914b228e45240d7868f105523be45d81b111dd263656383c691df0014211845515d6035473d48bb917618641d480050846185422a898d133e0014211845513722bac56d88ee93730014211845515d60014211845509062b6c4d083dd01a239a496b9387043a06bc0da81a91cb926860688e64933f2b6c575898f81a2396a4c6c619000a02ec60e807101ba0534014825d042d22ee0d888ba91df034473348db81a24152464c0d120ad22ee0578569000a108c22a8adb24be2bac442c0d11cd520ce06890748faf132c27280d120b10ea61d48f9e8ebf4c4c3298627185d0ea600d861501aa0ea47dc900b0ebe1ed62148a288ebf03541d4801b0c2a402c1ee80050daf10f421143a98036034436b83a9085228a40688615000a1e4c7c643a98036034430a80050846115451283a91f191b5e30a8fbb0df63e02226c2db0355105e00280c70fae1d7a0d8c0d3000a03540d880bb082e02bc60e80710f6a15a40fb80dd005206bc226913b23aa464c1439222889b30bc92f913c882f02ec0688005089a105c645842702fe04f436b47b58176034406a8005183a01c40fb80dd191600a40d787b5185e429a3dacc2f0f691fc62728cba8f6b1ed482c86fb22a91ed62729381015d1e4e28588ee8ebf031c257802a882f105c31646d789021c6235fc3df0de51a8e05d8005224a3072316c0050c5919260da81bf1d3d18b605d82f90bae02722c7c25906550be600282f88adb186430a854f8ece290c57e444d888e187a1ecc1f7183907a60f484ca85f302ec919809d049f0de40b54221800a220421141d587ba30bc514864b0c5d06ee28583c8806317d42ff8534803700c414081b103aa2af40dd80d505f2149c294801b054e0e3c17081ab035e20fc7cc401b8376035400d861305f22af414b8221049d0be647a83d307aa136426e8b4f07ae137c27885d3075a32ec653424f835a06ac918825703ca4aec1958af1194e20cc1eb875e844306ec29384f70036184c55e80d5000e088414b803305520b341398a37049e083419582f909be136c51d80c5039e00a401680e908c601da17cc52709ee001c0198613147603140e7802901d21b5c03b424f809e15b441940ef8c6a03ca00dc1bb00360e741c7861f157a035414080ef000e010c7cc8013049e0be417087f085f34c1429488c30b0e1364144c5d322fd093e003804311ea149c17c884d09ba2d3c30484d10b1d03be14b801b8c3e2af406a82a7000e010c127801b059a0b4c13980ee849f0e9c302860f02fa060412786be81df001c0218abd065607449c281a9089a29ec2c88259277e01dc0a780ef0b1e136a00dc1ab2462074495d801a83771a8c0dd8f990c260a0444290110a1e402a0ddc2810512004c54781ba83f74e6c98941bb85020a240dd88bb03f50f3655c81d7035206ac1fe83cc83f7004c46441bb8c3e010c003804303764c5c1fa81fa851310e41448ca70c3e010c263867b000e06ee0218649037507560d8803105020754309862d01aa067c1ec84df09b2136c27b85270a5215a42a780130f2623dc26c85290a4e184c80e89a11f191e4e30980131faa3f3c7e58fd70df2001c019818f082607dc21483af27be18ac39a898c8a9f3ec47e0854f1f7518b601881b103aa184c14083d9087218b400988f70f250f6601881b103aa184c1408f9907b2004c4cf818c8f27402c272901a87b33f542878fce83ab0a0430f81d501aa0f6426f84db0ad2067c3c980130f6a00cc4c7845515720f441eb8f9b031a4c4c0d988db1c95263e0098281082a23269b390008f6b4a040ea47939f7a3edc218926f08251aa60218719075a11c421143d985021aa414483d90f251aa60cf81d585020754354843883ab075414087930512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c1bc80af16da23bc579843c905715a44f3440d9452034c0fc861706f21bec86741f981a610340fc837913411036069840d03f20de45c6440d83f22b941bc80d32262184c37d912e83f30de42068ac5081a2b94069801306f223bc30c8613087a20ac0fc440d881a28a61bc8b62881b28a4009840c945328a45728379015e034c8d286130df6468a572c0d315c92e3606a912c95cb2b941bc90a09717034481b4b6186021c4a572cae516c12e260da818a96c32d845c4837915e62b125b0cb6117112b1606a8ac49713034c1bc80af16db03448354ae586f22b945b0866d16c52d860698b6095cb034c5724adb82e6209a206c50b00062b6c20684cc96c7035420b4b6188620de498983dd16934354595c615219d2c7606990ca941328248754ae5815e0de48654a0981b6432a4f3c7670e661cac1a4875306424a542ff83910e26237a353cafd0a9e1a9c358499f95ca153a4c6c0d12069236e06a90ba89ab075c9104379931a13541bc89f70c3623221bcc4d5131a2c7407d837907ba18844c680af11b61acc30f81bb165600fc9ab800309ee144c008800d078e1154230845f01aa3ee4747914f1e42452c4f382f891b70de426a898d0df62d8a1bcc4d5131a282446d861b0c2e0de246dc99f0c26236a504c4d5131a282458ec61b16c1282626a898d163a28243098b6c963b13544c6866d1692186c30c861322a9135626a80af15822c9434ec03f0862104c82f84c50d39135658e83dd0c422e2407d8645015e0014573803f08620ee42088bb70022003422a845f24724d5c2b484f7076e137c26a8f0d1f4639ec87e80bb05f202742fc85e314892b3e06a8ace963b2e244c68a190c2e2c725c4c98d0a164d5c0578b7515e62e165bf861727292dfe8548b778c3a44225bad0a516e7185c8764ac79e2239fc60e8fa6958303545604a29815e2b9a4c6c98d015e1bf4573498d931a184c30c8013015e2dcc1e28a290a1f1394143850e94534e440689086931b2dcc46480af145226345634a2994522c92563c0d1158d2dce28580af1b264d5c37e8ae095b3035456c4b6d81aa45225b1c0d515a12d868558617220a0f7446481bb16b3035487d4b4d969a186c5aac619215d2d36887861d21552d265a486170c3a48125a4d1590c2a45425a3d0ef0c3243ca5a2d0ef0c2643b2383c01300223c7a0dec1bd0e0d2cae06a913e964b034481d4b1d8c2a42bc05790a501aa429c579c4e50d392b9e06a90ea957f035455f4ae5896e2bf2514c43114512b868798acb8c2a43b2348c0371e0d0f0e850861b21a102be06a8acb0d2202bc0028ae1000200dc790861707863d82570c691015e000c56fc0111e192ac60088ab095b303448284ad195a2453430d91fa95a3187430c9148959f429c30e90fe959b3d9c30e8f20959703540098a370d2202bc7864ac7a08a185481f4ac5a07a035c8664ac181a240f20c4c45503112afe87c861521fd2aee7b386151ec12ac60698f3a955700dc007c00f00052a3e3b38732943706d45074691943602bc06980d10d223bc40088aab0c2618544778a8f15012aae50d80af01a2034c3488ef100224f3c5558a8f07752aae30e8619134223bc21d93129547087419f4a918df63cf23b9c7730de92a3e272843c95131bec33691b694f706140e04a1b950a286c30e861701a21a4453d4a1b94362a1601b806c950310ec1de4a1b943602bc34880d11ddd29ee05780051df23bf41ee84e5076e1b5e21486d694ef08d43f24a6580520cdc0174a5d88760ee2528c26125bd286e009869101a2286c3098615208226348224a1b8d22286c51b80af1e1e20ac77e4a1b815e1acc5288a1a94af07f40f94a519dda280c81f4a37806e000a50dd0410c324112501c43b176520ae272898a8c5b373c0d1441781a643320d8c51326ad02be06a8417036220ac0068a0301a20f7405783c708aa3e8c3168e7a9407185c50d482b8c2e02bc00283c321f118b6002862d084d0f0e1ee83c707862eca20bc0d50362185c30d8835001a105a3dac1cb0859105e06880af000a43e481e8e7b07ba105c9ab851322022ab41e390fd08aa180c52284270a9e17542c54417800a110420b8422836303543da83bf140620ac21481b1015e28dc98983df1cf5292e11193069487078c0cc4a3b8fae2a449a54a37815e0efc41581b1085227f474747b581aa18743da80af214d286e05790f8941303548a347b58c3a0efc504882b0f6a18540578a1981aa43e2504c61d140702bc3c980d5214d18c637b86308d8715a460d86c293f308746344991844e4b5a4c7c1b50f5922163b887e49067098c4dc47738eaa19e2240c2d3072d10f60698832815f00143b984230852109c2408691015e187430b80d1087a0f744c780d1085218747c9862d13fa221221ec005084e10f47c688bb0c5a0034732485983964882240c69109021dcc0028423088210a421383dd015e263c068861d10b22ab484d48598c3a034430d8617098629142ea88590ece23a484e498f89ca0eda3b9c77309011f5e0ed8a56890302bc30b8480887b034484b410d80022642057c10d015e15a44c7843d14061f5a4d0c0d12095263e069843d1406004c4c789a109ca184c4fc83ba940710f430a8005021a108c22a83c713f30f741e2443d800a0434211845515b504361df810d0f2610f44fbc0d12065) (ReplayFast.packedGroup 6 0x10e6271850f00ea3ef426186190872231a287c56d00ea13942718fa70c323eaa283c0af0a0e44e432c80af00ea143c8e445078a0e02bc2b690a28a0f02bc03a84e50a0d143e30c86132396143c8e3465981a64642283d0e10c324392212c0371e150c4601b8f3884431b2c39640a786a61cb203ac075084a088405383108a0b305497f81cb1475029e053807501a6187427290d4884b088427180d3014e187403a84c3000a141452984248a0b191405382210cb2034c30e861700ea001428284e50849141600291b71b72103c8e044e3800a07e2212c4c9099613dc2b483d3084a0f5c21483b6881f089c96b8455081d0f3621881bc86f308a496b4311963a10c428340a781a6029a17cc4c30555029e03a80a7214104ee60984890a5a0be2053c13b1056029a09dc645014e188430f8075098603ec00280d3044204ec89584e32266354c0fc840f1f6611544c8413b8442034c32280a70c42187c03a8b1d00ea130c07d84e321a60c4409d90b4862300140fc83791f39088603a80d3015e4322083c4490b0615f435440a780ea029c21880d321422c845a440a780ea029c0698107002600348978e8b0c2a21346739134820f01d45958107219507a61e6884c820f01d486a88bb08fa20d47ce40a7815e029c08384e501a644a42b69190820f034c8cd40a7815e1854069919480eb07a40838431014e187426180fb007e06f427289e70022003478a8e8300ea430c158923718ca447422a82ab07aa4dbc88d852d05f23eaa03ac61d080e09a432287b501be0c3c18c8669223a02f403a911a83d3041c21880a703d2187420382690c8a130c057803f21ca139447790e7062242dc1588af7077a088491b830f002243a403a8f08862302bc9e58011001a3c2473b86d901bd07a630b8183015e437c3af8b7e814f14140f4862110662b14008800d1e0639c40838431007e06f432280fb18ca029c22a8573098a0f541e8831121660fbc858854f0a5a42b417c8cfb1f312b1608389e7807e1d3a419c1e9020e20ae218840c8f0b304c2448235144e488441588330f0920ae6098489046a289c9108785004a0f42282c1e9020e10c4057840d214507a60f48107086214143afc4e50a0f00fc0de4505820e1bf45c241e9820e10c405790a321be004c30a83bd09ca43920dec4c909ee1412083c507030606f427281070ebe0044006882b13ce2dd40f488ef21e21a3c26484f707a60f541eb84550c564b5c33986f7044a1d54376917693cf39e406f8f0a90571d7c0068011020e141c30b8183037a1394562882b16e901d630b89e70ece1cb42d580750b1217e494f482b8d6619144778269217243d41589237099620ac87b4ac596e623bc97f8d2521ea3c2c73c81cb182a28ee0d5823305922a9c51d475f820e06f427288c703d302bc86d410783d2041c0de86a389ca1a8a224c4270892109228ec51d07e60f4a358cf1301be3a02351c6a3099213dc6b183b68cb3185c002847b098e1d7c1e88395074e119435882370d0d041e0578659020e088685b899b21c5041e32c81bd09ca0884008810693430dcc11b4075800a48743a9835500e9041e35980af020d23be37c850d15d1041e85b8f090562132426592370a1a15a4874810721cd196628388ef03d2268432c40df90c6072c60a81ab06e6037c11d8a3b01762c5455340df8396082c12c934b01be00a24d0c00d015e438c73b86a3153a07dc6c341e9837a139400281e891df0884000800d0a0e1b6697f80af1a3a39dc60a821d04664a4c51d46598c2e1962110c1bd09ca088424180af106a3e7a32cc0af21bd141e32c81bd837a1874879861d0c2e191426180fb000a1b6447783a9222a07e47d58507218523be36c861d0c2e00143af81f911de003488a89a10d46361c0fb8e83153b0e5c9a582a914530a0413649a18c2e2dda0fcc46503f123be41a8faa8ebf001423d84c70c1e218c54b46d98c3a02bc87246a3800a10a41da9381084919ee508884c8cb31914359861f0c4202bc32c8b750cf6428c84f843705624b34856467b8c3e02bc00290a31a1610dc0fc867b1f3239c401d93468cb3139405780131b2613dc2b683bb07ae0f4c86d456d800a1962283c2b124a9138e002847b098e0f5430785fd0c1619742b6853689c3054407c4437800a11ec26384230c0a183c5af845286f307fc21b41bd86f206f48528645131e42e40ff840d253630bc21b8429087639e40d78fa11e161a8c0d44437807649da0dec6450c42130c07d80af000a06f485183a9215a1a3c21b8569099a13dc28683d307aa42c41eb84550c5619cc21ec6f70eaa1bb221bc68f084e115423e8b571f3106f60de84370d1e263c21e8569099a13dc28683d307aa0f5c22a93870c564b5c33981af0dee08743aa86ed0352431221bc0fb0986191431083a9002610342148a9d106a3ea21d4c00508f6131c1d483d50bfa182c36985368753001423d84c707aa183c6a3854f0cb906f605780051a36347c21e85690752438c347865909c2138c266850d0a0e103421b83af104e4e1c315884503790ea600980af000a1034214843b08463c242418835075110f60028425085210360ff875e86f302bc0028b8515c20de430a8d4321ca1e4c0fc8faa86f302bc0028d3321be1e4c7d281f9953a11f41e886d907a902be069840d06f22b1420681f90c3a)) (q (ReplayFast.packedGroup 6 0x2f2c382c35100ce1c143008152979705e40b9817710ce05c44908bcb124e079c49192ef06e6096411b891f179e0cac1a68925030a4d2c6844bcf82e605dc49082fb14b624945e6c1851a112f2e0b9817702f2219c1b5834704ea0c841398bc900b6001a382c0670e092f268c080f4971701a45c54bc786ea175c4f0816a978b00a417e8bba97870dd40b389e18232001a4ded3250e15268e4de89a913462f0c4f044bf83520b72133c4bf04cd2f0e0c28b6897770d44195825d17752f0612f826303312efe1a392949777097c014493182ee05cc498892489df13bc26d4ba985fe2ea248dc17702ea245c48d8717123927be021806f075a1c644f74a4985f629225d8c50905664dc49254291858a0a4413d4baf84662a3255bc133156d2eb607880f50b66054a5d5c2d103552ea62ad933696d342cc85385732149124e5b48492974b45cc21d8f2a974742ec86385732171205606d84da87b70f6c40a4b9f853607725ccc2d30de92e5e8558737215d2e3629c85370aae0f425c5c5b702a52dfe099812284cf099c065425b86e6096c1954b77890a4c0240ac55510292dd62d3855516db17441d64b6b807210cc2094b5f85522ed25acc01b25f22b1c00882b1162a01149b78eda96af006c5a6c0071693010c781444b88962582224c0430891280e0088a02947f004451f462587421892304c0d50c1102c624e80b08d0315943404b4781322c52595c01b25f12c9602184c693d30ac452589e88817102c396478584ca2a62354c6a90f092c861a283208e8f1d1c3954b1d8c2a184c0f44b158036001a560cab907ea075c5604ae580364cf2567c47d07a907e602281f8958f0ac4001827103d60692562c2d9046206b2082c17302ee0412308c2350c212b060d48abf812200b2559d35504112ac613180cc8eeb088c807437d86fa1dd254ec00d1d311a863c286a10819294e1f983ce947717f4305853714f128c6159936e93d70c649704991801a4e424c6c0371eb523be11381f491d706cc0d148c9863249b245dc03d11d520ce3ba872a878b0ad41e2482b85620ad48c147ed81aa43f23dac03f09f91d7e0088a808e93139467e46d9a15e1b2e27281bc8d6313dc60946a389122ae22c8c8351f35138e55e8590886f0dc43ba440d891208d43434307860e1e5a1e2d0470562431200dc0d1015e006c81c801b078a034c5c543c5800a496c00d86a30026103446486130c320f148228287120206340da898c881b1a8c009801b081a0f1430a9045050e4d9a206c6450d46060c00d8005081a10a42188b2509c610dc21184551efe264482146a3803640cc30d88c90c3a2b0482284e50d62000435183cd16491a8e358801b158240cc30e86a320891ac600d8ac12066187417b90448c9f14c43784417858e27aa1d4c3a90c36105a1d4d1570c3a483217bc4e5118d056e92d908e829f0044790407588ce0de200dc075029e035400d8075214e186c03a8b590c2e0bdc0ad82b1003601d45678a1915ee292c13681a50346079c1d484310caa194c35d8627076d14b60068a308a0b07a430f44178c32457217bc0d505ed103e522854f0bb614da17bc0750a5a0bdc46d80750d96186c5ac803f0fda10c420b86cb0c2e103c03a8a190a0a193c35486b10d1e1b640698eaa8db301d400281cb182a06ac10e867708aa0f543c1809d01762ac43a746b181a646c2327c0d31fbd141630b8a191f461aa487e868f1b0e07dc6f8864f153a4dfc39b8ece882f006c03a8ace881f01d4365861b16b21b2c01f80750e9e0044006841719f61ac46958f0d1cf61ed4282831922020aac88142f78a5a01d4573807505ee138c7d142f780ea1b2c573861b00ea2d6430b861b00ea03ec87c800505ee34ac20746cb803601d485346a98c2e186c97f8235224d14b603a80af21b910e610e8ab282b701d45b1401b81aa10e403a815b185a00ec35981830036138c01f8ae6803700dc00d8ee2890f121c23b83ac8a1f14b424383d489fb10c40fd444b87aa2d3c23c8b6a887301d421c8621157d10e606a843900ea43e487f861910562d6221cc15b0f2601d41d4cae709c603547d142f7875243f20adc075029f02bc06a90dc810b056c0014075887200fc17b80750872021422584e50c26186c0578d0b1f3242a485184c9037a13dc219831707a62d3c1ea8f031ce20fcc243814e810b034c042440b8b561622042c40b08961394463800d05ee01d4309861b0872428468690a91ce223bc85881bd085e10ac28790ad099213f4042450f8a3a132c30d8d0b0ad215cc32c90b288970bdc287440b85ee01d430d80af2145053e0a783ac85ef1bf421c414f800a02ec0a7844b00e1056e000840b077902164758467044e15cc04282f70cf1037e111815a80eb034c3a486d90d961aa40068011000210e403a81bd0852037c0028f111cfe3e9c56380bb0326477a06fc61d0c2e43448878d37220a3c4473f88ef1496444485f850501bd1d26354801300ea42aa36cc6a9002601d42728b4c8d534e4421c45078a5a12141ea4439887201d4283861b21dd141e03a86a90a0e1a8c0c18b4c8d9701d405790e08d53141c271861b00ea15b641a8fa68a0f02bc30d807521c110e62838439002615b485246598ece195c395848508ea1d241d6456d80261a8c287c075169910e628388350872231c03a84e5168d) (q (ReplayFast.packedGroup 6 0x33bc2fc85d70bc2032c48b8913079e017c02183c1122210246e0406782ea05dc031817910ca05cc481808713c2018c0ba817702e6240c0bc8865011a24240438067120e079c4868a6302ea05dc031817910ca05cc481808d1212019c48381e7121a0dd4060817101ba0cac1a487af02d60ca42f1872a81bb05d40bb806302f221940b98903011a2424033890703ce24341cc929502ea05dc0318067120e05e443281731206023448481e7121a021c531406782ea05dc0bc806310ca02ec03383990275019e0ba817700c605cc481837502f22194060817106560d141a9816b02ea05dc0b9890302f221940478913011a24242eb85e30e66247448d868b0ce23872031c17700ce0dd403180dd02c2001408c8bc702d61e0c0b385f50bc617840a9839906a20d1c1aa80d301aa039439782dd0472070449e8935127624e449f84c50e3a380a11cc029034e027a0e0c06300ce05841ba811902d617d40a9839901a60b742f0878307aa00145e385e3068e0d54397839b0bf2059c06e8177011a12fc34581d7004a1abc0e081e71292250c4a2894b128e0f0438d8dd483831cbc0bb894112a2253c4aa895312ae19bc38b8e1c82c3019c1ba806302c20d340b882fb06560704060816d0bea054a0e0c0dd00ce0d340bb817903820dd40b882fb06561c145dd8274838309cc5df416181ba018c03385eb07160e241c2817702f2005411c816103364d2c3d9834706aa16e440c886710de21ac438827510d221f44208093030a2f1c0e088790f7a1c6c5d3486790da16e240cc5b90f660d1c0b0823901ba019c0bb8179034e122c13a45b98f660d1c1cd823901ba018c033837502ee05e42dc92ef103116e606e806314c9058606e8063175a219c2dc823901ba019c1ba817702f20d1c0b0886d04ea024c92d486d8916019a433c23901ba018c033837502ee05e43d9839b068e268440cc275100b032c2fc816c8f6703740318bac8e0b095c01445b981ba018c03383a105fa2994014848b810e001a13ac86d10d6079c438423981ba018c033837502e20d445dd813b8742173c10a40dd80ce0dd408980dd02ce04ec04980068277019c1ba82ff02260374031816b0bea03a40a9834702c20d541a8839b01d617842f185d70bf2059c0b8813b1146027c02289a903ae072c13a82390cce1a2c357427582f222c445e88b9116e22d43d988c0847321046b681fd1919058613e82dc8277037408982ff06ea00840b380c1011a0cac201834d1145018e033806301ba044c1ba922502cd018e033837502ee05c40bc80630176010401482fd178e001c43c81190f0605ac43b85e30bc248cc12b848b034e0cac20180db05ca08e41aa813b13da05846838dd50a16380a031c06700c6016c5e1406380ce0dd40bb817102f22f14014886b05fa4bbc43681e710e20d1c13a840314de05b400382650bae1784031804310f61a2443c887510e619bc2048dde8b1f22843a240e386e6163a054c25f0429019e0548805103202a4382817702f205cc433892100ce03041a88cc119e2054c10a8929125e16cc2dc85cf000e24b4499840301c6249c3d98924903302a492380a90e0a05dc0bc8173103202ec4028866903320640548804903302a4382817902e605dc43380c11032249c0f3892306e6024444a8399124a07dc003925b01a60b74245934b179a247a44ac17302ee24ac0bc886702e22e2c6788153065624a4210892f0b6616e418084090da224c46f14819868e09d45e440a98e0a05dc0b8817902e6001402080a91032219c06080891246079c493834714922f2240cc17301521c1440c808905fe03042018041008a030c01189a9112a00840fb8005026603a4075819911460e3c1bb8cf102a616e439788a7075e4e7c4d148a793aa079c4db48a384fa12fa44cc1a905c922564da81e713a521060ff820318e1206605481f70e0a0104002817902e620641a38355069a227c45681e7113204cc44a884103fe080c0cc8c70912b05cc0bc889f03ce226444d8389070a04cc0758841114e225435d813f030a228642792a7051d20661c4838502f205cc0a980e901d616dc2dc889b114e228c456864d0d7604fc42792a7051e06141d78895004e2282054c705008205dc0bc81730152219c44b83511982206445140a98e0a010406088a906a202a476548a98e0a030c0228041115226a62db844e915305cc0bb89210e0a011402082a9135604140998c67086633ca382c17305522f2c3828bcf0042008c09980e901d606645e8805b115226a44d68bd7075e26aa5ebc4b917160e6c06548a9915207f40828c6697a320145e54bcf979e05e40b98705112e2f2c07480eb17a24bbc44c81e7113e0d1c0a98bd70b6e228a5e8c17302f2226c44b889503322f325e7c17902e62f2c5e788a300c620125e7c17302f22f4444f836b068e0c841398bcb0e0a0aa409980eb179e2f5e0bc8173114e009c1d788a0979f05cc0bc889b112e2f3c44a4bd18e0a05e40b9889717960aa40f3889925de225409980e911362f3e0cc8185115304146744705979605e40b9835119821c14451881900c2201240cc5eb07120e140bc817319e2054c07480eb115216e444d88a7115a1aec3d9889f06d60c9c190871504d24c743a047b38d7617ac1c285e70e361d044248819075e31ac51f87b2979705dc0bc817310ce) (ReplayFast.packedGroup 6 0x163416e4371873a0e9c032866304310d4e11181a085bb013c1ce8395064d0196032826525020a9600d860b02fa18140bf86ad01e60a9427a4197832e1ab213acac918b20f7c6e34265873a0e9c331821684bf0e741ca82398642013a115c371064d070e2af932e824f158409341c185360c920bac569020105a6169878b0d35059e12888150aaa176429d416385a604620b0c74d0ea615ec2d8881482771c443cb811f8abe136208ec4690cf104660d582570359043e0e7822d0351042611781a904ca1a1a082c74d14be13bc3a840e18ab6158426c40dd87de00b2060c5590f3502ee13180ce81630c6485040a98aaa16c41d6409380861632045c375024a05a2033c4090b2a018e40f881b0aed017e045837500be0bfc089806701620b74069817900c605d4245922505ca1b4c03c85f10706179c0038093012a01140548883111605ac11285f50bf2175c2f1889111261d9442f880b08da102422788888163017c045811306ea019c17f80b10176008404684be8177017c045811302f205d403183750176001c07082a9111a03543c1816b111e175c44884c5020a33da05dc0b10336017c045811306ea019c03c82ff00c617c41c583830bce05d40bc8093012a021c44184bf11161e0c0b5888f004e178c4438893078219c4237822b0fa2203a058c06300be019c045819b0226034c00380a986ea01e42f8838b0706179c0ba81790126025404388830f0605ac447888b0bae178c12888930ce208ac3e787cd101a217c23787650a12144c67b408b80ce018c0ba817902e621fc04580891629022e0ba806302e6017c0bc887f0042259403380c3018202ec4b685f10bde0e2c1c485e7002a25a40588975023e202408c81090da602a40d480dd12de022c003810f027502a603c82ff07d6200c59981c3038a066c112818308de25bc0458007021e0b941c7836b015225ac0f38966821305cc0ba806300ce05e443f810902c225ba084c11f10122174031817502e625a402f817910fe00844b2806712da01e42f885ef07160e241c185e7002a06a408e88430e1225dc08488031666070c112876508de25ec37380dc82130fac08483c10dd225c208ec11d0d32070c1f58109044a0f043b289710dd625ea08fc17302ea018c00a805f00ce25b40bc887f004225942f885ef07124b2c3fe816312de06a408f810912f61b4c37389770c521c220b1c17502e605e443f816181162c5209dc0d305c5046631086290231047e3fe92cb00c605d40b9896900be05e443f802112ca019c4b6807905fe17c42f783890706179c00a81a90ce20424369876510be202c23783c112e2059c374870912ed042606e83eb0c4218a44bb8567239d037617f83bf078225c408b855b0a7614e417282e30ba20dac40a80ed26a102c60ba817312d205e443f85f10bde0e2c1c483830bce1a3431380b10386071411285e9105a20c442b92cb00260374003808b12de04243448d3a81bb08940cd82ff021e03744bd87650da60b94001836b03d625aa06ec37705ca1b4c373816312ed02c631387c30f7e200441883eb016225bc0458081815e001a033c05f00c617c41c5817502f205cc00a806701ba21fc4b6802104ce25944ba8627010225bc189809104be25a44b3811f0f7e20c4675869f044e080c631411f87160e240e181c5044607f463140818c4e05e40b9817510fe17c42f7838b071202044bd8377021202c467589690cd2096411d410986ee0bfc41b883910022ccc1f581c30782066c4b881170dd60b92040c62702e605d42f885ef07160e240bb82a90cd617a441b883910022ccc1f581c3078225c408b810926de3262033c05f00ce02041ba81130bc205ba040c05f00c605d40bc817310fe25b401080c7018a259404086210c4e18a44ba811992ee4b7c2b388fe810305d4031817300be05e443f8021018a25b403380150102066c4d089690446327a040c17502e625942f885ef07160e240e187bb0f861efc3e5880110620fac1df80811656123a040c17502e6259422a838b070605e43348ceb12ea19fc4b4822b0076020a033c05f00c605d40bc81730232047c033802312da0f4408c808102ea05cc031805f02f2047c033896f12e2156c08b802112ca031406382ff07160e241c185e702e200540b3813b033606a40e183730476058407141678c4218a44bb86e90f2d058633483730f761efc42b883119d625d433e897b0ec61d9436985390a760b842e8829712e64d4438b834912f104ee0b9817512e205dc15489a112d204ec0848c98827705c423082231b16010c3018b6d084d020602f80670101047e43f811f111d046627b83d500be018c0ba817301ba25b44b783c1010332dc02f817900c605cc0ba887f0042046401d80808233087411181a91b09037602f806786ea044c0b3405f80c605dc0ba817312060dd4033816700c6019c0ba817702e6240c1ba817910ca0464003805f120e097c02e880480bf05dc0ba806302e6240c033817910ca037401284bd120a017c13380cb12320e6c12c890903ce243467792950bc61784139891d0d12244c4858bc10cd606146b8405f82ea05dc0bc806310ca05cc481811900ce001c1ba805f008605b448885d70bc2245c48984091a4503760bb817500c605cc481811900ce047c48a800702f22194487802f04c64bbc48481e7121a)))) (q (q (ReplayFast.packedGroup 6 0x3962ae80e50d8a113a072c5b70732157425a817f0d8a13d4072870e8b1f12d42db834706aa2e441a68af907321acc35b86bb171e2de42af870f089e05fc27a80e581ca148c26e4057868e285c00a835114fa0d545c8834d15f20cb421480570cce151c4a984970bda12645b781990b1e1adc35d8b8f16f2157c2d9818108b21cbc5c98b870e2e456a2c7c5a105e21d14640884e8a8f0d1c1a68af9065a0d4453e8b6506aa2e44326805712a60bcc00a85a10cce0e6433188e3097a00940cc8a17049206142a386b30b1d151e1798177002a1dec8ac86b70d762e3c5bc855f0e261c3c2d9817f0c4216ec0e284f50f86148c41385471701198e32685a10496014c05c879526464b243a2882904121acc5c784a5830a114450b4057802a009c0118a1711c609240c284a500ad15061a3854080af014c02b45df868e1c5c5c9835114fa165c3bd85bb0bb6178c2ef8b8113b22dbc33186610a8315042a3866f96f219ae07589528cc717e42db84528cc305cc024806911c6092c03e849f266519662db84b50c730534229444f8b6e12d40bf84f5029a15fc227463386860db40be426f84de132c35d87208c4f0dcc027460f8406328c38d81f28c1700340088e2c8c0b0ad41588ea28c070f7475345fd8be23a9c1ee8eac8be30fa451045eb8aba136223ac47502fd17a625285a1016a1d0c99187948117022c0b645b985e604c22c3c2f510521adc4de446d893210242364577a1a20c64889455b9e320c64783453983fa07fc78840678b7e126403340b784a602da271c05d0051134e002813301e201841a88bac89a34c1429482750511131e01f80371e55124e2eb85dd04a1123e3478674891703445bf4487839e074c0be428989b20a2426e446f9e3201047d74465a2060c64866446387ba0eda22ec4af09762bf2225c27f04f64aec1a1817c809f013c27140e3809e038a054c04f0151096e027825a87b7013c1ed4449809e2dd2223c04f149110f6027849287cf013c24343e5809e1962083c04f020d0eb6027844a874f013c22443a3809e20721cec04f0e310e56027863286e3013c592433d809e131a106c04f04190cae0278a408647013c553430b809e2aba152c04f08c509d602785868473013c2694201809e13420c0c04f260505fe02783ac82fb013c195417195de104a0acc04f07aa174c5a7895c82971cdc35e843d0e3d03e616d81ab0de218e418586c50abe1c4a059c00d0d7d020e154807189ee2e82037c573082501964b08585000a109a02bcab30171013e0c0817f00ae311c0158065009e052c2238c6d002228e202bc06f00e2019407c84651942013c0a5844718da004461a842902e200240528057067a0ee41de83d707ca0f9c2cf80b324fe207c0ac90650105052e032804f06e2182c2fe860f0c0a052a07cc065009e0dc430585fd0c1e181407c814b93de114a07cc065009e111c03780f90006004c008861718e503e6032804f088e03e400980110c3631ca07cc04f08520ee4307860b07f62bc413a406f80de00dc636406f80de0196302860f009e03e40328013001a4a7c62440658c0a183c027844f00ca05fc0be800501e6137c44040f98c1e0604302804f089e05fc032802b000a0f5c214817d040203ca02ac21d03e9013e02a801300220034027814b064631cc61f8c7d00e2218c63c82b10c3a28a407c414b830205f4245404f80aa00440c0817d009e052c191404f809e08e402a8011002611bc1528c7280ab01541d2848e80ab013c02a807107460e741d383951942011423287a50f8e34742b48aed08b912fe5cc82d30fdd128e0d78a0e891f31b42378055830205f402a807715aa000a1c1c56916d50c8e009832285bb0114549404f950a013c636818102fa01dc0fb82dd15ba07ca191c84b18e5013e191830f009e17f4302858d08de212c6858013146e31b2191c383064601bc6364323873a0e54191804f15ba01b2038c07119c90e1600d80f284bf137c1de40f98c1605f4302817f01f213d406a86ac82f70fa421d8d5880e301c406b8385009e05ec0bf812104e61ab2038c38504bd01be0218065830205f4037806500e111be0218b0484730e741ca858504710e1623780d902f605f40bf83848917015403b400b801623b2237c17d02fe006c68080f30d9e1ab21f5c1af034509961138ae2832f1be43bb405580aa0994002819684cb01541ce83a70c36350410c4055873a0e9c10a826500aa06040be800500e1015613283a7073a08540c0817d00e20e9c1ce82170c2634cc0be817f150e0e9c1ce821500820fac237818102fe1e8c0158055118a310a02ac18102fe0e9c1ce82170c260854019804107d611bc3d1802b070619842fe860f0c0a015424583d10922123c51d858913d9123e0c0817f00560e9c1ce8383042e184c33081f7091e32ec1f480df1899123e2fe8181074e05fc01583d107a626e4293821d09461cb418781ec8917182c0c0860f02fe122a02ac1f7074e0e7410a82170c2601041f5846f0c160604307817f00aa2934245c3fb005609d465d40558bfa18142c4825f00aa2e24689446f906a329a1f5c3a7073a00cc10b86130c32182c1d1818102fa183c302817f001a004c6ae8c491aea35a4015802901e60f5c1fd81e109ea0fac1ea87eb09b90fae27b852701ce35e21c2c123099e03ca1c1c5fd0c0a) (q (ReplayFast.packedGroup 6 0x2b0c24d811126824c341c6882106c2165c5938bc7170d04461a3801716ba0064471839b069a2be41aa8b9106a229f42d9804b01d6254c02680cf002a16e2026c2f302ee1dec196839b071e125c25c80ab009a2d94429812d0b4227642f987a7018603240468ac306c20d9c59381111725030e2fc8015018604bc07d816e825b214c0b9877b065a0e6c179838d06d20d8c1b28b93164e2b0c0488b6f093604440678015025904461cc832d0bf2181c25c8b650b4219340888745171e1acc373870e825b0cb41cd80cb025a01e45c080b501fe1e743d8815e826305cc02585b3068e0064471801716ba0d545c8834d15f20cb41cd93410156033c00a80eb12a60bcc05a812d170102ae3bd8497097202ac413412d8aaa05fc22485d90bb62e1c5b78b930b2e126c103404d8ef6125c25c80ab0fed012e1a3801716ba15443354019868e0d4400c8a7d00960132088c77b104e214c422832d071e0bd435b87890fee1d0436987590e2a1dc45c940e58b7617142e685bf170227645c3917b040902e65c085c913b102d607f812e815716845b2401980320d1c00b8b5d09520d4453e824b06aa2e441a68af9065a05440558b7901d6254c2a882f313a102ae3ca881126461e6425481790ef615242ce86bb09d6208c3a084c30b761c542b8844e80af0ebc5b24019868e0d3457c83551722015c5c786b7002e2d74254835114fa092c05c801912a6053407586d11e29015e1a3801716ba12a41a88a7d049602e400c8953016a01e40bc835517221dec1a68af9071e159c0a6815101d62de42a4859d075e2d9402b882710a604fc32284530bf212b40b68b6f00fa276202bc5bb02fe05b425689d90b9a2dba00bc351068e29f41aa8b91069a2be4196838f01562d942d0864d002e17b402b85f9095e12f45b788e30496014c2a98b8f02221e5407280b482234c8c964874504121acc25240e580f201f40b689d880d72e6c3cb4057868e005c2a08b81015617b42a3853f06aa2e441a88a7d16ca1934333839b01ca17642e885db16de2e1c5c9872f08121c5c8f9806b019e3dd402988e2802f0d1c1aa8b9106a229f40558b650c9a16841a68af900ae005c5b784af01ca0cb42b285630aba155c4a98b8f16f22e0417986b710520444991812d051d03960a8817e802f015c1a3835517220d4453e80ab16ca19342d086670ef60d3457c8399065a12642a380e5026204fc3a2882916f21acc5c785b30aba1144389817f142e185c25e81851d26238c00b866a8263126442888530f32209c2e285cd0b9616fc5c089d917262e1c2ab85ad02fe29bc25e807911c6092c02980b481cb0d1c1cd817911c612f40a680ce80af0d1c1aa8b9101562d942d083510cce1dec1a685bb00ae214c0988b810bb2177407240578bee16ec2fc834706aa2e441a88a7d01562d9432685a10cce1dec1a68af907320cb41cd87450e8620a43598b8f08a21c4c50b8617049206146b6805702ba2dbc24c88230f9208240248053019e238a0aec5f70bf217d40c0845917261c5c5c341318b762e442d0877b264604c45c385d70ba627645b781730932207a098cb910ef6168442981311726212442b93230bee16ec53e864d15f215a439787171c2a207c24c8b6f0bc227641b487610da61b6c36a8b27171e473c3208617142e06148ad41318bee16ec2fc85f50302178c072cb6f13b2126456d40ab868e0d545c8877b06a229f41a68af9065a16dc25a858f0b3216ec2fb82a5170e165c05580e516f2177c32c879f0b0e2e04262837f0e2e2e4c0c085e316de27640b98661103e057424f8a1711c60bc40aa8015004604c44a9437f8b2e0dfc3a045878bbe02ac1a38355172216641528b870b2e16ec2c785b70ef60d4453e834d15f20cb42ec85dd0bb62dbc4ec8b9302e60da4330871702ba1d0450b858710a9177e055834706aa2e442cc82a5170e165c2fb85bb0b1e1dec1a88a7d069a2be41cc832d0bde15045c085dd0bb627645c983690e2e1d04424885510ae1d8436987110c82285c2c3c2f1049230a2055c347171e02ac2a9c54b0aa619ba055c347069a2be45c78355172216641528b870b2e12d42db80ab0c42161c322863881570d1c0558b7906aa2e442cc82a5170e165c2fb858f065a4a7400a80eb12a6198c42785df0e89198e1a3834d15f20bd464040ab868e0d3457c8355172216641528b870b1e12d41a88a7d065a19640968663109e4a9c0554663868e0d545c88597069a2be4196813f0bbf1d0432285de825b0bd441e870b0c420e641cd8183030a285c0f28027025a254a32cc5970bee16ec2db877b264604fc3a086450e2e2e4c0c085e316de276433084528b33163c25a85b706a20d1c53e835517220d3457c832d02fe14fc2b285630aba155c4a98b8f16f22e04179859d022202ac0c18185142e04b499188110e8213ac38a84c3098a113e2c58b86825b0e641cd883d0f3e1c2c0988621002a0792088c7db25824d04088883d025a13ac2868598854b0d1c1528b810a82163c2db835517221dec1a88a7d069a2be419685bb0bee17542eb85d3172627645b7817306d2113c5bc859d0cc219645c7815d142e0bc41248185257d057625a815d08a119662a0834706aa2e443bd835114fa0d3457c832d05ea1b543c48845108e209c614849f0492238c50b802502a9113e22786190cb1) (ReplayFast.packedGroup 6 0x40822d1c07d048d16862ec85db0d0512c6258868a8b3f1d9c50545998aae12f40bf4597807e07c22c9ce5107d2405a29ac60702660fbc29a458f8b7e11b2123c0530c96091a236c46d0b2a34420abc5c30b4a055a2c3c5a10efe191c4c387428ae3004c5634565a1220acc8364563a06a0acc8234553840213721b6c36d05e20c8221bc5db086d1546840908908c23e52132c46904c90ff634d82d307f915263b3822a8a77174429d85ff0b190a6616c82c902f903be07784d885270a4c14c817c8a8f0a7427980f48a8308a4634453f8b0a107a29ec045067914e601d82270a9914661138364849f03b4015409f951620fa04ec09d049e027a28ac5150a3216742cf89968a3314544ca85a517a514562cd85a10b46267227fc779168513ae3938a5e8973036416884b387fa09ea256c0390825047e3fc8619023e4a0a224c41f08920f52255c0d9025d12a619283fd88ea48c208fc61307fa047c47f447586864aec08c8474894b0a5c9a14485808a0e8a23acabd02f9116623483ca855f1cd43b389ed0e5a15a418782af099511462b785c70999113e00d844787ba05749ab4403826604821d7c6310de10e2e2428474871316cc27a4381940e09f2030c00d00220184715437f8a62260a030c3af00c2100c006800106fe0e0473d8e7709ca06f4218861b1cfd0e06006838116290dfe58a8043001a39e41d78617001a39f458a8041001a0da47204061875e185c0068e7d088e2c5400283af03de01840d784250806185c006800107120dfc1b48ea707163ad442d83d707624b521c4c447162a10940208403075e185c002800d1c820da473b8389071613dc2948e85145a3962223c00d162a10941c0c0431cf107be1c081ee80c310941d7861b088e113c0308b14889f2c542128043075e185c002800d0002113c1c0838b06fe3aa475793e91d4d113e0f78eb4888f10941d78b15000a003436981ef1cea018600281ab03520aa41b9826d05020664030929706451096008800d1c55100e201800d1d05100e30e83ae83df0ce414d81ef04fa09ec947836b068e100c30d8361033206a410592e4875f004c1c6c00d1ce10e2600283888717149c1c4c3d30bd629e21c3c43510c10e0614d87de83df0a6c0f7437fa44a391a1b4c3dd17790d9e11987e506ee06b21b2c46925ad0d8617281c702f90d7623392d686a3440487d82ab21d50d3601f842486730b0494c43358c0e4b0a10bc255042e288c10a432f8bae37da189c04511f5058e14887df05a6058c13f863303590c3629380fe820f010c08342fb8686111a011c4bd00450bce02183a285e30e3c1cd8236857f006c91242a58c3642fa139c423084e49042d4868306721dbc394858a84bf136c26c85790a3205fa120c257046e0e440f1423d844a27fa11dc2fb05be0e3c153422185920b64191421b84c60322104c5b701e5081e1e9848b024604dc202420585b608446fb8128837f436c0218f08830b06141ee93d2830b4d3486f4181826605de0178029097a0fea0b7c13502cb26bc07a415f8d0e02ac341415d89ee1bfc1dd41598ad213fa0aac25f09b1050e2188bb2827f10c45db413188be0f1a07cc52b01f21e32097c52901fd04b68c480f2822306fc0ea40ff82b2137207ec58509b503ae139822081cb1a2c1ea875526d503363b3868481971dec1ae833481871de4197871d168502e618f873306ee09fa05bc04102d902d61c7839b047502ae1bd877081230e4c3b840198a7a1fec00c408f84a6188c93e402387320e6c011928b019e4e24066408d8a723c0c10190aa80d70b7c2c982e480d305cc24f807d0b9a086a02fc5af00af12d40bf404d8ace0c34387404b8dca15640354019895602da00bc35506a20d1c5c88a7d002e2d7400c88e300962de402680570c8a19345b285b70972114a02bc347069a2be41aa8b9106a229f400b8b5d0032238c0258b79009a16742a4877b065a0e6c1c7813f109e214c42a93230f7e015c25c81550196017c0348b6f0936209c2dd85cd13b2021c92d816a80d302440478ac313b20d941208c2902860bc44a98021142d017e00a817302ee0e241c5805f13b2254c593808d00422b0c50b819d14f5015e5bc805716b901360348056809705341a3835114fa01341208ac3070e0e2c025801911c6005c5ae835517221dec1cd838f01d602444a98b6f0936039405589d9011a032c06484b901862d9498687c081570e3c1a3801911c60d4453e804d04822b0c0488b6f01ca03ac4a98249070e0e041c5804b06aa2e441a68af9073602d45c085550156032c04492c681570e6419684b901562d9442987e10b4219343a288290d662e3c38783fd0da62c9c07e81a1057d02d61c783470032238c1a88a7d009a0904561809116de039400b8b5d093603ac4a9838707020e2c025835517221dec1a68af907320cb41cd80ff07822e7442980b50c0e12e45b285a10c9a1fd43a28829102e1acc5c785150da61c3a05ac0ff0196033c03c801502ca08f405a404d8b660d1c00c88e307360e3c02685bb029a03945b784b3062605fc0478555017101360a6804b0b660d1c00c88e3002e2d741a88a7d06aa2e441a68af901d6254c02689d9026204b2026c39b068e0064471834d15f20d545c8835114fa005c5ae85b3009603ac4a9804d01960bcc0bb877b065a023c043808d16de))) (q (ReplayFast.packedGroup 6 0x270c44d89bf134a050402986ae802f127c196804d05ea0a3c3e987d925824a9c40387dd165e213c03e8127002e05e415d89cf1392272c2cd874082f327744ec8787134d005e196817302f20aec1b1801704a64b720bcca7116721e1c59a4127824e05cc46982bb11b905ce2e6846a824f227c15d889c80fb05cc0bc85e708d62292026c07d115605cc026407d8b7201f41358b3714e62cc44e68247169501f64ed801716e22d9c2d18a7e809b22fc46a88e5051623e2012c37b0e0608d42ea80d113f6069c2d38025065e04840948127022a013429983950c3a04d2011c37b0e0608d406881a70d66008c012832f009b169c09384f4804b133c1bb81288047069c06886b3009a0dec381867d046a1ca42ea872501f6095c0be832d13f6066c0478023004a01f20f2c1a701a217544fd837b0e0608d4012c02507a2156203ec49f03ca086c35d8b7b167a301c03e88f08437127c5a88c2b172a23f403ec2e900f9079635c86b705ea23cc5be8b3f181201f615d817904a60d64502402381a203d40d380d10d6601344fd872506fa01a4047837b0e0619f411a86690baa1c5412b817d065a04dc099832f02520454299832b0c76008c0f281930c7201f435a89c51632233c2d18b0680fb270400e88cb160601f4125408f86f61c0c33e82350e521c94068825702fa27ec0d384d90a3603f4255837704020484099854b011e130410d814d01ed023e0478047000d023e0a6932106ad01a61bd8703046a19f424e8725093e19a439480d1034e2c5c58d8b1f15f62bd417783590b1201a41bb89c702e612ac12b817d065a04cc2a58b010c46023c93e88d1049a086c59d8a6c8a9718ec1ff4069834e095c1bd817d01a21c94381823515ea16243948afb06b2152c2ea80fb13f604dc1978129022a271c299832b00462c24468859b00d1162619781208ab30cbc08a404d8e1e01342ac8124822b048408a81288a1b03dc0a88588893f1dfc3bd877d1855127624e849b093e2bfc01288cc824f1554093437d86fa2c3458886b516250df6286837d17d5143635c86bb17f50df635b8bec86ef178c1be82351bed03ae18f923126a20ddc0758c6e8a0b18dc51544f3826602221a6c1b50da904ee279813a85270d840cc422d803649ba0f6c1ed0352073c08c82cd129a1abc32286eb0036187c149827d061e3c0c937841883db0464180801b045a0b4c0f6810f059a19640d392210552141478c834d03f23bb478b8f131e12144c0a44505845a006c13e8055861e01520f6c01b045a09f4187821d0d5e191437581ed16823b720f6c6af03fe087400d81ed045b006c0038119034e1abc32286eb05a60b04166830100360224076813d053a0a5c071817d005a08bc11683d70a0a262408c82d306021abc322861f0c42143437f8ef31dfe239c77b46ff8dfe3c943f88f688dff09143a48f4a8a1b2aec77e8f7b1eee3ba47a9850d08b11bae00d8c1505364d2c67c827c83df006c0f746e9a73e05fa04fc01b036a027c92846e7803610d621a80068dcb004c17b46df82660e2236dc18f082a104c0fb84550852199c25d83d08dab20fc0d1828105520c92270c01b01fd12fe14b84f109c108ae4fc80e483db09f41878007006607b20b4c169099e2e6425f822a8da7058439546cf836a0a0441f46c789ea04b21c4c01b07111b166738bb48d87101c02346af9e221ab630d8b4700263c0a1d7c4f7075d1a7e04c80068d3704cc9e6802f04c6021c0f0839102d91a66136828125264d2a327c133182a072c044438981ea03c45548388886b004c04c43f9803603841fc802e869f006c18643498036287421a864e84b3088c056413b8036136c30c861504fa0d2409d4089805e00a40448259066d058606d8161069e4d0a13cd26d04f24dba342c7a1030119fe00d829b01ea295413e46718ef61df435e430185a2046209dc0db09b20c9436883010dd204ea1dbc431076d17762ee827a8107006c08c808301fd14ce1e885328cdf121c0d4466b80360bfc182827a8cc713cc30f4661840607c2225c6f90dbd046608c801b08962af413d40c18ece4a0c06086ee8cb34d0c13d82c102f90f3e1eb8455079d195e15992cc8c9706e46ab4647a14e0be48524631835606b40d7821d0c61190601b8f0888ff11fc0bf46398c72190454f86bb1569190635c86b7154118e65368a6b0d6a29a2184c309150518c696b9163270d182e36184ca8c0f1a2c2d486eb1719103e1e883d50aae181c5c6845d07ca103a303c5f90bb6174432b840e8c0718540f445f3844206aa2f7d25504520aa43b9440b8a0e1d9c2058a8e8bdb00fc2a640ef81de03da2f5c57902fd17a637c92fb1741177e2988693091604cc2f0808a8bbb11d413f433387c206e419945cb86ea2802125c24b00a617a210fc095043d158e2ec88ae8a6b0f7423187e90791030636380c0819705cc06542bb86b20aea1f4c5f90a690d061a0856286c30bf41b043c587d2180a1a0c0fb0789055e1a081568b93097498d44d181b213422a3c0d50a8d171601d93768b87034c0b1456b8026182a148c0d3052109d606c827489d712241e844a581a612921a4c34909d5017e2ae805e86fb178c1be44bd84c215aa1cac3ed0729009625e8025156102e605c88328b7700fc85c45b99d663f9c0528f42857709ac15d45a98bb2176c34545a593ae) (q (ReplayFast.packedGroup 6 0x103c5b4428d8c3242ac0fc90a50036489478182678072099a145cf030c3242ac21d86b3170a0a2c856808d1b0d0a2e30c90ab002e4294781803504cf10ec00893c484c31154034425f8ece1fe42af820883a315842ae802a839f05f40e882e4818b03140e7802884b714a406c84d681ef006c07b409b8136096c8f6846123ad096e2348467238d095e2ea86f484a7145c1f3424d83fa08f2125c3192231091e464908a8483133c096423f89b6155426e41238116048a11bc4db07b6137210dc3ef02fd085e27286c084131bb45b086f4825314c409441e584be15fc26d41a7883e064e239847e82f3036c07f409d88fa2b3c982809c82e711c41e8416f803623d20abc04125010556864831921d1053e25a83fa828304549cf4135808a0454210839d019d013e2fa85f90bee17442ec83a7009d0276022809d0b320f42065d3bb086e49aa002c0050195033e04e80cf13e60e4c14641278af64e7a065c527086d02ae29381548123004c34a401786e2005a029c011001a389a00bc005130613dc266847b0ad2107c23d83d10852487c00b847b000a130c4c1865d09ee004c0088b491b26187478a404d89ca1d7a002c47b000a109c021805315be11ec002841f14720f42002c0ab0c3602ac30e80ab002e014c4c185d10b16180423d804d000a185c52280911531023e31f8784800b02ac00b833d00a6260c2e8858b0c0211ec02180050a7a0dfc1e8855707ae185c52284050f020e5c093808f019604d2026c0ab002e0cf402989830ba2162c300847b07a2155c02180050a7a1a1c341804d043a1e041bf8617080a049c1cb808f067e04d67718f3b1dee292c796412782ae053a055c33d00a611ec1e883d7008602ac0938f0d14ba43ea055c0ab00a60cf40218017130617442c585ab0b4e16b4300847b07a2155c20d853d0c26101409a816f214e0ca432286af0282085c25e86868283199c133814082df184c4c18017000a11ec6c1814f87a2155c5c6816f0f02053c341416f84fe09ec2a4879b0ddd053e162825b0c0d04d600b833d00a6260c2e8858b08f60f442ab8645008616b420d80050a7a0e6c19b81350d5e053c0ab87810d160bc42e183010a6d055e13f834304f5053e19490a7028307f42328812826b014c00b89830ba2162c2d385ad000a0d2c07b40ab8c32014c19e80430156049e009814e815714f400b8053067a00cc0218615130611ec2e8858b0c0229143c0812707a20f5c05583b8824f40347b191f72292037c0fe921722f902ae21d8f0c811f4234806917d149646ba034c0ad092a01a2026c01708f61a1c341804d0155014e029847b011e0f442fc801708f612ec343868307aa149c055408f811e001426d41158afe17aa047c47b0afe15e40bf851707a9017e221843f02fd014e23d83d113061484267805f083d014652280ab0ee21a1c1c99240802f001400b404f82fe114c2e8841e800b001419e401788f614f400b8053083e160c2be83d11306155c0bf84bb07da1a1c341876d0e4a013c3338bd508f6014c29e842307a2107c2be85831306155c0bf84bb0d061db4343801707da14fc22e853714661ca4392804f0cce045411b83a1047e010c1788cf107de09043aa830709ee16641eb85690e2a0b7c09080ed0a2a023c30e8051024e04d45dc80cb22f904d65dc813523fa404c7668009840610ec004413595ae46b4518900a824f497c78640519e2a0144101918d237a483c51890228197004452e405180a2049a047c47b0a7a108c1e8841f0afa160c4c1855702fe12ec341876d0d0e08dc1d0804305e20fbc1f68725009e199c29f84f707ae15a414082a70d66023a028c813019601440ab8a94819722fc44b88b311820bbc0654127930225fc4b3898512fa0bac065408f8ad613341dc81271e1e023c5664127887647dc8be8a1b15a1045611789f11d3a05f415082a3272e05ba027c04f028d014e97c8052820f00ec7d140f380763e62047c649031901a60dc862e80af391c1118e9a80a7015c029801708f6260c0348635041204b202bc0530852005c23d83d50a3e015c1b8832b0b6a1cac398876d07a20f5c1a18321053615ac1dc4053802e11ec55c837107a2260c1958557096a01a407e805302fe110c2db899f01e604cc29b40538bea2ddc2d485db025a114c352865b0e5e0c14319401788f6014c1c7839b0732023c07a80f70d020d1c1aa8151002e0f4419584b50e5e1dac0bf405787a20f542978056802f11ec340853d083e160c1e8898302fe12ec1f7845d0d0e1a0c9448ba9046e005c0d5408f87360e3c23d853d1b36041c1e8898300d2112425d83ef0d0e08dc19e803300fb0184001405380a611ec6cd810713060f441eb8bad09be01a429f841f0892169c1f484f50c3a15ac1dd406987a2366c25a832b00be16bc29085db08a61d1c27a405388f603d407b8681020e054c67885b7083d01362d0898280974b9410c82610d0d00960e381c902f9008e0fe803724ed00764178ba0802f0094047837b0e0608d419781e5004a008c1bd87030cfa08d433487290baa1c940d380d104f61c5407d825702fa0cb44fd819b024204a408a804b077e0f4419586d10c76009c09a818301ee064c54b850d029a125c2038017009a00740348b12803b014c3a0873f0b3a0072029c84910a2201c597817314ce1e1c587404d938e) (ReplayFast.packedGroup 6 0x21c04541dd83ae006c30e90f305a60044785922526de3e82013c09f0c2e43b403f801b0522187483f829b173e4a141b5903b004e1bec86d40278c3643bc03f90f309ca130c1c48d9309ee0f4c013819906461d7c78541d78c2e43b400d82a9250a432c158903b02662ed450e8320813f42940eb90db013e43cc009823b05d240ec16a81dd03c20a0447b90ec85ab3a8486541e1813e43cc174903b05aa0782174c66d00fd08ee03f809f21e61394009823b131643b211dc2a9013e43cc03f81e121960ac4362903a83c3188403f809f21e6139400d82ff04f5027e04f86150475027e04f90cb05520ac481d8bb509ee185419641d783ae43cc04f90cb03ae43cc00d8007012a40ec4c78aca83af004c1694197816e01fc87a819703ae436c28481e11b2643ca0f0c61d032d075e87a807f0036001c30e90f30e92364c81d84f703ad065e87a80b700fe42940cb81e121e6139433d82e8832f43d485c819721960acc03f80b70036436c136828105de23840998a6083c3429400990b9032e432c03f80b70036185487681b5031a0a043d6903b026603d426f83050f464f340f09360860b28445da4197a1ea02dc03f819705ea185c876830511d2436a182c07f21ea43cc3a4903b09860a6c36f42e980fe429400986f307ae02dc00d874920764f349b0825f03c3098c17e81e084bf001c5da84030a5e1a6a0cbc25f2172027e30a809f21d90446367827a816f02dc879807f1cf2003416986bf21b502de30e80b71cf242e4852811121e60a1c0054111a14a42e473c81b3016e065c0d18e790c2a43b400d82a9056240ec16f811121b50b7e2988a1d14f2159c37840b79cf242e486580b7214a0b7c15493a516e50b7e73c80b71ba642920cbce79217243d4006807f032e43cc16290db05a70bdc03f42c58a12314a0cbc19704bf18748524197836602fc86580b7803606cc0d18a8b001501fe19580b721d6065c19782c521b60cdc876807f21723054040801b0c3a186c10e803309ba136487990ef0ad2137c0a590f704be43c4001836500220ba203fc07f05a640ec158833721d6065c19780d5275a4ca427684dd041217548bf825f06090b4e1628337016e43ac1978bb50d0a0a7e15483ea832f43d419582c521b6065c81d8617036243b20cbc32b016e0b1487581970396185c3424197a1d60cac05b80d9000e01fc134832f02d32ed4245837505be0a7c26987d6816f0cdc73c90ed016e137c18b40b7865e4ca4875407f80fe0cdc19590eb21961874879832f04a20e7c83f84ed0c36082418e90ee80ff43d416290db00fe40ec289833c80ff43ac197832b219601fc91482ad176a122c099867f06d6124c05b407fa1d60cbc865839f04a2282473c819700fe05a415490b9066e4e948764197a1960cac87a833721da1874879819721720b1486d8e7921da0f8487584b9048a40ea0cbc2c521b639e41f0819684774944876407f84a20e7c91886f50baa01fc3b3917e82d30b4c0b4923080b7122c099925b176a0dd4014823b05be021c07883a100b629921a1c5d709150cf619683378c2e0caa197c32b09ee0b1486d8617065b4d5c876411182221864877432ba14a004c573869e86431f5486d431d861e15a43948b8321ed0bfe14087b716890ba67d092251e150b1687584e105fe0bd416290ed21d613dc2948527207643d418e90cb056a0ba218ec52721ea13dc87680db09660aa41744307852a05f217fd0eb05fe1382182d2cd21e10bfe85c90eb0a5240ec29390f5057213dc16290ed05ea0ba630e82e885eb006c21a90a484a7094c1e842e9974243ca097c0db025d0b1687582c52196282417490b909660b0416681790a420c341f882f50d660bfc9c28613276205f40f4817f175212fa17fd3b3055243d427b84d121e22a940a490f70c260584369831d040205f40e783ed0d56190a17ac62115c10ba617490eb058a432c17a90f50a4e213473c81b30da90bd6268903b05720bd4878936f0daa3e840d98489157239e217ac4d10eb640ea162c2c505d3185c85242c5a1d60ba429482ef2172185430981e9058a39e2177c013158e40ea174c4e121d50b1600682bb81aa1a7a10fc32526a20dac17282fd05fe00ba04ac5310d26177c04a848a83af2ed42458375043e0f520b2c61302ca180c85141658c2a075c4c982db2066184c16990a1129a087415490af04e20c3c05890b3151e19b48538585214a165c04683f707f20802033cd9309ee142c819806702ca2ed473841658a16019c1f083c70262115423090ad1f32289c034909e80cf40cc35982a905960b6c16a909f274a39c44fb813302ca137c033844521650a9e14590af00cf1c546868d0900cd0a8e203828b215e0a8c8538b6924bd0a8e00d8a250a6a1184219828f99523e6208fc28b215e0f741df86211a1a342438a8067214e047c858885b048a06bc8198685268e39c2033c4e50992132c2318a2509f2019a08fc01b0faa047a145c6b3170a0a2c85186192156280c78186192156006c91292f91f3204fc852428d82fe0e2c386428b80360a347cc828b00920a3c5a690a4851f0a347cc8619215600f41478c9d21590a3e30c90ab08620a347cc803d05161acc5c286150036319491c84550ad24f1c73883d507a20f5c1f783f3076e291426f85db09b605fc280803d080e4c2c20984550ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x61c85183dd144a0da427c84630262115c23641878a3a48945a783d507ca277c3b48490810b0b0c0424055804e061c02a90a2858713945aa4055807e184c855843118ca48e400189fd08aa118422f8569002239c47cc90ad1e0648cc02a8a8e85231bdc35e41878c2642ac0c3800d1ce22ae422a87b8830f42ac9ca811f89ca4f2a055c027030e009c00580ab01ca016e854805b069e046e08f90a281571c5401386150156429c6948d2d21fe184c08d90fa84a714c403d86370ff1046e218811b26261ee491684e709d2126c2df927481571854005802701ca184c1a790a3215600fc05590ad0ece48e42b4939f277502ae01f8e8d215500762188527003621341c680aa80170394005801d03af130c0138b6903ad08ee28492c483af497c85781d10c3242aa0e8c431247212b401e8f03057e3e6200ec027003a04a20e6c225007e07d420a871d0cf101c614580ff00e242ba0bacf7f244a3bb2088c529109900760058027003a044485d90bd213e004c0ba90b707ba2ecc1228433206a3c1406c8bbd03a105d601f817509fa42fa0bad0c702ea073491b90b4839b036c30c80ff00e2430a0bac17500260d0485a80db04a63c14912859082231bf408882a9214e42a411d936f1f3248947818433002227945d983b908aa360485141118dfa429c85490b30222428c1ee9357066609140eb41118222073491b90a0839b04bc0e64205851642ba00ec027001600741028613030e0aa411d86fd216642ac01f936f24720a3e307828e8477036c06c82e2803b009c00e8205a13e431c85d8613217e07fc0f890b50632129a0e8d2251f350076013801d0c2608140e88186840b0ca437e90b3215642845cb80b108620acc5948b0b1645074691880db061e00fc13c81f3011a07440f881e1a44a3e9a0e8d2251f31061e37e90a682eb4c14294845507a62d4c1eb85691976137c12d411185660ae4850812f2065007601386fd214e00fc30990ab02ea48e2005c11100160a4411d81110016009c0c382a9004e078430c81d12186081485e84e5003a32ea0e8c2a903c24944154910926de13943a48fa505ce40fc214843303a23c3c16782c3041a30744758e7c830f0aa4854909f0036061c9b790ab1f32186485784e50df2112c91286bd0eaa3c0c39a83830e5508ee088800b04760a46858910b218a0aa4928423b8222002c11d802684a710cc2568c6105cd08ee37e823a83c3094c0f042759f3e489478441f1807e10c400981f084bf0a044d94253830e4944882423b8552427c85390a9047642bc9b78ba11f3213dc00d922509ba0e0c781423b8c32065a088c027022204a2102d0b711ce430a06fc0df004d07c61de841303cf137c2b48814824b094c1e9400b804e04a4005812483bb065c28486191375049601381110dfa04920ddc14321f5049685490a3032e047e1ee8131215a00fc08f4111804e037c072c6fd004d037e30981968017009c092800b01be42c4862910b0036039486b86e5223618648888431131e4f1c98990471d0a0f5c12f40e58036044206fc02701be42f484f80e5216a06ec861861903c106ee1438b2c81cb006c13d8281030e42fc30c8b2d2185037e01381bb01ca006c0ee861903a206d406f8a1b185e07c49ed81e7249107c67ce92251e0d0746867895f2211039600d827b04fe0a04187803f03ea087411282230eba20fc8838fa5033a122407241bba15207440dd41d79ce240cc27b8bb4837742841598d09030e09b492490ab062a186485781bb089617a492f828308a206dc06141d1803609ec14081872156186459690ae8017049400590b1218a440488581b503a2435c25587ad208d002e09280270016065c0eb81e1830e42fa0ebc02703ae07760c39105182243420ebc18721f644140e8c6cf0649016e145861e8017009c0e88619001642f485d90c3095640d402d835b2169016e00d8013064a48c4140803f2692137c40a82390ad21c9c36d400b8c32009c0e8801303ae07740f082870e7a002c41f875d143240fc0d78e7d21f214a402d41e1a19e433406f8a1b1f3a055c78341dd8c8a006c13d827f05020c3c01f81f5043a0894111800b24461d748838fa503fa39f424492330d5d075e88490ff0956411447b8281064a2b1c86a41d1a13e429c85484ab039b0a2c81990af05721d6c9b78ba103a242b2092c615024a073485886e5223507360138615039a04920e8c6b11f3107363098197030e1b9488741bba13e195c8504125804e0494094c6fd216104960138129004e184c0c390bf21f64434092827526de41047d384890455065e0c390aa8253184c0c390bf21f609d43ad9040824b42fc87d82b904ea4102090c1211466049203fc1ad01a21a4c2988129000e025c2f08204804f009c0dd82f500fe065c87984e503a2436c336903b089a072c0e68e79062e43b20e8c07f09ca009c30b90ed062e39e424081cb219606ac46382a9002209b4785828104424d2a0ddc07f21ea065c87984e500360bd4013861721da0c5c9a48e79050230549a58007043a07dc01981f0832f187417a40b7835206ac10e82a915c648ec0a4409f835e06a40d5821d05521b32043c03324b5009e85c80b7032e027c03f801b0986185c87681d7004e432c0ee90db07ba18740dd83c9207613dc099848b04da0a0407a80f10b66001c27a85f703a2) (q (ReplayFast.packedGroup 6 0xcf6203800a86770c6490d433786324922149c29b052609ea147c01b051d0cbe06d829b055a12ac197433381b60a6c156832f84f60dac1728399064d0cb606d8278865713dc0a4432183de0a6c156934b068a0c9a18ec2ef03dd0c565d09029029240c2183d2ff060d0c160be822f0cdd0c0e1e983d10a2e0e2a180c21d06b90bfe0e5831908590a3e093828e85eb00f47cd405f802e017a129c4990b1d030e1af80c2840f2d3c103414f8bee053a03dc25300f5073e17e81ce809f005c027409581a20252177c61b0dd50a2e30e828a85d3034420142e786061722142c4af0ac509560c182a681871704061420781a2081a077c0d501dd085632184a30d5d0836106860d050a199a106c78f041a085412a866e850b16ac054881485070acc13682711742112c0d1828505060d7c2e381b709fd0b8e9128f3685bb489479e42d5a44a3d6a04ac095000d08e63518ab907ea11dc0928527047215ec2d882d18e5610dc39842c38c2647c2153c20500150a76272860a814f1d9c05382868133026492d42978ece12c406642918a52122a147c8f501fe148414642878ece2a3c39685ab0ea509de14887f88317010c0c5426f958e3e2a102cb2b0409097e864801721a508f6101823c840b081411dca851e0508160ff804524b608145558f070ae23bb2102c16503ff004c0fdc8350006077601b8eda83a3004476e41bb80223c920c6c20316b5062e1ef86d713f9061e063817e82e30b74241899e82cb0114934416388d20de20b0cee3087640320a7c51f027304e4091413b83fe062a02fc961000a148428b805e826303541d140cb81aa0bca05cc0d50909001607e89610b0a0012027c01b12c214842c282bd01fa02e436481610152197c238853e800b013c15e80cb0b621cc4002872a81af035c7d1410384be07ca06fc14f00ed035e9128f0c813f00fc69a407186320a9a033c0bd2219016e823903f17424112005c0e501ae016c0388027001642cc1df801b00ce0a3a005c0d7077e01c40058027007e037c85584311d1a27f48568e710ece059453b809e81bf016c03880d7004e019e1df828b00ce184c85440d781ca016c03884c30016009c85180d716d2037c855843102e2081206fc01b02c6428485980b10c3209bc85740d780b6009c09880710c2642a402d82c30036009c01f81bd062e10cc7388f030c26132426584f70ad2061a038c0e500e2016c01390b103ba08ec859407181ca01c2047c4eb081a023c910408388664f12038c05b0986009c85890a300e242ac0e8864716d101c603890a90986009c0418b6924be2d52041d0b10586186485786f90e2a342401f93490d7a0cec26588c7099206f42b783b109f610ac2c3862a80e342c4013803f0986184c85584310c8e01bc859405b80b601c203fc2db00fd01c607290a680b701c402d80e5004e020c005813b2165027e85590a3027e3e62041c3fd0015016e03880270016039402d861321560d3c851843113ca117c4fe90ad02ca39c2038c00b004e037c0389101214e43e404190f92206004c04f90dd07ba091481e803f01ae4334232810281af0b4406b81ad035608740d7818c825317b46989236813f43e4009803f004607ec78684290f263e8c35490fd0eae354404f8e7b07b2062a041c0132202020c86e81bb002606c481e8301219a2094143861921fd020e13b91010c3243fc009803f03f610ac217808312024332041c61921fe1c546968d2902320aa41688ba1207a13dc288850307aa207c22a881b0aea1052038c0710252009a038c0270016020c06f86fd00e1065e06d8297029a26c4146928e80e342cc038813ba14202c4081c1030bd901c685484b9206601c40d890a280e3036c25982a900e1020e04186e72161020e04180270dfa065a08dc29d027501c600d80712151020e06f80270106046a169d0c9036240da08dc6fd023642a2041c0df0016009c30c84ab003603fc27b86fd215242bc81986f915d2020c85042cb88c22baa13bc7b521f506360fa830f031a0a0413b42a7a2ce0aa491b41e9807e075e0fe81f304be488a06fc0e50016009c85880df216618540eb90a303d242b430990ab086227f45db8e7109aa3e620f4c45f15c62bac10e894d1ce1075e005861303d2018401389e72155037e06f90b08017002c072909e83131d9c0d181a10552087494181890d15019e8518067215d050e11280ab88be3222046cf13244a3ea202ac2cb1f5d002e005805501ca075a00ec03f00de000c1da84448017009c055801d0016429c87c90fb0026050c3da90dc8017007401380550156002c37e8027216642a48558431054e4f1c73890a1007e02c44f285ed24da07cc22a821d1f3248cc04642a7804e42cc15182a6859f37bc0008bb2803b009c02a80ab003a429c88190fb086207fc30a8ad321fd00760558055003a002a165d2251e31007601386fd004e42cc855801d05964284058828f15ee2b62165c0272156007485982a781b60a3e85190ab007e319491c8461051d0a8e29381788157002c02a80e5004e429c30990a9069e0a8c851408583fe2f9a03dc53100f60d243fc82cb0a09015600580ab01ca009c02a90a9010a04c415390a2826304c400090ab08620a2c36c4131a156047c1024085804e015404280111e06003473882c32152006c6868d09099613242b4856f09ee) (ReplayFast.packedGroup 6 0x20e0fc8004805700440414023982a072c0448006800b00ac00280db002e008c054830d25f2031a002c4ab000a00ac00b80a9069e3e747d68faf13d63dfa027c0111e0100160158017000a013c2559049206e14e4821404f869e00ac00b804f025e431488b899b21ad04be1df802b000a013c09790b50a82097a097ca4b01f727ac863404f804603ec1a5802b148e03ec00d84e102de013c01592f9025e4e7c0bf847107a212d420f412f8af20902027c30925110016027802b002e008c261801b0c360012085c10b00050446089808a821700340088e32821300ec11381f5061e0ab2079c2cd0641037619c83068163018441a402b8056009a027c61d0047008c06d804f01ba02c41868fc281bb008c06d800b009e042c06e80f300050376011800b009e037400b8fa901b6093497c8eda81bb008c005804f01ba04bc00b81411fa605e428b8521021212a416082a9002e12e40bc84f708e203b41e881112031050606d814114b215a412884f702920aa413d827f08ea3e6a0a0c0db061e09fc154832b02f104be06d8fd902f2177425c84f70a2e14841548f97025e205426f8141203e03b43744141802e0c5418b84ef1cae05fc1f78172825f03ec00b80db0b0a3f640bc85dd09ee145c15482c1022a11c407683d1203e04461f7928b0a8e0c52085d2f903a1013e011832d0f26427c011800b0f26013c00b80db02f2177427b82a9216642b40a483fd216104260a0817e81db11c49d740dd8016013c01140b18046036c21a405f856248da011c023002e002a011c3bf0016017c12f805f1f3a017c850805f004642d40588229034206cc0da90371cea044486740b18036150418690d680bf008c02f80b101aa03747e9902d061a0cdc81540dd81ba232486040dda31e0c34518921081630354011805f01623ebc003803306763e6a058c5390046017c05884ab209102c64cd90c68047002c02f80dd004644dc7d9913301aa4be434880b111dd008e06a92f900463c1a06ec9f501ba002c076810920ae14a406c8b4f260a001c23c841d04b613c421e410981da017c29c90b281bb037402f80d5000e00cc0388fae81bb017c06e80ed0a72035418689eb22bd03b600982ba81bb03540038033185a42ca02fc0d501ba161426180fd12c20af402f40a98b0a130c1a7801b075a03f402fc52105a21b24054805f08e2107a06ec0d5000e037402340eb8026448a06ec0cb0015031e18e832e80af036c14a829b0c3603ac13d82930b9e0d8497288988057015c06d83650056015c06d9391018e04bc30480dd0212046c076829b055a0ccc30b827b061e0c7c25282a905ca0a4c335814701ea13b41c5868b0eaa042c0068e551ca6112c727410ba4da0bfa084c2a300ad03b602b80c701ba04bc9c8802b04860d1c0098091001a305c74c40dd8056015c097860901b6101c0bc85dd0606145c29082cd05820a140cb810902f9031e01580c701ba015c06d829b27220bb41c082fe81bb031c015805727220d1c12180db061a037446185691176095408540dd8486004c34a810b0a822a72063c3790057015c06d830d00560cf419782ad06420dac2ee402b80ae0dbc14880db061a129409380dd049e145c290817f07de087c14d805706de0a4406d830d094a049c06e824f0a42145c0bf83ef043e031c01580ed04022052127c0db061a0e7c276855307de031c127821e8403160402b84a5024e0374147836f0522036c186840701fe145c10083ef018e087c1e8802b005a03a450a807704ba4a8417340dd81b605e42ee92b30a2e1484160866f090e05fc07180dc80af0d3c02b410b801a3a5202bc3412722015c19e84ab0696185c085828f06ee3e147f48fe50eb63f1a1bbc00106ee41cc233861b18ca41c21bbd0b5044631a48dc91c300ea186c8df43658d86001a1a0c057067a12ac1a5810b051e0d047bf8f9b1f5a1d6c7d4434181aa0a3c30e834106ca4dbc81a43658c2e0d9488b92cd21890d969b790c3218242f451693991175015e02b939105db00347204057a722003403084ab05da397c1b18375001a018402b8c6885db0ddc1b28061001a0bb21bbc06105ff003473942ed8c0a4dba085c34f0956042a121c0131d11042e17f810b1f0a3e5c7ca824305da0d2c19b8f8285db0bfc0859391001a38fa121c2ff02164e440098f8082170cf417f837706960dec7ce93910c360ac4000826d034609c42708281035e15dc27b81a5033210c491c810b048607dc176865486970d6c1a5437b9fb23f5c4f58fc686ef0bfc9c8837906ee0dec0068e4686f70ac400692371cad0de6030939086ef003472241d1802607421a3c00d0026390a17fc2ff206e0bfc19e834706ee0d6c81a8a31208d0dde19e834705fe4e441a5903500222324780434785fe4e441a3836594620034736434785fe4e44000834700e240d217fc33d05fe0d941bb835b216a305c86b437786ca0bfc19e939106960ddc60b80111e890dde0088f2686cb0d9417f9391182e0dd60068eb486e300340088e2e86cb0bfc9c8806106c7003474d42ff94960bfa1afc00d002238f21aac00d002238ea17fc33d05fe0d1c9c8801106aa431c1adc1cb182a2c540d5837305c2296c18484e286ab0d2c79a4347a72200340308ea485ff0cf41a389eb05fe43121a5c1cb0c4a30546d381aa868f26449c880611ce5))) (q (ReplayFast.packedGroup 6 0x5fa034c01b244a03aa02cc0e500d210c458e800b05162c5460a803300b208740de84e5221244541ae8faa80d3002c0e581ab01d60aa41108068804702a403d802301ca0014862828b01ce0aac8618ba324bd008e005801b244a2c5460a81cb0252008c04b81ab022e0f52075c02b0d5d039e152800a80f702a403d80cf80160bd430e861b218642fc063c4e5079901ee005834b082e002c60a81cb03560dcc1548b1500f6011a054c0a9019e006c03c8005001642ec06380d701b72a8c60a40cf819e002a05bc0b707a1033e00d80070c2e001485d8fa3018e43e402c8c15060243f2054c0a900f2006c00280c704ce035a063c00b0c3643ea054c0e501520f5c1fa8005001642ec8808fa3051643e430d803d21fe43ec632923b01cd02de60a81cb157d02a61e98005001642ec0e58a350696045c0d5409d8876361a03dc32300d328a49a5405983964bfc0d58299008e088402c405b800a18742a7807b081611541878c6504e20ac4846405985424d2a02bc82b0aca4182002c4ab069e001200cc299090e06aa002c05700b600140b2801900b6036c002922524d200cc61681bb2722451202bc00500b6036c9128057018d0066002805b01b6006491280c7000a016c06d8019244a015a00cc01900b2006402d80db000a48942b58069159e0112034c0050a42027400c805b01b60014912856b00890166278939f0b5a03ba022c08f0005006602d80db000a4894022805901521a8c55c8455003201a482785451ddd01a6034875b0a8a450a034c75b1e45006642680db000a2ae422a82390d46489400a80a9000a01e403481e900320934161406980d23c0477a81cd1df501a63ad86af03e23d7202cc05900b6036c00292250c8a2a143574059808a005402d800500f201a405b80cf0033080c21d80370022036c3af925d09be0e7c02c81f30ca60ee427b830f003209fc3118d18819f415415c92cd025e455c00b9140816f00dc0eb4069808a016c06d8005244a02dc777875b00d23c8a05bc05b016e004c02d80db000a07c409d81b505aa3be400b875b1ed902de1a68f6a808b016c06d8005244a011405486a3109a2ae41fa84f70472115405b8645019e03ac2a28aab224503ae78d8f331e6a1d5c36e86730dee1a3410a40cf81b600149128ac0816f2ae422a80db000a213411c92250c06185405b91731e5645e45d2917504062b4a05bc54501f50116002811b016e011406740b7823602dc02d80db000a489409280eb1e56448c26381fd0205049602d8125025f10cc00883bd03ce12b2092c0050236016c06d92250d5902de02d80db000a05e425486a1021e2a6c05b85170a420b0416686010419040e081818e8237016c08d861e81f73cc40f88f1a819f001423e80ce811b0dd4001408386324122033c20324b9016e02d80a9025d016e02d903700b6435c0338083000a016c85a806989120ae4115405b80ce016c0348005011a411c15980eda46e4122046c07905622b1c91b801100360152034d03501f6431202dc08300ce02340768005182613dc27583d70912049402d909900d20a3c736405b8566016a092c005024a442c00281250562068c0dc828f1d09049600d80170cd22b1c0139225017a004435740ed800a304c27b84eb07ae1224076906920c64e7483340ed800a431460984f7217a0ad45d090c2811b020c00b861d0015020e04190370106434c041808d0eb6435a047c03f004d0236033808321690226219815916d5020e04190430106411c03386572069020e033808321822b1c0028079098600443f6808c8107020c0338089133643143ad808f000a130c8618027217a28b446d84f7244a13741c18f04819f108c1898a23087e15fc08a80cf0a2e294a047c005008a11f42c284268107019c04180898112266c86240898eb603ea041c0890106431412a861d2161020e3ad82ff010618642dd80270e9e42fa044c127024a4eb2033c00500ce02242448611011d022603380a9011203b48d38b1d06f103b60338089222e02a40138b1d015200fc0768613017a4d1c76840ed8016092c60f4067800a07e400286a90112019c8d391b50112001407691bb0c361bf489940ed88621ed4296913302523ac2033c0050d52022482180050d52022488b80050d52022403380ec8253072c1ad8c150356173c11882e081db0ad491b911880cf0014354800b0c36445c033802681530fc4002847d159e03b455c8521026902260549037000a07e405480890251052618c8037141904a68248129004d051e01f8a0c81ff00dc9a340b7824a03fa054c005015207e430d800a815302240a380a921b2435c86790d1016e18c40d782a9270e20bc0a44147800a0fc4301812f08fa03b452381348153022400281f9004e02a4094911e8153009c00292e1003648942ad802b807e00aa044c0890cd202a4002800b004e186c01f904100361d3c91280111dd90226044866901520014013803f003648940158f06811319a404480a9025f185c0054089811204ba092c5210a2e001410d8124825f19a405480050016009c885861b007e444400d8431244a14b478b8e8504064b6c60a40898cd202a40448617004e00fc30d8005025e441400d8c87244a05060088f0e825f0ad4013803f0c3a4d1c00280d5024e03fc09284f70a2e14845d0817f07de3a0a044c0a90015) (q (ReplayFast.packedGroup 6 0x26e1aa8a3100a501e630d80d1267a14c430e81fd05be044410340318c3600c202dd2ef0b3d00c630e805b0c2e00c486e90e70566492418790df21ca139437c925f08961af42b4937880b7016c572805b00f2185c018809b0cd20d4405680ab144a0f749ab84f9020600fc0ad920f24be1394204846282b70edc26292388207379c6f491f509ca497c12984628157481c9058af323dd016e30b803100b602ac0818a311f45040e0cd901323fa4dbc0c680570f563da2055c231015a2a140558a2508aa3c5c02184270ad2497c88d40ab9ede1eac84c405b8c2e00c404d86690e2a016c0558a3103f502ae80991e9027e47f202dc231015a02ac51283dd26ae016c2a884f702062ef48128221205d040e8038ec316be4dba055d01d240e04fc8f7409b8c2e00c404d8ae50156056c8f481032401056e1598143a59a43f2055c01b150a489405540ad8566492492588e1034a07ac1d98002815702ac5128bb11ef2117c7af40ab9eb63db46b08f6e8137185c018809b00362a14055804302b63e947d688e901ad02ae0f381f10436069415982191dd61f147bc409b8c2e00c404d8143144a0f749ab85a5045613dc0d280ad05520ac41598e55176a1542018c031043e185c0c48171057e02ac8e291d126da3d2a055c0ab032e476c9b68f528313062415f821e8313087c572861700620624055803f00da03320c4c20d238903367a68f4f046e3d42055d1cb239201347a44031843e185c0558189015e06740669389034a0aa406088df25060e1c07a81c3006213d2118c10d158d02ae15f8ae5150a1abc0558f5d1eda3ddc218846309ca3d92055c2250155087e10f8f9f26de49b4187826b0462437211bc431044a4dfa118c29d21c908a6178836d050d08263b382970d160cd424685d90411087e30b8269043e1d9c0c481af019a069415480c1141606641c88b21014d087e30b821f0452010c0ad8fa5144a115421385690cca3e8a0adc35326de088c9368b5b035e0ac4187826b03ee06646378755023a056c14e91148453185c04d814326ae28941ee84f70b4a08ac0d282a90dea1d5424790030452403a115c225042a400c114d029044313941db414382863ffa04dc03b06a64dbc111883524da2d6c0d782a90562003418781f7033231bc3aa811d01364d5c1b484f7210a2ed475f409b813647b46329202843f185c0ce8a8503e2079c10d81a5043249b476d4219861e09ac14e8f14833b1d9c0c481af019a069415480c1141606641d08399043103360d7821d033a033414b826d14a24aaa10dc19d26de4b3477341e79aae079a081c03f0cae040a055c0ab004d01d68718f9f21c201d486f4215844a1dd2106d1d31e96474401f8066840300fc01b8f588287405c0a1901882c73ac40b18eae83fb17d42c18769277507ee805901119860a0a0f8cf651ec23d8c0b18ee283db41cc285919883d300dc01f8ef483cf0d4c77341e5a67a395a0ebd1971fe623248ee41d39fc2391c3258fe483a3023c0f941cda322469c0b191a2837b4644754805b2345015e1348056816f001405b4167800a059a0ddc63d027506e606987908033101c00c41b78c2e04ea0d9c183027503be077813a832f139426482af09ee09da096c4ed0259063e2c280fd025e1b244f6417fa0a2001482641798a264d7a0bac1ed1c6d05ce17b8f9282df000c040c033010105a69c89006821f006c95985dd0582043a0aec03f006e3e245958ed8810b006c042413b82ba04ec7cc412f8ece04bc26d415d801604ec01d800300222d5a09dc0130275056606a8c0a829741dc474906e827707ec595800a82430344090413586321062097c9ed0b624eea034c069046d048610882db024104a62728316824b00ec11386608237030c75740fb81f64cf208ac2d3219d043e2528304820747f4746920081df006c07740fb846a289c2418a1311ae172a077d33d001503ae18c80e6805f0c2455e81d3005e10042ae81768053121c01440e7806e295a067d1ad235e280c79d409781b2025a014c029061205f2063c569029502a600d80a8818700341ef815d079102de40a8a2f04a1022e099852b012e122c2bf808a8153002c97c823a812f14ac26e407b86320eaa02dc3e100b501a608a84ed03c9016e13083c680b3009c00cc01b0016016400c80070066060c30e83c3018e435202cc019000a433200cc019004d00e6158936f246e405200cc02b0072002c00c8617007e186c99a91048033006c00580070c2e00e400c8059003a11bc1118a3126de17b488f861d05520ac41a4904880b3006401c800b00b6016430b803f003601a420989e50ad2115403d80951e2e0be4357407b800a05d415892cd081e3c4a034c4310d5d016e02c801b244a327c0038617007e066c02d841313ca15a422a8069012a05a47d684f70566492437086e327c202fc9668701036e030a034c00502ea0ac4966840f1f51016e218861b1f4d016630b8a3126de49b430e82a9056209ac187829d22360d248224039800a0064005803900563c3201cc617007e001400d804901ae43e41118a312202153428e91030c3643ec03a90fd0a0e0a34300805a804700449c84019803602a40118019019e4894073843101ca0a2c78290c300721b2a00cc51d00360164912850f021e2b1400c80690862002c01f80b7037a0fbc26f82a12552) (ReplayFast.packedGroup 6 0x3b62027c8c9009e20d2029c01b0042014c99e80070f5604cc02b8d9309ee048c2fa85f70d8d015e7d588c9150a3df2029c02100a6006c97c801b267a0dc430d861700ae139437983bd00de088c5ad81a103ee06bc0cc8281042e4f94314864d236501be7f083171c8d015e8de8f43031a3f9a029c02100364be4003861700364cf402b84e500de186c029406f86be20d480f831703c9014e27288c900a61bcc2c9807b1c4e0c5c772405780ae00ec46493471dad015e77480ff1ca501561cd83990542083c52140218c3a001c0cd80570036185c02a829b04f609f41b5832707360e64107814d143e06640dc856103c613d401085af00ed0156003805700aa012488190cd0036232406b405580ae009c01f861b00360124003818300aa15cc4f1923908aa15dc0fa921b0e46497c10e92d10751015688e911300aa044409f90e880af001c30b80270216008c3578f0d007e01bc7be8f7109ca0edc1ee81111ead012e8d480231e85001e00380d50096258427b80fd09be1614080848505e6049c00286170c36015c033822316b649b40d081f7061e06bc39893b70331019e770875f1fe5015e9ab83cb08aa14fc21481410779012e003804b0536023c19282a9055a0c3c033404b8096185c30e861b000e049c06a8005033601d48cd9191232a465c01f923918ca15a426e93bb006213dc3aa82e315ae293c02b919c80eb001c02580d501124894003804b000a3e7c003804b0c2e001430d80270c3a066c03a80571462439a044c61b0c2e187401380890216001438a802318fe03347a9922d0cd215a4141812f1ea9022600280311e99012e30b861b000e0354013808918160264024804b0a6a10c49128fe28133042c29a8a851e79022601386170c36001c044809901aa302c29a843103c102660ac80d526d102260138617000e035408580890a6a186c30b86690c3a067454286af017a3dba044c0d5007e14d469a806d1ed9015e114820880970b747f040318022022200ac4310a69001e02b800720fe0c3c00a804b002e07e4018404b80ae001c14d80d3002a4cf402583811fdd012e00380d320fe0a6c13d8057002a026415484a50c2e43e430b861b034628940d784550332012c021820b04e50266069829b04f60aa40a14057800e034c14d907f061e09ec15480568063085408381f4800f00c400a8617235a187430d91af0036026400380c12362005c8c992f9019d0306347822524ba486c6ab867503ee0c3c0d7875518de0662003c03316c6001a04cc0150062468400d861b0c2e46bc8d684310a5a3aac02c9193027e033c9128fde80f30dc4001401580f2005414d907f061e006c13d82a904f2026499e805780ae074204cc2a9053e06640fb92cd03a2005c7d4401580f200c430d8014810301647544015803600540039225006601b4783401580361c540c1861d0c2e0054040822316b64dbc93681a103ee09241758359061e0cc40d7831b03321f9c3f18c6f0f7e1d540e280991b6636c43284099877e123c12f80591ce9005600a800d018220d404c801703a503068d982591fc5026600688351fce047c7ee40819fc6391c02c80d1002e3b7c11e8fe480f3006c03c907f061e186c04090e1075609e413a408180f241fc187801b053609ec15481a3035e06640fb808103e501e630d8078812b1184001841107622ef203cc07900624324018869d21a101e630d801b006201e430e8617267a46448d291a323521bec026906b27123ce203cc0310c3a185c04a80991fc23f6c7f18a8900f102660c1822316b64dbc93681a103ee0cc412482a906b20c3c0d782eb03320a0463780990182047412c814b23362cb48ce414ba6ae2a24474814b09ee2ed475a411da32a36b46d591b723721fcc10b82c50bc902663aa822314de026412c811d232e123c8cc411da6ae04740b184f7091607b204cd195023a46d204ad191234a3f748d19357151207349b784f720d62d7c0de407994063e143d58ede80cf07cc02bc1f70c5900c6134803100ae006404c803f268e39ea02bc03104d2019c00d80d10062026403380790036185c912819b012a005c021925b00ae08540d2407980ce00c4134801b00f2034697c805880f300c404c80670036489430b8095002e01e4068900b1c9a192c80740d180764d1c5258e62812b3ff475e825923c5019e04c80670036025499e8026812b2a147718a311ed1019e04c80310036025430d933d01a23d648f2926f00ce479a04ac0310132056c008814f1dc602549b782b11dd9056e00180330076496c137414f8022003471a410b886210cc357409980620264085814f2722186c134801900364894006815d02b604462728d9309ee04420aece5114623b520a7c03f0006006c912861b04d20064006814f02b71874741414f84d2006427281971b2613dc0888e511da2119c2f741118f720f3c1db410b8062026400d926f04d2006401593471c55034630d84eb0912185c35340998062009c04c801b25f20342081c03b02b903465ac801b267a18747768011074a05ca056c03b1f1102ae9a38e60813700ec01b8ed88133034400380990086009a04cc61700620344056933d0132026c04a814f01560a049f08f168137034499e8007006601e404d80028133004404c40ad81a2001c019826900b2042a055c13301a203d407885b31075)))) (q (q (ReplayFast.packedGroup 6 0x3e3c03d818b1db1024604180b10106029c0489034814f2b9405380a9000e1642053cae50205020e0728007206a020c0729043000a072c30b861b03560aa4076802f014d039607281030151039600d82bf15ca07a438380028107006c002808320f603945728b2b1f0e3bcc092861b20f9039600d8005010641ec261817f02762cac05c8ef301d6420a041c0e501360394000801b030e2b940b3822703ea116404184f712b5061e00d802682e7009c05c90c682e300547cb41679f12025c59586171f1e3b645018f8c81cb039441a8f7e8207040c61640e581ca006e19e816b0c36185c0b3814b007a042c15f801a82d7001481c41678c2e40fa080c00502010596002853b02cd058e249816a8123001c0484161836a07520aec00500ba3f6a0adc2c705ae05f205ec9990a46095a03ac29b017a07ba00dc01b00e900c600d8030829f006c0c7402f803600ba0a5c01b0a69050e00d82888283006c50f40e18036038209ec01b052903c600d80f08273006c11f412f9e5210ec8b6412d8c3a430a060c5f70181048e464806881a7034c077411d800a1a1208dc61701dd04661d783c880cb4d5c51284f708aa117c0328026822b06440d5862703510446203826900b239ca082cec1005638e2080c06922c103f600290b681eb4e4401380f380364cf42c840e595ca009a04acf2b00220252061c01b018502562638002807b00f404a40dd839617cc9a540d9802e016206bc13b0c3a3eac06b80d900c20bda06cc13b0c3a3eac30b802980c2139437987ff0051035e09d86170036025c8068e4d201614b40b0843125f23ff2068c29b017b072c19c81ab26960bbc1668322815f072c5d5409f82760464166809f015e0ce41778323269502be0f7813a813f0a6c09d40978c3604ea033c0371dc90126024809700d9017609d81c100ee3e6c00a80f3027500a672483171fe100560028f9f002a006c04f8067004d005609d861b0052019c80190210036185c00a9018805300a406b813b0c2e019c7ff861b202e19a400280231dca016c05e901c8053035c057813b0c36019c29a844700c2072c58a92ff019a06ac02380dd0552116c13682812696083c02e802880cf04ec00280d10c36006c17980fd12c2137c27b93c900cd035e0398f9a81ab03ec09d40d3a5fe2ebc0be82c7175e00940d540d1817206da066c2330d2e0d9a02dc13b0c2e1874104822f019a04ec0e4805a819b185c53a861d0bf61d9c2cf832303320bec63740c181b2146c09c40bf800e0812053c01b182a08cc06e861d039606ac42c830505424d2c1918345156e029c170409b802602a204ccb2b00b1025e7cd80351e0901ae01f803b1fd901a603b806b01ca025c5958068812f2b94072408b80763e72034c01300d102267a18f3b0d7e38ba034c83500d101de037806b01a6059497c81fe80e7001c153406f800e002a035c007015101a65558ede80af010c02b4053807e014a02fc03b03b901561de87390995014e01b8f48807300fc1884021947e46a2003c02100720ab414d832506d60aa40038327068a18b201cc03900420354002800700a6017c9128fdb000a01da029c6170c3600e4029802101aa017c912805500d2302c01340699fba3f8c00a8fe080ab03549128f9d00861eac0028b5b03ee01a402a811521ad01a6021844100e5017e01c8a851e0d013e09e80688073014c01080d5000a001c027861b0c2e01ac912805f03ae00e4218803f082615a49cf84dd09b6137c27683b707ae01bc4f4908311923e1a037c525030e4f3202fc0d5244a017c037815900ea0ac491b8fae80eb3e3400a8f8e80df01bc158923726de4022037c2471f11017e06a9225000a017c34281af06a602fc7d6406b809e008406a800500d6009c0188f0880d7001c0358a850ab62bdc776406b800e013c30b805300420354002813324b6017c3428033035e065400181a301ea004415984df0d5e3d7c7b7843108c501a606a85ff0259017e04b878d0a560d0c8bf404f80420354003933d009e1eac02f82b1246e4dbc7d7405f8086020c081924924da486c7ca8f9100af258c02ac0d500d1013e00380210652014c06a933d0336015c02a804e80af185c06a933d000a04cc342808b032a076c5d6838f00d62ed4174852502d9015657b8a850ab5014e010806f0c3a001402980d5000e186c30b90c90186046c7598eb71cbe3ab40d893570a6a113c75a84f7076a031c26e40538c36014c01080d5000a001c0378055244a015c56390831de601ec83e40558042035430d861700de001c30e800507fe066c0618a8500be0154082832900ea0ac491b8e8680eb39bc7328e6b1cce020c1ee81de80bf38a402f8e3c80df014c8b89389011e01ba029c021000a0354003805300ea01dc0618e7480eb001472380c31fb5014e01080d5000e022403a800500a601da044c02101aa00147cf80c31c8101d601080d525f201d203bc15524d901d601d806f884a000a029c0c3181623247624039a39a23247f64021804200e4069933d05360e0497c8a851db500e602990cd00422b94029800700de00e47c588c9212501be0298021000e1eac5428ee30ab649b202bc011001a38c2029c61d0036008402992f900364cf402b8a851dbd015e86a800724da186c2ad804d0aed014e00d8021267a001c5ac805325f2013e04d804f00da) (q (ReplayFast.packedGroup 6 0x8d400d85250061006e016800f00a6006c11a83671479006e01680ef0c3a014c000800b000a006c8cf919d2336465c8ca86f90e6e4e8435e401b805a03bc30e80010016006c020803b01190106000805100823acc0bc907480a30004002906f1d5a17c4122404180a6000437c80411cbe41c483c935f0e6e0ada020c001000a0f14122401b9f0a391c7f481791fc1002e028800f01de4bfc034800b10b204cc0dd400b80d20144020800b01de01ac00781ad0352034c1508b1500a6011c00d81510b1a175453b401b81e203dc089917f028617e400d406b801e014458a800b00d501a60348051162a002c016800f147a01ae11a804680d3003c029836680a3003c01680ef0016014c30e8213065201441ad86090b1a17e42e985d514890146077800f01a6013e10782a1029a0d5a020c00b00a600b4077861d0426003c00285d100822c5404983290a7616b4069820f05420d5a020c00b000a14ec58a800b099e1744007858d008e16b451381170709002e01680ef0afe15e4005804103962cac18581ab022e025a020c00b09ee010458a8b2b006602740014041800a0ffc0168329001e03ec07785fd25fe2cac06483c902aa05747538f37014a2362005c02d0afe003c07d80532652137c0208baf165605b492b848b0552013c13880610015013e01680050bfa0dc41dd4041805a03bc0008b15165600cc04b8078806f014425b815e806303bc0078053019a2212016c4a9059a003c25c83fd00a6058c03a80d50276488411a803101560284131802d0036253496f86890f021dc42ea83e28063003c03a813b244212a416684b905820ff4029810f057e049c25280a7039e054c3318384805b18042fc858d016d006e05080a3008202ea007c0ef0c2e003c002801b006200b48ca80052332014c8cb868f057e057411380370196293c33b4037857e057400281550f8900b6016809f12b200c600d800f00a6001401891971e6e46640379194806300b40078053000a00c48eb91d91ea210ec01b8011010a14b405480d11d7500c60078053000a437c870806f1e1100b600d8069001e014c002916b22de45b4347806b057e0014034916f0202057408480ee8037003c029800500ee006c15f802d1e9e05248ee80b900624722016c00f00ee006c038804f005901c600290de809f001400080ef057e01bc0388f49278e38c402781cb030101c600282bf01723d5c320807080ef006c000800f00a60014039916b22de45b4347938900d73ca409782030ca5006e007801b005a0054029800521c2089c67d833f004e019600281bf026100b6007800521c5006e0078005003647847fa803b00e2048c8b7401b801e006c18c8053000a1cec29c82811fe23fcc03d8ee1005a01ac7f6921b026a07cc9e38f9b015207dc9a58e48805b101c016401b8002014c00291dd1ff6171467d8203239a1eac7ab400f8036003c15f8b2b1f4a00f601e802680bb01a479e83fd1e5d006e5428f0f001f037c0328a8500ba01dc00780691e4d003e007801b1e65003e28c80e1001d01de02e80df00ca2a1403b8f410a32031476f8ae51e7101de0778001015a113a02eca8500ca037c02e808300ee02541fe8f5f07ba0914061844f1dea38cc057870680bb2a1403280df15ca01dc02e85191e66030c0ba40e1800e058405440df80ca055c5958027027e3ea4062c431059d01965428065018a037c070805c81bf2ab40298f7302b22cac8f840c580ca03bc0038a8500a6480c7b59185057e0ff402e920704ca056490480cb23d501960299105150a03bc0328053018a3cfc8dd82bf155a3f8a062ca85018a037c070c2bf0d5d037e029856c818b000407780ad80c2072c08e4065800e014c8b2918b015a0194863400f801e3e6a058cc1501dd02b600380532316003c29c8f9a815705940a140a781c24a22016cb2b1fd9008e73a82cb004d003e15f801b001e009c26380231e66042c6f7401b800e02a4009816e801f45c4000400b8ab62a042bb400181de185c007801b01de0004002800b00c2072c06e8c1503562af408a82a10532038c062802d01c203a406f400b906a000415f8fa5089e002a00dc0ab0036003c005826901de0004053811b06b60afc3ff8244814f09a400780ef00020d6c05382bf033e20d40b440ab84d2003c077800106b620d4053c061001d025e0e58c150356173c6d34001801e0aec000809701de305410e81cb03560aa434c409d80e20d7a04bc4250575014e30d80ee805f061451f8026801700145428f091656002c0028053057e01aa005c00b150a0014784400b805e2a140028b15037e001415f8f9f0016185c002861b21c6001411390df06ba4382017c00f0016025c58a8859008e003c00581cb03560aa442c861b04d20014017805b02aa09c2017c1cb0356305430b8269005e369a04bc07d001d002e542800b000a04ec15f8f1c80df080c04e400b800a01bc18c90e90366060c05c800a80df039c0d98ae5001e06cc0a38005057e3d22007c06f017e01bc04b80910152101c05381731f3600ec0078f04814f0c640738f048123025c07e8617217a02442274097965601be03780fd00de009c01f8003004e05647cd82bf0123004478240838862052a00dc0910036025c05680830155025e041801b0122398415f80ff1de902460b5808315ca024471f8171012e) (ReplayFast.packedGroup 5 0x6c7ef40078002006c0674003801e000a002c0a9003a001430d8019000e364430e8027000e430c0168011005d00b633884cb099216f43798dd700aa150c250859500c6365c21d8c76800b02a430d80a9003a00d400c8007025a02a4003803f09ca364c85f811f18ca0edc002802c806b00fc00390c7027a186c83f829b061e0c7c30b92e703e607dc0cc90bf217a0bf49e3817d03b239ca00cc00100310076054801d004e00d4017cb2b005d00d60038ae5009100be0038f04805b0f04006401d8002007400cc007217500567789071009a41d2006c0ef0002437400c8003001a0054030802c80330064047400d801a186c870400d8c3a00b400690c9003600ba006c61d005a0034017d0e500c2047a016c007216d006620380151cee03fc0df8b14802b005405f8019002b0054013401b81de0e5c1548c15043a2c540198698802b00540778b2b05de00040778b1500662cac30d861d182a0e5c10e82a900363cdc8c99197009a466a00dc69901dd005600a90c30c3a026c0794015803645b4000916915ca497c2b48145002a3ca200dc00122d213943af8b2b1e5100660038255227100560088003006a3e7a009c03f0076019c572898c801f000401d81071c8202cc7d5400d81a203ba005c0ef162a0bbc04b80098c9e03ba002c019001a04441b1400180e60014009800101e9001605480070122000600482bf0016000416482d902760024007800501ba0a8418240058016002400780f90276000416482d9014e050497f817c8003002c07c8001001e0024029802d02760e5c3048057000a02f430b805b0bfa16349588061126d00260078009046a00b4058800b01f203ec000803900f1002600780090016014c0a780471629002600580f90002014c01690d1001204ec30e800b01f200040168a851e863d1c00a861700b90056005844f26ae052c27b83b5018e0f8a004c053001603e4000802d000a465c09d8f3701b6014c0028f371d4e465c004815c801703bc30b800f0016006c01b8041000a01840618835002a03ec0178e2a806f00dc020c01b005a03bc0e5811d012d00de005801b006e01840298005008601048704043800a01947a44041800a10ec0c283b8806f006c01f806102160ef43d484128037006c018c061168d006e01680ef057e00140e5835b01820602005c02d01de0014005801b039606ac1f1813902ee045c1ad8096803700b4077861d001e014c00d80d3175e2c5401880410a4a1dc401b804306520144300874b009d01460078053000a1234522403780360104292851b00622c54005939f008e003c02981a7032600da020c00b07c500c600583e3001e))) (q (ReplayFast.packedGroup 4 0x142c6c9804a80170afc00480010006002c0308099001a04348388f85027e41aa005c04500132cac8688ae50c2e000c0048017150a3cf476f8f41044e4b5c22a83d50c3a13dc6c98f4280132b9400680010006185c02f806d15223bc2000c0010c2e000c00c8ae51656496c004800b043a305400e80610bfa0034379861d21a202248db817b1d65002e572808b21a20cfc9a3800b1c5d0026108807f089a0484004821d035e04ac03085fd00420cfc00f8eae8043007c71740198c2e006403f82db089a00341cb81af0bfa0de408c91a28033185c0018019004218748688023278e433a011ce7521aa435c04c88e7001900868d191ab0c3a46a427288e9062e020400640198032185c001800f0c3a008475491a3025246a2010c061004200ac79f8f3d278e38ba010c001001a17f451f80888033185c0018019182a007403085fd0de618740108f428033185c00082bf035230540d68a8d004a035c0a080190046003200ec001182a06a40d68019038e056c150861d0711006609b811714f1003e0e584f31629000e001800d001e00c402c8ae501b230541cb80b5043a4b94154934b0502000413691af067e3cea007c003001a026401840038c3a000c0008ae50c2e0afc0678201000f006c03e4003800e018400140078002185c0038b2b007a) (q (ReplayFast.packedGroup 2 0x182001c0030002185c30e8009001a002c00380130df607a2005cae50036018441a80291f55002630e8b150066002457280170016364c17b84f700c200441ea8c151e223c3c21c8f1280173eac88a8f15024a443a004c05900c20bdc9a381048003000c0008009001600e430e80150032003402c807c8033) (ReplayFast.packedGroup 1 0x8b461680050152186c03a80030002001c043807c800f003c60a4001800600043d5808f000d000e000800300122cac02240098036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40713 : (runProg 6 (evenMask 217) (s40713,get4 s40713 0) p40713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h34 h50 h51 h53 h57 h66 h67 h74 h77 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s40713 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,Z7147,(R u1 Z4 1)⟩,⟨(R u21 Z1104 21),Z5331,Z7828,(R u21 Z1104 21)⟩,⟨(R Z1868 u98 98),Z5840,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u112 Z2478 112),Z6648,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u135 135),Z4753,Z7368,(R (R Z321 u3 3) u135 135)⟩,⟨Z1307,Z5462,Z1307,Z1307⟩,⟨Z2018,Z6068,Z2018,Z2018⟩,⟨Z2833,(R (R Z6789 u13 13) u77 77),Z2833,Z2833⟩⟩,⟨⟨Z522,Z4903,(R (R Z7472 u13 13) u77 77),Z522⟩,⟨(R u96 Z1446 96),Z5615,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2198,Z6280,Z2198,Z2198⟩,⟨Z3061,Z6931,Z3061,Z3061⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5091,Z7615,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5739,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,Z6405,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7054,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3759,Z7163,Z184⟩,⟨(R u21 Z1159 21),Z5376,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1919 u97 97),Z5864,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2628,Z6704,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u67 67),Z4774,(R (R Z7400 u13 13) u77 77),(R Z351 u67 67)⟩,⟨(R u74 Z1350 74),Z5492,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2041 48),(R (R Z6110 u13 13) u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2867,Z6814,Z2867,Z2867⟩⟩,⟨⟨(R Z559 u67 67),Z4922,Z7492,(R Z559 u67 67)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5652,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2226,(R (R Z6316 u13 13) u77 77),Z2226,Z2226⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z6952,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5192,Z7705,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1652 96),Z5764,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),Z6444,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3434,(R (R Z7074 u13 13) u77 77),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R (R Z7302 u13 13) u77 77),(R u65 Z221 65)⟩,⟨(R u32 Z1203 32),Z5405,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1954,Z5956,Z1954,Z1954⟩,⟨Z2674,(R (R Z6733 u13 13) u77 77),Z2674,Z2674⟩⟩,⟨⟨Z385,Z4811,(R (R Z7419 u13 13) u77 77),Z385⟩,⟨Z1388,Z5537,Z1388,Z1388⟩,⟨Z2079,Z6140,Z2079,Z2079⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6860,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z671,Z4968,Z7541,Z671⟩,⟨(R u32 Z1535 32),Z5692,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),(R (R Z6337 u13 13) u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,Z6988,Z3181,Z3181⟩⟩,⟨⟨Z1010,Z5240,Z7727,Z1010⟩,⟨Z1770,Z5784,Z1770,Z1770⟩,⟨(R u48 Z2404 48),Z6569,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3512,Z7092,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z281,Z3885,Z7325,Z281⟩,⟨(R u96 Z1242 96),Z5430,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1990,Z6024,Z1990,Z1990⟩,⟨(R u114 Z2778 114),Z6771,(R u114 Z2778 114),(R u114 Z2778 114)⟩⟩,⟨⟨(R u74 Z489 74),Z4854,(R (R Z7456 u13 13) u77 77),(R u74 Z489 74)⟩,⟨Z1409,Z5570,Z1409,Z1409⟩,⟨(R u34 Z2138 34),Z6166,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6892,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z747 u13 13),Z5053,Z7579,(R Z747 u13 13)⟩,⟨(R u32 Z1577 32),Z5715,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),Z6373,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,Z7016,Z3234,Z3234⟩⟩,⟨⟨Z1037,Z5272,Z7793,Z1037⟩,⟨Z1828,Z5812,Z1828,Z1828⟩,⟨(R u112 Z2436 112),Z6616,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3578,Z7122,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3683,Z7151,(R u1 Z36 1)⟩,⟨Z1121,Z5338,Z7836,Z1121⟩,⟨Z1873,Z5848,Z1873,Z1873⟩,⟨(R u112 Z2482 112),Z6664,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z329,Z4759,Z7375,Z329⟩,⟨Z1322,Z5469,Z1322,Z1322⟩,⟨Z2022,Z6076,Z2022,Z2022⟩,⟨(R Z2838 u115 115),Z6793,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z4907,(R (R Z7476 u13 13) u77 77),(R (R Z537 u3 3) u139 139)⟩,⟨(R u96 Z1456 96),Z5623,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,(R (R Z6293 u13 13) u77 77),Z2203,Z2203⟩,⟨Z3077,(R (R Z6937 u13 13) u77 77),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5104,Z7620,(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1637 32),Z5744,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2343 u77 77),Z6416,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3331,Z7060,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3763,Z7167,(R (R Z188 u66 66) u67 67)⟩,⟨Z1167,Z5381,Z1167,Z1167⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨Z2648,Z6715,Z2648,Z2648⟩⟩,⟨⟨Z357,Z4779,(R (R Z7405 u13 13) u77 77),Z357⟩,⟨Z1360,Z5498,Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z6115,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2882,Z6831,Z2882,Z2882⟩⟩,⟨⟨(R Z564 u67 67),Z4928,Z7513,(R Z564 u67 67)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5661,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2230,(R (R Z6321 u13 13) u77 77),Z2230,Z2230⟩,⟨Z3147,Z6962,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5212,Z7709,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1656 96),Z5768,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2376 112),Z6508,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,(R (R Z7078 u13 13) u77 77),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z247,Z3873,(R (R Z7306 u13 13) u77 77),Z247⟩,⟨(R u32 Z1212 32),Z5412,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨Z2749,Z6739,Z2749,Z2749⟩⟩,⟨⟨Z400,Z4827,(R (R Z7435 u13 13) u77 77),Z400⟩,⟨Z1395,Z5541,Z1395,Z1395⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6147,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u114 Z2989 114),Z6865,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R Z695 u13 13),Z4974,Z7547,(R Z695 u13 13)⟩,⟨(R u96 Z1549 96),Z5701,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),(R (R Z6344 u13 13) u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3192,Z7001,Z3192,Z3192⟩⟩,⟨⟨Z1017,Z5249,Z7771,Z1017⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5788,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2408 48),Z6580,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3531,Z7098,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z288,Z4735,Z7330,Z288⟩,⟨Z1254,Z5436,Z1254,Z1254⟩,⟨Z1996,Z6040,Z1996,Z1996⟩,⟨Z2787,Z6775,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z497 74),Z4858,(R (R Z7460 u13 13) u77 77),(R u74 Z497 74)⟩,⟨(R u32 Z1414 32),Z5581,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u34 Z2153 34),Z6237,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3035,Z6898,Z3035,Z3035⟩⟩,⟨⟨(R Z772 u77 77),Z5059,Z7598,(R Z772 u77 77)⟩,⟨(R u32 Z1582 32),Z5723,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨Z3249,Z7020,Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1045 21),Z5292,Z7801,(R u21 Z1045 21)⟩,⟨(R u34 Z1834 34),Z5816,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u48 Z2462 48),Z6623,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3595,Z7126,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3708,Z7155,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1140,Z5351,Z7851,Z1140⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z5852,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),Z6680,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z336,Z4763,Z7381,Z336⟩,⟨(R u74 Z1336 74),Z5477,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2027,Z6088,Z2027,Z2027⟩,⟨Z2843,Z6800,Z2843,Z2843⟩⟩,⟨⟨Z542,Z4912,(R (R Z7481 u13 13) u77 77),Z542⟩,⟨(R u21 Z1471 21),Z5629,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2208,(R (R Z6297 u13 13) u77 77),Z2208,Z2208⟩,⟨Z3103,(R (R Z6941 u13 13) u77 77),Z3103,Z3103⟩⟩,⟨⟨Z920,Z5146,Z7697,Z920⟩,⟨(R u96 Z1644 96),Z5748,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2348,Z6425,Z2348,Z2348⟩,⟨Z3339,Z7064,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3828,Z7171,(R Z192 u67 67)⟩,⟨Z1191,Z5389,Z1191,Z1191⟩,⟨(R u34 Z1930 34),Z5872,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6722,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z372,Z4800,(R (R Z7409 u13 13) u77 77),Z372⟩,⟨Z1374,Z5504,Z1374,Z1374⟩,⟨(R u112 Z2064 112),Z6125,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2892,Z6835,Z2892,Z2892⟩⟩,⟨⟨(R Z591 u10 10),Z4934,Z7517,(R Z591 u10 10)⟩,⟨(R u32 Z1521 32),Z5677,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2235,(R (R Z6325 u13 13) u77 77),Z2235,Z2235⟩,⟨(R (R Z3156 u117 117) u121 121),Z6966,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z991,Z5219,Z7714,Z991⟩,⟨(R u34 Z1725 34),Z5775,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2386 112),Z6513,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3460,Z7082,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3877,Z7313,Z262⟩,⟨(R u32 Z1219 32),Z5416,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1974,Z5994,Z1974,Z1974⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6743,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4836,(R (R Z7439 u13 13) u77 77),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1400,Z5550,Z1400,Z1400⟩,⟨Z2113,Z6151,Z2113,Z2113⟩,⟨(R Z2995 u121 121),Z6874,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 Z716 74),Z5007,Z7552,(R u74 Z716 74)⟩,⟨(R u96 Z1559 96),Z5705,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),Z6357,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3208,Z7005,Z3208,Z3208⟩⟩,⟨⟨Z1022,Z5257,Z7777,Z1022⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5799,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2428 112),Z6592,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3543,Z7102,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4740,Z7348,(R Z295 u66 66)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5446,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2004,Z6045,Z2004,Z2004⟩,⟨Z2807,(R (R Z6779 u13 13) u77 77),Z2807,Z2807⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4886,(R (R Z7464 u13 13) u77 77),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1424 32),Z5585,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2169 74),Z6260,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6921,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z777,Z5067,Z7602,Z777⟩,⟨(R u96 Z1602 96),Z5729,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2307,Z6385,Z2307,Z2307⟩,⟨Z3260,Z7026,Z3260,Z3260⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5308,Z7808,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨Z1852,Z5830,Z1852,Z1852⟩,⟨(R u48 Z2469 48),Z6630,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3616,Z7139,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3733,Z7159,Z159⟩,⟨(R Z1145 u85 85),Z5371,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1901,Z5858,Z1901,Z1901⟩,⟨(R u114 (R u113 Z2553 113) 114),Z6692,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩⟩,⟨⟨Z346,Z4770,Z7386,Z346⟩,⟨Z1340,Z5484,Z1340,Z1340⟩,⟨(R u48 Z2032 48),Z6105,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2862,Z6804,Z2862,Z2862⟩⟩,⟨⟨Z550,Z4917,(R (R Z7485 u13 13) u77 77),Z550⟩,⟨(R u21 Z1484 21),Z5647,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2218,(R (R Z6308 u13 13) u77 77),Z2218,Z2218⟩,⟨Z3109,(R (R Z6945 u13 13) u77 77),Z3109,Z3109⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5164,Z7701,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),Z5752,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2352 48),Z6432,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,(R (R Z7068 u13 13) u77 77),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3832,(R (R Z7298 u13 13) u77 77),(R u1 Z201 1)⟩,⟨(R Z1196 u85 85),Z5399,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u34 Z1941 34),Z5930,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u114 Z2669 114),Z6728,(R u114 Z2669 114),(R u114 Z2669 114)⟩⟩,⟨⟨Z379,Z4806,(R (R Z7415 u13 13) u77 77),Z379⟩,⟨Z1380,Z5508,Z1380,Z1380⟩,⟨(R u112 Z2071 112),Z6134,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,Z6849,Z2962,Z2962⟩⟩,⟨⟨Z600,Z4959,Z7531,Z600⟩,⟨(R u32 Z1531 32),Z5685,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2239,(R (R Z6332 u13 13) u77 77),Z2239,Z2239⟩,⟨Z3164,Z6984,Z3164,Z3164⟩⟩,⟨⟨Z999,Z5233,Z7721,Z999⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),Z5780,(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1735 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2390 112),Z6522,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3467,Z7088,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z270 u134 134),Z3881,Z7317,(R Z270 u134 134)⟩,⟨(R u96 Z1235 96),Z5423,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1980,Z6006,Z1980,Z1980⟩,⟨(R u114 Z2773 114),(R (R Z6764 u13 13) u77 77),(R u114 Z2773 114),(R u114 Z2773 114)⟩⟩,⟨⟨(R u65 Z447 65),Z4849,(R (R Z7443 u13 13) u77 77),(R u65 Z447 65)⟩,⟨Z1404,Z5564,Z1404,Z1404⟩,⟨(R (R Z2133 u97 97) u121 121),Z6158,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3009,Z6885,Z3009,Z3009⟩⟩,⟨⟨Z742,Z5028,Z7558,Z742⟩,⟨(R u32 Z1573 32),Z5709,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2274 112),Z6365,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3224,Z7009,Z3224,Z3224⟩⟩,⟨⟨Z1027,Z5264,Z7787,Z1027⟩,⟨(R u34 Z1819 34),Z5805,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2432 112),Z6604,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3568,Z7106,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z300,Z4746,Z7352,Z300⟩,⟨(R (R Z1302 u81 81) u121 121),Z5456,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2014,Z6050,Z2014,Z2014⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z6785 u13 13) u77 77),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4898,(R (R Z7468 u13 13) u77 77),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1432 32),Z5604,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2191,Z6268,Z2191,Z2191⟩,⟨Z3054,Z6926,Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5071,Z7611,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5734,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2326,Z6394,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7032,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1096 21),Z5322,Z7819,(R u21 Z1096 21)⟩,⟨Z1864,Z5834,Z1864,Z1864⟩,⟨(R u112 Z2474 112),Z6639,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3620,Z7143,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3660,Z7148,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u21 Z1105 21),Z5335,Z7833,(R u21 Z1105 21)⟩,⟨Z1869,Z5841,Z1869,Z1869⟩,⟨(R u112 Z2479 112),Z6649,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u135 135),Z4754,Z7369,(R (R Z322 u3 3) u135 135)⟩,⟨Z1311,Z5463,Z1311,Z1311⟩,⟨Z2019,Z6070,Z2019,Z2019⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6790 u13 13) u77 77),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z531,Z4904,(R (R Z7473 u13 13) u77 77),Z531⟩,⟨(R u96 Z1450 96),Z5618,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2199,Z6284,Z2199,Z2199⟩,⟨Z3066,(R (R Z6932 u13 13) u77 77),Z3066,Z3066⟩⟩,⟨⟨Z883,Z5093,Z7616,Z883⟩,⟨(R u32 Z1630 32),Z5741,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2335,Z6408,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7055,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3760,Z7164,Z185⟩,⟨(R u21 Z1160 21),Z5378,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5865,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2645,Z6708,Z2645,Z2645⟩⟩,⟨⟨(R Z352 u67 67),Z4775,(R (R Z7402 u13 13) u77 77),(R Z352 u67 67)⟩,⟨(R u74 Z1352 74),Z5495,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2044 48),(R (R Z6112 u13 13) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2869,Z6816,Z2869,Z2869⟩⟩,⟨⟨(R Z560 u67 67),Z4923,Z7493,(R Z560 u67 67)⟩,⟨(R Z1514 u85 85),Z5654,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2227,(R (R Z6317 u13 13) u77 77),Z2227,Z2227⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z6955,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5198,Z7706,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1653 96),Z5765,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2363 48),Z6448,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3436,(R (R Z7075 u13 13) u77 77),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3862,(R (R Z7303 u13 13) u77 77),(R u65 Z227 65)⟩,⟨(R u32 Z1206 32),Z5408,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1958,Z5958,Z1958,Z1958⟩,⟨(R Z2679 u115 115),Z6734,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z386,Z4812,(R (R Z7420 u13 13) u77 77),Z386⟩,⟨Z1389,Z5538,Z1389,Z1389⟩,⟨Z2083,Z6141,Z2083,Z2083⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6861,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4969,Z7542,(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1546 96),Z5694,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),(R (R Z6338 u13 13) u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,Z6989,Z3182,Z3182⟩⟩,⟨⟨Z1014,Z5243,Z7728,Z1014⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5785,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2405 48),Z6572,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3514,Z7093,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z282,Z3886,Z7326,Z282⟩,⟨(R u96 Z1244 96),Z5432,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1991,Z6029,Z1991,Z1991⟩,⟨(R u114 Z2779 114),Z6772,(R u114 Z2779 114),(R u114 Z2779 114)⟩⟩,⟨⟨(R u74 Z491 74),Z4855,(R (R Z7457 u13 13) u77 77),(R u74 Z491 74)⟩,⟨Z1410,Z5577,Z1410,Z1410⟩,⟨(R u34 Z2141 34),Z6168,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6894,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z748 u13 13),Z5056,Z7582,(R Z748 u13 13)⟩,⟨(R u32 Z1578 32),Z5716,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),Z6375,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,Z7017,Z3235,Z3235⟩⟩,⟨⟨Z1040,Z5283,Z7797,Z1040⟩,⟨(R u34 Z1830 34),Z5813,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u112 Z2437 112),Z6617,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3589,Z7123,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3684,Z7152,(R u1 Z38 1)⟩,⟨Z1133,Z5339,Z7840,Z1133⟩,⟨Z1880,Z5849,Z1880,Z1880⟩,⟨(R u112 Z2483 112),Z6668,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z330,Z4760,Z7376,Z330⟩,⟨(R Z1328 u10 10),Z5473,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2024,Z6080,Z2024,Z2024⟩,⟨(R (R Z2839 u115 115) u117 117),Z6795,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4908,(R (R Z7477 u13 13) u77 77),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),Z5624,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,(R (R Z6294 u13 13) u77 77),Z2204,Z2204⟩,⟨Z3078,(R (R Z6938 u13 13) u77 77),Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5137,Z7623,(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1639 32),Z5745,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2344 u77 77),Z6417,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3333,Z7061,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3764,Z7168,(R (R Z189 u66 66) u67 67)⟩,⟨Z1173,Z5386,Z1173,Z1173⟩,⟨(R u34 Z1925 34),Z5869,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z6716 u13 13) u77 77),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z359,Z4781,(R (R Z7406 u13 13) u77 77),Z359⟩,⟨Z1364,Z5501,Z1364,Z1364⟩,⟨(R u48 Z2050 48),Z6116,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2885,Z6832,Z2885,Z2885⟩⟩,⟨⟨Z565,Z4929,Z7514,Z565⟩,⟨(R (R Z1518 u77 77) u85 85),Z5662,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2231,(R (R Z6322 u13 13) u77 77),Z2231,Z2231⟩,⟨(R (R Z3152 u117 117) u121 121),Z6963,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5213,Z7710,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1657 96),Z5770,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2377 112),Z6509,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,(R (R Z7079 u13 13) u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z250,Z3874,Z7309,Z250⟩,⟨(R u32 Z1215 32),Z5413,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1970,Z5976,Z1970,Z1970⟩,⟨Z2750,Z6740,Z2750,Z2750⟩⟩,⟨⟨Z403,Z4831,(R (R Z7436 u13 13) u77 77),Z403⟩,⟨Z1396,Z5543,Z1396,Z1396⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6148,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u114 Z2990 114),Z6866,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨(R Z697 u10 10),Z4977,Z7548,(R Z697 u10 10)⟩,⟨(R u96 Z1556 96),Z5702,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),(R (R Z6346 u13 13) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3205,Z7002,Z3205,Z3205⟩⟩,⟨⟨Z1018,Z5251,Z7773,Z1018⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5792,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2409 48),Z6584,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3536,Z7099,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z289,Z4736,Z7345,Z289⟩,⟨Z1255,Z5440,Z1255,Z1255⟩,⟨Z1998,(R (R Z6041 u13 13) u77 77),Z1998,Z1998⟩,⟨Z2795,Z6776,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z498 74),Z4874,(R (R Z7461 u13 13) u77 77),(R u74 Z498 74)⟩,⟨(R u32 Z1418 32),Z5582,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2159 u10 10),Z6240,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3044,Z6899,Z3044,Z3044⟩⟩,⟨⟨(R Z773 u77 77),Z5062,Z7599,(R Z773 u77 77)⟩,⟨(R u96 Z1599 96),Z5724,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2300,Z6380,Z2300,Z2300⟩,⟨Z3251,Z7022,Z3251,Z3251⟩⟩,⟨⟨(R u21 Z1056 21),Z5303,Z7803,(R u21 Z1056 21)⟩,⟨Z1843,Z5820,Z1843,Z1843⟩,⟨(R u48 Z2464 48),Z6624,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3596,Z7127,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3710,Z7156,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1141,Z5362,Z1141,Z1141⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z5855,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R u114 (R u113 Z2549 113) 114),Z6684,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩⟩,⟨⟨Z340,Z4767,Z7382,Z340⟩,⟨Z1337,Z5478,Z1337,Z1337⟩,⟨Z2028,Z6092,Z2028,Z2028⟩,⟨Z2844,Z6801,Z2844,Z2844⟩⟩,⟨⟨Z544,Z4913,(R (R Z7482 u13 13) u77 77),Z544⟩,⟨(R u21 Z1475 21),Z5630,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2209,(R (R Z6298 u13 13) u77 77),Z2209,Z2209⟩,⟨Z3104,(R (R Z6942 u13 13) u77 77),Z3104,Z3104⟩⟩,⟨⟨(R u114 Z922 114),Z5147,Z7698,(R u114 Z922 114)⟩,⟨(R u96 Z1645 96),Z5749,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2349 48),Z6427,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,Z7065,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z194,Z3829,(R (R Z7293 u13 13) u77 77),Z194⟩,⟨Z1192,Z5393,Z1192,Z1192⟩,⟨(R u34 Z1931 34),Z5882,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u114 Z2666 114),Z6723,(R u114 Z2666 114),(R u114 Z2666 114)⟩⟩,⟨⟨Z375,Z4801,(R (R Z7410 u13 13) u77 77),Z375⟩,⟨Z1375,Z5505,Z1375,Z1375⟩,⟨(R u112 Z2065 112),Z6126,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,Z6836,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z593 74),Z4935,Z7518,(R u74 Z593 74)⟩,⟨(R u32 Z1522 32),Z5679,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,(R (R Z6326 u13 13) u77 77),Z2236,Z2236⟩,⟨(R (R Z3157 u117 117) u121 121),Z6967,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z992,Z5224,Z7718,Z992⟩,⟨(R u34 Z1727 34),Z5776,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u112 Z2387 112),Z6515,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3462,Z7084,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3878,Z7314,Z263⟩,⟨(R u32 Z1221 32),Z5417,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1976 u98 98),Z5996,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6745,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4841,(R (R Z7440 u13 13) u77 77),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1401,Z5555,Z1401,Z1401⟩,⟨Z2122,Z6152,Z2122,Z2122⟩,⟨Z2999,Z6875,Z2999,Z2999⟩⟩,⟨⟨(R Z721 u77 77),Z5008,Z7553,(R Z721 u77 77)⟩,⟨(R u96 Z1560 96),Z5706,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),Z6358,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3210,Z7006,Z3210,Z3210⟩⟩,⟨⟨Z1023,Z5259,Z7778,Z1023⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5800,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2429 112),Z6596,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3563,Z7103,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4742,Z7349,(R Z296 u66 66)⟩,⟨Z1281,Z5451,Z1281,Z1281⟩,⟨Z2006,Z6046,Z2006,Z2006⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z6780 u13 13) u77 77),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4887,(R (R Z7465 u13 13) u77 77),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1425 32),Z5586,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2172 74),Z6261,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3050 u115 115),Z6923,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5068,Z7607,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5730,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z6388,Z2312,Z2312⟩,⟨Z3261,Z7027,Z3261,Z3261⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5309,Z7811,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1853,Z5831,Z1853,Z1853⟩,⟨(R u48 Z2471 48),Z6632,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3617,Z7140,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3735,Z7160,Z160⟩,⟨Z1147,Z5372,Z1147,Z1147⟩,⟨Z1906,Z5859,Z1906,Z1906⟩,⟨(R u114 (R u113 Z2555 113) 114),Z6696,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4771,Z7392,(R Z347 u67 67)⟩,⟨(R u74 Z1341 74),Z5486,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2035 48),Z6106,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2864,Z6807,Z2864,Z2864⟩⟩,⟨⟨Z551,Z4919,(R (R Z7486 u13 13) u77 77),Z551⟩,⟨(R Z1489 u13 13),Z5648,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2219,(R (R Z6313 u13 13) u77 77),Z2219,Z2219⟩,⟨Z3115,Z6946,Z3115,Z3115⟩⟩,⟨⟨Z936,Z5172,Z7702,Z936⟩,⟨(R u96 Z1649 96),Z5757,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2359 48),Z6433,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,(R (R Z7069 u13 13) u77 77),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3858,(R (R Z7299 u13 13) u77 77),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1198 u85 85),Z5400,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u34 Z1943 34),Z5934,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u114 Z2670 114),Z6729,(R u114 Z2670 114),(R u114 Z2670 114)⟩⟩,⟨⟨Z380,Z4807,(R (R Z7416 u13 13) u77 77),Z380⟩,⟨Z1381,Z5514,Z1381,Z1381⟩,⟨(R u112 Z2073 112),Z6136,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z6852,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z605 74),Z4960,Z7532,(R u74 Z605 74)⟩,⟨(R u32 Z1532 32),Z5686,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2240,(R (R Z6333 u13 13) u77 77),Z2240,Z2240⟩,⟨Z3165,Z6985,Z3165,Z3165⟩⟩,⟨⟨Z1002,Z5236,Z7723,Z1002⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),Z5781,(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1736 u33 33) 34) u50 50) u162 162)⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3508,Z7089,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z275,Z3882,Z7318,Z275⟩,⟨(R u96 Z1236 96),Z5427,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1981,Z6008,Z1981,Z1981⟩,⟨Z2774,Z6765,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z452 65),Z4850,(R (R Z7453 u13 13) u77 77),(R u65 Z452 65)⟩,⟨Z1406,Z5565,Z1406,Z1406⟩,⟨(R (R Z2134 u97 97) u121 121),Z6160,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3018,(R (R Z6886 u13 13) u77 77),Z3018,Z3018⟩⟩,⟨⟨Z743,Z5036,Z7560,Z743⟩,⟨(R u32 Z1574 32),Z5712,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2275 112),Z6368,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3225,Z7010,Z3225,Z3225⟩⟩,⟨⟨Z1029,Z5265,Z7788,Z1029⟩,⟨(R u34 Z1820 34),Z5807,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2433 112),Z6608,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3569,Z7119,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z308,Z4747,Z7362,Z308⟩,⟨(R (R Z1304 u81 81) u121 121),Z5459,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2015,Z6052,Z2015,Z2015⟩,⟨Z2821,(R (R Z6786 u13 13) u77 77),Z2821,Z2821⟩⟩,⟨⟨Z512,Z4900,(R (R Z7469 u13 13) u77 77),Z512⟩,⟨(R u96 Z1440 96),Z5606,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2192,Z6269,Z2192,Z2192⟩,⟨Z3055,Z6928,Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5072,Z7612,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5735,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2327,Z6396,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7034,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1099 21),Z5323,Z7824,(R u21 Z1099 21)⟩,⟨(R Z1865 u98 98),Z5835,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2475 112),Z6640,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3653,Z7144,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3672,Z7149,(R u65 Z28 65)⟩,⟨Z1113,Z5336,Z7834,Z1113⟩,⟨(R Z1870 u98 98),Z5845,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u112 Z2480 112),Z6656,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u135 135),Z4757,Z7373,(R (R Z326 u3 3) u135 135)⟩,⟨Z1314,Z5464,Z1314,Z1314⟩,⟨Z2020,Z6072,Z2020,Z2020⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6791 u13 13) u77 77),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4905,(R (R Z7474 u13 13) u77 77),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1451 96),Z5621,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2201,Z6288,Z2201,Z2201⟩,⟨Z3067,(R (R Z6933 u13 13) u77 77),Z3067,Z3067⟩⟩,⟨⟨Z894,Z5100,Z7618,Z894⟩,⟨(R u32 Z1634 32),Z5742,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2338,Z6413,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7057,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3761,Z7165,Z186⟩,⟨(R u21 Z1161 21),Z5379,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5866,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2646,Z6712,Z2646,Z2646⟩⟩,⟨⟨Z354,Z4776,(R (R Z7403 u13 13) u77 77),Z354⟩,⟨(R u74 Z1353 74),Z5496,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2045 48),Z6113,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2870,Z6817,Z2870,Z2870⟩⟩,⟨⟨(R Z562 u67 67),Z4924,Z7494,(R Z562 u67 67)⟩,⟨(R Z1515 u77 77),Z5658,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2228,(R (R Z6318 u13 13) u77 77),Z2228,Z2228⟩,⟨Z3134,Z6957,Z3134,Z3134⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5209,Z7707,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1654 96),Z5766,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),Z6504,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R (R Z7076 u13 13) u77 77),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R (R Z7304 u13 13) u77 77),(R u65 Z233 65)⟩,⟨(R u32 Z1209 32),Z5410,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1959,Z5968,Z1959,Z1959⟩,⟨Z2734,Z6735,Z2734,Z2734⟩⟩,⟨⟨Z391,Z4815,(R (R Z7421 u13 13) u77 77),Z391⟩,⟨Z1390,Z5539,Z1390,Z1390⟩,⟨Z2084,Z6144,Z2084,Z2084⟩,⟨(R u114 Z2986 114),Z6862,(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4971,Z7544,(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1547 96),Z5697,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),(R (R Z6340 u13 13) u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,Z6990,Z3184,Z3184⟩⟩,⟨⟨Z1015,Z5244,Z7769,Z1015⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5786,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2406 48),Z6576,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3515,Z7094,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z283,Z4733,Z7328,Z283⟩,⟨(R u96 Z1245 96),Z5434,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1992,Z6032,Z1992,Z1992⟩,⟨Z2780,Z6773,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z492 74),Z4856,(R (R Z7458 u13 13) u77 77),(R u74 Z492 74)⟩,⟨Z1411,Z5579,Z1411,Z1411⟩,⟨(R u34 Z2144 34),(R (R Z6234 u13 13) u77 77),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3031,Z6895,Z3031,Z3031⟩⟩,⟨⟨Z749,Z5057,Z7583,Z749⟩,⟨(R u32 Z1580 32),Z5721,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),Z6376,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3236,Z7018,Z3236,Z3236⟩⟩,⟨⟨Z1041,Z5284,Z7798,Z1041⟩,⟨(R u34 Z1831 34),Z5814,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u48 Z2457 48),Z6620,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3591,Z7124,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3686,Z7153,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1137,Z5341,Z7843,Z1137⟩,⟨Z1886,Z5850,Z1886,Z1886⟩,⟨(R u112 Z2484 112),Z6672,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z334,Z4761,Z7378,Z334⟩,⟨(R Z1330 u10 10),Z5475,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2025,Z6081,Z2025,Z2025⟩,⟨Z2840,Z6797,Z2840,Z2840⟩⟩,⟨⟨Z539,Z4910,(R (R Z7479 u13 13) u77 77),Z539⟩,⟨(R u96 Z1458 96),Z5625,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,(R (R Z6295 u13 13) u77 77),Z2205,Z2205⟩,⟨Z3086,(R (R Z6939 u13 13) u77 77),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5139,Z7624,(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1642 32),Z5746,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2345 u77 77),Z6420,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3335,Z7062,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3826,Z7169,(R (R Z190 u66 66) u67 67)⟩,⟨Z1180,Z5387,Z1180,Z1180⟩,⟨Z1927,Z5870,Z1927,Z1927⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6717,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z360,Z4782,(R (R Z7407 u13 13) u77 77),Z360⟩,⟨Z1369,Z5502,Z1369,Z1369⟩,⟨(R u112 Z2058 112),Z6118,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2890,Z6833,Z2890,Z2890⟩⟩,⟨⟨(R Z588 u10 10),Z4930,Z7515,(R Z588 u10 10)⟩,⟨Z1519,Z5670,Z1519,Z1519⟩,⟨Z2232,(R (R Z6323 u13 13) u77 77),Z2232,Z2232⟩,⟨(R (R Z3153 u117 117) u121 121),Z6964,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5215,Z7712,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1658 96),Z5771,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2378 112),Z6511,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,(R (R Z7080 u13 13) u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z259,Z3875,Z7311,Z259⟩,⟨(R u32 Z1216 32),Z5414,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1971 u98 98),Z5978,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2754,Z6741,Z2754,Z2754⟩⟩,⟨⟨Z404,Z4834,(R (R Z7437 u13 13) u77 77),Z404⟩,⟨Z1397,Z5547,Z1397,Z1397⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6149,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2991,Z6867,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z714 74),Z5001,Z7549,(R u74 Z714 74)⟩,⟨(R u96 Z1557 96),Z5703,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),(R (R Z6348 u13 13) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3206,Z7003,Z3206,Z3206⟩⟩,⟨⟨Z1019,Z5255,Z7775,Z1019⟩,⟨Z1796,Z5794,Z1796,Z1796⟩,⟨(R u48 Z2410 48),Z6588,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3540,Z7100,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z293,Z4737,Z7346,Z293⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5441,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2001,(R (R Z6042 u13 13) u77 77),Z2001,Z2001⟩,⟨Z2796,Z6777,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z501 74),Z4875,(R (R Z7462 u13 13) u77 77),(R u74 Z501 74)⟩,⟨(R u32 Z1419 32),Z5583,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z6244,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z6917 u13 13) u77 77),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z774 u77 77),Z5063,Z7600,(R Z774 u77 77)⟩,⟨(R u96 Z1600 96),Z5727,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2303,Z6381,Z2303,Z2303⟩,⟨Z3252,Z7023,Z3252,Z3252⟩⟩,⟨⟨(R (R u21 (R Z1063 u17 17) 21) u149 149),Z5305,Z7804,(R (R u21 (R Z1063 u17 17) 21) u149 149)⟩,⟨Z1850,Z5821,Z1850,Z1850⟩,⟨(R u48 Z2465 48),Z6628,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3614,Z7137,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3713,Z7157,Z141⟩,⟨(R Z1142 u85 85),Z5368,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z5856,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u114 (R u113 Z2550 113) 114),Z6685,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩⟩,⟨⟨Z341,Z4768,Z7383,Z341⟩,⟨Z1338,Z5479,Z1338,Z1338⟩,⟨Z2029,Z6096,Z2029,Z2029⟩,⟨Z2852,Z6802,Z2852,Z2852⟩⟩,⟨⟨Z545,Z4915,(R (R Z7483 u13 13) u77 77),Z545⟩,⟨(R u21 Z1477 21),Z5634,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2214,(R (R Z6300 u13 13) u77 77),Z2214,Z2214⟩,⟨Z3105,(R (R Z6943 u13 13) u77 77),Z3105,Z3105⟩⟩,⟨⟨(R u114 Z924 114),Z5158,Z7699,(R u114 Z924 114)⟩,⟨(R u96 Z1646 96),Z5750,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),Z6428,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,Z7066,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R (R Z7294 u13 13) u77 77),(R u1 Z195 1)⟩,⟨Z1193,Z5394,Z1193,Z1193⟩,⟨Z1934,(R (R Z5895 u13 13) u77 77),Z1934,Z1934⟩,⟨(R u114 Z2667 114),Z6724,(R u114 Z2667 114),(R u114 Z2667 114)⟩⟩,⟨⟨Z377,Z4802,(R (R Z7412 u13 13) u77 77),Z377⟩,⟨Z1376,Z5506,Z1376,Z1376⟩,⟨(R u112 Z2067 112),Z6128,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z6837,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z594 74),Z4955,Z7519,(R u74 Z594 74)⟩,⟨(R u32 Z1523 32),Z5683,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,(R (R Z6328 u13 13) u77 77),Z2237,Z2237⟩,⟨Z3158,Z6970,Z3158,Z3158⟩⟩,⟨⟨Z993,Z5226,Z7719,Z993⟩,⟨(R u34 Z1730 34),Z5778,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2388 112),Z6516,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3463,Z7086,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z267,Z3879,Z7315,Z267⟩,⟨(R u96 Z1229 96),Z5420,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6746,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4846,(R (R Z7441 u13 13) u77 77),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1402,Z5557,Z1402,Z1402⟩,⟨(R (R Z2130 u97 97) u121 121),Z6154,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3005,Z6876,Z3005,Z3005⟩⟩,⟨⟨Z724,Z5010,Z7554,Z724⟩,⟨(R u96 Z1561 96),Z5707,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),Z6359,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z7007,Z3211,Z3211⟩⟩,⟨⟨Z1024,Z5261,Z7779,Z1024⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5801,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2430 112),Z6597,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3564,Z7104,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4743,Z7350,(R Z298 u66 66)⟩,⟨Z1292,Z5453,Z1292,Z1292⟩,⟨Z2009,Z6048,Z2009,Z2009⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z6782 u13 13) u77 77),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4896,(R (R Z7466 u13 13) u77 77),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1426 32),Z5596,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2183 u98 98),Z6264,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3051 u115 115) u121 121),Z6924,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5069,Z7609,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5731,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2318 u13 13),Z6390,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3262,Z7030,Z3262,Z3262⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5310,Z7815,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨Z1854,Z5832,Z1854,Z1854⟩,⟨(R u112 Z2472 112),Z6636,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3618,Z7141,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3741,Z7161,Z161⟩,⟨Z1148,Z5374,Z1148,Z1148⟩,⟨Z1912,Z5862,Z1912,Z1912⟩,⟨(R u114 (R u113 Z2557 113) 114),Z6697,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4772,Z7395,(R Z348 u67 67)⟩,⟨(R u74 Z1343 74),Z5487,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2038 48),Z6108,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2865,Z6809,Z2865,Z2865⟩⟩,⟨⟨Z554,Z4920,(R (R Z7487 u13 13) u77 77),Z554⟩,⟨Z1499,Z5649,Z1499,Z1499⟩,⟨Z2223,(R (R Z6314 u13 13) u77 77),Z2223,Z2223⟩,⟨Z3121,Z6950,Z3121,Z3121⟩⟩,⟨⟨Z941,Z5176,Z7703,Z941⟩,⟨(R u96 Z1650 96),Z5759,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2360 48),Z6436,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3432,(R (R Z7071 u13 13) u77 77),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3859,(R (R Z7300 u13 13) u77 77),(R u1 Z207 1)⟩,⟨Z1199,Z5401,Z1199,Z1199⟩,⟨Z1948,Z5942,Z1948,Z1948⟩,⟨Z2672,Z6730,Z2672,Z2672⟩⟩,⟨⟨Z382,Z4808,(R (R Z7417 u13 13) u77 77),Z382⟩,⟨Z1382,Z5521,Z1382,Z1382⟩,⟨(R u112 Z2074 112),Z6137,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6856,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u74 Z606 74),Z4961,Z7536,(R u74 Z606 74)⟩,⟨(R u32 Z1533 32),Z5690,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2241,(R (R Z6334 u13 13) u77 77),Z2241,Z2241⟩,⟨Z3177,Z6986,Z3177,Z3177⟩⟩,⟨⟨Z1004,Z5237,Z7724,Z1004⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),Z5782,(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1737 u33 33) 34) u50 50) u162 162)⟩,⟨(R u48 Z2402 48),Z6528,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3509,Z7090,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z276,Z3883,Z7319,Z276⟩,⟨(R u96 Z1238 96),Z5428,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1988,Z6012,Z1988,Z1988⟩,⟨Z2775,Z6766,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z486 74),Z4851,(R (R Z7454 u13 13) u77 77),(R u74 Z486 74)⟩,⟨Z1407,Z5568,Z1407,Z1407⟩,⟨(R (R Z2135 u97 97) u121 121),Z6162,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6887,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z744,Z5049,Z7561,Z744⟩,⟨(R u32 Z1575 32),Z5713,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2279 112),Z6370,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3226,Z7012,Z3226,Z3226⟩⟩,⟨⟨Z1031,Z5266,Z7790,Z1031⟩,⟨(R u34 Z1821 34),Z5810,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2434 112),Z6612,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3572,Z7120,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z309,Z4749,Z7365,Z309⟩,⟨(R (R Z1305 u81 81) u121 121),Z5460,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2016,Z6058,Z2016,Z2016⟩,⟨Z2822,(R (R Z6787 u13 13) u77 77),Z2822,Z2822⟩⟩,⟨⟨Z518,Z4901,(R (R Z7470 u13 13) u77 77),Z518⟩,⟨(R u96 Z1444 96),Z5607,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2193,Z6272,Z2193,Z2193⟩,⟨Z3056,Z6929,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5073,Z7613,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5736,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,Z6398,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7035,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1101 21),Z5326,Z7825,(R u21 Z1101 21)⟩,⟨(R Z1866 u98 98),Z5836,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2476 112),Z6641,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3654,Z7145,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3680,Z7150,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1115,Z5337,Z7835,Z1115⟩,⟨Z1871,Z5847,Z1871,Z1871⟩,⟨(R u112 Z2481 112),Z6660,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z328,Z4758,Z7374,Z328⟩,⟨Z1316,Z5467,Z1316,Z1316⟩,⟨Z2021,Z6074,Z2021,Z2021⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z6792 u13 13) u77 77),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4906,(R (R Z7475 u13 13) u77 77),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1452 96),Z5622,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,Z6289,Z2202,Z2202⟩,⟨Z3075,(R (R Z6935 u13 13) u77 77),Z3075,Z3075⟩⟩,⟨⟨Z897,Z5101,Z7619,Z897⟩,⟨(R u32 Z1636 32),Z5743,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7059,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3762,Z7166,Z187⟩,⟨(R u21 Z1164 21),Z5380,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5867,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2647,Z6713,Z2647,Z2647⟩⟩,⟨⟨Z356,Z4777,(R (R Z7404 u13 13) u77 77),Z356⟩,⟨Z1355,Z5497,Z1355,Z1355⟩,⟨(R u48 Z2047 48),Z6114,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2876,Z6830,Z2876,Z2876⟩⟩,⟨⟨(R Z563 u67 67),Z4926,Z7495,(R Z563 u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5659,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2229,(R (R Z6320 u13 13) u77 77),Z2229,Z2229⟩,⟨Z3141,Z6960,Z3141,Z3141⟩⟩,⟨⟨Z967,Z5211,Z7708,Z967⟩,⟨(R u96 Z1655 96),Z5767,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),Z6505,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3439,(R (R Z7077 u13 13) u77 77),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3864,(R (R Z7305 u13 13) u77 77),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1210 32),Z5411,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1960,(R (R Z5970 u13 13) u77 77),Z1960,Z1960⟩,⟨Z2748,Z6737,Z2748,Z2748⟩⟩,⟨⟨Z392,Z4824,(R (R Z7422 u13 13) u77 77),Z392⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6145,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u114 Z2987 114),Z6863,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4973,Z7546,(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1548 96),Z5700,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),(R (R Z6342 u13 13) u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3189,Z6991,Z3189,Z3189⟩⟩,⟨⟨Z1016,Z5245,Z7770,Z1016⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5787,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2407 48),Z6578,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3528,Z7096,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z287,Z4734,Z7329,Z287⟩,⟨(R u96 Z1247 96),Z5435,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1993,Z6037,Z1993,Z1993⟩,⟨(R Z2784 u117 117),Z6774,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R u74 Z495 74),Z4857,(R (R Z7459 u13 13) u77 77),(R u74 Z495 74)⟩,⟨Z1412,Z5580,Z1412,Z1412⟩,⟨(R u34 Z2150 34),(R (R Z6236 u13 13) u77 77),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3032,Z6897,Z3032,Z3032⟩⟩,⟨⟨(R Z771 u77 77),Z5058,Z7584,(R Z771 u77 77)⟩,⟨(R u32 Z1581 32),Z5722,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),Z6377,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3248,Z7019,Z3248,Z3248⟩⟩,⟨⟨(R u21 Z1044 21),Z5290,Z7799,(R u21 Z1044 21)⟩,⟨(R u34 Z1833 34),Z5815,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u48 Z2460 48),Z6621,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3593,Z7125,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3688,Z7154,(R u1 Z41 1)⟩,⟨Z1138,Z5342,Z7846,Z1138⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5851,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2485 112),Z6676,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z335,Z4762,Z7379,Z335⟩,⟨(R Z1333 u10 10),Z5476,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2026,Z6084,Z2026,Z2026⟩,⟨Z2841,Z6799,Z2841,Z2841⟩⟩,⟨⟨Z541,Z4911,(R (R Z7480 u13 13) u77 77),Z541⟩,⟨Z1466,Z5628,Z1466,Z1466⟩,⟨Z2207,(R (R Z6296 u13 13) u77 77),Z2207,Z2207⟩,⟨Z3101,(R (R Z6940 u13 13) u77 77),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5143,Z7629,(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),Z5747,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2346 u77 77),Z6424,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3337,Z7063,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3827,Z7170,(R (R Z191 u66 66) u67 67)⟩,⟨Z1181,Z5388,Z1181,Z1181⟩,⟨(R u34 Z1929 34),Z5871,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6720,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z366,Z4789,(R (R Z7408 u13 13) u77 77),Z366⟩,⟨Z1373,Z5503,Z1373,Z1373⟩,⟨(R u112 Z2061 112),Z6120,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2891,Z6834,Z2891,Z2891⟩⟩,⟨⟨Z590,Z4932,Z7516,Z590⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2233,(R (R Z6324 u13 13) u77 77),Z2233,Z2233⟩,⟨(R Z3155 u117 117),Z6965,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z989,Z5217,Z7713,Z989⟩,⟨(R u34 Z1723 34),Z5772,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2385 112),Z6512,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3456,(R (R Z7081 u13 13) u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z261,Z3876,Z7312,Z261⟩,⟨(R u32 Z1218 32),Z5415,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1972 u98 98),Z5980,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6742,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z405,Z4835,(R (R Z7438 u13 13) u77 77),Z405⟩,⟨Z1398,Z5548,Z1398,Z1398⟩,⟨Z2110,Z6150,Z2110,Z2110⟩,⟨(R u114 Z2992 114),Z6868,(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R u74 Z715 74),Z5004,Z7550,(R u74 Z715 74)⟩,⟨(R u96 Z1558 96),Z5704,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),Z6352,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,Z7004,Z3207,Z3207⟩⟩,⟨⟨Z1021,Z5256,Z7776,Z1021⟩,⟨(R (R Z1812 u97 97) u115 115),Z5798,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2411 48),Z6589,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3542,Z7101,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4738,Z7347,(R Z294 u66 66)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5445,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2002,(R (R Z6044 u13 13) u77 77),Z2002,Z2002⟩,⟨Z2797,Z6778,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z504 74),Z4883,(R (R Z7463 u13 13) u77 77),(R u74 Z504 74)⟩,⟨(R u32 Z1420 32),Z5584,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2168,Z6252,Z2168,Z2168⟩,⟨(R (R Z3047 u115 115) u121 121),Z6918,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z775,Z5065,Z7601,Z775⟩,⟨(R u96 Z1601 96),Z5728,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2306,Z6384,Z2306,Z2306⟩,⟨Z3254,Z7025,Z3254,Z3254⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5306,Z7806,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1851,Z5828,Z1851,Z1851⟩,⟨(R u48 Z2467 48),Z6629,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3615,Z7138,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3716,Z7158,Z158⟩,⟨(R Z1143 u85 85),Z5369,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1899,Z5857,Z1899,Z1899⟩,⟨(R u114 (R u113 Z2552 113) 114),Z6688,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩⟩,⟨⟨Z342,Z4769,Z7385,Z342⟩,⟨(R u74 Z1339 74),Z5480,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2030,Z6100,Z2030,Z2030⟩,⟨Z2853,Z6803,Z2853,Z2853⟩⟩,⟨⟨Z548,Z4916,(R (R Z7484 u13 13) u77 77),Z548⟩,⟨(R u21 Z1481 21),Z5636,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2217,(R (R Z6306 u13 13) u77 77),Z2217,Z2217⟩,⟨Z3108,(R (R Z6944 u13 13) u77 77),Z3108,Z3108⟩⟩,⟨⟨(R u114 Z927 114),Z5163,Z7700,(R u114 Z927 114)⟩,⟨(R u96 Z1647 96),Z5751,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),Z6429,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,Z7067,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3831,(R (R Z7296 u13 13) u77 77),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1195 u85 85),Z5398,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u34 Z1936 34),Z5922,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u114 Z2668 114),Z6727,(R u114 Z2668 114),(R u114 Z2668 114)⟩⟩,⟨⟨Z378,Z4804,(R (R Z7414 u13 13) u77 77),Z378⟩,⟨Z1378,Z5507,Z1378,Z1378⟩,⟨(R u112 Z2070 112),Z6133,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,Z6838,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z595 74),Z4957,Z7521,(R u74 Z595 74)⟩,⟨(R u32 Z1530 32),Z5684,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2238,(R (R Z6330 u13 13) u77 77),Z2238,Z2238⟩,⟨Z3163,Z6983,Z3163,Z3163⟩⟩,⟨⟨Z996,Z5228,Z7720,Z996⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z5779,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2389 112),Z6520,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,Z7087,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z269 u134 134),Z3880,Z7316,(R Z269 u134 134)⟩,⟨(R u96 Z1232 96),Z5422,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1978,Z6004,Z1978,Z1978⟩,⟨(R u114 Z2771 114),Z6747,(R u114 Z2771 114),(R u114 Z2771 114)⟩⟩,⟨⟨(R u65 Z446 65),Z4848,(R (R Z7442 u13 13) u77 77),(R u65 Z446 65)⟩,⟨Z1403,Z5563,Z1403,Z1403⟩,⟨(R Z2131 u97 97),Z6156,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3006,Z6882,Z3006,Z3006⟩⟩,⟨⟨Z741,Z5011,Z7557,Z741⟩,⟨Z1570,Z5708,Z1570,Z1570⟩,⟨(R u112 Z2273 112),Z6360,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3222,Z7008,Z3222,Z3222⟩⟩,⟨⟨Z1025,Z5263,Z7783,Z1025⟩,⟨Z1818,Z5803,Z1818,Z1818⟩,⟨(R u112 Z2431 112),Z6600,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,Z7105,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4745,Z7351,(R Z299 u66 66)⟩,⟨(R Z1301 u81 81),Z5455,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2010,Z6049,Z2010,Z2010⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z6784 u13 13) u77 77),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4897,(R (R Z7467 u13 13) u77 77),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1431 32),Z5597,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,Z6265,Z2189,Z2189⟩,⟨Z3052,Z6925,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5070,Z7610,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5732,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2319 u13 13),Z6392,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3264,Z7031,Z3264,Z3264⟩⟩,⟨⟨Z1095,Z5312,Z7818,Z1095⟩,⟨Z1863,Z5833,Z1863,Z1863⟩,⟨(R u112 Z2473 112),Z6637,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3619,Z7142,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u3 3) u132 132),Z3758,Z7162,(R (R Z165 u3 3) u132 132)⟩,⟨(R u21 Z1149 21),Z5375,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5863,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u114 (R Z2574 u98 98) 114),Z6700,(R u114 (R Z2574 u98 98) 114),(R u114 (R Z2574 u98 98) 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4773,(R (R Z7398 u13 13) u77 77),(R Z349 u67 67)⟩,⟨(R u74 Z1347 74),Z5491,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2039 48),(R (R Z6109 u13 13) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2866,Z6811,Z2866,Z2866⟩⟩,⟨⟨Z557,Z4921,(R (R Z7488 u13 13) u77 77),Z557⟩,⟨Z1505,Z5650,Z1505,Z1505⟩,⟨Z2224,(R (R Z6315 u13 13) u77 77),Z2224,Z2224⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z6951,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5189,Z7704,(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1651 96),Z5760,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),Z6440,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3433,(R (R Z7073 u13 13) u77 77),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3860,(R (R Z7301 u13 13) u77 77),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1201,Z5404,Z1201,Z1201⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨Z2673,Z6732,Z2673,Z2673⟩⟩,⟨⟨Z383,Z4810,(R (R Z7418 u13 13) u77 77),Z383⟩,⟨Z1385,Z5534,Z1385,Z1385⟩,⟨(R u112 Z2076 112),Z6139,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6859,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z616,Z4965,Z7539,Z616⟩,⟨(R u32 Z1534 32),Z5691,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2242,(R (R Z6336 u13 13) u77 77),Z2242,Z2242⟩,⟨Z3180,Z6987,Z3180,Z3180⟩⟩,⟨⟨Z1005,Z5238,Z7725,Z1005⟩,⟨Z1765,Z5783,Z1765,Z1765⟩,⟨(R u48 Z2403 48),Z6532,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3510,Z7091,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z277,Z3884,Z7323,Z277⟩,⟨(R u96 Z1241 96),Z5429,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1989,Z6020,Z1989,Z1989⟩,⟨(R u114 Z2777 114),Z6768,(R u114 Z2777 114),(R u114 Z2777 114)⟩⟩,⟨⟨(R u74 Z488 74),Z4852,(R (R Z7455 u13 13) u77 77),(R u74 Z488 74)⟩,⟨Z1408,Z5569,Z1408,Z1408⟩,⟨Z2136,Z6164,Z2136,Z2136⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6890,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z746 u13 13),Z5050,Z7562,(R Z746 u13 13)⟩,⟨(R u32 Z1576 32),Z5714,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),Z6372,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3229,Z7014,Z3229,Z3229⟩⟩,⟨⟨Z1036,Z5267,Z7791,Z1036⟩,⟨(R u34 Z1822 34),Z5811,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2435 112),Z6613,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3575,Z7121,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z310,Z4751,Z7366,Z310⟩,⟨(R (R Z1306 u81 81) u121 121),Z5461,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2017,Z6065,Z2017,Z2017⟩,⟨Z2823,(R (R Z6788 u13 13) u77 77),Z2823,Z2823⟩⟩,⟨⟨Z519,Z4902,(R (R Z7471 u13 13) u77 77),Z519⟩,⟨(R u96 Z1445 96),Z5613,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2197,Z6276,Z2197,Z2197⟩,⟨Z3060,Z6930,Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5090,Z7614,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5738,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2332,Z6400,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7053 u13 13) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1102 21),Z5330,Z7827,(R u21 Z1102 21)⟩,⟨(R Z1867 u98 98),Z5837,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u112 Z2477 112),Z6644,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3656,Z7146,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40713 ok40713)
