import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s26146 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 810737552788455440) (lf 2113540) (lf 2113540)) (node (lf 89464347826477860678565896) (lf 9298086840443081441308) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 127552476479496) (lf 1679437) (lf 1679437)) (node (lf 1135039063399415980) (lf 8707773038774536716358) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 112709673787531) (lf 837761900606865448) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686313) (lf 9371909852132142661672) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 7453160223793056235534) (lf 14027432137) (lf 14027432137)) (lf 139654889947322)) (node (node (lf 10182981059645553180693) (lf 1135017068199903304) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4094074925) (lf 9529729038) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 13288128532) (lf 14564270233) (lf 14564270233)) (lf 3211543)) (node (node (lf 990879889489084556) (lf 7526974227183351070744) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13691846853) (lf 909835987185123398) (lf 13691846853) (lf 13691846853)) (node (lf 1827037) (lf 891797393312727066) (lf 1827037) (lf 1827037)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 810737553325326360) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 7600842271570151194654) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 8707502790911056789516) (lf 121509793849485) (lf 121509793849485)) (lf 132507057660081)) (node (node (lf 43433863553039) (lf 927836092177694764) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363464596172608667668) (lf 8043699252721969889338) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 51132995510293) (lf 8707610878401625505806) (lf 51132995510293) (lf 51132995510293)) (lf 1056895)) (node (node (lf 100615985488019) (lf 1117009266760155220) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 111061479538708) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 84672461881366) (lf 14698504347) (lf 14698504347)) (lf 3473695)) (node (node (lf 122606218076311) (lf 7600878297068635340824) (lf 122606218076311) (lf 122606218076311)) (node (lf 1035945575865442438) (lf 6051171642093026263048) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892515) (lf 129753378816036) (lf 1892515) (lf 1892515)) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 783715955829489692) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965025444) (lf 8855274911780210950174) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302214727) (lf 91268860657676) (lf 5302214727) (lf 5302214727)) (lf 17114800359)) (node (node (lf 7600842271574581174406) (lf 1116988376039227438) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825655861) (lf 1319041) (lf 3825655861) (lf 3825655861)) (node (lf 1777879) (lf 7453376396575170412558) (lf 1777879) (lf 1777879)) (lf 3318163)) (node (node (lf 972878685320454294) (lf 7600743184681767469072) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292319) (lf 11006148641) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 111060741341206) (lf 16980353237) (lf 16980353237)) (lf 3522857)) (node (node (lf 1351717) (lf 9371657643955939688476) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 1044909887320129544) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 1062940778772709414) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506545))) (node (node (node (lf 10403029131) (lf 783715955963707422) (lf 10403029131) (lf 10403029131)) (node (lf 855780697969049742) (lf 9298140884738121613342) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999912930287337614) (lf 8707908114877520871436) (lf 999912930287337614) (lf 999912930287337614)) (lf 13872528070709319761976)) (node (node (lf 6493974569610265067656) (lf 918834390481076278) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416524441) (lf 725157614727577612) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 891797393312530452) (lf 5973401673) (lf 5973401673)) (lf 3162383)) (node (node (lf 8043618172539944263826) (lf 6420241635954756255760) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105533) (lf 13556596769) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 7231862351899992031258) (lf 14967070935) (lf 14967070935)) (lf 3195205)) (node (node (lf 96218610196615) (lf 7896026204447548293148) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 90169080578056) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925323) (lf 129755526299716) (lf 1925323) (lf 1925323)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 918823943845543952) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 9150566931048665137180) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 909801896485994504) (lf 42336231399437) (lf 42336231399437)) (lf 8523751503)) (node (node (lf 95118293082253) (lf 954855490918711336) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 8043564137036567134252) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 7305604285601620901902) (lf 14027399313) (lf 14027399313)) (lf 1711438235534458972)) (node (node (lf 30238650343447) (lf 963882481382768716) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 909815644944941070) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 107756703334420) (lf 52232909840411) (lf 52232909840411)) (lf 3473689)) (node (node (lf 1302559) (lf 6420178589958019465240) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1044946175029739594) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 8560181047596826542106) (lf 1826977) (lf 1826977)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 918823944382414872) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 8043591150937750011934) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323533) (lf 882782497342128140) (lf 130306155323533) (lf 130306155323533)) (lf 1153054011597390000)) (node (node (lf 9961593105864873607183) (lf 1116987276527599660) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 1499191) (lf 9298140900131284402234) (lf 1499191) (lf 1499191)) (node (lf 1777877) (lf 111060204470286) (lf 1777877) (lf 1777877)) (lf 2105599)) (node (node (lf 7896026205551489900690) (lf 1117010366271782998) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341883) (lf 127552006717460) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 6125057705276382412822) (lf 6241869853) (lf 6241869853)) (lf 3195173)) (node (node (lf 8191210140627843072142) (lf 6420178592157042720796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 40136939708425) (lf 7231763262812585050120) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 7453367401470543560740) (lf 15638257863) (lf 15638257863)) (lf 3342697))) (node (node (node (lf 9740205152083657170948) (lf 900809546141335580) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8707709976289488437388) (lf 7600959365160463040542) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300615) (lf 8707610877302113878028) (lf 114912858300615) (lf 114912858300615)) (lf 16711868599)) (node (node (lf 82209907429036952849072140) (lf 837768497676632116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 88519813005320) (lf 3825639449) (lf 3825639449)) (node (lf 14564384919) (lf 738672804676943892) (lf 14564384919) (lf 14564384919)) (lf 3449251)) (node (node (lf 32437673631771) (lf 6862891436130552741904) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 11140382753) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 909809593067388950) (lf 16980353181) (lf 16980353181)) (lf 3391803)) (node (node (lf 1315079681179164676) (lf 6420241642551826022428) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 114912455598217) (lf 7231799291609604079624) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 8560181054193896308774) (lf 128108608430249) (lf 128108608430249)) (lf 3375481))) (node (node (node (lf 13624369291) (lf 918823944785068062) (lf 13624369291) (lf 13624369291)) (node (lf 3288719401) (lf 7600842277067709333544) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 9529622542) (lf 7583965263) (lf 7583965263)) (lf 16712016089)) (node (node (lf 7674638256168252833928) (lf 1135007172595253302) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33539064487963) (lf 738678858970333196) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385241) (lf 90163309215764) (lf 5973385241) (lf 5973385241)) (lf 3408145)) (node (node (lf 1286173) (lf 7600842263873569800208) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 15570575464) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 8707601877799440515098) (lf 14967038159) (lf 14967038159)) (lf 3342661)) (node (node (lf 8486322024707362447522) (lf 7822257242551085383708) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 181425459003467) (lf 7453223270889304653832) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129722466349) (lf 127556905664586) (lf 62129722466349) (lf 62129722466349)) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 1080953530431176720) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 6715371534432717832222) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114897932) (lf 8560172030501967134728) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 201219084517454)) (node (node (lf 774704907479523466) (lf 1116985077504344104) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3691421747) (lf 8043618181331607306286) (lf 3691421747) (lf 3691421747)) (node (lf 14430150803) (lf 7231862345302922264590) (lf 14430150803) (lf 14430150803)) (lf 2072813)) (node (node (lf 1252030385236410391) (lf 1135019267223158860) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 90170758299668) (lf 12685107357) (lf 12685107357)) (node (lf 14832853195) (lf 891820483057057812) (lf 14832853195) (lf 14832853195)) (lf 3277083)) (node (node (lf 34636696870927) (lf 7895918115857467949080) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167328839) (lf 76974940848136) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810593) (lf 7231871364596804927524) (lf 1810593) (lf 1810593)) (lf 3391835))) (node (node (node (lf 13355835527) (lf 981874339165716504) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 7822239229252087496734) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 6051225687487578062860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980582613)) (node (node (lf 113810124972175) (lf 819750800632234030) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307581975) (lf 9298077857433082495048) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368581) (lf 891790796242960398) (lf 14564368581) (lf 14564368581)) (lf 3162371)) (node (node (lf 1253401) (lf 1117024659922944112) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 1044923634303172630) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 8560027923010472411158) (lf 8389369933) (lf 8389369933)) (lf 3326245)) (node (node (lf 270361) (lf 7526983236581629083676) (lf 270361) (lf 270361)) (node (lf 99135164195684672269221896) (lf 8707502788712033533960) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959)) (lf 3342701))) (node (node (node (lf 110512261177481) (lf 963859940924637212) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243495) (lf 8043699237328807100446) (lf 4228243495) (lf 4228243495)) (node (lf 113813078204559) (lf 111060070252556) (lf 113813078204559) (lf 113813078204559)) (lf 139654621610198)) (node (node (lf 97316511015053) (lf 954862087988478004) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 10805641224) (lf 8120639513) (lf 8120639513)) (node (lf 1761479) (lf 882787994900283412) (lf 1761479) (lf 1761479)) (lf 3383707)) (node (node (lf 1270046982769180699) (lf 6346391609265000529936) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564861) (lf 1318962) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 8560172038198548529174) (lf 6376087631) (lf 6376087631)) (lf 3375425)) (node (node (lf 98967322140834) (lf 9297933718055750565916) (lf 98967322140834) (lf 98967322140834)) (node (lf 128107132035209) (lf 8707538817509052563464) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 13153894450) (lf 136904835670185) (lf 136904835670185)) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 1080953531370700830) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 8043618178033072422952) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 909805195020632078) (lf 5436448785) (lf 5436448785)) (lf 16980467931)) (node (node (lf 15944596496389) (lf 1116994973108994106) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107355) (lf 10805673996) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 1062939679260966932) (lf 14564384981) (lf 14564384981)) (lf 3522833)) (node (node (lf 33537051025421) (lf 7600959357463881646096) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 127550328553505) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 8560036932408750424090) (lf 14966972575) (lf 14966972575)) (lf 3260743)) (node (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 7231871349203642138632) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639378441399271468) (lf 909834881834975282) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3506559)))) (node (node (node (node (lf 1409392645) (lf 734173610880778264) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 6420241643651337650206) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793849541) (lf 8707908112678497615880) (lf 121509793849541) (lf 121509793849541)) (lf 1974385)) (node (node (lf 918828892453732493) (lf 810742501865848876) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339638579237) (lf 8043618184630142189620) (lf 31339638579237) (lf 31339638579237)) (node (lf 14631469202) (lf 7231871352502177021966) (lf 14631469202) (lf 14631469202)) (lf 2089087)) (node (node (lf 118207768879251) (lf 1117005968225271886) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 1318932) (lf 16980091061) (lf 16980091061)) (node (lf 14967070875) (lf 1044943972181000212) (lf 14967070875) (lf 14967070875)) (lf 3490077)) (node (node (lf 86441664369572614550798358) (lf 7895963151853741735960) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865450695) (lf 8559919828922833928200) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105553) (lf 107763145932836) (lf 2105553) (lf 2105553)) (lf 3440993))) (node (node (node (lf 1122313) (lf 1144003925751349272) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 7600896314765679738910) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 7305649320498383061004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16913465556)) (node (node (lf 6420178585566483398790) (lf 927837191689322542) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819292311) (lf 9298276015816687157320) (lf 12819292311) (lf 12819292311)) (node (lf 52232641372183) (lf 7305793436785970806798) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 1144052854756982908) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 738678859909857306) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 8560036930209727168534) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 1319065) (lf 8043492070646436053020) (lf 1319065) (lf 1319065)) (node (lf 128106595147973) (lf 74770146295816) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 129753513033766) (lf 62129453998121) (lf 62129453998121)) (lf 3309935))) (node (node (node (lf 900812294115631238) (lf 1134996726765027356) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 855780697969049742) (lf 8043735266125826129950) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8191291231262545068174) (lf 891789696731332620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139653413519542)) (node (node (lf 114910844559503) (lf 1116991674574110772) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622839) (lf 1157533965012746248) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 738675003700232212) (lf 14967038103) (lf 14967038103)) (lf 3326217)) (node (node (lf 120407194837147) (lf 7526983229984559317008) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105535) (lf 13154656324) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 8707773012386257649686) (lf 8523604055) (lf 8523604055)) (lf 3506497)) (node (node (lf 161631296618535) (lf 9297942725255005323292) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560262138234951729288) (lf 7231817306008113594376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129196200) (lf 15838576690) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3219847))) (node (node (node (lf 9887652997286160605188) (lf 774711505823563816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879702701) (lf 7896134297435675148328) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 82472901722126) (lf 14027448525) (lf 14027448525)) (lf 17114554555)) (node (node (lf 46731190509573) (lf 963880282359513160) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094124085) (lf 675618011645919246) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 1044926379994693652) (lf 14564368585) (lf 14564368585)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 5829873772398985314328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463588810756) (lf 909834887673495620) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 761945) (lf 108861986488346) (lf 761945) (lf 761945)) (lf 3457353)) (node (node (lf 57727112241189) (lf 8043681221830785957916) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982156300426) (lf 9127215112) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104396091565) (lf 1044946171204288562) (lf 139104396091565) (lf 139104396091565)) (lf 734173610343907344))))) (node (node (node (node (node (lf 1138823) (lf 819744752043212816) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 8043735265026314502172) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 129751499767816) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218401956012) (lf 8707908146763358076998) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 95118293049483) (lf 900812295390167080) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686289) (lf 9372062974519473537064) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 8707538820807587446798) (lf 16174948557) (lf 16174948557)) (lf 138554170359994)) (node (node (lf 10182981059645284720644) (lf 1144024267454660680) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094074909) (lf 10805690382) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 13556596756) (lf 16711884953) (lf 16711884953)) (lf 3227927)) (node (node (lf 990895282853224602) (lf 7895909108658213191704) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14228717765) (lf 1157536168196784198) (lf 14228717765) (lf 14228717765)) (node (lf 1827033) (lf 1062934181702942746) (lf 1827033) (lf 1827033)) (lf 3293515))) (node (node (node (lf 4630814725) (lf 819744752580083736) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 7822203200455068467230) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871693) (lf 747674506507747340) (lf 130305886871693) (lf 130305886871693)) (lf 132506789224625)) (node (node (lf 43433863667727) (lf 954857689941966892) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622757) (lf 8043735281518988918842) (lf 12416622757) (lf 12416622757)) (node (lf 1531274456747122708) (lf 9529868302) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 1056893)) (node (node (lf 118209782210711) (lf 1135023665269669972) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 141300800765972) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 7231817313704694988822) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 8191075032088930599054) (lf 8043618169236979400728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 6124958618387998687240) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 882795691481907236) (lf 1925283) (lf 1925283)) (lf 3178857))) (node (node (node (lf 40134926082057) (lf 810737553593761820) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 9150422816960100646942) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 43435743043599) (lf 747674507313201164) (lf 43435743043599) (lf 43435743043599)) (lf 17114800343)) (node (node (lf 7600842271574514024582) (lf 1135002774548742190) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825655849) (lf 725156514947497992) (lf 3825655849) (lf 3825655849)) (node (lf 14564384919) (lf 8560181040999756775438) (lf 14564384919) (lf 14564384919)) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 7895891089861657165840) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 11007172644) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 127553416003606) (lf 14832803997) (lf 14832803997)) (lf 3309875)) (node (node (lf 29140078370853) (lf 6420223628153316507676) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125705) (lf 6051207670890045292552) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803303) (lf 7453367402570055188518) (lf 136905372803303) (lf 136905372803303)) (lf 3539313))) (node (node (node (lf 13624254603) (lf 819744752982736926) (lf 13624254603) (lf 13624254603)) (node (lf 104465350049934) (lf 9371927861033094037534) (lf 104465350049934) (lf 104465350049934)) (node (lf 1712209) (lf 675618010907705358) (lf 1712209) (lf 1712209)) (lf 2040041)) (node (node (lf 7674566190327676371080) (lf 927841589735833654) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 88520081440780) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 1062934181702746132) (lf 8120901719) (lf 8120901719)) (lf 3211535)) (node (node (lf 8043618172539944263818) (lf 7600833256674315042832) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515697) (lf 13557309514) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 7305649328194964455450) (lf 14967070927) (lf 14967070927)) (lf 3227973)) (node (node (lf 100617059360903) (lf 8043600157037493141532) (lf 100617059360903) (lf 100617059360903)) (node (lf 1486237360290627659) (lf 738665109035188232) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941613) (lf 111063962566726) (lf 1941613) (lf 1941613)) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 927831143100301328) (lf 1335435) (lf 1335435)) (node (lf 97318121824393) (lf 9298140883638609985564) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710733) (lf 1044909887320375304) (lf 59928551710733) (lf 59928551710733)) (lf 8523751471)) (node (node (lf 112710479126669) (lf 963862690173468712) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 8043618180232095678508) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 7453178238191565750286) (lf 16174948497) (lf 16174948497)) (lf 1711438235534327868)) (node (node (lf 47830836387863) (lf 981896879892283468) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 1044923633766301710) (lf 8389107741) (lf 8389107741)) (node (lf 12765570287955624935450) (lf 108856349179924) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3490073)) (node (node (lf 17044242358287) (lf 6862900447727854010392) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 630578715964833800) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 8707755000186771390490) (lf 1810649) (lf 1810649)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 927831143637172248) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 909804095509004300) (lf 121509793800333) (lf 121509793800333)) (lf 1153054011328954544)) (node (node (lf 1216014783430770703) (lf 1135001675037114412) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31339772698647) (lf 9371927876426256826426) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804037) (lf 127552879132686) (lf 14832804037) (lf 14832804037)) (lf 2105597)) (node (node (lf 7896026202252887867526) (lf 1135024764781297750) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 141303082745876) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 90170020102166) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 1318945) (lf 6641539521041959993372) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 7305550239107557474312) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 8560172045895129923620) (lf 15638257831) (lf 15638257831)) (lf 3178861))) (node (node (node (lf 9740205152083657228297) (lf 918823944650850332) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 9395650572) (lf 114912858300559) (lf 114912858300559)) (lf 17114652887)) (node (node (lf 82209907429036952849072136) (lf 900818892459933748) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 725164211529007112) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 747680004065902612) (lf 14967038151) (lf 14967038151)) (lf 3482023)) (node (node (lf 50029859676187) (lf 7600761199080276983824) (lf 50029859676187) (lf 50029859676187)) (node (lf 516153) (lf 11141390374) (lf 516153) (lf 516153)) (node (lf 9298154428528259072156) (lf 1044917583901769750) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3506491)) (node (node (lf 1315079681447600132) (lf 6862963500321660567580) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128107668906181) (lf 7305586267904576503816) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 8560199068592405823526) (lf 136905372803273) (lf 136905372803273)) (lf 3408249))) (node (node (node (lf 909811796654784651) (lf 927831144039825438) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3288719377) (lf 7822203205952626606120) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 78068681179150) (lf 5436465169) (lf 5436465169)) (lf 17114833131)) (node (node (lf 10403111059) (lf 927843788759089210) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371881812018) (lf 1157515273583230988) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 8120901705) (lf 882795691481792532) (lf 8120901705) (lf 8120901705)) (lf 3440913)) (node (node (lf 15944730714125) (lf 7822203192758487072784) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105521) (lf 17248878696) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 91269800181786) (lf 17114587351) (lf 17114587351)) (lf 3162439)) (node (node (lf 8486285992611741450374) (lf 7896044218846057807900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 181425459019851) (lf 8560027915313891016712) (lf 181425459019851) (lf 181425459019851)) (node (lf 68726792233005) (lf 129755928952906) (lf 68726792233005) (lf 68726792233005)) (lf 3408255)))) (node (node (node (node (lf 1409359877) (lf 1116982327450206224) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 6862945487022662680606) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 7453376393276635529224) (lf 114912724082885) (lf 114912724082885)) (lf 201218144714798)) (node (node (lf 918820095555379338) (lf 1134999476013858856) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3959873587) (lf 7600959373956556062766) (lf 3959873587) (lf 3959873587)) (node (lf 14698586259) (lf 7305649321597894688782) (lf 14698586259) (lf 14698586259)) (lf 2072797)) (node (node (lf 1252047977422454807) (lf 1144026466477916236) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 141298250317844) (lf 16980091067) (lf 16980091067)) (node (lf 14967070923) (lf 909834881834975252) (lf 14967070923) (lf 14967070923)) (lf 3391773)) (node (node (lf 52228882915343) (lf 8043492068447412797464) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007486189767) (lf 630578717978099720) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777873) (lf 7453232293481722200100) (lf 1777873) (lf 1777873)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 1080953530968047640) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 8043600158137004769310) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 6125012663782550487052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980582581)) (node (node (lf 113811198713999) (lf 837765199141748782) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639143) (lf 8855365006862502707272) (lf 12416639143) (lf 12416639143)) (node (lf 14832804037) (lf 909805195020877838) (lf 14832804037) (lf 14832804037)) (lf 3187075)) (node (node (lf 13745439023113) (lf 1135039058432458864) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 1044917585579933718) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 91269531746326) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 270353) (lf 7600770212876601507868) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 738665108095533064) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841)) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 981874339434151964) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436111) (lf 7822347315643144585246) (lf 3154436111) (lf 3154436111)) (node (lf 122609439694991) (lf 127552744914956) (lf 122609439694991) (lf 122609439694991)) (lf 139654621610166)) (node (node (lf 114908697059469) (lf 963869287243235380) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 882794046778015752) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 891795194289242132) (lf 14430036119) (lf 14430036119)) (lf 3178761)) (node (node (lf 1270064574955225115) (lf 6715326490739862650896) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564857) (lf 1056818) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 7453376400973216923670) (lf 8523604059) (lf 8523604059)) (lf 3408193)) (node (node (lf 98967590576290) (lf 6862972507520915324956) (lf 98967590576290) (lf 98967590576290)) (node (lf 8560262142083443769540) (lf 6051225685288554807304) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621465800) (lf 13288128562) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 1116982328389730334) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 7527172394363048755240) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1044913185855012878) (lf 7583965257) (lf 7583965257)) (lf 16980336827)) (node (node (lf 29139004497941) (lf 1135009371618508858) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325083) (lf 88520081686540) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 11140382740) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 51129237069837) (lf 7600977371862391160848) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857270853) (lf 127554154201138) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 8707610884998695272474) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 26940786663461) (lf 9297996768450533867548) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221707) (lf 7305658325498614562824) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057873069) (lf 909835981346619442) (lf 132507057873069) (lf 132507057873069)) (lf 3539327)))) (node (node (node (node (lf 2483134469) (lf 756694357796782104) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 6862963501421172195358) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 6124958620587021942796) (lf 130305886871749) (lf 130305886871749)) (lf 7584194665)) (node (node (lf 1171471) (lf 819749701120606252) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 8043618185729653817398) (lf 33538661834789) (lf 33538661834789)) (node (lf 14631485586) (lf 7305658328797149446158) (lf 14631485586) (lf 14631485586)) (lf 1720445434923302974)) (node (node (lf 100615985504407) (lf 1135020366734786638) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 10804936724) (lf 12684992669) (lf 12684992669)) (node (lf 1794251) (lf 1062958370958917652) (lf 1794251) (lf 1794251)) (lf 3359007)) (node (node (lf 86441664369572614550798350) (lf 9297915701458217795608) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350214) (lf 8707493781512778776584) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1712289) (lf 108862657576996) (lf 1712289) (lf 1712289)) (lf 3473761))) (node (node (node (lf 13745036271621) (lf 734173611149213724) (lf 13745036271621) (lf 13745036271621)) (node (lf 130303739076749) (lf 7822257243650597011486) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 7453223273088327909388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16913465524)) (node (node (lf 7600770206283894702214) (lf 954858789453594670) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282290327) (lf 9298113888429124780108) (lf 12282290327) (lf 12282290327)) (node (lf 1540282755513507862) (lf 7453367389375915655182) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3260675)) (node (node (lf 84628054252200188107194376) (lf 5756068777307456864272) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 10335035418) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 10066739222) (lf 16980353243) (lf 16980353243)) (lf 3309863)) (node (node (lf 1319057) (lf 8855148809891132719132) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 882780298318872584) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 882796790993535014) (lf 66527500509225) (lf 66527500509225)) (lf 3342703))) (node (node (node (lf 900812294652502150) (lf 1144003926019784732) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 104465417232550) (lf 8043744273325080887326) (lf 104465417232550) (lf 104465417232550)) (node (lf 936862535504150670) (lf 1044912086343630860) (lf 936862535504150670) (lf 936862535504150670)) (lf 2039929)) (node (node (lf 97316510998665) (lf 1135006073083625524) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 909815644542287880) (lf 12416622761) (lf 12416622761)) (node (lf 14430036119) (lf 747682203089190932) (lf 14430036119) (lf 14430036119)) (lf 3178765)) (node (node (lf 120409073885339) (lf 7895918111459421437968) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548473) (lf 13154394180) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 6125057707475405668378) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 161631833489447) (lf 6862999529118679597084) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262142083443769480) (lf 7305604282303086018568) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621220008) (lf 108864805060676) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391869))) (node (node (node (lf 9887797112474236461060) (lf 783718705078321192) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702697) (lf 9371873823335123632168) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 675618012786769934) (lf 14027448521) (lf 14027448521)) (lf 15772377275)) (node (node (lf 46732801187861) (lf 981894680869027912) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 675618018088370190) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 1062940778772611092) (lf 16711885013) (lf 16711885013)) (lf 3293461)) (node (node (lf 85837127663781805736230924) (lf 6715317487938654404632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857246212) (lf 1157536168062566468) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1056857) (lf 111061009776666) (lf 1056857) (lf 1056857)) (lf 3539273)) (node (node (lf 57727112241161) (lf 7822338307344378200092) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576194228362) (lf 107761266884616) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 132507057627309) (lf 1062960569982206002) (lf 132507057627309) (lf 132507057627309)) (lf 756694357259911184))))) (node (node (node (node (node (lf 1204359) (lf 837759150552727568) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 9298113862040845713436) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688581) (lf 882780298319118344) (lf 51132458688581) (lf 51132458688581)) (lf 1135037413930401964)) (node (node (lf 112710479093899) (lf 918826693899681832) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686381) (lf 9372080988917983051816) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 6051225688587089690638) (lf 14027432081) (lf 14027432081)) (lf 139653681987770)) (node (node (lf 10182981059645553156100) (lf 927853684363739212) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107765) (lf 882794047180668942) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 15570108436) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 8117414157133615939724) (lf 8043483061248158040088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14228750533) (lf 1044943976006484038) (lf 14228750533) (lf 14228750533)) (node (lf 1827025) (lf 7305793443383040573466) (lf 1827025) (lf 1827025)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 837759151089598488) (lf 9597689991) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 8043564129339985739806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323589) (lf 9395404812) (lf 130306155323589) (lf 130306155323589)) (lf 1153054011597586640)) (node (node (lf 1216014782356914191) (lf 963864889196724268) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12685058213) (lf 8855419042361449857082) (lf 12685058213) (lf 12685058213)) (node (lf 12544200349672429617172) (lf 107761669537806) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1056889)) (node (node (lf 6715326495144419672198) (lf 1144030864524427348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228341807) (lf 127550328414228) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 7305604289999667413014) (lf 6241869901) (lf 6241869901)) (lf 3522847)) (node (node (lf 8191210140627843104918) (lf 7896134288639582126104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 78074452492296) (lf 44535120453701) (lf 44535120453701)) (node (lf 15705358498) (lf 891802890870865956) (lf 15705358498) (lf 15705358498)) (lf 3211625))) (node (node (node (lf 9740061028098951421956) (lf 819744752848519196) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1062952877965025420) (lf 9297996769550045495326) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302214671) (lf 7305658327697637818380) (lf 5302214671) (lf 5302214671)) (lf 17114800311)) (node (node (lf 1187857) (lf 1144009973803499566) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 630578723279699976) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 8560199055398266290190) (lf 14564384967) (lf 14564384967)) (lf 3350935)) (node (node (lf 972878685320454280) (lf 5829873768000938803216) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 909817295487451172) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 129752439291926) (lf 16980353229) (lf 16980353229)) (lf 3424565)) (node (node (lf 24741763391493) (lf 6862945485923151052828) (lf 24741763391493) (lf 24741763391493)) (node (lf 128106595147913) (lf 6124994647185017716744) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 8560172046994641551398) (lf 132506789404841) (lf 132506789404841)) (lf 3359091))) (node (node (node (lf 10403045515) (lf 837759151492251678) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 7379481348182792060968) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 738668406630416398) (lf 5436465229) (lf 5436465229)) (lf 2040025)) (node (node (lf 7674638256168252850316) (lf 963870386754863158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9150418326558640242840) (lf 76974471151628) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401625) (lf 747687700647411732) (lf 5973401625) (lf 5973401625)) (lf 3244303)) (node (node (lf 8043618171440365453450) (lf 7379481334988652527632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515681) (lf 13557047370) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 7453223280784909303834) (lf 17114587355) (lf 17114587355)) (lf 3260741)) (node (node (lf 127005875364007) (lf 7379535384781250838556) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486237360290627659) (lf 7231862342004387381256) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930637) (lf 127556637229126) (lf 68727060930637) (lf 68727060930637)) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 963859940119330832) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 9371927859933582409756) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162629) (lf 7305793433487435923464) (lf 59928820162629) (lf 59928820162629)) (lf 7583948847)) (node (node (lf 112711552868493) (lf 981877088682983464) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 7527172396562072010796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855378520966094717072) (lf 6125057700878335901710) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 14020102025498287898684)) (node (node (lf 47832447000599) (lf 1080976071694614604) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 1062938032275816462) (lf 12685107381) (lf 12685107381)) (node (lf 14832853195) (lf 111055640870932) (lf 14832853195) (lf 14832853195)) (lf 3522841)) (node (node (lf 34636696870935) (lf 7379409281792660979736) (lf 34636696870935) (lf 34636696870935)) (node (lf 179225630408775) (lf 6051162634893771505672) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 8707908122574102265882) (lf 1810641) (lf 1810641)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 954852741401444376) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 1044912086343385100) (lf 130305886822541) (lf 130305886822541)) (lf 9445818463007429755056)) (node (node (lf 113809185431691) (lf 1144008874291871788) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638307680295) (lf 8855355999663247949896) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810645) (lf 129751902421006) (lf 1810645) (lf 1810645)) (lf 2105593)) (node (node (lf 7896026205551489900678) (lf 1144031964036055126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309023) (lf 10066599958) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 7231862349700968775702) (lf 8389369941) (lf 8389369941)) (lf 3260709)) (node (node (lf 270367) (lf 6715326497336932417564) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 7453124191697502322696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892551) (lf 8560181053094384680996) (lf 1892551) (lf 1892551)) (lf 3195245))) (node (node (node (lf 92919001391241) (lf 927831143905607708) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189316623) (lf 8043681222930297585694) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 107761535320076) (lf 114912858267791) (lf 114912858267791)) (lf 17114652855)) (node (node (lf 82209907429036952849055752) (lf 918833290969448500) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 738678858701897736) (lf 3825541145) (lf 3825541145)) (node (lf 1827031) (lf 10066509844) (lf 1827031) (lf 1827031)) (lf 3514795)) (node (node (lf 50031738724379) (lf 8043483056850111528976) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 17248337958) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 7305793441184017317910) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 99517413531813) (lf 7527046286976412385308) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502109321) (lf 7453160220494521352200) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803241) (lf 8707773021182350671910) (lf 136905372803241) (lf 136905372803241)) (lf 3424633))) (node (node (node (lf 1155085) (lf 963859941058854942) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 7896026211044618059816) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 882783596853755918) (lf 5436448841) (lf 5436448841)) (lf 17114833115)) (node (node (lf 1237139) (lf 963872585778118714) (lf 1237139) (lf 1237139)) (node (lf 11584834534455804051482) (lf 747686058225090572) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973286937) (lf 891802890870751252) (lf 5973286937) (lf 5973286937)) (lf 3457297)) (node (node (lf 33537051025429) (lf 7896026197850478526480) (lf 33537051025429) (lf 33537051025429)) (node (lf 9445588753034933305504) (lf 15838576673) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 7231871359099246788634) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 8486322021408760414342) (lf 8043618171436002656284) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416455883) (lf 91268592222216) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868428) (lf 129757942218856) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3441023)))) (node (node (node (node (lf 2483101701) (lf 1134996725959720976) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 7895963155152276619294) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 8560181037701221892104) (lf 130306155323595) (lf 130306155323595)) (lf 1648386740366983214)) (node (node (lf 918828891648401546) (lf 1144006675268616232) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1378133375436881971) (lf 7822347324439237607470) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14631485652) (lf 8560027918612425900046) (lf 14631485652) (lf 14631485652)) (lf 2072765)) (node (node (lf 1252047979033067543) (lf 963883580894396494) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058221) (lf 91270269943828) (lf 12685058221) (lf 12685058221)) (node (lf 1827035) (lf 1044942872669356052) (lf 1827035) (lf 1827035)) (lf 3440925)) (node (node (lf 52231030431771) (lf 6715371531134182948888) (lf 52231030431771) (lf 52231030431771)) (node (lf 127008023060679) (lf 7231754255613330292744) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 8560036937906308562980) (lf 2105561) (lf 2105561)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 1116982327987077144) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 7379535385880762466334) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 84671790792716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16711852213)) (node (node (lf 113811198697611) (lf 900815593925050414) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639127) (lf 9150666034429723279432) (lf 12416639127) (lf 12416639127)) (node (lf 1761367) (lf 1044913185855258638) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 31337759301653) (lf 1144046257687216240) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341855) (lf 1157552657650221078) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 7231871356900223533078) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 1319071) (lf 7822131141761518780444) (lf 1319071) (lf 1319071)) (node (lf 114912455614661) (lf 747672307484491784) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 111061815083046) (lf 66528037642313) (lf 66528037642313)) (lf 3244399))) (node (node (node (lf 756688309946753158) (lf 1080953531236483100) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318524477583) (lf 7896134291938117009438) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 129751768203276) (lf 122609439662223) (lf 122609439662223)) (lf 139654621479094)) (node (node (lf 97316511015049) (lf 981883685752750132) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639145) (lf 1157532865501102088) (lf 12416639145) (lf 12416639145)) (node (lf 1761431) (lf 909809593067159572) (lf 1761431) (lf 1761431)) (lf 3211529)) (node (node (lf 1270064576834289691) (lf 6862900443329807499280) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564849) (lf 2105394) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 8560181045397803286550) (lf 6376087583) (lf 6376087583)) (lf 3440961)) (node (node (lf 1368103) (lf 7527055294175667142684) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 6125012661583527231496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621465768) (lf 13556596786) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3539321))) (node (node (node (lf 42334217707533) (lf 1134996726899245086) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703081) (lf 9298059825442386935848) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 1062927584632930318) (lf 5436416017) (lf 5436416017)) (lf 17114685659)) (node (node (lf 46731190542357) (lf 918844286085726280) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466222637210) (lf 1044923633632083980) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885015) (lf 882796790993436692) (lf 16711885015) (lf 16711885015)) (lf 3195157)) (node (node (lf 85835946946058649289785356) (lf 7822347307946563190800) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953868503918762827780) (lf 891820489163980868) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 778333) (lf 10335174682) (lf 778333) (lf 778333)) (lf 3342663)) (node (node (lf 31338833174565) (lf 9371783744745506291740) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 7453232278088559411208) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900154029) (lf 1044943972181000242) (lf 130307900154029) (lf 130307900154029)) (lf 734170311808974864)))) (node (node (node (node (lf 4630618117) (lf 774708756306296856) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 8043555122140730982430) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 78074720927756) (lf 112713566560397) (lf 112713566560397)) (lf 111225898279994892218925104)) (node (node (lf 25840603766799) (lf 900814494413422636) (lf 25840603766799) (lf 25840603766799)) (node (lf 29140480991253) (lf 7896107283534492270646) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 7453232281387094294542) (lf 1744981) (lf 1744981)) (lf 2089183)) (node (node (lf 118208171548823) (lf 1144027565989544014) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 107762944606228) (lf 16980091053) (lf 16980091053)) (node (lf 14698504347) (lf 1044946171204288532) (lf 14698504347) (lf 14698504347)) (lf 3408159)) (node (node (lf 86441664369572614550765582) (lf 7600842268271616311320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035941177416278150) (lf 639585915219591176) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9445732885817342951584) (lf 111061680865316) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 756694358065217564) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884109) (lf 7896044219945569435678) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 8560027917512914272268) (lf 1695823) (lf 1695823)) (lf 16644735156)) (node (node (lf 7600842263877932630150) (lf 963865988708352046) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855785096552431766) (lf 7896161339924160348238) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12617996333166656798742) (lf 8560172033800502018062) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3285391)) (node (node (lf 828750302635278472) (lf 5829855753602429288464) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325179) (lf 10805788698) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 107762206408726) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 1351843) (lf 9150296715071022415900) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 891787497707831304) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098120) (lf 891803990382493734) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457393))) (node (node (node (lf 900812294652559497) (lf 756694358199435294) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 96768768655502) (lf 8855419026968287068190) (lf 96768768655502) (lf 96768768655502)) (node (lf 999913480378728590) (lf 7453367388276404027404) (lf 999913480378728590) (lf 999913480378728590)) (lf 1693423836756377656)) (node (node (lf 114908697043081) (lf 1144013272338382900) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622745) (lf 1044923633363648520) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 10334978068) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 120409073901723) (lf 8043492064049366286352) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548465) (lf 13288128545) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 90170288537626) (lf 8523604047) (lf 8523604047)) (lf 3547567)) (node (node (lf 161631833538599) (lf 8043591149838238384156) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443753096) (lf 8559982879317617229832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941739) (lf 111063828348996) (lf 1941739) (lf 1941739)) (lf 3416479))) (node (node (node (lf 9887797121271134789636) (lf 810740302842593320) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879702673) (lf 9371900844932887904296) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 7231799294908138962958) (lf 16174948559) (lf 16174948559)) (lf 139654890078426)) (node (node (lf 10182836931263069331460) (lf 1080973872671359048) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4094124061) (lf 725164211931660302) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 409620) (lf 14564368537) (lf 14564368537)) (lf 3326229)) (node (node (lf 121506572230797) (lf 6862891440528599253016) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747322053) (lf 1157552660737228868) (lf 117111747322053) (lf 117111747322053)) (node (lf 729121) (lf 127553684439066) (lf 729121) (lf 729121)) (lf 3162443)) (node (node (lf 57727112224777) (lf 8043699236229295472668) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173263995018) (lf 108860778528776) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104127393965) (lf 1062977062656868402) (lf 139104127393965) (lf 139104127393965)) (lf 774708755769425936))))) (node (node (node (node (node (lf 1335431) (lf 900809545336029200) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 8855419025868775440412) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 891787497708077064) (lf 59928551710789) (lf 59928551710789)) (lf 1135039063399170220)) (node (node (lf 112711552835723) (lf 927833893154439208) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879653521) (lf 7527055302971760164908) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 84671925010446) (lf 16174948553) (lf 16174948553)) (lf 2072701)) (node (node (lf 1237015) (lf 954875282128011340) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 891801246435426318) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 15838576660) (lf 51133398212635) (lf 51133398212635)) (lf 3424537)) (node (node (lf 990895282853224588) (lf 6198817661073102192664) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630279) (lf 1157552660871446598) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 8560172040397571784730) (lf 2105567) (lf 2105567)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 900809545872900120) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 6862999530218191224862) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724033677) (lf 76969169551372) (lf 114912724033677) (lf 114912724033677)) (lf 1153054011597586608)) (node (node (lf 1216014783430656015) (lf 1080958479508570156) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 103366442524836) (lf 9150566947541339553850) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564368581) (lf 108861181181966) (lf 14564368581) (lf 14564368581)) (lf 1056881)) (node (node (lf 7895918115861830975622) (lf 1080981569252753494) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 127554154201108) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 8707556839604143472662) (lf 8389369947) (lf 8389369947)) (lf 3178789)) (node (node (lf 8191210140627843104910) (lf 6346391615862070296604) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 639585917232857096) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 7305793448880598712356) (lf 1908967) (lf 1908967)) (lf 3309929))) (node (node (node (lf 9740205143287027277828) (lf 837759151358033948) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1062952877763625100) (lf 9371783745845017919518) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302181903) (lf 8560036924712169029644) (lf 5302181903) (lf 5302181903)) (lf 16711999703)) (node (node (lf 9346855575561) (lf 819754099167117364) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 725157614459142152) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 8707773007988211138574) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 1044925280483049505) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 882787994900512790) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 1315075283132653572) (lf 8043537106642709839900) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128107132035269) (lf 82472499068936) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 7453376409769309945894) (lf 136904835915977) (lf 136904835915977)) (lf 3252619))) (node (node (node (lf 13624270987) (lf 900809546275553310) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 7527055300772736909352) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 747675606019375118) (lf 5436465225) (lf 5436465225)) (lf 2039993)) (node (node (lf 7674638256168252850312) (lf 1080963977066709046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 725164211797442572) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 11006148628) (lf 5973385289) (lf 5973385289)) (lf 3375377)) (node (node (lf 8043618172539877081226) (lf 7527055287578597376016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105529) (lf 15570108449) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 8560027925209495666714) (lf 14967070879) (lf 14967070879)) (lf 3293509)) (node (node (lf 6715398561535624495238) (lf 7527109337371195686940) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 181424653697099) (lf 7305649318299359805448) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930605) (lf 129755660517446) (lf 68727060930605) (lf 68727060930605)) (lf 3359103)))) (node (node (node (node (lf 89070240874630) (lf 981874338628845584) (lf 89070240874630) (lf 89070240874630)) (node (lf 101716168335497) (lf 9372080982320913285148) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 7453367386077380771848) (lf 59928551661581) (lf 59928551661581)) (lf 8523472943)) (node (node (lf 112711552966797) (lf 1080956280485314600) (lf 112711552966797) (lf 112711552966797)) (node (lf 32439284441139) (lf 9298059827641410191404) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602709) (lf 90169483231246) (lf 14698602709) (lf 14698602709)) (lf 14020102025498287898684)) (node (node (lf 47832447049751) (lf 1117004868713644108) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 88521021014036) (lf 12685107373) (lf 12685107373)) (node (lf 1810651) (lf 127550328553492) (lf 1810651) (lf 1810651)) (lf 3244315)) (node (node (lf 52228882915351) (lf 7600770210677578252312) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167279687) (lf 6124949611188743929864) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105565) (lf 91270471270436) (lf 2105565) (lf 2105565)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 963859940656201752) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 7600878300367170224158) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306960629901) (lf 82472767504396) (lf 130306960629901) (lf 130306960629901)) (lf 3031090)) (node (node (lf 96217938927759) (lf 810743601377476654) (lf 96217938927759) (lf 96217938927759)) (node (lf 30239992635415) (lf 9150503904843137646664) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745093) (lf 882783596854001678) (lf 1745093) (lf 1745093)) (lf 2105585)) (node (node (lf 7896026205551422750854) (lf 1080983768276009050) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341879) (lf 10805755926) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 7305649325995941199894) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 270365) (lf 6862900449926877265948) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 8559928836122088685576) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892519) (lf 11140481062) (lf 1892519) (lf 1892519)) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 954852741669879836) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719399) (lf 7600977379558972555294) (lf 3288719399) (lf 3288719399)) (node (lf 122609439695047) (lf 108861046964236) (lf 122609439695047) (lf 122609439695047)) (lf 17114521783)) (node (node (lf 79724190736521) (lf 927840490224205876) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 9127075848) (lf 8120639529) (lf 8120639529)) (node (lf 14967038103) (lf 82466727706644) (lf 14967038103) (lf 14967038103)) (lf 3547567)) (node (node (lf 50031738740763) (lf 6198817656675055681552) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 409633) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 7453367393773962166294) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 94569275629730) (lf 8043555121041219354652) (lf 94569275629730) (lf 94569275629730)) (node (lf 128106595131529) (lf 8559964864919107715080) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 8707908129171172032550) (lf 132506789159081) (lf 132506789159081)) (lf 3449251))) (node (node (node (lf 15944059559941) (lf 981874339568369694) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288703017) (lf 9297978760649094119464) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 891790796242714638) (lf 7583965261) (lf 7583965261)) (lf 17114833083)) (node (node (lf 1269907) (lf 981886984287633466) (lf 1269907) (lf 1269907)) (node (lf 1414164371881811994) (lf 9395511308) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8120901657) (lf 1044925280483049492) (lf 8120901657) (lf 8120901657)) (lf 3490065)) (node (node (lf 51129237069845) (lf 8043618164838932889616) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 15839010924) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 7305658335394219212826) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 8486322024707295297670) (lf 8855274910680699322396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 747672308289945608) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639371844329504812) (lf 891820483057057842) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3473791)))) (node (node (node (node (lf 4630585349) (lf 734172511369134104) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 8043537107742221467678) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082829) (lf 8560199052099731406856) (lf 114912724082829) (lf 114912724082829)) (lf 201219084238894)) (node (node (lf 918828892453707914) (lf 783720904101576748) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 8855364992568851546158) (lf 1482805) (lf 1482805)) (node (lf 14363033746) (lf 91268994875406) (lf 14363033746) (lf 14363033746)) (lf 16980484285)) (node (node (lf 1252047979033116695) (lf 1080977171206242382) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058205) (lf 270356) (lf 12685058205) (lf 12685058205)) (node (lf 14967070923) (lf 909835981346619412) (lf 14967070923) (lf 14967070923)) (lf 3473693)) (node (node (lf 86440483642843358226989070) (lf 7822176175558769311768) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 127008023109831) (lf 7305541231908302716936) (lf 127008023109831) (lf 127008023109831)) (node (lf 1777825) (lf 11006263332) (lf 1777825) (lf 1777825)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 1134996726496591896) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 7527109338470707314718) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 90169349013516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980287669)) (node (node (lf 113811198828687) (lf 918829992434565166) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292327) (lf 9298239987019668127816) (lf 12819292327) (lf 12819292327)) (node (lf 48934106488855) (lf 1062927584633176078) (lf 48934106488855) (lf 48934106488855)) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 1135043456478969976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 1062938032812687382) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 7305658333195195957270) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 1319069) (lf 7895918118056491204636) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 9126969352) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 127554489745446) (lf 66528037642281) (lf 66528037642281)) (lf 3285391))) (node (node (node (lf 900803498022609030) (lf 1116982328255512604) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015105872015) (lf 8855364983772758523934) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378728646) (lf 882782497342373900) (lf 999913480378728646) (lf 999913480378728646)) (lf 136354878636214)) (node (node (lf 114908697059465) (lf 1080962877555081268) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639129) (lf 891801246032773128) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 1044917583901540372) (lf 14967038151) (lf 14967038151)) (lf 3293449)) (node (node (lf 102815008792731) (lf 7379409277394614468624) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564833) (lf 13153894433) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 8560199059796312801302) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 30239724216359) (lf 7600842270470639566876) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560226109437932765320) (lf 84671522357256) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110232232) (lf 15570108466) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3187075))) (node (node (node (lf 42334217805837) (lf 1144003926154002462) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 7822347321140702724136) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 6124994650483552600078) (lf 7583965201) (lf 7583965201)) (lf 17114685627)) (node (node (lf 46732801155093) (lf 927851485340483656) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 88520215658510) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 891803990382395412) (lf 14564384921) (lf 14564384921)) (lf 3227925)) (node (node (lf 85837127663781805736280084) (lf 9371900831738748370960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459208065542299652) (lf 1157533969039278148) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778321) (lf 107762474844186) (lf 778321) (lf 778321)) (lf 3424585)) (node (node (lf 22542605918217) (lf 7600959364060951412764) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398221003) (lf 8560036922513145774088) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104396091597) (lf 1062958370958917682) (lf 139104396091597) (lf 139104396091597)) (lf 734172510832263184)))) (node (node (node (node (lf 2483200005) (lf 783715955561054232) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 7379481342685233922078) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960629963) (lf 7453124193896525578252) (lf 130306960629963) (lf 130306960629963)) (lf 132507057856721)) (node (node (lf 43432789811215) (lf 918828892922937388) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638464533) (lf 7896134305132256542774) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 8560036925811680657422) (lf 48933972254741) (lf 48933972254741)) (lf 2089151)) (node (node (lf 118209782161559) (lf 1080980469741125716) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 108862456250388) (lf 16980091037) (lf 16980091037)) (node (lf 1794203) (lf 6051225692985136201750) (lf 1794203) (lf 1794203)) (lf 3440927)) (node (node (lf 87421577519247) (lf 7379508360984463310872) (lf 87421577519247) (lf 87421577519247)) (node (lf 1035945575462789254) (lf 5534662808028219293704) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925351) (lf 127554355527716) (lf 1925351) (lf 1925351)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 774708756574732316) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 8043618172535514284062) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534087) (lf 8707601870102859120652) (lf 52232104534087) (lf 52232104534087)) (lf 16913170612)) (node (node (lf 7600842271574581174410) (lf 1080959579020197934) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1515577) (lf 10805583892) (lf 1515577) (lf 1515577)) (node (lf 14564384967) (lf 8707745986390446866446) (lf 14564384967) (lf 14564384967)) (lf 3293443)) (node (node (lf 972865490711134344) (lf 6420151563962208682000) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292335) (lf 1044923634571608090) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 108861718052886) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 1368227) (lf 9297870667660967264284) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 909801896485748744) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551554600) (lf 1044926379994791974) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3482023))) (node (node (node (lf 9597722763) (lf 774708756708950046) (lf 9597722763) (lf 9597722763)) (node (lf 104465417232526) (lf 9150566932148176764958) (lf 104465417232526) (lf 104465417232526)) (node (lf 999913480378695822) (lf 8707745985290935238668) (lf 999913480378695822) (lf 999913480378695822)) (lf 13872528070709319761976)) (node (node (lf 114910844559497) (lf 900819991971561526) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622837) (lf 1157552656710696968) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 882790193923571732) (lf 5973401685) (lf 5973401685)) (lf 3326221)) (node (node (lf 8043492070650799079562) (lf 6420223621556246741008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548449) (lf 13288874054) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 738675004639838234) (lf 8523603999) (lf 8523603999)) (lf 3178821)) (node (node (lf 100617059377319) (lf 6863008536317934354460) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 8707556831907562078216) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 127556503011396) (lf 15906726091) (lf 15906726091)) (lf 3441021))) (node (node (node (lf 95117487743115) (lf 819747502097350696) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686383) (lf 9298122875837170237480) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 7305586271203111387150) (lf 14027448465) (lf 14027448465)) (lf 139654890078394)) (node (node (lf 10182981046451145187332) (lf 1117002669690388552) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8389107771) (lf 738678859104550926) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 13153894420) (lf 16711885001) (lf 16711885001)) (lf 3162391)) (node (node (lf 846764701413228684) (lf 7379400274593406222360) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 116561924391109) (lf 1157554859760517188) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 129752707727386) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195211)) (node (node (lf 89464347826477860678582280) (lf 9298077833243826683932) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173398212746) (lf 111059801817096) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1135039063399416012) (lf 8560199085085080240196) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 783715955024183312))))))
set_option maxRecDepth 524288 in
private def p26146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd541314adf95be1f3435786ad0baa3b1c7674f159c161ca235dc6bb00013c4e1d38ebb9d760e32788c02306f13c3e1d6873c9c831f347204ec980463b22761c6ab0d520d841ac8ec29e1b07ec0ed4f0b80460dea3b7c7b50edd393e72781dc8f6b1f1c3da4f0983ba1afe00086bf0e753c1e00d81c68f9b0d64354859f0d5619fc33e83610f993c1628e849a9e070e443b6c0010eda1f6435a47b38fb21eca4b9ce5503b9259e1d3837692b3259c4b980a312b13c062d7826087270e4c1c04eff95622a342f38aac9c6f287c4b846e5831602ac0008e370dc91dee0d780f5059a04ea386c77b0e193bf601f827100e22e1a77dc6a704ea16e430e4ef98506039277bc61307ce1e0c3dc43d989160a2c07343d787ae164c1ec4ef5890214e42ce4187836e061a779c28304893bc6185868c823f047c16b8ee69ddf16042c284369ddb13cc2b4847b0b393bae2e585cd00b110461b8846d08210ec6273837107613ba60d980730a6605ea347c6a30a5a1a3a773c4f702813b9601280d5042a016239ec73d03b5080616782009c4316b47104ee3883a018c04946f18de21dee3ae877a9dc303bc76a4edf8f821bbe3cf86ee9dbb09dc23b80c8955738f41e94a6389a6049a523c3bb070119860d882d109de04dc3f48660941b1f8c38cc79f0e3127d61dd805a9383291c50689f5029e2702523ca63148e052c5554e0986fa10ea392c0ed1c111b3e36787248f571eac30e4a63829a052453147db8d561aa428d85e10cf91b1e18585350d161b1c3ed4edb8b4e169276cc4af08751cfe3df873e9c7b1ab43558e3c9daf03ac76ac061001d1c1e3e787068eab1d541a74b87836204ec0668b7d8e0e1f3c3754ad58e2605e23f4c7d30e171e7c38546ed970e2b545bb83ad16f91b2e36586ec8e371fa438d4ed3840e0742768c5d3044101fe03f800e970f2b541d78b8683a306f40e84b8787522e1a767c6af0d5a16642ca836b06ce087c1ea85ab0ba53b3675683769d970f3c1c04ec986f63ab675681c89d8f1abc35685ab04261752762c6cf0de13b0e33f867d0f9b147c17a46c9869e1d5436487cd0cb92b7e35786ad0b5608242ea4ad986ee3ab40e347bd8d961ef256acad915aa0e9c56f4ec18fa21de63df87788e831b3c3a04ebf80d2003a75ec38f1d770de475cc75f0ed53ade13b84770c393ad6182868e9d670c2c29a86610d1e3ac63e58eaf8fba1f6a398c7690e62072a72cce5903b53ab639787678f261d9a755c6cf0e193aa60e682209d4f04cc752c00100921b4c3584e538e661b4e3eb86d28e7b1cf4729838e9d47134c1d04ea181de01940074e9f8d5215bc2ce4e8f9d1a3a3a4e8c281039a087a4e5c9cb05fe0bec4e849cb93960c244f94e9d869e197c3f3875482c712040b14e9b898a117a5a6c33f169938161b183531c092626050809f13113a5618682f482c70df41ea416182c600240b04a4988f6158c74a8a490b3a0fb427c83849d330df429f84329d2f17242d2462d8d5e18b274ac5370a720e12589cb1316220db2749c98f013a26723a9c753069d3a2e30d86129527043c4d04a4988f63a2c2ce4a1f9492028404f8a1e9493292404e8a929d2313dc27e84969d1f087c11485ab03dd3a360de81bf043d3a2e1db84589d1301840484e878d9e1e825a6c1df05792a0e35086a515051f9e36487cc8e2715fc38987dd0f2d05d65a681748f3b06dc2a3808f03091e263ee87888d9b1b343ce857e8da315fc3ca86d10fce1a6a742c58308b11c063ec87008d8f1b1c3e5865c8e1f1f1c3874e838bba1812735ce6b0e013a062ee8e7f8b5e169273ec5dd0c052bae5758ae906d939ee1408315039a08fa3a2c7cf0e8939e62d585a49cef16c42d2413d837204f273ac5dd0b4939ce2cf868496ab11141f54b5188860e325a6c719069e1b343ac477196aa2d441b6470596962d341b646bd82261c1435e8771071d39c619b82f49cdf12bc24c4e6d88020fa20a1c1b902851b8e3718e6b8fb21dfa734c0ab1cca1dba733c7371ccb1f1c3724e63871a1ade3b686b70efe0f9a3a3c7e90e8d39863518535069e05ec3a987c58fba1c4a3d5c34f0f7a1efc3ab45f18be21df239cc7050d7a1ce40ed478d8fd21e32359c7d70f5517c635987ab0be118be1a787510da21f143174e5f8f6e1c12727ce4f07191dce3c987729cbb38e41f546b98d72000272dc1d90392396639387328d83000435fc6c10d7d395e1f58e2707191b16362873c9cab1cf41c88e538d8a1dd2728c7d90dc5393e3b987930e751e063e387809c9b008c0e547318d8a1cc2725c41d070939260b5801900f9384e0008e1303951bce3eb86f29c8f12d43284e4584a60772721c3a70719390635686a906ce0d64328865309aa0af271fc16b0032041271ec4af0c711c9e3eb87269c771ab4355836706c20a9c31d46db8fae1b6a71cc0010f0238de3e386b89c6b033c0128e3380be02f2718c73503b138be01181c69c5b017c7164e239c460dda3c1c7930f0538b6018800e9c570fac714c3911c4f382c3bf4e2587d20dec711c77d0ebf1f5c3af4e218d5a1aa426886509c3f12bc1c24e1d891e18e270dc37d08613866016800e9c2f072470ac0011c271c9c3eb86b09c23017c012800e9c1f017c0074e0d880e0dea705c7d90ed93826269849a8e6b1f6439a4e0788820e42702c1bf04b1) (q (ReplayFast.packedGroup 6 0xd841ac8ab50e092ade2208e62956b38f456f4ab3802a3852554caa90292282a558c2a90ca51bc637883b2955f008c1bb4aad8fce1e52555c6cd0fa61972547c03703d92a36200809694eb1e842f74a73804a3a823e6c1f70e791bb6031841d07f51abe01f8b868d5b090404846ab87461aa62218e628b33186c2208ab28b0f38f476185870dda1ab43558b7f0c722cac2cac49d0042163e79083788b0f1bb42d98ec30d5e1aac2cc85950b1e161c71e843107a61aa42f485eb156d1aa635786ab155a179c55845878b6616642ca8aab0dda1abc35686ab0b0e1aa455c8a73156d1aa635686ed0d521f3453985e5156a2aba3e6cec30d5e16642c78e3d08622ddc2038aac8b0f1bb435486af0b32161c3e68a730882115c5594a738dda1ab4355863b1d860dac1b085b714e62a3c7dd8a7494e71ab4355863b1d860dac1b085e5156a2a347dd8a72956b3b0c2cc858f1c7a10c23e6c6af0d5a186c55a46a997061bb459187cd0d5a1aa47234b238ed61d7c35686ab1c7a18e45918b7b093a3ed27dfc037073d3bc619a869a9c773bc43ac46ed9c4216cc1d187cd0d5a1aa432986511c8238f471d86ed023e3ef60148fbc86671b3419987f10d353ef6103805a95ab06bc183807715a93eee0e682409f73088402c4fb7840e073a7dac02106f12b660118ad89d87177476146c58d8a1ea27b0c1f11ec13ece0c580aa9f631cc41bb4faf83f2076a7d6c25303b13eae015839e9f5300ac0074fa7911e2254305887a9f4b231430488be824304840d24edf9d463b7c75b4fa38d7e076a7d0c0110d85391e723838e9f3f081c7cd4f9d8bba1f627cdc02903d53e661d383771f2f3ae41c64f958fc61a322a1c543062206127c9c067001d3e4613f86289f1f00dc0f74f8d8a3e03bc24c476d8eda0e327c5c3a30bad3e2613e80e89d27092c7494f8788820f9a59acb3516620db27c2c68b1f073abc3a94f81880e0dec1f48f7f893a141424c4f7d82d601f47bdc6dd0d713de610e83c51eae073c1ce82851e653dde19d82f49eeb127424b4f73893a12527b8c4b51edf147c077849a9e3308ac78c4f6d8d761c440a94f6b862a09e41b64f698c6e1a0a7b3c4830c593d96205840718ad3d8e14286289ec30a5c0e84f5d8b563d727afc3a917b93d7610481ea9d6b0ebc75a421b84363d6e15181d09eb3121476e4f57843a0f142eb4f55879e0e0a7a9c4d31d320e7c23d839f09360f0479e4f518d723cdc3c08e6099d73d4400b801319d53d465f2802117653d3e24c8497097e3cf20e3ce15038d3d362218b4c9e97125425a838307460e3a5a6cb4d07193d26283875a9cdb14147364f47895e0e0a7a2c49d1e873c841bd4e61874639827a0c505096a126a79fc1f917313cf628785150b393cee00f8cf49e7303440484f379e420dda79ac0130d753cce23e86289e63186c2df420d841a07aa0bec15f036e05f42ce46df8dbe1da2797ce2307cd3cb613e825a9e570eec1c14f29876a0e72793c47907010e2e220838a9e4b1f9c3f64f238e921d4a790c75f00013c7e00c86c09e3b14141f44f1b875a0e3a78cc1f1039d2f6e1d78bda9c53110c71483e69e2f3b4c10382a503d607b419f836c9df3004c36142f185e23be277ec2a3040a074277dc48501cd3be6179836c8f971f2c778ceaf0d1510ae21583849d6b101c00b83769d670ea41c74e619cc20e72749c2a903dd17b634386190bd9398621e83e69c3301940758e18969b0f9c4c4c3a308020e023eec6b51c160e3a3ecc1bd0b491f5e1dd87cf8056015a3e3c40b07cd1efe22183908f6f1ef43cb4175835e05d23d7c4751df91b1e35186c68f4b1a8c75947a385aa2d323cfc1af1cc11e4e4c48e928ef713a43bd46618d4a19821d8c46d0761104629584108ebb1a8c778474f8d4a3ad232fc6a50cbd05e60d7817882ef06bc0bb417b835e05ea34dc6a10d351976352865c819b06cc06640c98366032230ec6a70c3904ee0d8813a826f06c409b4139836204e2345c6a30d151a2635186888d1b1a8c346474d8eba1d32391c79f0e451b0e3a786c28dfb1d3c37e46df8e9e1b7a36cc74f0db11bee3c986fa8daf1e4c36b47878f7e1e1a3c7c7cf0f1d1dde3e787768f231f743c847498fba1d22388c7b70e211be63db86f88f431f1c3d746dd8f8e1b723cdc7d90f491b563ec86d48f331f5c3d1457f8f4215fa3cbc79b0afd1e563cc857e8eb31e5c2bf47578f2a15fa1a7c759069d1ac63ab834e80031ac400046c38d86000235ac6b5000106660d68198833706b40cd4197835a065a065c1b3019506760d6819c9dcf11cc77d4edd83763be2767c1b91dcd1a3e182868e9d6f06cc76e4ea38d4e3ada74cc0351d45058e27c816293a30b6c4e84e8789023a62074c1bb01d1038e0dd80e281c306ec07040e78376039a0c1c1b7030503960dd80e4830306dc0c0417f836e05fa0c2c1b7030906a60da81a8834b06d40d2462b8d5e18aa314c6af0c51189e35786268c4b1abc31241458372051209fc1b9027d05060dc814083cf06fc0f341eb837e07aa0f6c1bf03d907be0df81ee83d306fc0f441cf837a073a0e9c1bd03a5068e0da81a2834f06d40d343d983760f6208fc1b9023d1e7618d879c8eb70d3c2bf8e870eb51d463a8834e9d8f0d3c3ae875a88c3017c067809488b7094c6d9426388c2161422d425d84ba) (ReplayFast.packedGroup 6 0x271c38c8ec70f161f944fc863714b214bc01d44a583560bec0a4894d05fa1d54383898501e6172409d403b81ea04ec77484a500763cda4fcc2fb05fa05240da899313bb1a2c53049cf8b360da42e7862c938f00fc23a813b137305ac066494d836a1a9c3528a5d20b6297a2e4c1b505f605242cd83690b921a9c2e8c62914b9172617d81b5029226140dd895d007e293401c80f310de0bf42cb81ab036e166c2c88ec7069e1e2c38c8ee913fa174452c837d07ba10c42e486c98bc216922e8c59b0b2214bc0bd806d08760dbc25242fb930a0d940dd81b5035606dc1b489b9129a0c9c3648a0b05f618cc31889dd14060be416480f709d22afc42989c720b6281c13b87550e0e1d1409d82a1007200fc0e085d113f1214e01e8273205a04ea17dc1b70d92282c0da89b9064e26142cd836914120b4427788530c5a281c83182fb05f20ba44e789dd20ca271c2db8b72a0cb0d7c1b48fbaa0c706dc0dd894d04ee13bc16886a503563b1c3ea900aa0c3186c5b74853836e2824352835f036a26e419381bb129a214c0d5859b06d216cc32f86290faa281c13b8ec705f60be44e789dd13c61a142cf8fbb0ba9278e3358eda8d9306d40db89b9064e261417f89e314120b4427786a3036e06ec4a681ab0b361b242d9865f0faa3b1c1388277139e3d8c50346c98d4606dc0dd894d0356166c1b4862d0d92281a4f1c6870d0206d40db89b9130a06e4322864313c604a40848b2ea0bf1e543c784ba965706ac5554a43837606d44aa8277148127c60da81b71486052c4f8498b836a06dc595497d836a06dc0dc897d0296262a32ec30b05a213bc13b865d1d8a3aac7638191031a417675b816b026d1b2613b86c88cbb1f5432e4993829214d45304985836a06dc0dc89930292261282dc59b06d2173431650598d961ac2595cb2b14891ade0768005042616ac0f6805b0bb20b5c096438b88820e0c1c283a308021adc1c546ad86d20d7c0db81bb0d593c061a38f00a0af14f478b4ff7a09e3fda82ac2dd20a713f40a2407980021b6c03c5051824615b40d240e9850603a2259c4b109661672827c39f08f60e82826c315054d412e1fe847907fd41262ee86910d05411e29c8436a08b11f43154fab87763eaa7edc0171fb5410e2228e5ca083090c44f4f0581de3c1281fc63905be18fa81ec41d07f13f3619b81d31f9a07427c2c4791c42126c7c28498a077129c1c150398412175a81bc59b0b2210c481b4f07845a3c1a81bc1bb036e024a81ac1bb036a0da41ab80bf017600bc12d5033836a06e44c7810d14a940c60dd81b900a911460dd81b50062114405d502f8746015a1ccc4d10731298e0da81b901da298a1f1c78107c53ec60118fb0a05b1c1c3aa502b88023cda814c30b0d15409e32f87e70dd540963af872706f203dc0e45023893a163a810c5a7203f198c2ec501d8daa1ad280dc3af074e2b5a80cc2d703d93fc623f8ff0a02f0b6c16981ec818308ec0e940bf817e000c060495b878a00ac1ce494380aa016c2448edc848f256c08489428487090c1ae8246a02b110c781501380b6015427984890b39390e2238e4296fb0b44277813916fa032a808c09d06620672807c4710a561e52806c2d504f6077c113500b85a21972804c5730351401e20e8380a00b13e4278839e847316042c6845c846708e4119836c846f08c411b836ca007177c3ec50018ece1e9a7ffcfe50c56122c02c4ffd8dfa1da27fdc207005216ac7ae81d11f6e3fe60f6833f05a60d627fbc3dd073d3fce7f98445088e37ca7fac3490ae6069a7f9ccb1088232ca7f8c27d0166039227dc4ff09f60e0a7f7c27f0c593fb61c283fd070213e42b1853708f616727e8c5611fa13fae200807a9fd308640e84fe7875e0dda7e2c0371f893f96243862a9fc7081c7ef4fe18a7e16727efc1cf062a07427eec037074110e623c845c886b10e42c684348db31b643b44fdb87520dda7c7c5b11f1d3f6609980489faf3f1c2e045d18ba208a27eac51b09353f4e1098f9a9fa313cc5b54fcd85aa3f327e7c341024615b40d44fcd85020c3c1b64fc9837606e40148fc89f9705ac5644fc9840e015274cc5ad1d3126460dd81b5037226944a1809f13213f1e3b987a69f8b16c41ce4fc38b3e181430084830c553f0624386249f6b15b40d14ed7804e3b5a7c2c4f11ed715a42ce4f538a360ff27a7c40707cd3cf61578fa29e33017c067846101263c5e18d81829deb019c2f083fc8afb15e42bd857d06523e12776c0ed09aa125a761c32305821d4a756c53500ee17ac0bc8a0d0d193a86165865c9c8f140c1718144825b140c0a04129825200140964e418b42175271ec51b07fa002424c4e218a7214fc24c421184220acc0f6435986b23daa5c1c3591ea52dfe1ac8f1682fb0d640be4b7b86b23d3a5bbc3591e790bc61ac82f096d70d6477a4a4986b23bb23edc359149116761ac859c86db0db41acc7db06b12cae0a589f29647008c756837895bf16fc78c85ee957311441ff4ab59126223c2f388789543157c19a86d094a3397c0884983936e04244c1497b935a042c4bd49fd93fa29440a48aa0943b03bc28f815e9437269c50e814d1435161e2d1867d02ba19fa1b5c0cf00ad0d9e185853502f21c643f1868a826b04d43ad43599c420d640ea8e4086c3017c0de800e86b3161c5b5836b06ce))) (q (ReplayFast.packedGroup 6 0x6d40db816100762cf20b6c031017100ee0da81b702da00ec0a7814d0b9226ec0dc8979107605c42cf81930c963b6c3268129136e26b40868b370c362cc20c9ce7302e305c40db816d0076053c0dd81b5029a25142e489bb08ee09dc35381b912f206ac0c989bf0a4e0bfc34587e30d9a13a427284ef136a26dc4de86350c8626ac4e082c90af9064e0b881b702da00ec0a781bb036a05344a285c9137611dc35381b912f206ac0c986330c6e26f44da82d109de148c3ca87e720c2197a0c9c59106be06dc0b6803b029e06ec0da814d128a17244dd82770d4e06e44bc81ab0b360da41ab89ab05f20b240c989c10d0a0ca42f0834f0dde182c4d4825f01363adc0368437048a26c403a8a1a832706dc0da883b032319ac2d2417182da00ec0a781b7036a053441d854f0aa615444db89c1032226ca01dc1bb036a166c1b4817112aa00ec23b8194807706d40b8816d12fa06dc4d7803b13e213bc0ce85290356064c4e085530d9a1f4c805419382da25f401d89f109de0b440ce81b5036e05c44d7852903562aac0b681b502e2153c2a88a3d147206d443281918c961b242c4859b09a2115a01dc19d036a05c40b681b70326064401d854f0aa628f432189c0833b06d40b8859b06d21a9c0cac629148106460da8171036e26bc0b6897d09d213942768a3b147a28d432189c10322290c0ca86350c9218c45138a2b13160c1407982c9065e1e7a0cac1b5037625540db89af0b36164403680731c1228da0c8c59b06d206420c9c1b5037625542cd836908ee11d45208a350323172c316403b82da06d40db8171135e14a40dd895512fa06ac2cd83690d9a1d642bf87e30f8a1e247628eab00762904316905b0b96284c51a8273059a271a01dc16d036a06dc0b889af0a5206ec4aa897d04ee06d40dd8955036e26bc8148a450c6218cc51d8a2705920c0c4e3803a82e305b44be81bb036a06ac0db814b0aaa25240b889c10d4217244f784770322064c4f886310c6627a44ed852309d203dc3ac87890945064e2c881710d0a17842cf81bb036e05b40a589490b9227bc23b81b513821a842aa897d0b360b44277819d049216d44f28195036e05b40a585c9032627ba124c1ab1712197c2838aac833b196c0dd81b7129227bc23b81ab0b3616442d985d30cbe1f4c36681958a4a148c4f38e1b13d106460b8868082e70b44277865e82e306dc0b6814b0b360da40b8862913dd05c60b6814b036e05c44e981bb129215544be819113e213bc0c9852713e619ac0b9900b0c9619343e489eb13be1c6c087901082e305c40b68555029625f40db8369032227c427781930a4e27cc33581732016192c780864d0f9227ac04d89df0e36043c0ce419382da25f427782d1037606dc0a5894908ee1a9c2aa8b2a83230d5c0db814b12fa0d940da835f06d206e4322864313be04a40848b370c36198c59a4173836e211c2d24171837606dc0b6814b129225f40da834d066a06440c68331065a27044e989df0b9219144f789f108ee2df401e89c503be1e2a0b6c2490b360da40b682fc82df1f2c32f416d837209244d182fb154e13bc1688325036e27b40dd896f036a28fc0d5835f06d209dc23b865d155205cc0b78303060e05b40b88a9915162e1c01e8fbb14e105ce47781b9134606ec4b781b5147e06dc19a8191031a0cc419689c116fa2a4454d89e3007200f48068a7082df064c23b82770eb60d3c0b781730dde1c2c75b818b026d064e13b81950326063c1a786ef0e16417217dc325049206e44d181b7037625bc0da8a3f06960bec16682c5059229c454d8a9920b6191455289c108ee157c0dc89a3036e27b40da8a3f035618d43198aa3155214bc2748e3a864b09242cd83690d4e0bf63148aa485f70924252834b05f606e44d181b713da06ec4b781b5147e06ac1a787530e163abc1928a71007a1dec17e8aa2864b0924252834b05f606ec4b7905b064a11dc55244a5836a28fc0db8335065a27043228a9a869706dc12489ed036a28fc181830b153218cc55443258372268c0db89ed036a28fc0d5834f0ea61c2c75782fd154614bc27480f50eb6063c09b42fd8c622aa429a868a85f706ec4b7827304ee29c482d8aa4849306ec0da81ab130a0bec0a482fd12ba09242bd857909d213b42778a59149a297c192834b094a3b1c1398277142e273c52e44a5836a0b2431a8a28869706d43f2863113b90c960da81b706460ca45198645138109260da82fb029206ec4ae82fd130a06ac0db8325142e00f413982cd069627042e48a5d0d4e11dc25283231466191452f85b70492409c0664249859a09cc01e81b5036e0d7c1b4806d00e205ac50d813b04921c240e0873f040112961668273007a0d3c42986ef13710d2e4c282cd037606d40a4895d04e600f417e81ab0b360da4350832910a60d3c0b586ef019a11dc2e84325836a0bec0a481bb12ba26140d581b7129a0c941a582c505a20b245198a5f1452416c52e84770c8a27043248a5b0ab21a6c3f886cd0c66264a192c2fb029206d443781b7094a0c941918329144a28cc4e0875514c206d432286c714bd1e2e1b4835704b51d560ef836506d219ac4f182210c9a1f622e4c59b06d218a2252c2fb029206ec0da895d0b360da425282770ba1129617d8149036a12945148985037625740d5894d05fa1d54383834f0dde) (q (ReplayFast.packedGroup 6 0x25562d686b3801a1b22118c2311a06339c2d6861b0d651e6e8078b768d6713442038005073e0e841d1843d07ce1dfc3be879b0d662b7a118c5ad202237547a885ad202208c23d0c2af1e1108c62d68021000a13441cf83a30462103c1bb87638ec21d8c3cd87a10c362b7a118cffb18a2134401085e300120dbc81b902506de178c0049037000a13442d9800d0b4a36d477e900f1fee3edc1188954a04b00141cf83a3209e3cf436181fb0ed22ffc1bc8f5313d312744f45011880e00847ab4f519b3a101c01080050b5a3d42807c4a90cca1254806c6710c71402e268857a99a703b4669500983f23eea644c16b1911385670a8aac9ffb03b46a14ffb81da35023dac6c10e763c8239bcf2104a61ed439b4fed802e0ebc79b4ec19d820eca50dc42914353f7620080091fb930ee2048c3a9fbb025404b80c502d202941f081529f8f0ebc7ec4fc18b3a2ddc256849488ab1154226859c9f7f135c22a83a09f771afc7d64fa38e5e2ab27cbc35504811a6629083fc8c2b1a6430a407d8042103c0b5807d06f53e561548fa29f0b111477b4f799dd229020aac71102a93dae21e80aa9eaf00147a84a0d87fe28341fe4f53898a0f0c1cf4f21855e39121e0c3c11e0313141cf4efb875a04cc0fd80489dd3162c2c984311e313b1e0fd81d89a8f03b46a34ec58c4e3f04145828900b13b0e0768d4a9a9303b46a44eb7888639723dac7b51d15071e0fc81c69d5b03b46674e2b888638aa755c0ef01da347a74ec0ef1acd0cce30d87750f760e34745861107560cca740c0ed199939de0768cd099af03b466b4e7381da34f2691c0ed1a451b4636886109cd3155c82f4e51835e06c407e4e4f82e61fa409c4e3d81da3322671c0ef19c5349e07780ed1a4d38ee0778d7e9c731b0c2218e2f8f0a0f9a70dc7851f0d38261d38de8987738fc7fe837a954b008c00e8c3a946728cc0fe86d50e522ab236fc01d154901f636f807c8e6715c40d2472794ea07e439987271559322e1168e129913103c116807c94e329c432c4b89874e163a5c1c4011e852dfe2078f4296e730dc00e8d98966f007400c8cfe8fcb3aac3f24aa187462a823e1c1ff0e821f0a59ac40f12cd2cc66dc822d18812cae72880a4964739a41c64ad99b46007c6844ad5888e2afe12986e4955f008c0108ce494af062c52b4aad803e0a740e44aab802a0a7415781f7155339640e44a5f8752297a553c24b1c9d2a961d38f3695371f1428d8a9a95470a747094aa1818a016254dc40107fe3d0c21e849d1e0612d424a4a9989521252548c4471e0505360a6810495170b4c32b4a75855e3eba538c6990c2d298e067805494c304c40814a5f9f2e3f6a52ec3a717d5296e1c68fc71e611cae02b8055074607c456c45ef8e5617ba520c0cf000a290252cc3a9071929361d6876c87c70f8c3b14a4586a20d54521c2410a8d29061b5873f8e7e016251fc5810b1a115a51ec50100a928ee53a87628ddf0e9c7cb86ee947309f41b64a3780463c8478546d982660ebc3a686d9009128d600a801f177528a60028009145128ce00f83ad03fa3f62515cf210e9928a60678e350176289e1a281a48f330e9c393875f0f3238bc37785e90b7d140609e81410a0201622a3c091012a151c0c14a2583e22c8a50dc42f0b39285e2038f5094270a141458094941b113c4d54a0b81223bec04b4a09800a0f1402d4a07862a0902501c3a70fb927f616e84f7028527e61d781fd164527d60db81bb012127061d389c093e71214218472b8f421caa4f8c3a70ed927be1d48f3693db084c06e83d100b127ae0ad89e293d32ddc24a49e7868e194a4f2c33706d926ae20b89aa93c70c440c149df87fe412c7b549dd805207b24edc5670345274e64584411911273e0148ee0938f024c18d8094938b09f4073423d897e0f043aa4235847a08d41b649c187522eba4dfc4f700b526f629b853f07f926ee1d3838e9373146c3e28f8507fd26de01583c5073d26d63c283e8935f0ea40fb8b22935710842ce49a384fe09624c9c22b012d262e200898587463cda252c6a7094913960d984e482c306c40b0497d835a2a824b7c53315a925762d48f7892b716a45c1495580522dfa0bec06102f915fe191857e929b06cc807494980464092477c2f91d8521be7f683fa8f5f13b43d746b188f21ac2429c1bd2081211e1848eac832b169c0ca41938b4e064a3f8c5352051089627e8140844708941b182228fa70f2c81d47cb80c640f2108c5a704211f162f08f528f6f178471e47ab8b523d5a3cfc02b13e91d7629a875c8f2b0d04828478b806a298a228c06708a11e262d4895a8ef70d2480447558b623efa3a9cfc91ff504b6171812c8e9b005c1d783788e7f0b840a04709837e39da377c3a7155d1ac623d83808d17111c12989728cbb0d541b182bc8c9b13ac2da865e8ba309e412c45c98476073a2bfc2f905821ac22bec36306ba0a9a2bdc5ad1fb915e600e8f428a4f19042d241df83be096a291c6cd1f29139613b84770f55129623b87b71d45128e2cd83690cc618aa1a7c06307f90d360df8e8086971d343f2403ba09200ea196c2bd0cb10ca6268849a864b0da41ab825e860b28340bc42fd8bbe018c21183fc85f706ec0db80630121092610e81ce833b38e41f341958cc6174a0c9c6630ba905c600f8b0e82c30b442778e9c8077) (ReplayFast.packedGroup 6 0x1bf431a85a11562195c169904d037e33cc31b90a51b6a363c4c98db1004612740e581050a0a002c28f8d6b187631045468e249563041424786fc936b06fc08286fd03962ac44da8db31ed2123c8494f69837e2ac44da8db30396233c47d85930b0a04145a5800b0b462dac1fd84411b6926d647d80070b4226d2558c1bf132636c447d81cb000e168423d847d119606546db83a71b6626d6268904e932712bc37e48fb820a145408286fd0a6e06fc5a584a90b39232629b84f10ac2167237ec8fb0e521bf40828505037e2d2c006800b119a416c5bb89b91b621a444648db51b721b0c20389b491f71ca425a86fd020a06fc5a5800d1b6e23342688b771b6236cc4648a0291ab18e418c82a6919b426c1c148c9837e06f46c7802321220e0c6d84729801a125a37ec00d0982125a37dc40907d1072e0df81bd1b1e42b46d74105837e33cc37e81bf1b5e06f46c785a30b420a7408286fb0e86072c34282e715620a520e5c1050df21cb40df81bd1b1e007c6d7829d11aa428400585a321460ff46da8b4b0e520b9c7b49049119a36e41f08407119e072c6d8856f0bd20e04259848711ad1ca608286f90eca1cb40df81bd1b1e007c6d7829d2142127400585a321460ff46da88c90cde072c11584af0c0a36c47068db8820b06fc0de8d8f003e36bc14e90a1093a002c2d190a307fa36d4006810511f61ca4705849b09a212d47038db291f742840df81bd1b1e36bc14e8169003e428c47d8637039606fc0de8d8f0016168c11580970c0a2cc247dc1bf037a363c00f8daf053a1bf400585a321460ff46da863b119a1a446dc840b132523262d18f691191235685081bf037a363c6d78cf3053a235431b90a31216002c2d183fd1b6a2d2c0038f690cfa0c3415382dd21320b6c25684af095220c42b59013111a36c42ce8bed080e010c6dc88fb090e17fa37ec00d093206fc8518daf037a363c31a86fd119a42b614e8cf28dfb18d437e81bf19e606fc00585a321460ff46da8b4b1b5e06f46c7800d053a23541f088cf093612b452446fd837e002c2d190a307fa36d45a58daf037a363c00683811b6242ac27a84990dfa12b4318863519e6101c14e8db911aa17fc1f088cf0ad211f42ce50ab801a126a851c00d2146126a854c5d90ba60a2474650a7a0963a7c1ff50a58c76195c18b82d3054d0b6616982d90c75428e0068e210802428c37ec1bf1b5e06f46c7800d000e168424c849d095e33cc6d88021053a3c2c764876903e21bf4081813100b62fb40fe80431b6e232c31a85d8a14706fc5a5848109e613342ce50a1801a126284fcfd1083229241ff509d8ad61a1284dc3851fa2126284cc5a105a60b7c32b50978ac616724c9c1cb1326310284ac5a105b60b7c2ec50939196233c1c488d29fc30e0c1c084f11fc111260df847908fa11241c08db31b62186c1d388fca12306fc0de8d8f004600546d883c917d9423e1298db0a11b22fc44b85e71185422e0318069186142262d687d8a10f01a46ae47cd87521f32799c5a71e6530ee00c8c3a9df7004c77d4a0d80c6283259ac01d166912960d984a489cb1a9c272497d8d4225f24adc03512b539fe0df8e7e86e700a41b941198b5204627ecc0131fb1348e0778d22937317844dc42578b5e095a7dfc0311f7d3d4e2d68f5293db00a44f649cf837e273a1b5c02506d51a660348698936f16a44db5085819e009402c50838bba1c22840c30f05e941fe348867ca0fb121c7b1507b8a0a054a83cc5ab037e1b224eec5ab0426277283bc21d03a141d62d38789078a3cca813d0271f153a0e3488e82a0e70b6c31e476f9d161dbc1c64f1388823c4a838c6910c013e2e7058735071a3e2c0ec506f88123d0a34cc5e10d312c8e0c58253164541b634f867ea0d7366c1b98bfc81ff06bc0d880fea0d307440e98205046d095e15b825703dd3f8e2808fe2a0cf06b40d88110a0cb0654831c5d920c30a24314505d803a1b0a7fcc5ab1ff1416e3318638a0a308742e450418d2217fa718ce310d69407e0f8901ea07b163478c503b850e039a7c5c1f11f153f1e0108fc6a053016c02b82870441409e30c861294131afc72243c18d2218fa08ac133022904661e089b7043a04645045025802e1b02811c2e102853d5e3c684bc8d67003473a42318b5a1acc1184adf8506281a3cdc40f06ed08c62d6800d0b4a3d5c1188023000a13441cf83a3209e2d8c3cd8ade9eaf16b47ab4e2f8d8611147174f57880e08c40118f569cb339645564e618ed21e14730500f9ee60de27f1c00514c53e7e0c58b7f96fe1aea0aac18b02aa1aea799c663032a17641448f3296ff397c08b4b278bc20ffa1b9cfc906e51b6601086d88fe70e8c2c746cf8d9e1fca4f4c6630c79257636187a88efb00745bf43c1843a0f14504812d0bb108c62d6800d0d9208c21b9cfe31f3e081c7db81ed03a209e419f901706d908c61e08017201e178c002823106e625745db4373976613444db4231a01e08c45938d1d1782101c00284d11ea60e7c1d0904f074610f41f3877d0ebe27a41b943c1800a285c11883c0a023198c3284e61880e39827fccf5d041207447fc81cea01f16b43598231201d0d6680b8358a01f16b480883c1800a37a45b183c109a2198c82786510d3a3f027fdc2a503a53d4600685a49cc339841bb423192aa08c256fd0230929)))) (q (q (ReplayFast.packedGroup 6 0x2c8222cc5890b3611640da903313222a7c0848a54a037410c5834f93841216ac0f449658b2e16242cd8387075a11641ed89649697115c12d80be92d3017c7cd416d92d205b40018f93001240bc80d8b4aa05f40bc7c95033888e3afc5c0502f86d20d5c12d85890b36115c0da81b703722d8c5af8b2f1632110c51789d7133a2884078810b1e05406e0da81b9024a049c15484b50d162d7a7c9c1bb036a16242cd845706d20d5c12d80bf16053be60da81b713ae02744d9496982da0fcc2c48365037606dc1af859b06d20d5c0dc845704b640d477c823b16c61c145af8b0315e23afc12989d712d2031c0398ad11f2640bc3544ef98b12166c0b68457206a0da41f981bd037606dc1af82450126100477c800f1f270da41ab825b0b12166c22b836503760d7c0dc8b630e0a2d7c5818ebf1f26094c3548027133a25a401f8ad09df30d7c1b48245037606dc04984010b12166c0b68457206a0d5c12d8b6301da3e4a50ec3e91df21e120b6c5ad02d919de0da81b7143905b633b836906ae096c1f981bb036a0d7c7ce82451606017c0b64fe98bba422233bc5890b36026c22e8e9906ca0d5c15e84d10ced3e6e7ce82448cef16b41f986590fb219dc33a803a9ed30fcc0de835f06d239d41dc9037048928be1b2835f06d20d5c12987048e9f06d48198a2e87e70fcc1b4835f047e09040dd81b70126002c2ee85a51ed2166c1b4862b0d221d3a7b4c36906be08fc1f981bb036e024c12085dd00163b6a75fc441088a2c1a74bc1b900ae3a5c02a4e378b5239d251cc5dd1db50fce1f7835f06d2090411f842d16b10fbe1b781b5036e0d7c2cd859106ae021c21983f307da0fbc7b445f582be0bd21f9c35f06d2021c12285f50b22166c1b7843307e6171e0048a3887e7171c1af8369010e16442cd836f08660fcc11f4a398a360ffa2e3c5c706d20d7c04382450bfa17d42008a3892cb06ec0da896494730da41af823f1472127450f8f429473001471b87d88b8f0dbc043835f06d209142fe85f5047e10043958ebf1e8a06ec0dc85c7147201722e3c02b0b2e166c1e987d90b8e18e275fc08706be0da4122823f0bea166c1b78597037606e402b8055043a42241e943f3837a0d7c1ab800f1d7e0fcc17a803a9c6f18e432384968e57008400e8ae2810f1cac04381b5036e0d7c1ab8e371ed300ec50e82f49c6f08ec1b7851b206d2e162f08e7e9687406c56e83a91709287e00b80211591259650f8b4312ca028c4ab4b43837606d471b472b8e560d7c1b4824108462d8a395c36f0b3616441ef84310bea39fc3954a698a0a0b9c01d417d8b2e16240da835f0b360d5c01d817d05e91cae2c8859b06de0f7c2198087086208ec20083df0b1206ec0da859b06d20d5c12d872b017202fc01884568e570f7c1b2836916861cac10f85890b360f7c22e836906ae096c1b2835f15a21c14581844504a607dc534472b845616242cd83571ed21cac01580250ba211647c9cb5f06ca06d41af836906ae06e43828b03165e11141298e29133a042c510472b837606e43954f69837606e4013872a9d6315240c34e91804a3e4a72dc3bb0772089a729c2e11d9d2d1e5a381ef068a0db2728c3a71d792dc62048e2496db3a440a0422983de00a41144b4783da09ec0f74b3b841609547cd4b25993a110464d4a39839a18fa2a0c4f10a82167249dc3410256068a3c8c1a5034e00b409546f189d601042dd86f10195142e1f085250eb21e4428543b387120eca3efc063001d1f56348863a8e9f167c2ff41ff83fe1d063a087d48e8b06fc15e4739867e28e2381c283047d0206015808085431f7c3a282a08dfb219400746f786220bd237acb47164a0a745b8417f8e9e3ac432f4101857a16bc0f5408589161bf2041c6f301fd02062d6839e80fb12741c1407985522d3c042808100f22cb458b829d16823b4c0e88b4903e21ce48334079810202145a781af0366009c58b829d168206f40e9822b00fa396c770807915dd01f60408b4f162e0a745a080ed004e06f400780851fd2074c0e881b1035e06cc0d68b3b00fa020c4a2804d12f1020e18d808302fd01f611580ed03560d040918233046e125c1f18b6d15de127403e8b5681030aa458b81b1035a0202042c1b1035a0aa414b8b170103020459680851ca2394c37a408581022cb4010801920ce2d5c57787030f0212bc1c283831c9610041dd8b611f0e2d72040c1b1035e06cc07680271ed22cec37b810101fa1274010801f00322d5c5a08aef037a0e141c1800f010e021404081cf00a624ea37bc0ed035e06b437b870f09aa41ec24d4f6989aa3dba72dc01f00322d0457781bd1dad394e3808110987712b424c4ab1804627c2546c3310335279600c86b4936b0b4c4f249939e1a07ec7298fc6929300540fb8e5a91f7133424d41cb937a072a399c0b90e6602f2398c48b0c551bf614580e48093008436981f712920122224c005119a125a0f0c6630b5e00bc0f181e10ca6064c1a3827f04bd040e099801302050f8e2578496839713c44ef4105837a168c0df8d8f020a141437e849d11f6264c6d88023136a18dc0e5843d08f611e423e85ff032a36e46db84491b6a383420383e283972a340df81bd1b1e264c6d8802311f6164c2c286fd093a072c5a5800b0b460fec4d58415080231046dc8f0b045a1cc2546c1bd136a) (q (ReplayFast.packedGroup 6 0x87402e406f810e2b440dd81b9014a03e4578801900222b243eb8fc9163e2c5403784b5026a2bdc0d581090d1504d658a81b9010e06ec3eb8b1f15a200942ea82af163501be00c801115923f2458a81b9010e06ec3eb8b1f037a2b440da813500de042c0d5802500ae08bc1d18009017602e421e8aa6845f021c01290311d222a7a0d5cb1f0b1206ec0da859b06d20d5c0dc8af704c2117c2238793128101be00c801115923f242c7836506ae0af40dd81b713c201bc4b6413595a206ec0da81b70372043c4c1806f048d03e607c8f47010d03e6052813501f20546257808681f32b442c78365036a06dc1ab8ae300262b0c7e48aed15e60af415789ad01f228c209acad10b2e06ec0da81b70b360064008813502a20f6c7e48b1b03562c520a8c087037606e43eb8ac8826b163c1b28357057a3f2456440a5814a006c063c01f15c502961b2835f06d20d5c57580191621021e0438a87010e128417d85df014a16a42d280c7094202942d48087026a0d7c1ab800705ea0e741f6803a818f021c09a82fb084602944a9898b16b10296043813505f6108c2508b5902a22bd400e80a5045e0e8c39540a596b22b441f78087094211440a88b0b026a0bec2118af5003a1ae4732818b0b2e06ec0da859b03720f7456e80c712ae24f40528043087a253c7e28a5482a30fbc043813505f6108c250845116b210047f6859107461cac5618ac7003a3f2c0a8472b837606e43e74591810e0bec09a842316b210043958f3687df12840dd81b907de2b2c015805716b2021c09a82fb08461e2c57343ef961e12845ac8ad1026a10047f68b3f0b52021c2288afd05f6108c57380c70bbe06ec0dc81330fea169217dc087026a2d641f7859b0b220bea250c087026a2d641f7859b0b22128417dc2fb087503f60998f350df203f23c5c01d13151286250878b010e04d4211895316b210040dd81b91362001c4c2478b810e12842ef859706ca166c1b483d50b4e3b6c331878a9363021c4c0c5df1db5254e09a8b5907de008c00e801715d2092456144a1810e04d42118b590e5604d45ac84011e6e2d6409a840116863d0c24e859b0b2e0f4c25080870947146c24c44a1837606e40028056845f2d648158134810f021c24e859b0b2204d421885dd16b20fbc348863909461802043c08716b2287c5c18134810f16442cd813508662d640438597037606e4001805707de2b5c21885dd149e0f4c02a8fe906ca0da4841822083570abc4d6806f12a5054656886bb0e22054209acb59026a25943958099837606dc04c413592ca04d20c7cf451f1904d609a80b5167a3a0c5b18b6f0d861da4706849d1f1905460c5815114d22bfa0c6c6470c7104d658680b51d0602d456880010db641743c281b5035606dc0dc8ac116c62c645b7840902d61df44e689b100f6260424f84a107ce09c4117818f031a11ac09a4b0d837606dc04c8af0960b019c81a4aff83163db2570c49d1c4927de0f889f6950f03bc5434985930a015a56bc00b13e90c9605a832515a7017c4fa4ad18b1e2cba54fc58906ca06ec0da859b06d20d5c0dc82270fae2d2a54ecf7b00f52a1e0da81b70a3a01a40af4a5586ca06ec1b481b90f9e089a527c1bb1d2d292e0dd81b9079e015a4fbc24b1c61275680e8044934f135424d495995fe007c57b4163837606d40db816312b2269c543807113a9269e04e80a1149d25c601086c292d3008c0e44087837606dc4fa8087012525961af83570a3600ec17a89650ced026605a809892cb0d7c1ab806905e925864b08ac892c7389c1f2496180222b8a4a8c01503ee385a3c5ce8d0bb119ee33d85a48bab06ec0dc805500ae07c41d1873c8b1f163c0da81b901da1e2c2ea895115ad1756076858f036a06e42ea8eed095e2b4c4a8c4d5004e049a2eac0ed0b1e06d40dc84d5024e126c01680270a0a2b1c50f8fd51d6e2b6a2ccc4b50fb9163e01c859901da06d40dc84d51dda049c016849d07c6126c2828fd50b1e2de458e8b0500263ada2c7c039143e0ea42c745998f1603b40da81b909aa3f541f1812709362e045ba802d0a0a287c80d43f3895e3bb20b6c01300322b0a0b1c1bb036a058c0b683f300ee2544051896087e706ec0da81b7128e028c4a2416d836a06dc03a809f00e6269a0b1c16300e63be20b1c1bb036e258c03b894a816b02d40b685af07e63f240de8589037606dc1af859b06d20d5c22b896904be292c00180050b3208247c98e75048a18a404985d5207219240b184968b3325942cb83f302da3f242cd80b507b6162422b8969037606dc5848ac716162c1c2cc8ebf075a08ec731897113ee01cc5704a4b87e605b47e485af016a16242cd845712d20da41ab825f1eba3e742cc896586d20d5c2c4859b016a115c4b4825f07e605b47e48ad116be25945b445998b360da4315859707b6162422b8b09158e2c2c5868b07075a16624b4c16d0b5e0fcc0dd81b506be0da40178969017502d60b685af07e606f41af836906ae00dc05a82f51f3a3b8412240b5807605b4268857b0eaa00dc2d783f30b12166c22e8a4b1eba02d47b44a4b8b12166c0b684d10af6117421e850516c60fac3bf87b3006e16bc1f981bb036a3e7452a80090172092c5b78e8b16d128b65258a9d021628b2525c10d0212292a52ac02f037a0d7c1b485b11c1e3e6a4c8cadb0266) (ReplayFast.packedGroup 6 0x10c47b4a49903e00f43ff41258ff6001c02a8887103621fc006800b024a217405d8109013e2e7a517c2f50cf2051c232888c944311fc23d8a1f8ff6286e01f8882941b221444787fb0016168c04a88790c0601d42f48b9a93eb0a745f549e1837e06f45e78bc303f22f124efc1fd1a712756247863e939b23dc244880a9373010441349b599ca07ec67749b183f22fa24c1c1bd130526b660283a7180d26ae0fc8bf1074e2fca4d0c1f9176926765f38a5d17c9260e4c18be2932300f40218806931715ac33e4983837e260a4c2c3ad075e37ba4c1cbef03f2302a4b6c96d11ca0424436496d8216043443149659a9a35541d78bca92c3212442883891099256e07b80f3109d256640d81d7103d1b3e0cc86cf0d35255e2ad855f1259254e0de82a6898713c42618f8d034924ee254849688e311c429880c90d1a3abc374490781f603dc40b44178016168c20b83fb08fe024a46ac1bd05ba2352466c5a10902120c2e948c9911e22442da888290df001c02b81bd106a209c40d85bb17d601043fa47db85023a323ebc1bd140e090418e863a8f9f24641c488fe8f4b24ec0d3474f801606f4121830f0e9d16762f1822d0816214a288c5450b390ff628883fc8f17008c706474f81260a0c120473980ee3152395c4e905a21e92382c1bd061e08fa2fcc5fb048504ee07b813a82ff0b2c0bf459d8a7e18fa2cdc31d037a17e414282408a9706fc13c825a8a770034710853a8a7b31342038c508a7714ec2ce853d0a1e152a29ec59d0a7a428229dc53b0b351ab6427837110951a2e61a822d1afd19de0298e8c8ce3241c07a88288bab01c4039889e8a17168c0de82430bfe0a1411f44658aa2119428545c7801606f40498adf012d167629b859b801a30ea2cbcdeb081237822c8c1bd0af9163e19d8e948b130b3c2db865e841f16c42bd904f0ac6058a0b8c5630a6e129c1af816302e23c9a037c127025e13f4037420b8416083c0a845498a920c7c0c1454188f212ce1e38380807712bc01d407f805606f4124821d023201fc250c3c50056016201dc03b092d116647a85a4807700ec466435980760d6222ac03b0e71114601d8fe0889300ec2a041cb8076072a211c03b214d0fd601d89de87e300ec22443ef807623221f2c03b13690f7601d909e872700ec5a3438f807641a21b6c03b14350da601d8ff886cb00ec7e0435f807611521abc03b14190c9601d89b885f700ec4d54235807608d2178c03b096508de01d8236846700ec11942618076404a123c03b1fa108be01d8fcc83df00ec43741bb8076256a0dcc03b16f506de01d8b76836b00ec17841ab80762daa0bec03b149105c601d87da82db00ec74f4163807616720a8c03b06d904d61d38e5681d302340744117839e07441c083830bf6040631a85da813300ec2d6853709a2413c84b83a080df0b5c0a24065807603b41dd84d307360e7c1c983830e4a388423c84a7212d00ee01d810100d22d8c01d810100ca2c0c03786c30f0a026420080f8820319dc01d40f9888a0f9a078c13313a902d62688f6e814b260c4f040878bc2171c7ea404588860f9a01dc9650b1e0d941ab8045057a021c1af82f5007605441c2838308020e8c05285ad09a2196424b86751ea102961af835705ea00ec282806f0d861dd43c280a5096a0e3c1f48b80814b163c1b28357057a16240dd81b50b360da412d8457017e05c458140999c3e021a022c087037e16bc2d281bb036e0d7c1b4835705ea00ec0228ee30bbe0fc41fa8245160a097c5788163160501161af835705ea00ec28285af0b1e01bc568858906ca06d42cd81b9016a0294078809913ea0c9402f8401000607bc080845d03e21b0c35a87850daa0fa45848adb13221e4c02240f1810e16bc0df835f06ae0bd401d85a50bba166c07840a5810e06fc2d785a50bba02d41af835705ea00ec2cd80a50012124c4fa90470709029604381bf0b3616bc2d285dd06be0d5c17a803b014a03c68238e1e814b00a40dc808703761f5c02b80b501320c94569837d03de125c15484b5014a2c1c1c58b08814b01bc5688f9f167901be0438ad1037606dc0dc806f1dc6026420080a501f206ac15480f102da1f5c014805706fa08bc004806100be04d44ac817d0316125c28284b520660f947358116845f01bc04381b703763b8c04c842d014a1ab20b8d0330b12166c22e8ad103721d3c22c810f02e106ae07c806f010e06dc0dd8ee301e200a42d7832503dd05c608589a082db029404381b7037601bc7718b45003e2c8209ac0a502e22ce207cc0a500de021c0db81bb1dc6026421686ad000603c4052808706ca06ec1b481b900aa292c11040f1814a03c4566801f159103c6052836506be0da41ab801500262c4a052c06f010e06dc0dd8ee3013210040dc80b513ea000c02f80a515ee2c240098ac70fae015c58380c787462ada052c06f010e06dc0dd8ee3016a27d402f800900060294043836906ae097c06385af1cfe07bc0be8671095e0f8c3248638818f0d941af836906ae1c12052c08700de06ec0db8ee3016a27d4744805f0006073c5688589036a166c1b483570372075412c845d145e02948198a21133a275c0c580f1161d0296043836506d216b42688e5b073d01be03780a5018e006400d8b10818f02940638ae8814b02940b68960814b021c0dd81b9079e))) (q (q (ReplayFast.packedGroup 6 0x4c450f812494f719940b14a7985120882394c6310e51104623386a10aba1042274ca1d133a0ebc1d48dac827713a409d4a1d97ca36ac0fd8d9093432f044d08bb28e132e345cc8b9503f20e9c5c78709172d265e2ab855914f51e1e27384ed132d104629584e70f2e1e1c20849f7874e2f224bbc60f12ed27ce0fb81f9180127561298c788e8303d458747018ab229e237fc3fb0a2e2a1a370c1ab0a2e3bba369c48302c50e6e2268031076a0e6a320c5dd0d221acc33f86410c711af6209816283df17840f744db97fa0dbc5f08105037e300411183d703f20e9c44141718bba41fa03ece9909b616b4776872502e201f2339c067064915f60499057012915ee33989d48a8315f41f243c388023a0a0ddc009012227cc04b411188f6122405d40ff8706065424182f081530e9c57b89ba810f112c1fd4083873e0e742a089c480fb00d48028ff700f703b40dd404b80f22d7403e83c3077e01ec0258081836e125203ec07916ba01ec040404b893a012c5ab8b170042020a025c07b00f22d7402585ad1f55012e0258b2d00f603b41f1404b959e06c40d6804b0dfe04445a381ad159e06c402586ff02220aa4370810700f601e45ae8755076e02a2025cb17002601e45ae86d30de6012c03e407b80f213445ae407981fe2d5c3a0807900f61af4580407b943a2b3c07f8b570af60e9c5b383a300f62bbc84281f1043a2d043608b171f462d3a03cca1d159e01e407f8b570af60e9c5b389dd16920e8c0438b6100f62bbc21e8443160238d44fb90848af71ad4705838d010e11045b0408781fe2d5c3a08701165a021c25a857a951f397c0894087943a2b3c03c8701165a03fc5ab8741036206b4043843d0d761db472f83a702222d9c4ee8b46943b03fc5ab8741036206cc1d480468e0301ec57780ed092115ee0d881ad0e0101ee50e849d01fe2d5c00e81af036615ec5b08001081201ea50ec0ff16ae00740418b168d7b06cc0d68b148af706bc0d980010db63fac3db40ff81fe2bbc2bd8019162d15ee25780ff15de0e1420081af03662a7203dc6db00f503fe07f84af07060e142158e4b07460f241e6840116c2058c3548b01004a017c0678e63087a02ec2b685670929020e041800081ff2b3c25780ff1dda2cb207fc1b1035a0e0c1d180ff15de392c1c28b6108021af425a8495162e141450e40ff836206cc0088047a03a011a05bc0190d7502ce0168e0e815306c40d981ad0af62a3c7c7843d049602cc0548b01016e408c49e407d80fa03fa025c1b103660e8c1dc804b16ce07c40fd81fd16922a9c5a040b388fe02ca5a5c5a7203d2d1e5a782af16911c0635a870102252d1636986fe8e83008458b42018b7613ac536874104012d0e25f8162967f07b40e881eb03c6073a12bc02f04ad2cf62d78f9c96733ed424d476f888e1dba597c441080e398a595c05f1e712c8600b8021176d2c7e58f8021003a005c5c54b1f963e2eec0088c28963f00640098b94963b102c7144b1b8b263a1258cc7730f063d3258acb2b0d692ae60338ab8962716b4588c4d1093623be24b87498742413c2b18537200a058a176c2f9051e23bc3a482ec961f0b14086813687cb0c341f24b0b8ac611e40b14abf97ae35e41d68d7c85431a3c07d82a0938b15a422847f3837a39e2248c063064907764e2849d1c7612bc24884ad0952341c6f080210fe636e455f8de703ba2b5465641dd9bb2341c5858ded004203bc002800903ba10f475d83a31e65077635f82af020e077412580c313322c362d39010961700845c44abf804200142d683a1087a0d7c55f8cac8fe7341c2578de10042124424e8b0b1bce1fcc3aa4b0b9a0e12bc6f080210d6a341c2578de10042003424e8e0b0b5e1b246f584411e26296475d8ded18062c261d186b6938b03b46a2435987463f620f2c40f1fb502ce05989c483c7078c0f28358951f16c454742b385660adc11b4b0789020f6a582c667056a195a581cb03074e3d7a581cbdb1b112bfe02d805509120f4a57ec5051c492bde25a8f7506f12b8624b850515c12bd61d481f71d992bce20386a895e311042038f9895db103c1168fb095d70ebc0fe8ecc95d307e44b44ae789a213546a94ae38742413c0b649998692266256fc11b03512b7614482d502a12b6e1228f9d047d0ff62f083fc8f873abc3f8477788ea1dda2c4c0b10ef507fe2db81ff0b11154e77380410b721f0a197c553065e1a6c792865e82f314d4185817895af00fc16284ed0271097e1a8835d04bd2b4e2b1845c95a312ac1c24acd99c234946b18d891b021c9c6b74acb88ea13b401f82c901e62e1a2e7c2890b9e3f92326c5b51d821932536c2cb0cbd25362b381a68d171a2c6ae4777813a09ac06542e382120b1409c414385c6140c0a143b1929a1ddc1d84a15867606a2508c11b133315cc0d249958902058a074c48501d1261e4c38a111332043c4ca4a118212042c5364987942a261c0868a109593366c6f3822d189d2b1e6f2861b1bcd04ee164813a81ef03dc23a82c90d5d2b0e2f083f695830c3419c8150954f00dc2d881eb151e07440e78359867e0d6254fc4a702c507be20e81ee87e312bc1f84a8789fe11ec0b14a6983ae22ba4dcc99113721fd2137c27504de229a52ec8b9122e182c48e4a5591c6075c45c495992b2208a527c00700aa122402d4a4b9056) (ReplayFast.packedGroup 6 0xdf4480892b10ea246c2708389097a3bc227fc83b10a20f044b088491de2138425e415b82b61bda1e0c57507810df615085a1000e14ec2d1867d0ca2003432c86670cfe0cdc3a281270a060dfc58583a102d214d4163837d078315dc2ac855d078223e21bec5a10ca2168c33f867d0cb20cdc003800d0cce1d14093850306fe14ec58583a102d20b1c29a81af05421a84083837d1de21f0c3f5437d90da21ac2088866858f14ec58584810356146428b82f521020d7418682c709fe0df431f42c7890214ec00381bf0016168c2e5860104b6411c21880c306fa3d5450542a18b42001c29d85a30cfa194400686590cce19fc19b8745024e140c1bf8b0b0742041c4968877127224742ad81ad0d4614b417a908106ba0bdc1868311115a237442d85350822240c2408677112a0b1c0e18533054224941be8b0d09fd14ce2f185e7126a172c7b3441189c20e2423384108a5b1a8c29d8b0b123a14640ad81ab02c6216c48184630a6a13841c484119eae1d5a1bfc5a10cb2194433385a30cfe0cdc3a281070cfa0c84208835d05ea051c0ad853306fe14b4456885b108e24e2299c869122614b64ab83350d9d149e2f485eb1265142e0df81bd111e23f44538a9d11ad10462d086590b4619fc19b81bf04b61944333867d06421814003800d0e8a049c28181bd036e198c11086271c8e0f9423d847f00b10f9652e8fa50c1e183449a43c1922a21ac48e84e112f90dfe42f8875108e20ea190d081061e056c28582350e9d0bce298853310b10b9e40885b510250b7e35386a5126104a60de81bf09d204a40fe81f71b8904a60df81bd017e3042052c6910782177431c82df0a4e0c54179828502a20b9c19e8171014a158c23e81290b4a14ec53d41298b864112052c2f30782149c14286910c720b7c18a815105ce0f9419d8129014a416c39841298a4e1a4431c82f3050a172c7f240a58d2217741e08527062a18e416f82f3050a05440aa80a508220b9c19e8171064217ec2f1862b0b1a118c73f8ea90e820dfc323896513d61f944c38129128a14b4617867b0eb21a6c30787008eb32a0454289970eb119ee53389c300e6257a1bfc5a506fe2b6a208c3c10a4e0c54348863905be0bcc142815105ce0cf40b885fb0bc6170c2e6867b15b61d041bfc885110e2224441889500da1042173c5dd0d2241b20aac347067219fa052c6910c720f0416f8527062a254c05240bf93562672052c1f10a4e0bcc2fd837f07820c54348863905be0a140a8893f0bba16942e1862b0b1a1a7c2d686470cfe05c4173850512ca27ac3f2805d02522c7c5a480a5199a02fc0f8805d021a055451687ed16062f623f6c04314590bce348905b05e51f960968e47004e016230ec567067605740d3427584ea18723cec6830aca19fa3c9c479161605b40b84741835a06cc4a74641973205ac5ee439993722782179c6910bba17fc1e08527062a18e416f8e7f0cca1e4c32081510d3e19fc0b882e705e60f94560833b0a0a14e4585879d1d521f940d5836d02c63bb41cc838315b61214323812d00ba029405f8b1f199a04340aa8a2d1606337a296c7eb0fda3abc383852d14fe27644cd874114dd251653e8a6b0c1e29da3f2c3c10d2218e4293831505be19040a8869f0a2a05c205fc0bf025225940528c688f27105420f81630a2e2d62052c0bf014a31e40868793129603d44a28946814b02fc05287e512ee274c0b58c1c8fcb1f944d28a93131d1f963f280f51579252e086879301ea26cc4a5809d13ad251e4d4809f128d25de08680f50f25251608687930146028407a894492eb26844fd89b48c831a4431c85dd12ea19fc3208aa690832154420860d10991d6626f875892eb3e344ba4689831212d44b6810f104514b629686888eb31a8c296875892eb149c1aa908092d70a143154965862a08ec15347598eb23abc3444941836613844b2474189be1d0249fc5dd0d220a140da906d02a124f629c856102c513fe27f83d28f271e4c49e8a53013a2a5249ec09f0142288a3c9c97512ee25aa086c793128224f4051893e814b02944bd810f021a25e24ecca01141e183c4ec4aeb802e2baa3f4c69d14f51f9607a87e48a4f3a0c2ee86910c02120c31c83c105be149c29c8b5f02c614642b2867f061a1fa47ce82a696bf1a4433286388a4f0b7c2ee817120920cf418681510b22149a5acc69d02e11fa62e1862b06aa0bd20b9ca1d182207e45f8413782e613bc3f481368bdb416c2f68194873316b41cc4b57879a0e0c27e80569693178428d83f6968f3b2c7aa83cf049241dc10e808d00ba2d0616e8224965b12bc215838307920f340b18b17899a020258ac3a9161f11043b64b018042332a557caaf1e76364257bc02500be033c3994aef874e3cc24c9c2af1325077e13d833f03bd2aee170813c81fb004c07e4117843a0f3c08b4a318d221a4c21b43b980262932041c3b90105289e3e285e10a3610041ff843d1f31281605d8a27017927fe004803a93f707dc0fe8cf8897b1fb43c784bc81d704a409580eb034d259623a87588fcb042c0868a308d1f0e244b242298452088209dc13b0fca1a3a297ca0513f614b429789fe93f728144fd85351575281629585310a6628122fbc5450bee10c2553c643092d2a760e184e8950f18c424b4a1f837e06f44c889a0826303cc07a88d0824b)) (q (ReplayFast.packedGroup 6 0x65e29886a70bca148a0a1c2ef0696050c43588b9122e1a9c136819705f2202a0cbc8e311720cac0d68007037a031414389cd1d1e05442708039009a0bdc41582e3058a40b20a1c2ef0696118c00381bd0b42050c0928489050e3a3c1148039009a16cc0cb80a3116222d440f84e107661c34171419790c218344384125824a218405087f8828706fc00585a318fe31dc1c4844113aa320445a848107f50496051809f0ffd0436097810b026e037c2d08007209e0a8432280530d3e075c086812d149d04362d08143021a1224242847f0bae0e0412788830d1e221a086c007037e002c2d18125022211ec240825d07f60bac0868197007a2924405860d1021065e0df8196821b06fc4ac810d18ed0bae0df825d049b223c443860d10f504962d085d70732206c3fd8883024a00fc23c8bcf17960e044fb41d7837e002c2d1847d0906122c24382ef07f604240a1810f024a26e40cbcbc517962f342208a54824b049440d410f8cce06fc0de82ea8213122c3338007037e06f41638eeb14f1014e150810b0c8a1a7c333812f0b42001c09b904f01be06fc0de8197028600e4084824d03ae014c026810f05d7173453c410f821e218443387f910e21384175860d10d50bae353826b0366118c0068007037e002c2d1847904c621a4825866d0cf221d437e85310bca0bfc34687e10fc61b2c36680cb0972116a087c4630016168c0d6855b021e22c447388df10061a9c27087770d961e5c30688e308f2098c470904b0a6219b447441d7800e12ec16381d7021e22c4473837d00b211fc175437d88f60bae30688e283af218c43081d702090b1e003848b090e0162085c12f0b42001c09b904f01be0a840df83c106fa1a7c32b825d0e8a0b5416b82cb05d6293c27f810b10ba0b1c23e848b090e21ac4dc87f910ce0e240508baa89ff293c16581bf10360b1c23e84830916121c4158381137221bc4138389135630521bec12f026e0df415044bb90fe043c42e43c1825e04dc15083c106fb0d2c1a3837c878306fc12e812f026e0a842d0869f0cae1d1416a82d70596293c127887b13aa04121bec1bf0b42096c32e86568697001c00580b908fe030a097c00d025e126a1a1c075064f0104384419989c6138447f4149923624cc30688c2825f0a8433c866d001a001c097812705ae1914083813701be3dbc7ea8eed02920664193883b10b206b42ad88570d4a164c2c28463000e06fc0de84bb0f1a1f247508757108614c482a8591109606ac24288cd1f710c9e0de85a12149066629d800b09c6138442b88ff091212042be81808293041c2d08007209e118c1a1834b0ab6052419381990e3a1c7c757878f0976138c3f88936869706bc231887310ea1a94271853520be155c435847908fa11ec23f826310d221c443387f9013617942da80731dbd0d0e0d7886511e223cc2ad86a509c614d482f43318b4611e423e85fe85f3027463c425984fa0962177c007037e002c12d825d04fa02ea09bc2a10a761fa409b4293800e06fc0de9028826f04dc28c424f837e278417c8292832f1a244b68818826f037c150853b001a001c0cb8363057e199c16a82d305ae049c34e81630b4204dc12785d8826f001c3158137058e093c02d42c785de0b1a17cc1f713bd0bbe4f9810485d72184085881e858f06f414982eb021621cc163887085d706f441a8833058f16dc6cf4293837e06f44f08d2903f634c209bc1bd10ba206c0858d2b103621f444881371192093e27c863c826f352c14e8136832f0a841a1853b001a001c0df82bd024e1a74322816309fa0b1a06fc2a10a76037c34e819706fa058a0cbc2a1001a001c06f812f0686049c16b86451252065c12782eb05960a4c74642eb820a06fc0de8223111627cc5f081fb1b3d0b2e2d085d9090e3902155c1bf037a0aac0fd81fd19190aae0df81bd192a07dc64f429386ba22f44368007037e002c2d181bd15ba0a1c1408223124e203405c88a5119a02744848603012a17a403a8c20849f118c1548007037e002c125825d03be096c13e827f0136044405d888b04ca203449388f9087a0b3c37884eb008225cc0ff424d800e002c12741978542003400380df025e0d0c09382d7021222f43228929020e21b40de85a1052623b40cb8147029221442a490a4832f041419881bd032e234c153831705ee0c6442882ef12560d2c3f8419786621a940d682cb05f20bbc3a587470e461d441268196852706f433781618a8218ea084c1bf0a66096a06fc86d054214ec2d083c111da058434e869f0e8a239432b84ff021220bc281814302c60a4c06f8104849f035c05c40df90da0c9c0d6800700160aac12780df0a6602e445e82531945093e5a981bf0ee2096c17b88bd05d6093c791453381be001c0df800b04ba09ec088805889ff34ec1e088ed02c20a8434f874505262392134c1bd062e0a9a0b0c5a10cce058454588d282c313fc417866712521a941b1835310da0f044768327037e0be429682d51116096c45e826902c216cc2db85bb124e3f9447c452d8cce14662d0865689ff199c2d084bd85ae195a1e0c2a106ff19e4855437d801a001c09384fd0a060b1e46a863c8543168432887290541023e2fe808f04850a862d086510cce196429d800d000e168c33f867d066e1d1408381270a060dfc58583a10542056c16383c109fe) (ReplayFast.packedGroup 6 0x42e07080530692001c00580910126152c23c8e3306fd038602686450212014c0b0866d0c76168c242847f0bfe1684003904f09120e042e982df0692118c0df81bd05a6171c3a281430486041c08d84db052606bc29a822305ee0384085846512ea05ac184870904da010c414446591f223fc47b84e31cd1042e1c085a1000e413c231810b160604a2070c19f0b2203820b0c04d0c8a168c0de846502c21a0a232c00d00a60d24005866f02ca26647fa83c101b21a540a84411921624bc2f48c5486871044038834288231fdc03a884a8663200c147880485e706cc232408f837a023a097c80b036604ba026c04d038b19b48554181875207dc6e4404d80a60d2402681491fea071429d82f301a60602179c53b00160bcc04a818085e714ec00381bf001611e4175c0bd03af096c1ae8182838b014c0a4853b1e2d05262d1815905d5051670183a9183101362d086570cce04240298349001a002c0de804d03ae05240a2854b048601b4049848908fe034c420877b035e041c198892b1266244448d89010d4e0bcc208414580a604242d08657009a05240eb81f10016025c0a2847b08fe175c0e283270baa0d0e2468808864f001c0f880590b42175c1c085a3037a0c241368eff064e2022136c52704d90c260df81bd189230fc0fb8b9a838b001c0f880590702002c04b85a3037a1fdc41f884b068621220a2c0530212168432b804d0292002c04b81d7000e413c2d181bd07f605141d184890a4607143fb883f109a216456480750612314422184ba838b168c00583fb0a46025c0de848d0a06168c00583fb0a46123404b81bd09fe2b2462885eb187e11040e2876c89ff168c00583fb0a46025c05087fc891b175403b87fc828b014c08485a10cae01340a4848d028a035c1bfcf6f1fe9051600680530b42195c3338593069216140a28f6f0f210cc61a485930b0a0d9c0a38ff50f22035c0a2414983ae07c433385a1000e413c2c98463001611e4240848500b205241378091032e136c0a186a30a6a1fc43f08eaf0d960cc403880cd028a26e2198c8a509fe22820a4c349000e002c0de854b048602f4420806d1fea051c1b3814883af07c43338349000e164c2c2800b0b460cc42ff8601090212142a5805903ad01361bf804c82f31684003904f08c606f412184db032e06bc0a186a30a6a05e445288a1113a10462ab841082f306f4564807102f231420a1c1bd0486050c48d417980e205e438b87190d961f8c064875d0886179c48b404d8b42195c0848053000e413c29d800b0b461a0c026848908f6120437f85ff01260bb629182ed0143168c2ff81bd0486028441f884d159201d407540a18b4617fc0de82430baa0284281c8ab0a42246a050c5a30bfe06f412181bf0a06026c12e8ff5028e211c45080a1112d148e2d185ff037a002c04982431012241442588530baa148656480eb88823142026c5a30d0604242d08007209e014c00581bd009a11e423f83310126090c075809b0a32202448689111096214c2f385d518a914660de800b0126090c1768519107e272c42c8075097514660de82430baa140c455852718a9140e0de82430baa0c2c25d88a70bca315225dc2710a4e11c2176c1bd0486204440a87f70ffa179439c41378ffa00fc40e40eb9fea1484131404d8b42195c333810900a60d242c280070b4604dc24285ff05da1dec0758107009a223c4458885110e220c41e86a70aae0bcc0d78410809b06fc0de8287009a087a176c5a1000e413c0de80d901ae034c746824305ed04de2d08007209e014c1a481090976002c05e8ff5028e014c00385a1209e0d2408484bb0cae199c0df81bd05da016409b8663044104de00380590b42413c00585a304ca0a042c88601012204dc0d9812f02861a8c26d83670a6a1fc40388eaf114a13fe44e85571281136e0de883f12c22b2225dc1bf0b46096c12e854b04f62cac30082f685db168432b866700a60d2400385930b0a002c0ebc0bd0ef605140754143837a24ac45581431201042602983490b42001c2c98585001611f4245827f017a1dec0eb83c105da195c075810902890bb6005848b08fa001c1a4827f017a16143228adf05d90f062d08b048733168c2d0889d08b22124423890083af002c245847d000e02f424184870702168c1fd85a1209e284c14286210512188c0cb82c705ee0df444e845911ee075c45a437d837a010426d812885f316ec60042f7837a222c43c88870286220a176c0070916121c02b84830b46054474682cb0c4e1a5c30283150c7509fe0df827f04b50ad61a48007037e002c1b182b504b602f43bd42e3800e06fc0de82e285d7055c34142e385c20a8602b822284db229c2f288aa83af01d4050853d1841065e0de880d0ffa202c403814387122b2209bc5a30c0220344018811102a202c40288070ffa20041c485e7051e37da097c8e3122e23ac46786a7021b0c8c176410b91f2066447b88f5109222742ab896e81bf0ab482c40538216199c09785a1000e04dc82780df054206fc34f864500a6075c0868143032e08a613d825a832f11fc23d847908c6002c2d1834b04c6412c33686790bfe065c438886910ea17946a24197845209b40cb82f91165065e2ad81ad18f2027445a88b71186138417f819684db0be445f42298ab606b44048807102a201427082ff1022))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc33e833b06260bd40d0832c811f168433384bd011d04ae4dc87fb1436206a085c8d91042236c468872b1085023e333808f0a5a0b4c3ea408f86c600f4314808f06b60d4c029800d02160b5409582cb1eee05bc3c8412b8cce0b6c31e800d000e0b54095835b007a014c29d81bf037a16842b9877b02c613e40c385d306d6088a085c6670b422a2c3338e41011e06f41ad83630482001c31d863d038a042c02d81d7019609bc33382bf03be08040e1865f124e23f448b88330fa2010c23387790765080627184eb11f1077e2d08007074224a447f88350f9e010c60a41c383be23dc46788a11496070c10041df857e197c3e8877906c60d4c0df84690c1a096c45a88bd103e010c1d941d7910e075c447410b807a014c29d84f902c615cc08541d786c60d4c0df860d04b621ea0e2c6670c7a00f4029853b0ae212a40b1419f906620742f38836830b0dfc442408f86b60d4c029808f1eee05bc1e081a482df168c2b385730d09046e33382bf109e248c490853502dd0426483895b1059023e29682d30cce168432880a10c7501365c78f3f171900f6026847d091600f4029819f0b4619fc19d81d6809b00f4029804d027211fc1f2404d80a600f40268667037e002c2d181bd0b4204242d9865906821d1408d8185011e067c33f867d03ae056c190847b01260bac14983270446071440d419f8e520132085c2cb0a91023e029803d009a199c08485b3030a168432c83410e8a046c003904f037e002c0de847909020a4c11181d70c6618c434a838302a2067c13c808f017a21040858131104e1fd440d8041017d067e1c181bf0b6606f4111800b0a160a3412e819f0a8e152417b84db12ea16e4098882683af001c0df800b0b4619fc33e815d0c3a3ddc05e835d04b506162d1818505cd0426029803d0b46077c0848185a0e2168c2fe867f0cfa0cec0ae90808213077c23c803d001604240c28091032e152c1f24197837a0d447cb418588f200f42c280530a76001c00582cb030a02f40d3835103050616029803d059614ec0df834503ad04260ef848108f2014c01e85a1000e413c0de8243032e04240c284db00e20bb645688a70c122282084c2ed02120f92176c1bd0486001c0df85a10bae016417b8c3d173207dc62341df807a16840ef865885d70d0c246889e830b14ec2d182cb030a1a54188867e83bf00f4029853b001606f40ef82e70486024c18d82cb03050b9e2d19040859b110c3b642cb8b4605640ab868483bf0134333805306821d1401e800d000e06fc00585a303be0b2c05e819f04b60d747388a870cfd0b2e0ef803d056b06fc150c25d07c9077e02983410b42001c827858503be098c34c81a683bf014c026866706821d1408d803d08962c34003847b00ae168c301800b012a06fc0de8223045226e40ef8beb1732167460c4229800e11ec23f8059056a206a026c03d0099066630588b4827306fc1a28f2c821306fc1a282288197032c49885b911fd032e2db85bb11f901362d08650807b001c029853b037e002c1a48109009a191401e8f6f13323fd45088107078204e4065843d03320baa0ffc1bf037a26e40ef844117e630540fc8be683bf06fc0de8c1713622fd20ccc53b01a6061418b831f0c7504e60df81bd0b42077c09c8489050e3b4209cc007037e002c0de85a1017a11ec2e982a0819707fc04d800708c6002c7208a4f02f204e405e80cb11221fec4478a2104ee2df209cc53b037e075a065c09b0b42001c8278463037e002c0de80bd08f211ec1c089910196201c274809b08c6001c0df800b017a11ec4c880cb100e0b9c4f98bf681970b3413980cb16fa1bac4948707033204e20ffc007037e06f42d0882f106a20cc41584e308f611fc2e980570fea088c13b881b10de26e416789f303fd0ad623c81c5944228320bcce41018a11fc4e68919110e058602182f8828722443fd881b110a223427782f2821706fc12e81bd12ea0932070c60d110d00f6026864502121684003904f00a6002c2d180e1021600f446682cb0ba60f4416a81df08f61f6c05e86031fea0bb4050c00d0016028201ec10b01c204240298349001a001c00585a3037a058401e854b048610942ff83810cda19bc23d8165017a3fd201ec16102160384026810900a60d242d08007209e118c0df81bd007a11e42408413084a0ad426d81970e8a046c02b822305ee09bc4dc81791fea026c06586e91d5e07143f8814282f30134029834901c20ad43a2810702160424006800b028e05e4050c66d0cde059201ec6450692118c0068007037e002c2d183810c0611ec1e482b50e8a00f412d80bd1fea06d40b2866d05d900f608d8107037e06f4111838504ca0a3412e809b014219b431b8411121e20244428829007a2df2208c1bf037a088c2d18603091a31541bf8975082212ee41f889901e62072208c5a300160fec2088c510bd20f8448b437f911e17a443c40a18b46002c1fd86030a4609b424680a106121fea0b0c0e1009a014c1a485a1000e413c005816108f60f5c15a87450236293c0ef80bd06fd12361a1848d107d11966638cbf08123082176c5a300160fec17641618216038402686450212014c1a4800d000e06fc2d181bd1ede3f5424d89991fea284433686790782026c02b82230c76413430084350a32243c442884b11ea244416784eb0d8d) (q (ReplayFast.packedGroup 6 0x1cc31985fd0b221f5a039c03d0ada06f403980f30c7213c41b68591140d01ce01e856d0a76168c2c7867f0d063fd4039816307de02f627a863880e706f421484790342281a038c0bd012e001c02b810f00e208ac01e856d0016168c2d080df00e618cc31b81a50bb20e0c2c88f670c5a0bac23e8c2518aa0fec29e8671109501ce01e8073017a163c2d1867f0d06190c70e40bd80e206f405e808f014a3094683822d19cd02f601e856d017a01c411580970b46037c0d286310c8619fc2bd867c817b01cc01e85a3017a123c09b863b0d2a3ddc34284d5133104de01e85a3091e18c4091c6430cf902f6038822b007a15b429d808f0c7a309427a86d305d501c6039803d0ada06f40388243017a0d5414281a70342048c27880a4824714ec0b1847905cd01c60388073000e025c02b889d107e04dc091810f10f222742d08bb701ea228c31a85d9115216ec320412389762eda06fc03d0a76168c34880a51d06180427886d2817b168c0de85a1048602f456d87050d2e19fc01e86430fa901c60398007012e015c0d88053007a15b40df81bd0b42208c41387f5102e01c440e82430bc602f441082c10606037c56d870506b61a5c412821f106e0c8c40d86a30eba09cc7c140df84ca0a0413c8285103625642a98832817b06f418a8591047d01c641387f508ea205c0038057036201c405e810f103626e416180de821f06fc0de82db0b22087a05ec7f5102e01c4138882708ea001c02b81b1104206a44dc881b017a3a341a9835b0cce069c7bb88350136209435280c90d9615fa05ec35d1eee20941478c4a80e7001c04b805700a606fc0de814700e6199c07980bd10461fd440b882105820c0c091822b04e201c40d489b91036043c10f822304f620cc2d9881f0d4e0cac0ba84e5011e18c40cf4123817a01cc0de881d0246090c3488586817b025c03980f3007a001c02b8053017a048c2c38631011e06fc0de86910cc6090c1118a1f10f103ce01e86330c86161a05ec56d0a7613d40b184630cce001c02b81b1017a232c46388431002075c162807101bf2b1406f40bd8cce051c05e80f3109201c440340f38ada14ec27a816304560bac23c848308c606c427680f300e2213442a86430c12216a079c301028e1fdc408880b01e61a9c67e833102ba203c29485510e2605da05ec3010592001c02b81bf037a04e416a81a9008600fc3fd87f7043e03cc13280bc835306f45fc8b8d053a2e2a09cc301059206fc46f8849100e03cc13880bd95ca33f461182ad02e901ce0a38007012e015c02981bf037a168409c81a900e6077c111828906b60b6c2d98adb051a02f447f882711be212440388cb00e203cc67e824f184502f60298097028e04e40d48073000e015c0ef82db037e06f411185b3051216841ad8adb051a02f441a881310ae08a446c8271159502f60298007012e015c0a38139035201cc0ef82bf05b606fc0de82230b660a242d0835b15b60a3416a81b10d4a13ac16882d70fea06cc4108271021a20940ae8831065e20e405080bc85af00fc3fb880101e633f4127810485ab208c4018845118e03cc3d742d1820a2fe427586a503620b443fa881708ea037a168c2af1c9d0a360038057037e226c454889d0976207409b8bb51772093e157866080e7001c02b81b1037a224443f888310361fec41e86a505a200fc23a80df10f201cc12140df837e0c1c1388071019a2e3c06f8b9280e7178c2cd85fb11262214298830b0eba01cc18241a98272001c04b80570b4606f42d081f11372176402681a9045216ec424880700e601c422c85f9113908a60de881310ae01cc038890f0bf222a20d4c007012e015c2d081f10bb226e46004139800e025c02b80530b42174c0d285e3027206fc0038057037a16842e9822310fe220c40d87fb1192223c01f8ea317ee302c3e082af0e162b5a0d2c1bf000e015c0de85a10ba6088c12181a51106206c43c87fb119220f401f8071173106962d085d3000e015c09cc9b901963002026c1bf037a0132091c64300790426321867e812f025c26a803c812f06f404b835d06c60a9c01e856d012e0d540d281230c86161c3188f8c811f04240478842824700f42b6853b09e6058c0058481012e05f41aa81a9034202540d2835d0246061c09c414380ea14f418441398016003428f81648247014c2d086530cde18ea05ec83706ce205a04bc03d0ada14ec0be80070016168c04b80bd03461dec50a851f0d09025e0df834504b5014e01e856d0a76001c0df800b02463f3c1a0865d00a605f427981630912096c05e4053807a1e5409181bf0c9e0b2c1a082bd05ae0b4c003856d05aa14ec130835b0c92051c32e800d001606f42d085d900a6058c192851f1f1a1f542578241051a025c09c847d08fe08a4175824e8273050c245813907c9050e00580970b421764175824f110e2a0c0a1424f837e06f412789b912ea260c5cc8b8f0e4e2e32146c00b090a024421a426f800e1684226839c80a713c431e403d807a14ec0298163001a24ea100c1bd13ea260a0efc1bf037a168474682230512174a0ebc039008600fc43e8801050e3a320e2c59b05cd06ce40b881d00e21fd20d8c1b303621fd20e1c31f02910686003800b050609e405e416f84a60412098c28b0e61023e08481311041014e0478053037e168c2d085670ae6) (ReplayFast.packedGroup 6 0x23f430688f6807f010c01e80070082164c27884f509ee13cc02b803f009a001c005824b017206fc0de822312d602740b78caa807f001c01e804109e613dc02b85830b26114427a84f109ba022c03681bf037a1684038828104461f6c4e885d306a6166c314827f1186178c3ff88b51176207c457803f027501c60038057045606f42d085d9025601c45f58c110046025c2a5833f13cd01c62d085d900e209e4315809d8196232204bc1bd0b421764095800700ae2fac3ff88b51176207c43d827301ee384a038c8b5118216ec43d40418082025c18e859b037a01c41208281032501c634880968083025c18e81bd00820a040574041812e02c42a580970b360274020808b063a010c074800700b20f9401e853b001615ac03881630902060c04940418086001c00580b9007a14ec0be856900b2058c23c80bd01b60aac0b787ff008222d206dc381037e06f460080cb0c62036c4388811121a23f449a891f0abe02fc35084e7070e0ec206dc5b90332240a05ec53b007a15a40b1846302fa010c003800b0172168c336864307ea036c131816f070e22fc3ff88b51182010416784eb0c9902c63488196813b025c18e859b011601b40de87fb013a09e4057c69104810276447847704ee010c42e887b013a0324373871b1f4e19bc3368881111a15540a78a8c812f022c03680430a76001c0df800b037a03640b180970906284c23e8487012602ec18d82410bc6187c12e80af01620d4c17180bd1ffe03a43a08893110a2244441888701c61a8c2758a2e81d306fc0058007017609740de8077055601cc5d081f91745038e42e87fb10f6224c442888104d6027417f84708163025c045800b0a7603640b1848301260c6c05781bd1426090411a869f0116002c50981bd01260c6c12082350b46168433f83370ca502be29d80d902c606f4045800b0906284c12085a3015e00f204bc53b01b2058c0458043007a001c0df800b0162065c071809708f202ec2e880e90c860f92074c479037e06f446680f305020b8c11040e3811603640588197007a002c0de8093063609041b180bd0c8609a431d40bd8b4619f40ad867e8163168c1b685fe8117022c0de82430bfa025c01e80070162038c07489bf0179038e058808b037a090c2fe809701b2010c01e853b000e002c2d1810908f2038c1f6867d0d060cf42a580b9014102c673d80b0821306fc0058043000e02ec12e808b037a090c2fe80970bf603cc05286350161025e01e84f3012d028623c80a081e7001c02c8e41001602e403b80db04990386070888e81c7114421940db819601ca06cc03d0b4615844c540bd837a090c04585fd0a76168c14184850e0a1e740b140b1811606f412185fd007a168c3ea80af821e029204bc03d0a76168c24082471316058a045c1bd0486022c2cd82850e0a168c04b868281433a6c0b14097807a123c052408b837a0b9c1214077824a05bc45c407385562eba038c043001a002c337866d02cd010e01e804300e2147c26a8fb480e3010c038803d0ada14ec03b847f02c613c427a80730142039c2c8863c80e7001c29d803d0ada01c4021807708fe025c0b180730b460b2c0458589069e131c58d40a1800e14ec01e856d00e2010c03b847f012e036c0b184f704c213d42788073001a002c0b290730369014e0298162812f058c27b80a080ef00f403b804309aa1dea03bc5a3007a15b429d868500ee058c03880430676025c24583e481430394071828704c1025e0df825880ef010c01e85a30d0a15b42648a1480e7010c01e856d0b46069c7fa833b0d090136086863c808700f4021804d0ada0d24261405389e202f2026c5a1007a010c27a80530ca5010e03880af016200f42b6853b02c6122c1f28071007a15b429d8163091202bc13780d701a6036426a81bf037a01c401e856d0a76058c244848b0b420d2432185d30446014c4cc8f8d0a3e01cc021813f025e0b92021c1bd06b61c0c0a38489090a00f40508399008627f431d4043891612142d18603037e06f424485a10ba6088c1c08043009a025c41e888500ee21e204bc5a10ba6032c0a28128809b06fc0de8489091616842e98223090a067c136908d02f218344864043837e06f42d085d30446025c0cf8ab50086013204bc1bf037a16842e98223061223246304073801a002c0a881b503860592038c03d012e01c408e8e53007a13dc0038059027d01c601e85a300e201cc097812301e618cc2c78108825f0c5c29d81830c6e0522091c0530b42194c00684990cda18e2086c5a1212a42a2039c071007a048c16580730c8618f2039c03d0016168c038812302b2072c2b6807308920b2c1a48157063e025c029853b0d2218c40c38147063e001c02b81b1037e002c0de85a1026e02542418479119a0b7c1ce822305ca0544132812f03fe043209bc00700ae06c40df81bd0b42166c120827905be174c1328281021a26e44ba80cb04022fdc53488c6821b21fc43e810d1101048e038854900e701c401e85a3029218ec084853b13c501c603980710c7e00f42d1863b021f123c091407180e6002c0388091012601b404b8053007a15b40de859b063a17f40cb824104ca0a0413c810f089211e40d081a701420f92087c5a10bae001c02b81bf037a023c4ba881b10fe223c44187fb0f0e0b1423986ae80e7002c03880910126))) (q (q (ReplayFast.packedGroup 6 0x10402d809b008614ec0b1804d00ea01dc145862880eb06fc047407380a6010402d809b0112010c01e853b037e002c2d185a1090624f40b183f50ad6036402681710bee189403983d9011e01da039cf55079e18c42ec40538082016c04d803d0a7606fc02981630ad60a82029c0410b0a014a020c05b01360104044803f007a14ec00381bf001605f42b4816301be11fc23e8479012a016412e887b112e22dc45f87ff0bd201d4184405b8082022401f803d0a76016c0be856902c6037c2d0847d0bae001c23f8059037e022c12e887b117e22d42dc8072811711e41c085a108fa175c003847f00b214ec225835f011621e444e837d0ff9022e2d085d7000e01640058095037a2b2404b808b111e220c3fd8885141a0eb403a8ede81170e0418485970115025e1c085a10bae001c02c800b012a061404581430bd22042045c3810b46168422c837d1011016e021803d000e002c04580530ad6013415a80c306720bba029c041011200fc021803d0a76001c0df800b0b42058c06f80530902121402c85d7017603a412e887a80a7001c0058053018602ec088826f05de035c069834705da0e042d1800b07f6016c4438917120a17a42cb830880b70e0402d890d0c12244a02dc1bd159216842eb805b06fe17a429e88fd081e04a202dc59701d5014e2d1800b07f614ec00381bf0b42097444b88b9116e22fc2f480bf1e520e741df805300b5022e0208089007e010c29d8007037e002c2d1808b02c6037c24582c7090e120c05d838107f6097402d408b8082010c01e853b000e002c2d185850a9a15842b580d9009a025c1fa81711f2218a443080c3117223141aa826505160cd417a87ff028e11ac0cd87210d9603240368a310115023e19c89a280b7002c04a887b112e22dc0a187fe8083002c125805b007a14ec2d1804102c615842b583f5015e0f9401e856b0ac205c404b80d9001618a41aa8a131d62023a057c1710a76003473784308083002c021824b000e016c061816f011200fc2d0858501be01042418481090a175c02c80e901c1010600585a307f6022c04a80dd0912122c1c0804080b705bc125803f008600f429d800d001605f42b4816301be0d2c23f8479012a0e04192805a811706f46478ca9195a167460e4089807a022412580cb001a002c19280430112092c29d8163069600fc06f803d001602bc0be847f08f202541c0816f00b7016c04580b1113e1194205840f197502c61168cac815f02bc0218089049614ec0b1834b007e00f400580b10746014c24080950116183445089cd00ea2412058c0af00860224125853b02c60d2c01f80df000e16841ce80b1017a02fc2f480b9049601dc051848510d102f6044816f008600fc044853b02c6037c05780b104960d2c05e8485120a17a465640bd807a02bc05e8619032902f600381bf037a088c02b84d51ca502c630688a0815f010c044824b0a76058c1a5803f01be07c401e80070016168405880bd01b6173c23e848b07020e7403b809500b602bc44f84650116167465440af81722414057880a81b7092c1a581f10a76002c43888a7121a036c0be847f07020254057881081b7001c0df81bd0b42245c05180b9073a0ef41df8222817b092c1a580070b4210e42418481090a02f448b40b1801a002c1924089801a002c1928089007a02c4065c5850ad215842b5817120c20f92058c03f0112225c021853b000e16840b180df069602c42448485091611fc45b88bf11720e742f480bf8172111c2228e0081630d2c00385a1016210e424088b9017b01dc1ce80b9994e110465440b18ffe225c0f881bf001606f404a88b7015e0e041e483c7044502be03a81bf037a14f46108c3f1892317c7d680230d7d0226021853b000e06fc00585a3037a097413d808904b60d4c19c81550442013434881630222035c79980ba811f010c01e800d00161584047409781b20c4c026408f8bea0132045c16f183902260df81bd04f6087c1a9825a80b706f4647405389e612240b1404d807a168c2b0909c807f00f429d85a3011600fc0468089009a13cc244808e809b022c01f8283000e06f402680dd00a6025c057829300b60d6c16d87d5048102be045803f0112013406e8053012e010c01e853b001a002c2d185a109ee058c2b0856b01b21a140af831d1ce2194a04bc03d0a76199c27a829302c613647674053811600fc02680dd011a022401e853b0b46168402985d309ea023e0b185610ad6036434286910e9d014e045803f009a037401e853b0b360364029404d809a168c2a581970d220552038c1bf04b90136045803f011a0e041418007037e06f42d0808f07b2039c038804d0bae11fc1ce816f116a22fc43d84e90b7204a40c08c00811f022c01f8089011a0a0c0368043007a14ec00381bf001606f42d0834b018615a40b184f109ea13dc04b85d9015e25d40478639038a171a057c381107a222440d8883110a03d41b88cfe812f13dc27884f509ba0e040df81bd04461f6c4e8804d0b66023c2cd86290a5e178c0858cff012e23fc0bf8900812f14bc356830302f6046c38a83710fce29b44874071811a0e040448283000e06fc0de85a107b2039c23f8417073a010445a88b9164a013443d85d700e607ec05f404d837e06f42d082230fb6199c2e940418b42001c1ce8ba50082329c1d48ca48083) (ReplayFast.packedGroup 6 0x93e26a824e84e31ad43d990268373001c76d866300f6134458686570d3e19ac16c82bc82ef12bc0bb81b884df101c022426d88121b7a0bac03102ea0e7a135c3a3210902c601a84d30e4a03b447740ad881215e2042c5ad077600ac058839e80ff08743c4807f0f561284056808484d316bc1b942658b2a0292127c0ed049d098600385af01da0aec24d86590cea169212cc0071db5017683b8f551682087476583cf022e2d1c77781a7090a0172127c24f093506ae0cf8f471c3e2c342b281aa84830844120424f800e3b6c33a8b0c849b0ea478842478b5e0dcc10480b907e20da2122c4af1c3e2c1c1c1424180b60a9c4f44143893a3af2075ceb31e2a050a044c4d107e2067c70f80eb01120e820bac175073908a601b836882f70ebc0bd4221800e260210fc1eb1f22064a107c00714710816129876e8407143c61d41e9874e2bca0ebc0070fbd05ce1e6817282b7001c2d781d717a607bc6b4815b0d9235940f4820199b211040ff8d61018f12bc70f83830802031a0ffc02113e1056e003808f1ac616bc0f78d690d92359422081ff096a056c20084071c3e35820ffc49b07c6141409a8d6083df001c73a41e99ac613447d582311ac107861d18f4683bf004c75341d78072357c0eb8d5b03be336400981e11a3e3aac03e8eed1faa0f8c6b1849d1aca35841d684411d75078666c81fb055e264c7868d610e763d1c36b835883bf07ec25a84d509a2347c6b182af1e1d075e0ef84b509a213042668d63075a3c6c3b58e0b0ebe075c6b0818519b2279461841df800e16bc66c801303be1acc3648d691aca1b0c3c287691d6a35840cf8e6d1c3d077e047849b1faa0f8c6b185051aca3584220813483af00e43a68b2106ee127420080a50f6e35a42038d6480af1cfc02b41cb89fa13e402b41c58046070e1d382cc82eb11340ba41bf855e39540ed41bd93b62ce2093c7a5024d06d6031857c836711ec0b64109889604220d8c06708b6329a0d7c0091fa906b62d6849b0ca2001457141a989260e0a0d3c53f153d05ee30d817a834b129c06d41a1862a09120cfc4af0929066e24083d283330a142ed419782fa401a0cac485148d06360bf8162830f05fc0b98382830b12bc70f817f132a0e0a0c0c4ab093105fe255842a822b04545a28fd882f73b1c0bcc6c5028905de1da838282eb135c5a141738792058a0b7c9ff1c3e0f747a3416788321af20b2c0071c6d021e033808682c312bc052415f82c606dc267849a82bb3bb426a849d15fa126a0adcf871c4e381a088c785022105662688ae10651023e2d7832909a2023c24b414982e628740a481fd1b89055e63680131751055651d837681b7144c06d4153883e10540b1414f99ca006c611414983ee28720a2c1fb0b7d050e0fb8968827f080c102838f027b0a940a8408f806e023a09dc4b51fa904e614881da826f01a40778324825f0f8c73784b50a0a38aa095c2531e4204a67338fb2824b147c1944123835a06bc0a941218042008c678411d8046046e35c86c30f0204463b48f80821f0ce412f82f4821b02347ac40a396fe1b0c3ba839101463c22085c0091c96401c37689bd09f204262298162820b04142cf85a71b5600242578e1f0a360e0c1ee8494820b04142d38e9c820b169c0768d3119de00844aa8dad0b3e002428d85af07fe412c6ca8ad5192a114c07f816306ca12b4349818c81ff12a407bc4c1092903d60c58133151e3cd2079c0e9027903ae1db8f0081d30b8480c40e783f2038e00f8e14813b2acc04e40e1855229c206fcf350df2040a06ed08f1949036e286816281b3101c706837701af12741d185ec8197127405240c984a63e1205fc341024102f613c827d0a8d023e29b9005011d02e633185a70326176424383d4816302c44e2839c81631ac479440af95c6196204fc4091fd902760fe80150391026e03181ee812f005c4f74095930a26b2047c037041d022e2af8ef080cb00ac03240898a722c2a041c5ab1fa501de2d68fbe80eb00ac7a9404b80962b3a039c07916b901c600b8a2a80b7198c31c831913d1014e2d381ed03c207a2023c42d0476011c060404d8912014481d4047839e0e141c086370b9e181a021c0210266011a020c005007f16a4041403d8702169c07f81950cc61614831400d890a3e22005c2d30ca5001e01e8041098a003400580410b26160c003832508ad001e01e804109ea160c27984f70a76001c029805b007e09840b785a10bb2230440f88b502c221ea01fc03d008600fc020858301be13d4278863d0c721a5402684f30b2606fc0de85a105b60a1c11090610ba5016e029809b00e1014e01e8043007e01042c180df09ea13c431e86390d2a013427985a10b2613dc83282970a76001c029826105b60a4a029c007037e002c0de822300a6030c1258fef013a06f46cf810512923002029c1bf037a088c1ec809d19550136279800709ee13d40df800b037a02ec02b810d044604ac0268077174901360de8e05054d010601f8043007a12d4003800b0b4606f42d0808900b60104029807307f63a0c026848b058e121c04a839d0702022c5648075011e165c62883090886221a047c90510d2027c4044075837a2b242d1800b07f601d41168b1d1b39022e42f88a1013e1ff203ac5a300160fec0de8ac90a7a31442218904809b00fc0398e8300a6)) (q (ReplayFast.packedGroup 6 0x54c0ce816f9922368c0958d2c82a701a4248851b0bc2018c1ff843d01da0b6407b8da5192604ac69740698bc2146c034806707fe19cc1458ef5209605f40a9406981ee05bc173806905c60c92034c0692116006466c42e782de03dc17380ef1d56357c3da8c8485cf05bc19280f7210d0b8e0be8b7282df03dc175851b0bc205bc173830301ee0b8c6cc430386120c0c0bec51b0bc200243e283ff05de106424a817d07050c2607b851b061217845b980010ebe0c0c00480ed0f8a0ffc145840106160dec24e8495096a0e5c6498d2f06330abc7cf43158ad20e5c22f430381ee0ad46cd419d8bc2002451383028277007450140f7826e03dc0a4831881ef0c6433980670bc2146c1ff845320961f1418a813b06360b7c0ce81a701ee059a0cec19d1b0d0c6e18c85e10a360a2c033904b07fe1f141b78152862b04dc18a42d98516018c16c4319826e04ec18c851b0bc205bc6bb4319826e0c4c011813b062a34843da8c86862b04ec6ba43138a360c3607689a6861704ec6cc43098276365a183c4470ed90c0e0828f5085d730dc00c8ce682770bac09d814982920bee28d80fe8397033c0e542f38802025a0a4c0630bc205241fd83ff0a2e0bea0a4c06308a6042417d83fc82770c1c175814900c60b7c3e2841d0276008c181413b864a03b409d82f3197a31f43938c6c82770bcc09d430785d6018c0a483070f8a10746e8430780c6008c1794305803e33fa181ccff01ce377a17fc02314690be663490091a090bde17b81f901ce3c1c6ec42f78036375c6f682f5853a322a179c5e115350bae16f82eb05e60bc62f082f085e7374416282771bbd0bc628d816e85df104c29f841b1db104ee0ea80dd0f42111c739813b1e050bb67598eb904990bae011836f02920b8c173c51b0bc2002411f8f5085cb12d424e8e5085c73f5425184b5093a3c0c7a1843d08022d22170c49d0ef90b7e2f082588197032c7a1408d811a2812085c5ad0515021e20e808702150b6e6aa900918fd090e65882d7180d052e0118ad882930a2c0a5851b0e4a178455c85a902de090c1ab82d9000600247ea84a304060e54265849d02c60e5c1fb8401090a015c58f81d50d861ad43b487351e1603740a481d885b3146c12185e107fe412c1cb844f06c9090e25f8a988297146c2f0816f02961244031834f01da100421083ff087a05bc07f83f502121254121849d146d090e6f78d4d025632e20b7c16f033d052e28d85e10296002411fc7c503470ffc825815381fe054c2c0869306ca192c33e41538f2610ea0a5c1d50a3617840a386731faa0c9425188fb0c96135426081b104ba068c342867d0a860c4c17a844902960d540a9823f169211f473e414b8486052a16bc01503ee3eea162c0230036313215ac51b0651052e56489c91512052c50c4201804e075a0ceccdf0e4e348a0adc4b507c5038e70f8401054102ce0ad80b31af6080415a8d7d058a038c2d78d6d0882336c00f819d13121db2071c1f91aea038c66e42d581da001a162cd7b0166056c10082b5058a16bc2d68d6e82bf03b40af42c583aa16b46c283f315990ad60118d7d058a16b46bc420182b602cc6bd8d670b5a08046b1415b8b4e02ca0aac027001d01261d48a5900921daa059cd7b0166056c15a815485a70e8c2008e6285a3110452642b580160ad2167c427010213340c242b5811207bc6bf82b517ae02246bc8e7f095e0e0c160838b079212d404042b59afa00e40fe82b482b70554059800b02b50956017827a841b00bc12a820c8597110437742c987a2087a161cf031e82397208ec4d100ea01dc8278364816735dc0aa8d7b058604746bd80b31afa008c6bd82c5888227c2059cd7909a2402c0598754823b35ec0aa82c31af60b140f78023023a0b246bc82730882382c1c68a5907461adc5eb42c99b16110458a876d16122f7a08ec11d0046362c163c6b50d72382c3c084411c0e3d041f5426189aa0982162c1ef011e00dc268823d057e349c67189b7209e360c14e8bdf0102037e24e80de82b7056c6b342c383de35a420382bf1ac6336401082a0857f08c4047415582aa35aa122c2790ca21a74335819185e218e20c3c383096229020aac2bf02aa064425782790582091470f8383090206dc04084cd030e28c431f8639207e0a9e1538643061a1a02160c0ff0cca403215fc08902a90aee1d682ac856b35e455f82ad8882296a155ce8b16321ee20c8c1550017198c257805b20b627a4153819100150a96800814485431b0c70d40b3887a0e8c01186c31cba1da4282900e800f001c0594191800e0642149c00714e50a460038e90851f001c716428d800e3ea2145c0070d910a160038e108507001c76b4281800e3b5213fc0071c3109ee0038e0e801f001c0074279800e169213bc1f9027105560aa8d7b04f209dc13d41398d82385c39d813884f7001c2d285dd1aee008c13d84071afa35e413ec4411f3109ee6c68d8b08822ac213bcd7b02aa09e400385a50bba35dc13b8d7e84f335846b381ef1ad2101c13c8d63074e2ada13cc4d10462125c24d849d0e9200ac0388bd284ef008c0acc40704620562139c7610f5a03620aac0071af639d40dc8d5d1afe198c6bb8d7919ba35d401184070882297c5eb824f1a420abc72c81f10326176430c84870746055406486291f221a2c643835515ed) (ReplayFast.packedGroup 6 0x1b0c397877500c22ab40f8812502222d440a9c3a3204104462d381ef02210186361877502ca0184680828d05ae2eda093c069007e02cc055808b024e028e14e8f6f096a028c5ff80eb024a378a051c061051a0a0c6f18d41055e028a093c0691a0502ae04580ab02a6039c034803f0166057c6ef80f7024d057e0458069024e022c05581530d861dd4034803f016603dc0af8ddb02cb3dc43df415f853a16a470981ef045a37820a9c08b015601a414e81270d82054c3978ddd15d237a20a9cddd0d821cbc14e8e4d045a04a61078dea824f3134628812704ee314a093c11b18aa05941638c4e824302946014105814a379a07bc409031d033607b80cc815701a46818069007e02ac05940f799fe071468240cd9a0233342698f6e815702ac0928d0081573dc480a408b85fa022c65140a78bba3a0c83884010c323bda045d0091bae01a404583871fe6328c2d3825304e1022e651820f1ba641d416b8bf880fb177405286911d0e17fa037c0691ba900fe034807d007e03b406680ab0116008c00f806f014e049c636873b1c3e12bc3b9878308023c747a540a7803e008c05381f9025603da053c12b19ad01be00f806f02a63352045c0a7011609dc65540a7814e01ba066c07d007e01a406681050046007c00a812902422e74636808518dd04a668b8bbf010a344a082c0ed020a32ac0fc8f3d18f10416076810501171b0439d808b01ce29d466640cd80fa00fc03480ab8156007c6868c6b1a1e3ab40fc80cc8157328c0558dd481ef39dc7d68b190e750336222825302523eb2055d009088a094c3728ec2814f001435c8e6505d63eec223825303e21db455080a6807f01f403480ed01ee00fc0558023003e00540668c69024304ac74040cd870e2b647f98c6b199e2ee41e7838104a610047d986e31f0d02ae01f80f700fa033407680ab0d861dd422082a11c0e1db472e846d07461384284850702422d2c79e412195f62be482f40cd994616cc36187850eea2b540908f4d1a8d00fe07b807d01da0334011801f02be00fc0958c6f008231b201fc00519a200fc669415f800a2b6401f8d0a819b03b4055815f019905be2d481b882bf31e479e81f7194e05bc5d240cd800a32c402081650b521b0c6578e61196d02ae2d9808b8d72399436187850d821ee4129844505ae3eec07c80ab014e184c30b81f3011611bc3f786cb0f7a03343e3827481ef01f4076806902be03dc00f8c7119aa054c68640f780d201f40af80f71951057e654815f0046007c68b80411a25057e07686c10d721cec732815f05ae3c846a9831b05f1057e6f982db02be3522090c2cd202a138422186b91cca1b0c3c286c10f7204820afc7890316094c7b5412f8752005436187dd0ed212d47ba824c80fb04bc03e8023003e00ec636407d80fa0b1c097815b80d232a20aac4a702bd01f6097806900fa055400a81f70072051c0ad80350d821cbc39d8127155a00540fb86b50daa31ec65a84d11f8e0f8c657412798c631ac53a8c7280df31c46408cc50e4e32ca01ac0350e4a134c28a8497024e01bc82983531299056e0aa801503ee05dc0b2807b02b61b04397824305ce2ab465742e78d821cbc08d8aad196d090e636811b18e9056e6388c81155632ca0aaccb10133005409c407d825e01f400f8b9d003e008c09780990056003c4ff8c6c8133007c637407d825e01a404c8bab173a2e9c0aa8baf0e4e01f45cf4155975a05dc0b28ba902362ec204cc12f01320b8c0aa802b05cd05566588c6f19861c9c63f89ff02a90266097830302b604bc04c8cb118de039c661415b82b604bc1214303813232e2121cca7005605942d48a171959056e097806901323302097c3030486005400f802302b601a451a812f177d0c0e0ad82430046007c00a8a3502ee2ef217ccc1300f62f32121c15b00d2090c07b830305d5090e17c815b048604e435a873506120c666008a7500fa2f1a184d0091829044636181111bcd04e60fb813885f30b5c121815b2012302a175c2d72012305a121c0f704850b6e16b8c088487056c034824305b606fc361878505d612d426a831905ae2f2a175c49b0a0a2d5216dc1bf05ae304a121c1bf02b6090a0dfc5a903aa06e20adc30905d60b6c17c831d0886007c011831f1a0a33fc66681f902b606fa18fc027001e27fc67f431d803e026468042f985b6007c18482eb049e3334095c44502550b6e18482eb063a0c0c17c86b50e6a1b0c3c28f2116aa0b6c282832885f3009c35d86f9028e1354776849b093a0be428a829d14c2049a18ec3030d6a1cd412780991e4234fa18dcae7136d0c260348309061603dc082430b803e340a184c0690132378a175c2eb00d20bf46ea830388860b0a17ec01f19f90bae04c8dd285cf27fc007409980560ca426880750132125a171c4af1ea904460888dda82df13444db4153888e04aa090c25305422d5430980a7080a101c28484a4820b40246f440f78b4e1b043dc86b5088e094c5048f031f160aa425a86190c2a1962034c5e101ee146c03482d909220d3c077841d024204146b18cd91ac200840ce4121829201a2082c0690922146c2f0806307fe10f41a7841d01da03dc0b780f700d212442f0851b02a60a2c082806307fe10f417e8021024238f4632873719d1054e28d85e100d2018c1ff843d069e107424880ed01ee)))) (q (q (ReplayFast.packedGroup 6 0x52e17f8cea827304e4648801f18d904e6011802118c904be011802119cd043e0878ba1003e2e72087c01500263192070cb011a6901be5f780171b75019603780650b5a02c4070812918fa3e740ac8c8280cb03842d68f9d021e04a407085ad1f3a01bc03287a103aa03740ac8cac821f04a40378caf02b232da070c065000e323c037c0650b5a1344361844504a628243dd80e080cb04e403280370b6202d41ef84d1209e402c13c812f15a603dc11c8121092a18c4340810f03d607c432d84d100de1d541d1814d057e052c6ef414d89a216c43aa83a3011e1acc6f6814b92ba17020a3c4071fd904be2b7845c8113160c22e40658b5a02240f7812e806b134c07680651ede00d208cc4071e5d01fe08c802b00fe003a09cc16f047a0f7c268900b0eaa08e40d98b0c825f36e40ac8db0815f16b405741298b5a0222092c229048d048626881ac817b0d7405e40a18ad2028208ec2c516e5044620e82ee81ef12a416040cd9642055a055c41915a1028e00b8fe6800f07040034085802e2c52037c5b1011100fe0098be280170014092400780d2002c055801f000e347400380ab001600fc04280150036007c0374085803e006c6168015178203bc0118d1502fe3c6420080ed030e02141d18ab71a31001e00380ab007e005400f801b0145001e0558007019a00fa075c19b207a0f4a066c01f1d0203b400a801f0036008c53a873b0ee62edc67f8c25010a05fc25781871a0205cc28a8f4a815702ac00580691bd2033407b80cd00d202cc1638007019a02ac00581110d821d0c36187850eea34147fe80eb055e04e46ef4111800e033436187850eea02ac005829d05320a6c37a8b2919ae1e8479e81f30882094470380eb07d61db425b84b91a2a141c1d2875a819b02ac003800b007e341414e86c10e76254408880cd1bc904460028de5063216b408e40f781de0b1a066c031162502ae13b800785fa002c6eb800719fa07e436081c71c2e1cec5a98b4f06020a7c0ec8faf04ce0ac4317406f985a0a145e0400781ee34ec06680ab00de00fc0038c4a80df01bc0058cfd1e3e1cbc17b81611ba101be136806e819b033407bc0ed1a75033601f817500de33f469d801f007e374c2698725092e141424e80cd16e23742066c7250a1e134c1cd81548157002c6eb4079893a0482024cbcd051a354a020c6c30f761dd422082a11c0e39743b6846d0a9e141c270905f0d4e1a84308400b801602ac020804901c6010407b8049019a00fc034811100f21b043a186c30eea04bc15787a11e7a07d40f9812916b633fc14e84410542381c12882951cba1db4236854f096e0ba47a441298d821d0c1578129053a04e614a80010de611041508e5d0eda0dc40a64129854204a42038d06825f39cc7408b15053a110415080ed178e102409c8c2e824b072c520404181ee012406680ed024a010469f8d01055e39640fb82e317f9049605581bf1bb61b0c3b487b10b4e07bc06c8de681ef03dc02480c7009203dc0a581251ba104a607786b30d2202940af84930b8605c4824863b067a3a52092c2a1080e05da07bc1d502de374a075c441169903566ee82311bd5012600580f700de01a406a80eb17fe340c5b08b651bba012409440d5819a01bc01f806901aa044607780b281ab00240a380ed0b4e07bc6818ddd1a8237ac00f829d055e2aa40f880e72042064c1d183d115da18a4628835d01aa151a07bc06903aa05bc6f140eb803e00545df40e7a04241f40c940cd825e147c73780cd025e3dbc7c684f1096a00fc03480e701ee044409281f704fe03ac15787cd1cb233fa075cd3d199a0a740754125870e2edc26a8bc7055e39640f880b8822300fc0978f8d1ede12d4066806901ce00fc14282c5058d03de24e8cfd1ba2007c07b828505da2fe207bc49d20de312a073c49d1bba340c6ea802304fe039c6a040cd825e022c01f811101ee03340a940f7807e04bc088818f1f1a127409280f703ee376c680829d1d92101c2d381ef1bcd04960928bfc82a704bc01f80250502054c0ad8dda831f03dc6e94177841e37620bacdd3051e312a09cce1702ea1db2097c03b025e008c51a803f025e008c00d801f050a30a2097c00b025e04e403482c71bb904be09c82c7027201a4059803f02ee04ba024c1f700920a7472c8af5135e03ac157840d0a56127c734412f825e2ffa0bbc28500021b6c1078c511bd63224681417583e209aa0b2c4070541057e2ee80a50d2212745c185fe827300fc07b815f1ba604e45fe415f807e054c6ed803f0222054c01f828502b7049c62741538b520f141018174824f1b0c3c284090df63dfc7a1411180d200fc6f180f7806216a458840cd8046376c14782c4814730941428bb6807f01a401f80b301de028c03080ab803e008c67f400b8b4e002a030c061014701a401f80b3011712bc7c6406180c2022c6528069007e02cc0518cab1ede0b947c640a380d200fc06680b28117028c0308ca5011601a401f80b3019a02ac7b78f8d096a1274634829d135e2e941418c7901cf0abc72c81f102a63af2066c125194d02ae07b8c1c8147056c030c069007e02cc0308ddd1ede134425a90151bb50186034803f016602ac0458061014603340738f6f024a12d480a8de4819b1b0439d80cd14ea3412051c0a31a050186055808b00d200fc05981270d82) (q (ReplayFast.packedGroup 6 0x5a407e4015802a00fc00a8ca300b200545fc81971ba20ea418340f98946050c7ea401581f2043c07c8015003e016408582ff095e387c1c18bbf08021aaa085c015003e006c17f809b171503e607c8059021632a45d2808501c63292085c0f9174a41e46558c6903fa385207cc05902161b0c0d987850eea06ec0c88e4301f230042038159180506ee0c88bfe836706cc3618785032e2a445aa82c717f633fc25a85051ce60a7406f84948367065c6ee410b80b21b0c3b4810b036609340588096836701640cb8447149a41e46ef419783c20c1a085c10b17f61b0c3ba8e4320f23002001c003000a0c92085c09b02162edc5c882f5180506462238a58830300ec6ed417b8a3a03bc7828181032e1f2a08fc029020716ac05d405980b203a60158dd280b305ec02c802b194e02e46f180e9003e3402074c0ef01da34046bc8d3f053a1b0c0c586b91c261e141a68e650e1e08ac5648fdd01f102e61ef80e880b305ec02c802b1a02378c01d8ddb003e02e202cc02b00760164001832480b341e46ed8d01053a007c1ef8de503222ff40eb8c4f09463f54081849d09e238fc37c872d0eca07241bd8f1103e210041d18aff1692016408f8ff103cd064614e8aeb13f202c620080b0820700ac6f181371af103a62d7828b1bc502e608d834d1bcd002e2d7800b051604a46ea80b90d6633f46ec801f0d86038c3c28dd1080e3e1a05cc00b0b5e0a2c05c8255189502e66ea812900360b1a005c5af005e04a40c886b3017203a406380650d861dd43c28769000203b42208e070eda397425a83a30a0a125424e81dd0f16040c3e3800b189903a62d78f510d6603b46a280f701d239cc0428407178e0b2c05d8ffc81d312bc70f838b070612d42408080817316bc14581911ea203b4004812904ae00ac0178d411a06007c14e80f7037606cc05c8b3b02b62904067819b01d102e66ee8d03053a02e20ddc5af1ea203dc2578e1f07060e8c24081b98b3202020c8c129037209540c882c6837316bc14581291a06007c14e81b881732ffc1d48a331bd200ac12c824101ee127451280b88367007c0d941b984aa06ce0f78c51191637aa081c6f30ebe1e2c67f8bfb053a040a0c6c7d3031906b60688546833b101c165419588821f1a074c9c701d1064600d801f18490616207809681472ff40518de481d3082c074405b84ae00bc0c2821100b605420c7c13314a23cd20c3c0cf147906162d5820c8177084c164902080cf0e9c1d48c16801b019c06180bb001a0fe20c1c4af1c3e0e0c1e483cd036e0204266864b030a28c433e417f825205ee0158d9a810f19cc2f0808702f903a602a80e902a105e60fd82ba82ef102455b414581da0512020c44100821db43618f3d0f42397478184e107561eec2dc82510a12141c3684175884e12ca0b7c40714bd057e3328190825304a408e815f00ca06746ce84410d8627c43c28d9f1f0e096420385dd1b4105ae1d38b2e82bf04a46cc415b819e001410982111fc50476094811d1b3a0194163411d8ce612447ea8c8f023a04ba0acc5ab03dd052e24d814309310516033802d001d050e25a8142825f12d454840a78b5e00a44ee8213010608444f682b7043e092c11a80a6825710f42008a5e82530bc40638d9c824f164c1e5866920c904863ba8f4a8217106c70f40e582f23c32008c011019903562238b22819b07ec1d686c30eda38c43d4860d028902c624e87b6812307bc6f0408f8476172410a8fc280ef0024067823b01821184048842f062e060a018c61b019100ae2d6802b006209e4268904f00ee03dc1b24089803a0064684407f82d603f201ac01d006901ee00e812680c300745b8404985123f0a01bc215039d00d62048e230df500ae0858035195204a4015803500f6350401b8061005601fc01a8ddd1baa0abc722873b204a2ffa01bc02b00c208a401a8db4805700d41c38037005601842d68f9d016203346ac8d4f1aae2c4c129800302f6012201bc5ad0056018401a8f9d006e0abc6f88df904a637ec118817b011e2c4a01bc0350056391439d86c11bba00d401b80e5164100de010801d185500ae0308035006e370c6e585ad09a23e746e682311626125c015849d00e22fd201bc06109a216c41b980370b620222030c12900c102be2ef8278811f00ac604406180c2255415a8061806a035401a80af0242023c0304121954a317400d8da8815f00d416c80af01ab16b435980d4819b353c1188d58815f02bc04782d900c300d46ce80611b6902d674986e4815f0b6401a808f01ca02bc0038da9002e2fa2057cd930046370a03accdb004235b2032c12f02b500d603280b5006a04a458f4035816a13442d6806507be00ac03a8035073e413c1d081b7010208e40d9811d024202bc31a8631045e1a0205ac06507be039405a812902ad02d61ef80e5025201942d680b1016a0f7c0aa814b019a05640af812b0299057e26885ad006e08a4044d00b209e02247fb40e5816a13442d6802b00ea3eac589839f209e0e8435981b7010208e40d98121015e18c43408e7106220c3c0dd403f807e2ee400a8ce8807f007c01f4035806a00ac1dd8f2b094e015c0ca803501ca0d8c14382250f3d056e1828d9882b32c845ec801319bd055e5908c05002634220aacb211792004c668415396422fec0098cfe829b2c845f8801319e9) (ReplayFast.packedGroup 6 0x23c6ed8de71bca2b1c2038031194e015c6f28bfd01460ebc1524047819a02540208047007612bc076838307462cb46f28ac71a7e2ff415780e4811f177434880c10b9208ec04786010546049a066c0cd012a010402480eb00ae098c06e8ddf1bda03c6010816481bb037401083a7059a2bc465640dd83aa09746f08ca501ba057439b861b1a7a2a5c0138ec481d701240788ddf1bda03ac60040f182a6012408080f101da0162080c0f104fa101c60189931a8903c66f0817917f503360208b2d0082387c2578401084e0e0c1d183db09e6067c282810e811f1a440478f9c809317743488f9d0b9208ec0248600812b374c0208095019a374401080f1049208ec0b28dd881e3010404a80cd1ba202145fc40cd808e05d40648bf90026038a064c249043a41dc7aa83cf1ec6040204acdd3019a010404a8dd71ba200841d382cd00ae328a04ac0cd02ae03246eb8ca3012a0b32064c0411bae2fe405b80c91a750336020804701e237646eb80cd194503c602080f1004a033c5ab8e1f095e0b3a078c041008e37646eb817917f103ae220816e809b00ec25780ef070601342a340cb880e032a06bc0c501e1015e05b8293019e009403b8ee901d6015a020c003008100de1198ffb006d01066e980030081032e3618f431e6e1ec406b40419baa000c08581030082042462584090195042e0818dd08213000c6ec810300823d9415041038206000c6ea41038006040c08481611bed0426625801901c5041610c8f5a819b110406641038bc600ec1f88e1f095e03b41c18481208e10dc2c585450c72416c32d812d07b601540f88003033e12d425783830746040c00c86c30fba1ea42e08df4820712bc1c183a318b2316c7eb8f4a81fb104c0d3812a81a700647be40cd84a60aaa055ce4b094e05ec055841d02121f2c0d280d3036902de076802d06c1029e83b821d016e0b74053407780ee0a12064c013203a3bea058cb210162303a05bc21d0206009408240b19642004c68940ad8b26050201fc297007d02260858c0e806f0544119803680cb004c606404b80be08dc0d6815080830224613802118ad000e015800302ce05f406680410032031c6284041818e340a001c0110006045c09080cd06de06046f181611c3e03bc563840102e603246534003802201046268c4f184a01e4629800318a2011622081fe8083004403280410096000e001851b062603fc0228f3d03e23d6c0a08afe8097178409b85b3049241dc0c3814304560a5c05b86b90df21b7471f80b11c9101060088039009601e40568b5b1bba377c0ae80fd008235da056c6c30ed202b424e80a50296057a056c0ad1c120de203cc249043a01e406c406583aa376c032828b0a360c4c2f08d3f0f4206c411f40659bc610240328d3f055e3cf47a18f37141207c424e83a3194e073c0e880a51dca06820ccc22101b104860b08e1f095e0e0c36183cd0dc204820b9c02502c200ec4ff8e1f095e03b4777838302e61a4c51f8639140a04b40288054832f192c0b8417d9a0200646274167966e31340108c24827304e46ed412b870a0e0c1e68166822f045c10e824920ee0f3c7aa81a10c6a0662022cd3d185e01146a14105843a092483b8fdf00aa3bcc16e850081b30874073824880f309642f981928023004403c8bfb012300ac04840118056024400840cd82fa00ea048c16101b100460158b1f00f2376c62680910516169c0088dde812331346ee82a1019a102c6ef85a701210366257803b1c3e0e0c0be8481086e28c42c586390cc60f6a03cc07901b200ac5fe40d980f203a401580791642313c68080d91bc6178418982591a7e264c6f240d9881202b47f68fa1093a37943b487b101b2041203cc12b172204ac03c8b2117fe052e20482a080f3146c2f08b21176e25c43b4825900f104ae590814b025606460428c5082972c8409583a906de065c04b8d03081e09942cb412b8752146c0a580090f8a04ac5934045944e0024022407982d2300459a80790321065e20486c30fba1e143b484b50df60dd42828f7283231db41ba843d08022b0a0c3c2591af905a61d3816880ab073c7ef8ef300a905a61d48c0082bf37ac6f48c51166a3772051cde7080e028a022c01d008905762208ddc82b308dc0e74139803a313a093c289044d043e22089630719040e01281868167169c09340a98b06057a053c02514c5002e00580148107070400a406581da0572022d05d0089016636180458ed21dd4054401580b204a4022801502720194063805880cb011400a801f00ca026c6384065808a005400d82f1183d011600a806500b20114039c443095e387c1698382808b2e141858015808a043c00a8059194a2e142d7826103de00a4654807304262774041821104be115451e4073995606746564045869a011402c810f002a374436187750052040c7218dd6808b005402c804500e6111c3b683a70b5e00a405d8dec80e7011400a805900e61b0c3c2826f0eea00a42d78e43017637a2039c0590b5e17847a8812f1fa901160878de100b200540878b850d861e141c38159139e02cc6ee807316b6110c72e9015059a011405385250a1213841998dde82b31b0c3c281691a2605646144169853a322c626415988861f1a0a1c2591a09043e00a8059095e0e0c1d183cd079206e2085c3ad1bfd03f607782c2807f))) (q (q (ReplayFast.packedGroup 6 0x2c2d78097051634040398025053a07041a6800b005634042d78279002a014400280f7013a02ec02d80df17f9027601581c10016378c6f38407002a3794563809d17fa02c4115809f159102c62f78e4c813f03bc0158051020e056c7bc819b08c1025e01581c10016374a022cdaf012e01cc0158db30012011204bc02b001202c404b8db51b66036c03940978162025c5518cf2812f02c41158b31005636cc1e182a0811b07c40e781d10b5e07340f681e303d501ce012802b0382001c6ed800b1b610146076808d000a009400180731a6a0da40458051012316bc1b98155019901ce03980ef1a4101ce04680031a660094046800300e6022c00283690122025c134809e812f0ea404b86c10d761b0c3b687dd080610143d387110ed210fc1f083790246137c82f86a70d4a16f4599409f812202340028369004a000c039808b179e0e9c1a68bd108820462048c0511a810236043808b805634fa043c00b1a660206003812880a300940288b8500d20302028c06900a22e1469a405180d20144039c0230042038459082691c790146361876900a20b7c5c28d3880a300241d389670eda100421e85e107f5012e2d38d70808f00bc00a40419bb6379404f8c4e807b147c7b785dd032e09e201dc35106820e4a012c0a107e20bc401e803b1c3e03b40128047008236d2023c0151f6e081c77e80ce8083028401e8025018e00ac0398db2804b12bc012403d83c2012c01e8041007a031c70f840105e200ac3548cf717e6004c3618785008e0f9a025c03d05e236d4020c4af07e200ac00a8e7f06d20e141c180f7160d00f6048803d095e0e0c70f848105aa021c0b08f8d13fe0fc4015804f01160f6c028804109f61a5431e82a3009501461aa835309020f6c1138583039e115c046404f84ae034201ec4af01220e0c70f848102c200ac01e8e7f00b603dc1ed403d813605fa012c03b07060f341e4803d13fe387c7768025052600ac0408161036e133422b8163145228142a28511009e014481f863900aa0a9a072c0af1b790116011809b19e6083c6db8a27008a36d2047cdb7011e36e40f480dd809a36d206dc5e1144e09646db40d985e61f12023c447088a371a01bc047006d00f670f80fd01b600f2063c0c70056329a06ac2690029034e07b8124818f034c00a85af0fb20dcc07b812501b2035407280dd0026031c63640e5818e2ea206ec2d11955035606a8ca881b3035465480d3002a16bc3ec80f7024a0dcc4e08b21161d035606985e1002a16bc3ec40d3814200ac64d80d30012319c06a85e10a361f14825828b164e0c5424a8111193200845138259193d03560508c9d18ce00ac64d8b2501aa328406c80f119310366050802b018e326a06ac02b0142326c633820f193e07fc0b08c9881a7035405080d3193a00ac64d80c7193103560508c6701a632740158c9b00420b1a069c02b0142326c2f084911faa096401d8c1b096a327c09d8c988187030c6d940d19dfa04fc0ac4069800601a2067c10d147902b651e8943015a3b72066cd4f1aa20b445e440c38006001c6cd40c1805634da059cdb5074e1dd4220838c813700ac059809b1b662fb46d880bf809a02f60428db4816702cc04dcdb30136031c6da40b3838202cc64b8db303822abc6dc8db1009a1b0c2238db50f0a3d3a059c0cf00be0a4c14280ed0166291457b40b3817a096c1a88a428163070400f814e815f00ac00380a900063692054c007000604a2051c40901a502860038095800605fa031c11d1b4d01360a4804c806303b410040038062000c04a804d8bc2018c09b851b0f8a0bec8258b2708420284040816d0d0a013433e409580620524001404d8d2a18c47388654808f05c419e9048806f041401b40038062000c008c0a50d2202bc2ef851b008212b40b884230c9606ba001c00300560042020c665095218e2008c041006206640084041806200440208dd11ba6375c6258dd9074e103c3b18b348083387c07e8513007b13340cf4031808200c4066803c8083075401e808f006300c4681802b008e010401e80c10129011e01580311a0e010401e803119fe3404682840703d231a402b844102a63e62020c0311a0e00ac02080470079010601e8b2d095e0e0c70f8427080207541ed84fb09e618e431e819f0d0e1a541518505008208ac2f883e8808300ec07789ff039e151c11380d1009900f60018cfd006300ac018803d0b4e3e7201ec041006207540474031807a036401880a30162010406481f1012a198c2d3869f1f2a194a051c041007a022e0ba80b3014606aa01ec0311bc600c401e808b1bba37a46f583a7040a32a40188de91bba010405b80571a82264c5ff408b8062375201ec0311bc6010401881d500760fc470f84af13fe022c59680ed084e0e0c6bd83a307b6160c27d84f301fe02a422b863d0cda0a8c32a82bd017e0cfc0618d4101aa32a2018c041006203340208031012a00f4060c5a70cc6036434f80c102a6194c25a82a9019207c40ed873b0e6a1dcc7038ddb04e6379a064c0e7039d00f60208031012a05d406483550c52169c331803d048a1a7c0c983a3096a194c0f882a905721cf469f811517f903362ee86910b9208ec30085c51f39030634f8b0c814713340c64095843608dc0ac81d3042e04f2023c175095e1f4c58b818c806301040ea80cd008e) (ReplayFast.packedGroup 6 0xc5908e7f0021006600b8b3d002e000c6d840178032001c1a680171b61006600b802b00c5005e0bf800700460d34008c0111b6a00ac00c807f1b7900560548017004a005200bc00104c20c342828eed093a00b4009800f028a017c6da8441026a01846234015800209846d84013849e000600c80130016000400a820900a5005600a80190b5e004c005802506e6054a00ac025003e005400c85af0026002c04a801706e602241834015803216bc009800b002e007c1b98015060d007e00c8013001601cc0004015812a019a000c0010032004c0058025007e2c7a000c017000200540128ddc802f2e1400c401580fe004a000c013002a006400580170082007c3a9801300021d7c0a58bff03ca37aa00fc0170026001400a800d1bd1005e00980150032002c2d783730032004c00585af20060014000875f002e05a43cd8dec802f41e400c40158032004c0058025189a0014629875320f206445c84013805600bc627804d0056016c00a802f0032005c0158c4f1bc6013c1318ca7088a004c10380290ea6273c2e48ac71af202147628a56802700ac00c8015005e313c0278ca716422ff48218e2f0a0a101c6f385c9041237940098070802b00bc00f801900560054023808d187101061a68018807f081c01487531f6e04140568051147a01747de8055026201f2017c02b00da009409c8ddb003e366c00c803f1bc610247178ca7005e0da402085af20d500fe00c802b0171004e24e8012803f00ac02d802b003e00fc627800d1bc500fe00c81c1008e0234041401f803201740414019803201a4012801f008a310400c8db1003a0f7c04880c7025e00fa022c04d0031007e0158db28033006400dc02b01850066050801b012e006400f8bed0086031c0128079011e36c200cc0a11882011400c8cf2808b028403f8db4803702846da80451882006c03f40458142007c5f680431b6a031c22180770046012a00fc01f008a01fc01280390299011600180990251007e00480811b69005e00f8d41015601145e3808b0752005c0494045805634fc043801f1a82000c699804501a9024602e8db4803f02940518091003e09a459040a3803e000c05380918122007c00180a2812302cc012801f01160f7c04840b3803e02c606987f28157009469e40a79602029603f808a803f022c05281290116007c03f40a58116002c66580071991028e0128d3480cb2c840328d1080a7073c1598052813f00ac072409d9b6a01ec6dc40978142363a01dc1f9074e1e64577876b0f4e26ec3b384b500763c4204ac44300ed00ee24e803a80b301ec6da4005800a0162031c00500c5024e00280f8811b001413d4085800a06f203fc005058d01ee002811a80ef00141614075800a075a02ec0050ce5015e00284a280a300145b64045800a0a42021c005050900fe0028fd48077001424b4013800a1262007c005001d0036002807a8013000c6da4005800a001c04a8005808a00ec01f804300ae01d4002800b06d201440778107013a300409980130b5e01740f880770012092c3d186bb03be01fc72f83a302d210f41c484410226377c6f48189035202ac006407f8d823c0c3dc84b514e1002612b85af00ba07c4009800500a2041c00480d70e6501de005805d03e2004c0288133000a0da465580f503163a941c480b5031d01d603a800b0b5e0dcc03f83a700ed01fe00585af00ba07c41b9800900ee00841a68a2718060ab45ff4077804a2fea03ac00b00a20eb4046405d800a2cfa02bc045007600fc021800b0b5e0dcc002836901de0a2c6bd844100ae2f74009808501c6361a02bc0ef077207fc0128bd8808700fc00280450076002c1b48d05008a00ec01f800b0b5e0d341b9828b1a0e2edc68183ad165e009467f403f808a00ec01f8ce50012010c5da802519ea015c05f8c2280af0ea40bb80d91b69010e0128cf5001201e467c83a7012e33ec59780751b6900fe022803f02fe00ec03f80430042012a021c04317da36d402886b90e1e3994361878500ba015c0638025031638e46d88fdd04de08ec6dc405780a203bc015810700ee029c012805680bb01446da86c30f0a041c62080930bba3e7404f8db700ba09246d8822b0145027e36180b3030636c2049cc41032a36e203fc009004a01d614585e10f8a146c02681a2809700946d8404381de2f5401280751ada012c02180ef004a35b403a802b1b6a01fc02b8d710386031a03fcdb5008603bc0128d6d00ea41440658d72808703bc0128d6d00ea30cc021814b1b69010e07780251ada01d4021403f804a011401d80ef1b6200fc0bf807f186606146b98011017901fe1d48c4100a201fc7b081de807f00ec01f817e809703bc021c009144e012c145403f8752004c02880090086077c79b81f10802074401f8092808701441d480c500850236002808d03bd0276134800a812f02942498036807700ac01d8cf719da00ac00283691a3216bc1a6828b004a0dcc68d8d171a22051c5de4073809e031a01dc03b0056016e0128dda807703bc0158051020e00141b7803b052e36cc6cd836903a23b4c6f281f117fa0f5c55d8133075e1b6424e80fb0c7e15244bf403b805636cc0158d9b000a0da46f280ef1af20dbc02881070b5e0dcc83580f307ae04cc03f83af189e267c80b80d1009e00ec063818b1319011601581c1008a)) (q (ReplayFast.packedGroup 4 0x41e46f940078012001c07440098002001c01582610185001e0128007025200240018db104c200046e840078012001c0e0800a800f001c02540098056005c0048011003236dc0018129004601ec6f4801504ba32ac129801d180200c4006401d80060dbc01c81f707520f5c1118a64802b002400a8dd6803300240088017003237a403a80330019006603d80211a0900460028c530013002400b8005002200646204011801200140088c4a8033000c00c4009809a0e9c00b80090016013c00e8af3018d00760088dd4801305ac0048db5003300ec0944017802e000c00780191bfa00446e74019802e001400780190022376200cc3a70006003c6e08c49000202dc0638307004233ea00bc005001e04a4005800701363122006c0011bad001600b8005001e36e400e801f0139001600e800f003200146f683a701260032002c005003f0b8402b4019a0f20016002801d00320036007800d1bd5006603d8dd4800b005c00e80050022004c6db40178006003400380691b3900461308000801f009400b8b3d002e000c00f851b1b6a14141078011003200ac01480011dda1274030800f00860054622400f802e0044013800f041e00f4024806a805336d46df809f074e110401a83eb18861dfc0218e0b1c86031a00fc017006e004600c85dd002e) (ReplayFast.packedGroup 2 0x1c00980af0002002402540018002000c0948009000e004c00780230142370402c80070002004c0508009000a013462140038006002400380010026002c10e8bef004a36ec0378005162a0374621400b800e003c06440098002002c05880068003001c00d800f005609840008df7004a37bc08f806500f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26146 : (runProg 6 (evenMask 217) (s26146,get4 s26146 0) p26146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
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
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h55 h57 h66 h74 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u119 := (R u55 Z2787 55)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s26146 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3998,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1015,Z5170,Z1015,Z1015⟩,⟨Z1924,(R (R Z6823 u21 21) u85 85),Z1924,Z1924⟩,⟨(R Z2782 u114 114),Z7771,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z277,Z4270,Z277,Z277⟩,⟨(R u96 Z1238 96),Z5407,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z7060,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u125 (R Z3154 u121 121) 125)⟩,⟨⟨(R Z482 u9 9),Z4582,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1530 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3424⟩,⟨⟨(R Z719 u74 74),Z4912,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6570,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2472 112),(R Z7435 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z5227,Z1037,Z1037⟩,⟨Z1959,Z6896,Z1959,Z1959⟩,Z2882⟩,⟨⟨Z310,Z4338,Z310,Z310⟩,⟨(R Z1333 u58 58),Z5720,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2154,Z7102,Z2154,Z2154⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z550,Z4662,Z550,Z550⟩,⟨Z1572,(R Z6202 u74 74),Z1572,Z1572⟩,⟨(R u125 Z2341 125),(R (R Z7295 u21 21) u85 85),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3464⟩,⟨⟨Z763,Z4994,Z763,Z763⟩,⟨(R Z1817 u97 97),Z6734,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2514 113),(R (R Z7507 u21 21) u85 85),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3764⟩⟩,⟨⟨⟨Z160,Z4134,Z160,Z160⟩,⟨(R Z1143 u85 85),Z5264,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u55 Z1989 55),(R (R Z6959 u21 21) u85 85),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u123 Z3030 123)⟩,⟨⟨Z351,Z4410,Z351,Z351⟩,⟨(R u32 Z1414 32),(R (R Z5907 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 (R u105 Z2218 105) 123),Z7137,(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,Z3326⟩,⟨⟨(R Z614 u74 74),Z4743,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3515⟩,⟨⟨Z883,Z5072,Z883,Z883⟩,⟨Z1852,(R Z6758 u74 74),Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7583 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4198,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1199 u119 119),Z5305,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2029 u119 119),Z7022,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R Z3078 u58 58)⟩,⟨⟨Z400,Z4478,Z400,Z400⟩,⟨(R u96 Z1456 96),Z6030,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R Z7193 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3382⟩,⟨⟨Z667,Z4799,Z667,Z667⟩,⟨(R u96 Z1651 96),(R (R Z6461 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z7401,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3633⟩,⟨⟨Z968,Z5132,Z968,Z968⟩,⟨Z1873,(R (R Z6794 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u125 (R u113 Z2724 113) 125),(R (R Z7647 u21 21) u85 85),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z5184,Z1019,Z1019⟩,⟨Z1931,(R Z6831 u89 89),Z1931,Z1931⟩,(R u55 Z2795 55)⟩,⟨⟨Z287,Z4286,Z287,Z287⟩,⟨(R u96 Z1245 96),Z5426,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z7073,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z518,Z4598,Z518,Z518⟩,⟨(R u32 Z1534 32),Z6138,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,(R (R Z7238 u74 74) u89 89),Z2310,Z2310⟩,Z3436⟩,⟨⟨Z724,Z4923,Z724,Z724⟩,⟨Z1770,Z6606,Z1770,Z1770⟩,⟨(R u112 Z2476 112),Z7455,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1041,Z5242,Z1041,Z1041⟩,⟨Z1966,(R Z6907 u74 74),Z1966,Z1966⟩,(R Z2890 u119 119)⟩,⟨⟨(R Z325 u3 3),Z4358,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1360,Z5745,Z1360,Z1360⟩,⟨(R u122 (R u105 Z2165 105) 122),(R (R Z7110 u21 21) u85 85),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z561,Z4682,Z561,Z561⟩,⟨(R u32 Z1576 32),(R Z6211 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z7307,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3489⟩,⟨⟨Z775,Z5059,Z775,Z775⟩,⟨Z1822,Z6738,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z7523,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3800⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4150,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1147,Z5269,Z1147,Z1147⟩,⟨Z2004,Z6966,Z2004,Z2004⟩,(R u123 Z3035 123)⟩,⟨⟨Z377,Z4426,Z377,Z377⟩,⟨(R u32 Z1425 32),(R Z5962 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2225 123),(R Z7174 u74 74),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3333⟩,⟨⟨Z621,Z4757,Z621,Z621⟩,⟨(R u96 Z1608 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),(R Z7345 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3591⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5088,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1857,Z6769,Z1857,Z1857⟩,⟨Z2664,Z7599,Z2664,Z2664⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4218,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1206 32),Z5332,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u122 Z3092 122)⟩,⟨⟨Z405,Z4506,Z405,Z405⟩,⟨Z1472,Z6046,Z1472,Z1472⟩,⟨(R u48 Z2255 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3393⟩,⟨⟨Z671,Z4818,Z671,Z671⟩,⟨(R u96 Z1655 96),(R (R Z6470 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z7406,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3641⟩,⟨⟨Z984,Z5141,Z984,Z984⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6798,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2750,(R (R Z7661 u21 21) u85 85),Z2750,Z2750⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4034,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,Z5196,Z1024,Z1024⟩,⟨Z1950,Z6842,Z1950,Z1950⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨⟨(R Z294 u66 66),Z4302,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u57 Z1258 57),Z5537,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u105 Z2113 105),Z7085,(R u105 Z2113 105),(R u105 Z2113 105)⟩,(R u125 (R u122 Z3189 122) 125)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4614,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z6178 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 Z2329 125),(R Z7248 u74 74),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3446⟩,⟨⟨Z738,Z4931,Z738,Z738⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6719 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z7491,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z5251,Z1133,Z1133⟩,⟨Z1971,Z6932,Z1971,Z1971⟩,(R u122 Z2984 122)⟩,⟨⟨Z335,Z4374,Z335,Z335⟩,⟨Z1377,Z5759,Z1377,Z1377⟩,⟨(R u122 Z2176 122),(R Z7119 u89 89),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3317⟩,⟨⟨Z565,Z4710,Z565,Z565⟩,⟨(R u32 Z1580 32),Z6270,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z7314,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5064,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1840,Z6743,Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R (R Z7568 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3817⟩⟩,⟨⟨⟨Z186,Z4166,Z186,Z186⟩,⟨(R u55 Z1166 55),Z5280,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2016,(R (R Z6974 u21 21) u85 85),Z2016,Z2016⟩,(R u123 (R Z3046 u121 121) 123)⟩,⟨⟨Z382,Z4442,Z382,Z382⟩,⟨(R u32 Z1432 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u123 (R u105 Z2229 105) 123),(R Z7178 u74 74),(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,Z3341⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4769,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z7356,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3614⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5100,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1863,Z6774,Z1863,Z1863⟩,⟨Z2674,(R (R (R Z7633 u21 21) u85 85) u89 89),Z2674,Z2674⟩,Z3862⟩⟩,⟨⟨⟨Z261,Z4238,Z261,Z261⟩,⟨(R u32 Z1215 32),Z5368,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R Z7045 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u125 Z3139 125)⟩,⟨⟨Z470,Z4542,Z470,Z470⟩,⟨(R u125 Z1502 125),(R (R Z6054 u21 21) u85 85),(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2269 112),(R Z7210 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3399⟩,⟨⟨Z679,Z4860,Z679,Z679⟩,⟨Z1723,(R Z6509 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2436 112),Z7417,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3647⟩,⟨⟨Z989,Z5145,Z989,Z989⟩,⟨Z1905,Z6808,Z1905,Z1905⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7689 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4054,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,Z5208,Z1029,Z1029⟩,⟨Z1955,Z6869,Z1955,Z1955⟩,Z2840⟩,⟨⟨(R Z299 u66 66),Z4318,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1309,Z5603,Z1309,Z1309⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z7097,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,Z3211⟩,⟨⟨Z542,Z4638,Z542,Z542⟩,⟨(R u96 Z1558 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2337 125),(R Z7259 u74 74),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3456⟩,⟨⟨Z747,Z4946,Z747,Z747⟩,⟨(R Z1812 u97 97),Z6725,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2484 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3760⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,⟨Z1139,Z5260,Z1139,Z1139⟩,⟨Z1975,Z6950,Z1975,Z1975⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,⟨⟨Z347,Z4390,Z347,Z347⟩,⟨(R u123 Z1405 123),Z5786,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2207,Z7128,Z2207,Z2207⟩,Z3321⟩,⟨⟨Z590,Z4730,Z590,Z590⟩,⟨(R u96 Z1600 96),Z6294,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z7326,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3503⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5068,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1847,(R (R Z6753 u74 74) u89 89),Z1847,Z1847⟩,⟨Z2647,(R (R Z7573 u21 21) u85 85),Z2647,Z2647⟩,Z3824⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4182,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1195 u85 85),Z5293,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2025,(R Z6983 u89 89),Z2025,Z2025⟩,(R u123 (R Z3051 u121 121) 123)⟩,⟨⟨Z389,Z4458,Z389,Z389⟩,⟨(R u96 Z1446 96),Z5996,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2234 123),(R Z7188 u74 74),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3359⟩,⟨⟨Z648,Z4775,Z648,Z648⟩,⟨(R u96 Z1647 96),(R (R Z6454 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z7372,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3618⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5113,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1868,Z6783,Z1868,Z1868⟩,⟨(R Z2678 u114 114),(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3868⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4254,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1229 96),Z5391,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u125 Z3147 125)⟩,⟨⟨Z477,Z4566,Z477,Z477⟩,⟨(R u32 Z1520 32),Z6105,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z7221 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3417⟩,⟨⟨Z695,Z4904,Z695,Z695⟩,⟨(R (R Z1736 u33 33) u50 50),Z6538,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3656⟩,⟨⟨Z993,Z5152,Z993,Z993⟩,⟨(R Z1919 u97 97),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2775,(R Z7706 u89 89),Z2775,Z2775⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,Z5173,Z1016,Z1016⟩,⟨Z1925,(R (R Z6824 u21 21) u85 85),Z1925,Z1925⟩,⟨(R Z2783 u114 114),Z7782,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z281,Z4274,Z281,Z281⟩,⟨(R u96 Z1241 96),Z5416,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z7063,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u125 (R Z3156 u121 121) 125)⟩,⟨⟨(R Z483 u9 9),Z4586,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3425⟩,⟨⟨(R Z720 u74 74),Z4915,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6572,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R Z7439 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5228,Z1038,Z1038⟩,⟨Z1960,(R Z6904 u74 74),Z1960,Z1960⟩,Z2885⟩,⟨⟨Z320,Z4342,Z320,Z320⟩,⟨(R u122 Z1348 122),Z5733,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z557,Z4666,Z557,Z557⟩,⟨(R u32 Z1573 32),(R Z6204 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z7297,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩,⟨⟨Z772,Z5007,Z772,Z772⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R Z7512 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3793⟩⟩,⟨⟨⟨Z161,Z4138,Z161,Z161⟩,⟨(R Z1144 u85 85),Z5265,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1990,(R Z6960 u89 89),Z1990,Z1990⟩,(R u123 Z3031 123)⟩,⟨⟨Z352,Z4414,Z352,Z352⟩,⟨(R u32 Z1418 32),Z5954,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2219 105),Z7139,(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3327⟩,⟨⟨Z616,Z4745,Z616,Z616⟩,⟨(R u96 Z1605 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),(R (R Z7337 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3560⟩,⟨⟨Z894,Z5074,Z894,Z894⟩,⟨Z1853,Z6765,Z1853,Z1853⟩,⟨Z2659,Z7589,Z2659,Z2659⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5306,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2030,(R Z7037 u74 74),Z2030,Z2030⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z401,Z4482,Z401,Z401⟩,⟨(R u96 Z1458 96),(R Z6034 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R Z7197 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3384⟩,⟨⟨Z668,Z4805,Z668,Z668⟩,⟨(R u96 Z1652 96),(R (R Z6462 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z7402,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3635⟩,⟨⟨Z979,Z5133,Z979,Z979⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6795 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2734,(R (R Z7652 u21 21) u85 85),Z2734,Z2734⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1021,Z5185,Z1021,Z1021⟩,⟨Z1934,(R Z6833 u89 89),Z1934,Z1934⟩,(R u55 Z2796 55)⟩,⟨⟨Z288,Z4290,Z288,Z288⟩,⟨(R u96 Z1247 96),Z5459,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z7074,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z519,Z4602,Z519,Z519⟩,⟨(R u32 Z1535 32),Z6146,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2319 u61 61),(R (R Z7239 u74 74) u89 89),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3437⟩,⟨⟨Z735,Z4926,Z735,Z735⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6714 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z7456,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨Z1968,(R Z6909 u74 74),Z1968,Z1968⟩,(R Z2891 u119 119)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4362,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1368,Z5746,Z1368,Z1368⟩,⟨(R u105 Z2167 105),(R (R Z7112 u21 21) u85 85),(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z562,Z4686,Z562,Z562⟩,⟨(R u32 Z1577 32),(R Z6216 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),(R (R Z7308 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3491⟩,⟨⟨Z777,Z5060,Z777,Z777⟩,⟨Z1824,Z6739,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z7525,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3810⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4154,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1148,Z5271,Z1148,Z1148⟩,⟨Z2007,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2007,Z2007⟩,(R u123 Z3042 123)⟩,⟨⟨Z378,Z4430,Z378,Z378⟩,⟨(R u32 Z1426 32),Z5970,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2226 105),(R Z7175 u74 74),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3335⟩,⟨⟨Z622,Z4760,Z622,Z622⟩,⟨(R u32 Z1628 32),(R (R Z6402 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2399,(R Z7347 u89 89),Z2399,Z2399⟩,Z3595⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5091,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1858,Z6770,Z1858,Z1858⟩,⟨Z2671,Z7606,Z2671,Z2671⟩,Z3859⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4222,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1209 32),Z5333,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u125 Z3133 125)⟩,⟨⟨(R u65 Z443 65),Z4522,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1488 u21 21) u61 61),Z6048,(R (R Z1488 u21 21) u61 61),(R (R Z1488 u21 21) u61 61)⟩,⟨(R u48 Z2259 48),(R Z7205 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3394⟩,⟨⟨Z676,Z4819,Z676,Z676⟩,⟨(R u96 Z1656 96),(R (R Z6472 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R (R Z7411 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3642⟩,⟨⟨Z985,Z5142,Z985,Z985⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6800,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R (R Z7662 u21 21) u85 85),Z2754,Z2754⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨Z1951,Z6848,Z1951,Z1951⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨⟨(R Z295 u66 66),Z4306,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u57 Z1267 57),Z5543,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u105 Z2116 105),Z7086,(R u105 Z2116 105),(R u105 Z2116 105)⟩,(R u125 (R u122 Z3190 122) 125)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4618,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R Z6180 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2332 105),(R Z7249 u74 74),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3452⟩,⟨⟨Z739,Z4932,Z739,Z739⟩,⟨Z1797,(R Z6720 u89 89),Z1797,Z1797⟩,⟨(R u112 Z2481 112),Z7493,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,Z5253,Z1134,Z1134⟩,⟨Z1972,Z6933,Z1972,Z1972⟩,(R u122 Z2985 122)⟩,⟨⟨Z336,Z4378,Z336,Z336⟩,⟨(R u123 Z1395 123),Z5764,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u122 Z2179 122),(R Z7120 u89 89),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3318⟩,⟨⟨Z567,Z4714,Z567,Z567⟩,⟨(R u32 Z1581 32),Z6271,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),(R (R Z7320 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5065,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,(R Z6750 u74 74),Z1843,Z1843⟩,⟨Z2628,(R (R Z7569 u21 21) u85 85),Z2628,Z2628⟩,Z3820⟩⟩,⟨⟨⟨Z187,Z4170,Z187,Z187⟩,⟨(R u55 Z1167 55),Z5285,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2018,(R (R Z6976 u21 21) u85 85),Z2018,Z2018⟩,(R u123 (R Z3047 u121 121) 123)⟩,⟨⟨Z383,Z4446,Z383,Z383⟩,⟨(R u96 Z1440 96),Z5990,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2230 105),(R Z7179 u74 74),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3351⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4772,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z7362,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3615⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5104,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1865,Z6779,Z1865,Z1865⟩,⟨(R Z2675 u114 114),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3863⟩⟩,⟨⟨⟨Z262,Z4242,Z262,Z262⟩,⟨(R u32 Z1218 32),Z5373,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R Z7047 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u125 Z3141 125)⟩,⟨⟨Z471,Z4546,Z471,Z471⟩,⟨(R u125 Z1508 125),(R Z6058 u89 89),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2273 112),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3412⟩,⟨⟨Z680,Z4868,Z680,Z680⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6510 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z7418,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3649⟩,⟨⟨Z990,Z5146,Z990,Z990⟩,⟨Z1906,Z6809,Z1906,Z1906⟩,⟨Z2764,(R Z7697 u89 89),Z2764,Z2764⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4058,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z5211,Z1030,Z1030⟩,⟨Z1956,Z6888,Z1956,Z1956⟩,(R u55 Z2841 55)⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨Z1312,Z5658,Z1312,Z1312⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z7098,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z544,Z4642,Z544,Z544⟩,⟨(R u96 Z1559 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 (R u105 Z2338 105) 125),(R Z7260 u74 74),(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,Z3460⟩,⟨⟨Z748,Z4950,Z748,Z748⟩,⟨(R Z1813 u97 97),Z6726,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2485 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3761⟩⟩,⟨⟨⟨Z152,Z4122,Z152,Z152⟩,⟨Z1140,Z5261,Z1140,Z1140⟩,⟨Z1976,Z6951,Z1976,Z1976⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,⟨⟨Z348,Z4394,Z348,Z348⟩,⟨(R u123 Z1406 123),Z5800,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R (R Z2212 u41 41) u59 59),Z7129,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3323⟩,⟨⟨Z591,Z4733,Z591,Z591⟩,⟨(R u96 Z1601 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5069,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1848,(R Z6754 u74 74),Z1848,Z1848⟩,⟨Z2648,(R Z7578 u89 89),Z2648,Z2648⟩,Z3825⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4186,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5298,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2026 u119 119),(R Z6986 u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3052⟩,⟨⟨Z391,Z4462,Z391,Z391⟩,⟨(R u96 Z1450 96),Z5998,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2235 123),(R Z7189 u74 74),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3372⟩,⟨⟨Z654,Z4778,Z654,Z654⟩,⟨(R u96 Z1648 96),(R (R Z6455 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z7398,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3619⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5116,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1869,Z6784,Z1869,Z1869⟩,⟨(R Z2680 u114 114),(R (R Z7643 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3874⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4258,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1232 96),Z5396,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),(R Z7057 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u125 Z3151 125)⟩,⟨⟨Z478,Z4570,Z478,Z478⟩,⟨(R u32 Z1521 32),Z6107,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R Z7222 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3418⟩,⟨⟨Z697,Z4909,Z697,Z697⟩,⟨(R (R Z1737 u33 33) u50 50),Z6540,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3660⟩,⟨⟨Z999,Z5158,Z999,Z999⟩,⟨(R Z1920 u97 97),(R (R Z6819 u21 21) u85 85),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2776,(R Z7707 u89 89),Z2776,Z2776⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,Z5176,Z1017,Z1017⟩,⟨Z1929,(R Z6829 u89 89),Z1929,Z1929⟩,(R Z2785 u114 114)⟩,⟨⟨Z282,Z4278,Z282,Z282⟩,⟨(R u96 Z1242 96),Z5417,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z7068,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u125 (R Z3157 u121 121) 125)⟩,⟨⟨(R Z484 u9 9),Z4590,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1532 32),Z6130,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,(R (R (R Z7232 u21 21) u74 74) u85 85),Z2295,Z2295⟩,Z3427⟩,⟨⟨Z721,Z4916,Z721,Z721⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6578,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2474 112),Z7444,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4078,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1039,Z5230,Z1039,Z1039⟩,⟨Z1962,(R (R (R Z6905 u21 21) u74 74) u85 85),Z1962,Z1962⟩,(R Z2887 u119 119)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4346,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u122 Z1351 122),Z5743,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R Z2162 u58 58),(R (R Z7108 u21 21) u85 85),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z559,Z4670,Z559,Z559⟩,⟨(R u32 Z1574 32),(R Z6209 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z7298,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3467⟩,⟨⟨Z773,Z5030,Z773,Z773⟩,⟨Z1819,(R (R Z6736 u21 21) u85 85),Z1819,Z1819⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R Z7513 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩,Z3794⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4142,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1145 u85 85),Z5266,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u55 Z1993 55),Z6962,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u123 Z3032 123)⟩,⟨⟨Z353,Z4418,Z353,Z353⟩,⟨(R u32 Z1419 32),Z5955,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 Z2223 123),Z7146,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3328⟩,⟨⟨(R Z617 u74 74),Z4751,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1606 96),Z6370,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R (R Z7338 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3566⟩,⟨⟨Z895,Z5077,Z895,Z895⟩,⟨Z1854,Z6766,Z1854,Z1854⟩,⟨Z2661,Z7591,Z2661,Z2661⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4210,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,Z5330,Z1201,Z1201⟩,⟨(R u48 Z2032 48),(R Z7039 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z403,Z4490,Z403,Z403⟩,⟨Z1463,(R Z6035 u74 74),Z1463,Z1463⟩,⟨(R u48 Z2249 48),(R Z7202 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3385⟩,⟨⟨Z669,Z4816,Z669,Z669⟩,⟨(R u96 Z1653 96),(R (R Z6463 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z7403,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3637⟩,⟨⟨Z980,Z5138,Z980,Z980⟩,⟨(R (R Z1893 u5 5) u33 33),Z6796,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2748,(R (R Z7654 u21 21) u85 85),Z2748,Z2748⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z5186,Z1022,Z1022⟩,⟨Z1936,Z6839,Z1936,Z1936⟩,(R u55 Z2797 55)⟩,⟨⟨Z289,Z4294,Z289,Z289⟩,⟨Z1250,Z5464,Z1250,Z1250⟩,⟨Z2079,Z7082,Z2079,Z2079⟩,(R Z3182 u61 61)⟩,⟨⟨Z522,Z4606,Z522,Z522⟩,⟨(R u96 Z1546 96),Z6150,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2326 105),(R (R Z7240 u74 74) u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3439⟩,⟨⟨Z736,Z4927,Z736,Z736⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6717,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z7474,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4094,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨Z1969,(R Z6911 u74 74),Z1969,Z1969⟩,Z2892⟩,⟨⟨Z330,Z4366,Z330,Z330⟩,⟨Z1371,Z5757,Z1371,Z1371⟩,⟨(R u122 (R u105 Z2168 105) 122),(R (R Z7113 u21 21) u85 85),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z563,Z4690,Z563,Z563⟩,⟨(R u32 Z1578 32),(R (R Z6245 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z7310,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3493⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5061,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1828,Z6740,Z1828,Z1828⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7533,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3811⟩⟩,⟨⟨⟨Z184,Z4158,Z184,Z184⟩,⟨Z1154,Z5272,Z1154,Z1154⟩,⟨Z2010,(R (R Z6972 u21 21) u85 85),Z2010,Z2010⟩,(R u123 Z3043 123)⟩,⟨⟨Z379,Z4434,Z379,Z379⟩,⟨(R u32 Z1430 32),Z5974,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 (R u105 Z2227 105) 123),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,Z3337⟩,⟨⟨Z628,Z4763,Z628,Z628⟩,⟨(R u32 Z1629 32),(R (R Z6404 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,Z7353,Z2401,Z2401⟩,Z3596⟩,⟨⟨Z920,Z5093,Z920,Z920⟩,⟨Z1859,Z6771,Z1859,Z1859⟩,⟨Z2672,Z7607,Z2672,Z2672⟩,Z3860⟩⟩,⟨⟨⟨Z247,Z4230,Z247,Z247⟩,⟨(R u32 Z1210 32),Z5357,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R Z7043 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u125 Z3134 125)⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4530,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1489 u61 61),Z6050,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2260 48),(R Z7206 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3395⟩,⟨⟨Z677,Z4843,Z677,Z677⟩,⟨(R u96 Z1658 96),(R (R Z6473 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z7413,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3644⟩,⟨⟨Z986,Z5143,Z986,Z986⟩,⟨Z1899,(R (R Z6806 u21 21) u85 85),Z1899,Z1899⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7673 u21 21) u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z5202,Z1027,Z1027⟩,⟨Z1953,Z6850,Z1953,Z1953⟩,(R u55 (R Z2812 u51 51) 55)⟩,⟨⟨(R Z296 u66 66),Z4310,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5559,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z7089,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,(R u125 (R u122 Z3191 122) 125)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4626,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),(R Z6182 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u125 (R u105 Z2333 105) 125),(R Z7251 u74 74),(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,Z3454⟩,⟨⟨Z740,Z4940,Z740,Z740⟩,⟨Z1799,Z6721,Z1799,Z1799⟩,⟨(R u112 Z2482 112),Z7495,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,Z5258,Z1137,Z1137⟩,⟨Z1973,(R (R Z6934 u21 21) u85 85),Z1973,Z1973⟩,(R u122 Z2988 122)⟩,⟨⟨Z342,Z4382,Z342,Z342⟩,⟨(R u123 Z1396 123),Z5783,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2189,(R Z7122 u89 89),Z2189,Z2189⟩,Z3319⟩,⟨⟨Z568,Z4718,Z568,Z568⟩,⟨(R u32 Z1582 32),Z6272,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z7322,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5066,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1845,(R Z6751 u74 74),Z1845,Z1845⟩,⟨Z2645,(R (R Z7570 u21 21) u85 85),Z2645,Z2645⟩,Z3821⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4174,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1180,Z5286,Z1180,Z1180⟩,⟨Z2021,(R (R Z6977 u21 21) u85 85),Z2021,Z2021⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z385,Z4450,Z385,Z385⟩,⟨(R u96 Z1444 96),Z5992,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 (R u105 Z2231 105) 123),(R Z7180 u74 74),(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,Z3352⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4773,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z7364,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3616⟩,⟨⟨Z936,Z5106,Z936,Z936⟩,⟨Z1866,Z6780,Z1866,Z1866⟩,⟨(R Z2676 u114 114),(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3864⟩⟩,⟨⟨⟨Z263,Z4246,Z263,Z263⟩,⟨(R u32 Z1219 32),Z5380,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R Z7048 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u125 Z3145 125)⟩,⟨⟨Z472,Z4554,Z472,Z472⟩,⟨(R (R Z1513 u85 85) u89 89),Z6078,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R Z7217 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3413⟩,⟨⟨Z692,Z4876,Z692,Z692⟩,⟨(R Z1734 u33 33),Z6534,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2456 48),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3651⟩,⟨⟨Z991,Z5147,Z991,Z991⟩,⟨Z1911,Z6810,Z1911,Z1911⟩,⟨Z2770,(R Z7699 u89 89),Z2770,Z2770⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4062,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5217,Z1031,Z1031⟩,⟨Z1957,(R (R Z6889 u21 21) u85 85),Z1957,Z1957⟩,Z2866⟩,⟨⟨Z308,Z4330,Z308,Z308⟩,⟨Z1315,Z5666,Z1315,Z1315⟩,⟨Z2136,Z7099,Z2136,Z2136⟩,(R u125 (R u123 Z3249 123) 125)⟩,⟨⟨Z545,Z4646,Z545,Z545⟩,⟨(R u96 Z1560 96),(R Z6194 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2339 105),(R Z7266 u74 74),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3462⟩,⟨⟨Z749,Z4971,Z749,Z749⟩,⟨(R Z1814 u97 97),(R Z6731 u74 74),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3762⟩⟩,⟨⟨⟨Z158,Z4126,Z158,Z158⟩,⟨Z1141,Z5262,Z1141,Z1141⟩,⟨Z1977,Z6953,Z1977,Z1977⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨⟨Z349,Z4398,Z349,Z349⟩,⟨(R Z1407 u89 89),Z5817,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2214 u59 59),Z7131,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3324⟩,⟨⟨(R Z612 u74 74),Z4734,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1602 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R (R Z7333 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5070,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R Z6755 u74 74),Z1850,Z1850⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7579 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3829⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4190,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5303,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2027 u119 119),Z6993,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z392,Z4466,Z392,Z392⟩,⟨(R u96 Z1451 96),Z6006,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2242,Z2242⟩,Z3375⟩,⟨⟨Z660,Z4779,Z660,Z660⟩,⟨(R u96 Z1649 96),(R (R Z6457 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3620⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5122,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1870,Z6787,Z1870,Z1870⟩,⟨(R u125 (R u113 Z2712 113) 125),(R (R Z7644 u21 21) u85 85),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z3875⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4262,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1235 96),Z5402,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z7058,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u125 (R Z3152 u121 121) 125)⟩,⟨⟨(R Z480 u9 9),Z4574,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1522 32),Z6110,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3420⟩,⟨⟨Z706,Z4910,Z706,Z706⟩,⟨Z1749,Z6548,Z1749,Z1749⟩,⟨(R u48 Z2467 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3661⟩,⟨⟨Z1005,Z5160,Z1005,Z1005⟩,⟨(R Z1922 u97 97),(R (R Z6820 u21 21) u85 85),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2780,(R Z7718 u89 89),Z2780,Z2780⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z5183,Z1018,Z1018⟩,⟨Z1930,(R Z6830 u89 89),Z1930,Z1930⟩,(R Z2786 u114 114)⟩,⟨⟨Z283,Z4282,Z283,Z283⟩,⟨(R u96 Z1244 96),Z5422,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3158⟩,⟨⟨Z512,Z4594,Z512,Z512⟩,⟨(R u32 Z1533 32),Z6134,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R (R (R Z7233 u21 21) u74 74) u85 85),Z2304,Z2304⟩,Z3434⟩,⟨⟨(R Z723 u74 74),Z4921,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z7447,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4082,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1040,Z5236,Z1040,Z1040⟩,⟨Z1963,(R (R Z6906 u74 74) u89 89),Z1963,Z1963⟩,(R Z2888 u119 119)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4354,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5744,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2164 105),(R (R Z7109 u21 21) u85 85),(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z560,Z4678,Z560,Z560⟩,⟨(R u32 Z1575 32),(R Z6210 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z7302,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3488⟩,⟨⟨Z774,Z5058,Z774,Z774⟩,⟨Z1821,(R Z6737 u89 89),Z1821,Z1821⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7522,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3799⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4146,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1146 u85 85),Z5267,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u55 Z1996 55),Z6965,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u123 Z3033 123)⟩,⟨⟨Z354,Z4422,Z354,Z354⟩,⟨(R u32 Z1424 32),Z5958,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2224,Z7147,Z2224,Z2224⟩,Z3331⟩,⟨⟨Z618,Z4754,Z618,Z618⟩,⟨(R u96 Z1607 96),Z6377,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R Z7343 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3589⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5083,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1856,(R (R Z6767 u21 21) u85 85),Z1856,Z1856⟩,⟨Z2662,Z7597,Z2662,Z2662⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4214,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z5331,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R Z7040 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z404,Z4498,Z404,Z404⟩,⟨Z1466,Z6042,Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3392⟩,⟨⟨Z670,Z4817,Z670,Z670⟩,⟨(R u96 Z1654 96),(R (R Z6469 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z7405,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3639⟩,⟨⟨Z983,Z5139,Z983,Z983⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6797,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2749,(R (R Z7655 u21 21) u85 85),Z2749,Z2749⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4030,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨Z1943,Z6840,Z1943,Z1943⟩,(R u55 Z2807 55)⟩,⟨⟨Z293,Z4298,Z293,Z293⟩,⟨Z1255,Z5471,Z1255,Z1255⟩,⟨(R u105 Z2110 105),(R (R Z7083 u21 21) u85 85),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R Z3184 u58 58)⟩,⟨⟨Z531,Z4610,Z531,Z531⟩,⟨(R u96 Z1547 96),(R Z6174 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 (R u105 Z2327 105) 125),(R (R Z7242 u74 74) u89 89),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,Z3445⟩,⟨⟨Z737,Z4929,Z737,Z737⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6718,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z5250,Z1115,Z1115⟩,⟨Z1970,(R (R Z6920 u21 21) u85 85),Z1970,Z1970⟩,(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z334,Z4370,Z334,Z334⟩,⟨Z1374,Z5758,Z1374,Z1374⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z7118 u89 89),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z564,Z4694,Z564,Z564⟩,⟨(R u32 Z1579 32),(R (R Z6246 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z7311,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5062,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,Z6742,Z1834,Z1834⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3813⟩⟩,⟨⟨⟨Z185,Z4162,Z185,Z185⟩,⟨(R u55 Z1155 55),Z5277,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2014,(R (R Z6973 u21 21) u85 85),Z2014,Z2014⟩,(R u123 Z3044 123)⟩,⟨⟨Z380,Z4438,Z380,Z380⟩,⟨(R u32 Z1431 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2228 105),(R (R Z7177 u74 74) u89 89),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3339⟩,⟨⟨Z634,Z4768,Z634,Z634⟩,⟨(R u32 Z1642 32),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z7354,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3613⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5097,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1860,Z6773,Z1860,Z1860⟩,⟨Z2673,Z7618,Z2673,Z2673⟩,Z3861⟩⟩,⟨⟨⟨Z258,Z4234,Z258,Z258⟩,⟨(R u32 Z1212 32),Z5361,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),(R Z7044 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u125 Z3135 125)⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4534,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R (R Z1490 u21 21) u61 61),(R (R Z6053 u21 21) u85 85),(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u48 Z2261 48),(R Z7209 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3397⟩,⟨⟨Z678,Z4854,Z678,Z678⟩,⟨Z1712,(R (R Z6474 u21 21) u85 85),Z1712,Z1712⟩,⟨(R u112 Z2435 112),Z7414,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3645⟩,⟨⟨Z988,Z5144,Z988,Z988⟩,⟨Z1901,(R Z6807 u89 89),Z1901,Z1901⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7688 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,Z5203,Z1028,Z1028⟩,⟨Z1954,Z6857,Z1954,Z1954⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨⟨(R Z298 u66 66),Z4314,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1307,Z5562,Z1307,Z1307⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R Z7095 u21 21) u85 85),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,(R u125 Z3193 125)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4634,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2335 125),(R Z7257 u74 74),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3455⟩,⟨⟨Z745,Z4945,Z745,Z745⟩,⟨Z1808,Z6722,Z1808,Z1808⟩,⟨(R u112 Z2483 112),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z5259,Z1138,Z1138⟩,⟨Z1974,(R (R Z6947 u21 21) u85 85),Z1974,Z1974⟩,(R u122 Z2991 122)⟩,⟨⟨Z346,Z4386,Z346,Z346⟩,⟨(R u123 Z1404 123),Z5784,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2198,(R Z7123 u89 89),Z2198,Z2198⟩,Z3320⟩,⟨⟨Z588,Z4722,Z588,Z588⟩,⟨(R u96 Z1599 96),Z6274,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z7323,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3501⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5067,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1846,(R (R (R Z6752 u21 21) u74 74) u85 85),Z1846,Z1846⟩,⟨Z2646,(R (R Z7572 u21 21) u85 85),Z2646,Z2646⟩,Z3823⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4178,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1191,Z5288,Z1191,Z1191⟩,⟨(R Z2024 u119 119),(R Z6982 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z386,Z4454,Z386,Z386⟩,⟨(R u96 Z1445 96),Z5994,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2232 123),(R Z7182 u74 74),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3357⟩,⟨⟨Z647,Z4774,Z647,Z647⟩,⟨(R u96 Z1646 96),(R (R Z6453 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z7371,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3617⟩,⟨⟨Z941,Z5107,Z941,Z941⟩,⟨Z1867,(R (R Z6781 u21 21) u85 85),Z1867,Z1867⟩,⟨(R Z2677 u114 114),(R (R (R Z7637 u21 21) u85 85) u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3866⟩⟩,⟨⟨⟨Z267,Z4250,Z267,Z267⟩,⟨(R u32 Z1221 32),Z5390,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z7055,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 Z3146 125)⟩,⟨⟨Z475,Z4558,Z475,Z475⟩,⟨Z1519,(R Z6102 u74 74),Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R Z7218 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3415⟩,⟨⟨Z694,Z4888,Z694,Z694⟩,⟨(R (R Z1735 u33 33) u50 50),Z6536,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z7424 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3654⟩,⟨⟨Z992,Z5149,Z992,Z992⟩,⟨(R Z1918 u97 97),Z6812,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2774,(R Z7700 u89 89),Z2774,Z2774⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,Z5225,Z1036,Z1036⟩,⟨Z1958,Z6893,Z1958,Z1958⟩,Z2878⟩,⟨⟨Z309,Z4334,Z309,Z309⟩,⟨Z1321,Z5681,Z1321,Z1321⟩,⟨Z2151,Z7101,Z2151,Z2151⟩,(R u125 (R u123 Z3250 123) 125)⟩,⟨⟨Z548,Z4658,Z548,Z548⟩,⟨(R u96 Z1561 96),(R Z6198 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 (R u105 Z2340 105) 125),Z7293,(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,Z3463⟩,⟨⟨Z761,Z4981,Z761,Z761⟩,⟨(R Z1815 u97 97),Z6732,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2511 113),(R (R Z7506 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,⟨(R Z1142 u85 85),Z5263,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1988,Z6954,Z1988,Z1988⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,⟨⟨Z350,Z4406,Z350,Z350⟩,⟨Z1413,(R Z5887 u74 74),Z1413,Z1413⟩,⟨(R u105 Z2217 105),Z7132,(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3325⟩,⟨⟨(R Z613 u74 74),Z4737,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1603 96),Z6326,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5071,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,(R Z6756 u74 74),Z1851,Z1851⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7582 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4194,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5304,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2028 u119 119),Z6996,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3077 u59 59)⟩,⟨⟨Z398,Z4474,Z398,Z398⟩,⟨(R u96 Z1452 96),Z6008,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R Z7192 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3380⟩,⟨⟨Z666,Z4785,Z666,Z666⟩,⟨(R u96 Z1650 96),(R (R Z6458 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z7400 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3632⟩,⟨⟨Z967,Z5127,Z967,Z967⟩,⟨Z1871,Z6788,Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R (R Z7646 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3876⟩⟩,⟨⟨⟨Z276,Z4266,Z276,Z276⟩,⟨(R u96 Z1236 96),Z5406,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z7059,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u125 (R Z3153 u121 121) 125)⟩,⟨⟨(R Z481 u9 9),Z4578,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1523 32),Z6114,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3422⟩,⟨⟨(R Z718 u74 74),Z4911,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6552,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2471 48),(R (R Z7429 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3663⟩,⟨⟨Z1014,Z5163,Z1014,Z1014⟩,⟨(R Z1923 u97 97),(R (R Z6821 u21 21) u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2781 u114 114),Z7742,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26146 ok26146)
